/-
  Wave 87 — CLAUDE_AUDIT E21: Fail-Closed `zedc proof --audit` Classification
  Guaranteeing Refuted / Unproved `@ensure` Never Yields `pure_proved`
  (`verify/lean/ProofAuditNoFalsePureProvedSound.lean`).

  Standalone zero-trust Lean 4.36.0 formalization (ZERO Mathlib, ZERO `sorry`,
  ZERO `axiom`, ZERO `admit`, ZERO `unsafe`, ZERO `implemented_by`).

  Aligned with:
    - `zed/selfhost/verify/proof_audit/audit_report.zed`
    - `zed/selfhost/verify/proof_audit/trust_closure.zed`
    - `zed/selfhost/verify/proof_audit/evidence_records.zed`
    - `zed/selfhost/verify/proof_audit/cache_verdict_audit.zed`
    - `zed/selfhost/zedc/cli_tools_wire/trust_and_cache_dispatch.zed`

  Contents:
    1. Worst-case `TrustTier` lattice, rank ordering, canonical labels, and
       exact biconditional characterization of `pure_proved`.
    2. `@ensure` obligation discharge model (`mechanicallyProved`, `refuted`,
       `unproved`, `dischargedByAssume`, `dischargedByForeign`,
       `dischargedByWaiver`, `unverifiedCallee`), record header / digest
       verification, and fail-closed lowering to `SymbolNode` + `OpenObligation`.
    3. E21 transitive trust closure, reserved unverified-callee markers,
       node integrity checks, and transitive unverified-helper (`#propTrue`)
       waiver propagation.
    4. Cache-bypassing (`--no-cache`) forged verdict detection, strict /
       non-strict CLI dispatch (`dispatchProofAudit`), and fail-closed
       checked-record auditing (`auditCheckedRecords`).
    5. Master soundness theorem `proof_audit_no_false_pure_proved_sound`.
    6. Five concrete negative-control refutation theorems ruling out buggy
       variants (waiver-ignoring tiering, missing helper waiver propagation,
       zero-digest acceptance, trusting forged cached `pure_proved`, and
       non-strict acceptance of refuted/unproved `@ensure`).
-/

namespace Zed.ProofAudit.E21NoFalsePureProved

/-! ## Section 1: Trust-Tier Lattice & Worst-Case Classification -/

/-- Deterministic worst-case trust tier (`audit_report.zed`). -/
inductive TrustTier where
  | pureProved
  | capabilityGranted
  | assumedAxiom
  | foreignFfi
  | unverifiedWaiver
  deriving DecidableEq, Repr

/-- Monotonic risk rank (`0` = strongest, `4` = weakest). -/
def trustTierRank : TrustTier → Nat
  | .pureProved        => 0
  | .capabilityGranted => 1
  | .assumedAxiom      => 2
  | .foreignFfi        => 3
  | .unverifiedWaiver  => 4

/-- Canonical snake-case CLI/JSON label (`TIER_LABELS` in `audit_report.zed`). -/
def trustTierLabel : TrustTier → String
  | .pureProved        => "pure_proved"
  | .capabilityGranted => "capability_granted"
  | .assumedAxiom      => "assumed_axiom"
  | .foreignFfi        => "foreign_ffi"
  | .unverifiedWaiver  => "unverified_waiver"

theorem trustTierLabel_injective {t1 t2 : TrustTier}
    (h : trustTierLabel t1 = trustTierLabel t2) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [trustTierLabel] at h ⊢

theorem trustTierLabel_eq_pureProved_iff (t : TrustTier) :
    trustTierLabel t = "pure_proved" ↔ t = .pureProved := by
  cases t <;> simp [trustTierLabel]

theorem trustTierRank_injective {t1 t2 : TrustTier}
    (h : trustTierRank t1 = trustTierRank t2) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [trustTierRank] at h ⊢

theorem trustTierRank_le_four (t : TrustTier) : trustTierRank t ≤ 4 := by
  cases t <;> decide

/-- Worst-case supremum on `TrustTier`. -/
def TrustTier.join (a b : TrustTier) : TrustTier :=
  if trustTierRank a ≤ trustTierRank b then b else a

theorem TrustTier.rank_join_ge_left (a b : TrustTier) :
    trustTierRank a ≤ trustTierRank (TrustTier.join a b) := by
  unfold TrustTier.join
  split
  · assumption
  · exact Nat.le_refl _

theorem TrustTier.rank_join_ge_right (a b : TrustTier) :
    trustTierRank b ≤ trustTierRank (TrustTier.join a b) := by
  unfold TrustTier.join
  split
  · exact Nat.le_refl _
  · rename_i h
    exact Nat.le_of_lt (Nat.lt_of_not_le h)

/-! ## Section 2: Propositions, Trust Obligations & Closure Structures -/

/-- Canonical `PreSpecZir` proposition AST (`trust_closure.zed`). -/
inductive PreSpecProp where
  | propTrue
  | propEq (lhs rhs : String)
  | propLe (lhs rhs : String)
  | propAnd (lhs rhs : String)
  | propImplies (lhs rhs : String)
  | propCall (name arg : String)
  deriving DecidableEq, Repr

/-- True iff the proposition is a non-trivial `@ensure`/`@spec` claim. -/
def PreSpecProp.isNonTrivial : PreSpecProp → Bool
  | .propTrue => false
  | _         => true

/-- Unchecked `@assume` axiom obligation. -/
structure AssumeAxiom where
  symbol  : String
  axiomId : String
  prop    : PreSpecProp
  deriving DecidableEq, Repr

/-- Foreign function interface (`@foreign`) trust boundary. -/
structure ForeignBoundary where
  symbol      : String
  libName     : String
  cSym        : String
  commutesAll : Bool
  deriving DecidableEq, Repr

/-- Capability grant required from `zed.manifest`. -/
structure CapabilityGrant where
  symbol      : String
  manifestCap : String
  scope       : String
  deriving DecidableEq, Repr

/-- Unverified waiver obligation (including refuted/unproved `@ensure` and unverified helpers). -/
structure UnverifiedWaiver where
  symbol   : String
  waiverId : String
  reason   : String
  deriving DecidableEq, Repr

/-- Verified transitive trust closure (`AuditClosure` in `trust_closure.zed`). -/
structure AuditClosure where
  rootSymbol        : String
  rootPreSpecProp   : PreSpecProp
  visitedSymbols    : List String
  assumes           : List AssumeAxiom
  foreigns          : List ForeignBoundary
  capabilities      : List CapabilityGrant
  waivers           : List UnverifiedWaiver
  cyclesDetected    : Nat
  dirtyConeBypassed : Nat
  closureDigest     : Nat
  deriving DecidableEq, Repr

/-- Worst-case trust-tier classifier (`classify_trust_tier` in `audit_report.zed`). -/
def classifyTrustTier (cl : AuditClosure) : TrustTier :=
  if !cl.waivers.isEmpty then .unverifiedWaiver
  else if !cl.foreigns.isEmpty then .foreignFfi
  else if !cl.assumes.isEmpty then .assumedAxiom
  else if !cl.capabilities.isEmpty then .capabilityGranted
  else .pureProved

/-- Trust-only evidence predicate (`closure_has_trust_only_evidence` in `trust_closure.zed`). -/
def closureHasTrustOnlyEvidence (cl : AuditClosure) : Bool :=
  !cl.assumes.isEmpty || !cl.foreigns.isEmpty || !cl.waivers.isEmpty

theorem classifyTrustTier_pureProved_iff (cl : AuditClosure) :
    classifyTrustTier cl = .pureProved ↔
      cl.waivers = [] ∧ cl.foreigns = [] ∧ cl.assumes = [] ∧ cl.capabilities = [] := by
  unfold classifyTrustTier
  cases hw : cl.waivers <;> cases hf : cl.foreigns <;> cases ha : cl.assumes <;> cases hc : cl.capabilities <;>
    simp

theorem classifyTrustTier_nonempty_waivers (cl : AuditClosure) (h : cl.waivers ≠ []) :
    classifyTrustTier cl = .unverifiedWaiver := by
  unfold classifyTrustTier
  cases hw : cl.waivers with
  | nil => exact absurd hw h
  | cons _ _ => simp

theorem classifyTrustTier_waivers_ne_pureProved (cl : AuditClosure) (h : cl.waivers ≠ []) :
    classifyTrustTier cl ≠ .pureProved := by
  rw [classifyTrustTier_nonempty_waivers cl h]
  intro heq
  cases heq

theorem classifyTrustTier_foreigns_ne_pureProved (cl : AuditClosure) (h : cl.foreigns ≠ []) :
    classifyTrustTier cl ≠ .pureProved := by
  intro hp
  have ⟨_, hf, _, _⟩ := (classifyTrustTier_pureProved_iff cl).mp hp
  exact h hf

theorem classifyTrustTier_assumes_ne_pureProved (cl : AuditClosure) (h : cl.assumes ≠ []) :
    classifyTrustTier cl ≠ .pureProved := by
  intro hp
  have ⟨_, _, ha, _⟩ := (classifyTrustTier_pureProved_iff cl).mp hp
  exact h ha

theorem classifyTrustTier_caps_ne_pureProved (cl : AuditClosure) (h : cl.capabilities ≠ []) :
    classifyTrustTier cl ≠ .pureProved := by
  intro hp
  have ⟨_, _, _, hc⟩ := (classifyTrustTier_pureProved_iff cl).mp hp
  exact h hc

theorem closureHasTrustOnlyEvidence_ne_pureProved (cl : AuditClosure)
    (h : closureHasTrustOnlyEvidence cl = true) :
    classifyTrustTier cl ≠ .pureProved := by
  intro hp
  have ⟨hw, hf, ha, _⟩ := (classifyTrustTier_pureProved_iff cl).mp hp
  simp [closureHasTrustOnlyEvidence, hw, hf, ha] at h

private def rankOfFlags (w f a c : Bool) : Nat :=
  if w then 4 else if f then 3 else if a then 2 else if c then 1 else 0

private theorem rankOfFlags_monotone (w f a c w' f' a' c' : Bool)
    (hw : w = true → w' = true) (hf : f = true → f' = true)
    (ha : a = true → a' = true) (hc : c = true → c' = true) :
    rankOfFlags w f a c ≤ rankOfFlags w' f' a' c' := by
  cases w <;> cases f <;> cases a <;> cases c <;>
    cases w' <;> cases f' <;> cases a' <;> cases c' <;>
    simp [rankOfFlags] at hw hf ha hc ⊢

private theorem nonEmpty_append_left {α : Type} (xs ys : List α)
    (h : (!xs.isEmpty) = true) : (!(xs ++ ys).isEmpty) = true := by
  cases xs with
  | nil => simp at h
  | cons _ _ => simp

private theorem trustTierRank_classify_eq_flags (cl : AuditClosure) :
    trustTierRank (classifyTrustTier cl) =
      rankOfFlags (!cl.waivers.isEmpty) (!cl.foreigns.isEmpty)
        (!cl.assumes.isEmpty) (!cl.capabilities.isEmpty) := by
  unfold classifyTrustTier rankOfFlags
  cases (!cl.waivers.isEmpty) <;> cases (!cl.foreigns.isEmpty) <;>
    cases (!cl.assumes.isEmpty) <;> cases (!cl.capabilities.isEmpty) <;> rfl

/-- Extending any obligation list of a closure never lowers its worst-case risk rank. -/
theorem classifyTrustTier_monotone_extend (cl : AuditClosure)
    (da : List AssumeAxiom) (df : List ForeignBoundary)
    (dc : List CapabilityGrant) (dw : List UnverifiedWaiver) :
    trustTierRank (classifyTrustTier cl) ≤
      trustTierRank (classifyTrustTier
        { cl with
          assumes      := cl.assumes ++ da
          foreigns     := cl.foreigns ++ df
          capabilities := cl.capabilities ++ dc
          waivers      := cl.waivers ++ dw }) := by
  rw [trustTierRank_classify_eq_flags, trustTierRank_classify_eq_flags]
  exact rankOfFlags_monotone _ _ _ _ _ _ _ _
    (nonEmpty_append_left cl.waivers dw)
    (nonEmpty_append_left cl.foreigns df)
    (nonEmpty_append_left cl.assumes da)
    (nonEmpty_append_left cl.capabilities dc)

/-! ## Section 3: `@ensure` Obligation Discharge & Checked Verification Records -/

/-- Qualified `(moduleName, funcName)` key (`evidence_records.zed`). -/
structure QualifiedFuncKey where
  moduleName : String
  funcName   : String
  deriving DecidableEq, Repr

/-- Explicit callee reference distinguishing resolved qualified callees from unverified callees. -/
inductive CalleeRef where
  | verifiedCallee (key : QualifiedFuncKey)
  | unverifiedCallee (raw : String)
  deriving DecidableEq, Repr

/-- How a single `@ensure` / `@spec` proof obligation was discharged (or failed). -/
inductive ObligationDischarge where
  | mechanicallyProved (proofDigest : Nat)
  | refuted (counterexample : String)
  | unproved (reason : String)
  | dischargedByAssume (axiomId : String)
  | dischargedByForeign (libName cSym : String) (commutesAll : Bool)
  | dischargedByWaiver (waiverId reason : String)
  | unverifiedCallee (callee : String)
  deriving DecidableEq, Repr

/-- True iff the discharge is a genuine non-zero mechanical proof certificate. -/
def ObligationDischarge.isSoundMechanicalProof : ObligationDischarge → Bool
  | .mechanicallyProved d => d != 0
  | _                     => false

/-- True iff the discharge represents a refuted, unproved, zero-digest, or unverified-callee `@ensure`. -/
def ObligationDischarge.isRefutedOrUnproved : ObligationDischarge → Bool
  | .refuted _            => true
  | .unproved _           => true
  | .mechanicallyProved d => d == 0
  | .unverifiedCallee _   => true
  | _                     => false

/-- Single checked proof obligation attached to a function record. -/
structure ProofObligationRecord where
  obligationId : String
  prop         : PreSpecProp
  discharge    : ObligationDischarge
  deriving DecidableEq, Repr

/-- Checked verification record for one qualified function (`evidence_records.zed`). -/
structure CheckedVerificationRecord where
  key             : QualifiedFuncKey
  checked         : Bool
  preSpecProp     : PreSpecProp
  callees         : List CalleeRef
  obligations     : List ProofObligationRecord
  capabilities    : List CapabilityGrant
  dirtyConeCached : Bool
  evidenceDigest  : Nat
  expectedDigest  : Nat
  deriving DecidableEq, Repr

/-- Fail-closed open-obligation category preventing silent `pure_proved` verdicts. -/
inductive OpenObligationKind where
  | refutedEnsure (detail : String)
  | unprovedEnsure (detail : String)
  | unverifiedCallee (callee : String)
  | uncheckedFunction
  | trustOnlyDischarge (tag : String)
  | corruptedEvidenceDigest
  deriving DecidableEq, Repr

structure OpenObligation where
  symbol : String
  kind   : OpenObligationKind
  deriving DecidableEq, Repr

/-- Blocking predicate matching `is_blocking_open_obligation` in `evidence_records.zed`. -/
def isBlockingOpenObligation (ob : OpenObligation) (failOnTrustOnly : Bool) : Bool :=
  match ob.kind with
  | .refutedEnsure _         => true
  | .unprovedEnsure _        => true
  | .unverifiedCallee _      => true
  | .uncheckedFunction       => true
  | .corruptedEvidenceDigest => true
  | .trustOnlyDischarge tag  => failOnTrustOnly || tag.startsWith "waiver:"

/-- Evidence digest check (`verify_record_evidence_digest` in `evidence_records.zed`). -/
def verifyRecordEvidenceDigest (rec : CheckedVerificationRecord) : Bool :=
  rec.evidenceDigest != 0 && rec.evidenceDigest == rec.expectedDigest

/-- Canonical qualified symbol formatting `<module>::<name>`. -/
def qualifySymbol (modName fnName : String) : String :=
  modName ++ "::" ++ fnName

/-- Reserved E21 unverified/unknown/external/waived callee edge prefixes (`trust_closure.zed`). -/
def isUnverifiedCalleeEdge (callee : String) : Bool :=
  callee.startsWith "unknown("
  || callee.startsWith "unverified_callee:"
  || callee.startsWith "unverified:"
  || callee.startsWith "external:"
  || callee.startsWith "extern:"
  || callee.startsWith "ffi:"
  || callee.startsWith "waived:"

/-- Single lowered obligation accumulator. -/
structure LoweredObligations where
  assumes  : List AssumeAxiom
  foreigns : List ForeignBoundary
  waivers  : List UnverifiedWaiver
  openObs  : List OpenObligation
  proved   : Nat
  trust    : Nat
  deriving DecidableEq, Repr

/-- Lowers a list of `ProofObligationRecord`s fail-closed (`lower_record_obligations`). -/
def lowerObligations (qsym : String) : List ProofObligationRecord → LoweredObligations
  | [] => ⟨[], [], [], [], 0, 0⟩
  | ob :: rest =>
      let tail := lowerObligations qsym rest
      match ob.discharge with
      | .mechanicallyProved pd =>
          if pd == 0 then
            { tail with
              waivers := ⟨qsym, "zero_proof_digest", ob.obligationId⟩ :: tail.waivers
              openObs := ⟨qsym, .unprovedEnsure ("zero_proof_digest:" ++ ob.obligationId)⟩ :: tail.openObs }
          else
            { tail with proved := tail.proved + 1 }
      | .refuted cex =>
          { tail with
            waivers := ⟨qsym, "refuted_ensure", ob.obligationId ++ ":" ++ cex⟩ :: tail.waivers
            openObs := ⟨qsym, .refutedEnsure (ob.obligationId ++ ":" ++ cex)⟩ :: tail.openObs }
      | .unproved why =>
          { tail with
            waivers := ⟨qsym, "unproved_ensure", ob.obligationId ++ ":" ++ why⟩ :: tail.waivers
            openObs := ⟨qsym, .unprovedEnsure (ob.obligationId ++ ":" ++ why)⟩ :: tail.openObs }
      | .dischargedByAssume ax =>
          { tail with
            assumes := ⟨qsym, ax, ob.prop⟩ :: tail.assumes
            openObs := ⟨qsym, .trustOnlyDischarge ("assume:" ++ ax)⟩ :: tail.openObs
            trust   := tail.trust + 1 }
      | .dischargedByForeign lib csym comm =>
          { tail with
            foreigns := ⟨qsym, lib, csym, comm⟩ :: tail.foreigns
            openObs  := ⟨qsym, .trustOnlyDischarge ("foreign:" ++ lib ++ ":" ++ csym)⟩ :: tail.openObs
            trust    := tail.trust + 1 }
      | .dischargedByWaiver wid why =>
          { tail with
            waivers := ⟨qsym, wid, why⟩ :: tail.waivers
            openObs := ⟨qsym, .trustOnlyDischarge ("waiver:" ++ wid)⟩ :: tail.openObs
            trust   := tail.trust + 1 }
      | .unverifiedCallee callee =>
          { tail with
            waivers := ⟨qsym, "unverified_callee", callee⟩ :: tail.waivers
            openObs := ⟨qsym, .unverifiedCallee callee⟩ :: tail.openObs }

/-- Refuted `@ensure` always emits a waiver and a blocking open obligation. -/
theorem lowerObligations_refuted_emits_waiver_and_blocking (qsym : String)
    (obs : List ProofObligationRecord) (ob : ProofObligationRecord) (cex : String)
    (hMem : ob ∈ obs) (hRef : ob.discharge = .refuted cex) :
    (lowerObligations qsym obs).waivers ≠ [] ∧
      ∃ oo ∈ (lowerObligations qsym obs).openObs, isBlockingOpenObligation oo false = true := by
  induction obs with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTl
      · simp only [lowerObligations, hRef]
        refine ⟨by simp, ⟨qsym, .refutedEnsure (ob.obligationId ++ ":" ++ cex)⟩, by simp, rfl⟩
      · have ⟨hw, oo, hoo, hblk⟩ := ih hTl
        simp only [lowerObligations]
        cases hd.discharge with
        | mechanicallyProved pd =>
            by_cases h0 : pd == 0
            · simp only [h0, ↓reduceIte]
              exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
            · simp only [h0, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hw, oo, hoo, hblk⟩
        | refuted _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | unproved _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByAssume _ =>
            exact ⟨hw, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByForeign _ _ _ =>
            exact ⟨hw, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByWaiver _ _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | unverifiedCallee _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩

/-- Unproved `@ensure` always emits a waiver and a blocking open obligation. -/
theorem lowerObligations_unproved_emits_waiver_and_blocking (qsym : String)
    (obs : List ProofObligationRecord) (ob : ProofObligationRecord) (why : String)
    (hMem : ob ∈ obs) (hUnp : ob.discharge = .unproved why) :
    (lowerObligations qsym obs).waivers ≠ [] ∧
      ∃ oo ∈ (lowerObligations qsym obs).openObs, isBlockingOpenObligation oo false = true := by
  induction obs with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTl
      · simp only [lowerObligations, hUnp]
        refine ⟨by simp, ⟨qsym, .unprovedEnsure (ob.obligationId ++ ":" ++ why)⟩, by simp, rfl⟩
      · have ⟨hw, oo, hoo, hblk⟩ := ih hTl
        simp only [lowerObligations]
        cases hd.discharge with
        | mechanicallyProved pd =>
            by_cases h0 : pd == 0
            · simp only [h0, ↓reduceIte]
              exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
            · simp only [h0, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hw, oo, hoo, hblk⟩
        | refuted _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | unproved _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByAssume _ =>
            exact ⟨hw, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByForeign _ _ _ =>
            exact ⟨hw, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByWaiver _ _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | unverifiedCallee _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩

/-- Zero-digest mechanical proof always emits a waiver and a blocking open obligation. -/
theorem lowerObligations_zero_digest_emits_waiver_and_blocking (qsym : String)
    (obs : List ProofObligationRecord) (ob : ProofObligationRecord)
    (hMem : ob ∈ obs) (hZero : ob.discharge = .mechanicallyProved 0) :
    (lowerObligations qsym obs).waivers ≠ [] ∧
      ∃ oo ∈ (lowerObligations qsym obs).openObs, isBlockingOpenObligation oo false = true := by
  induction obs with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTl
      · simp only [lowerObligations, hZero, beq_self_eq_true, ↓reduceIte]
        refine ⟨by simp, ⟨qsym, .unprovedEnsure ("zero_proof_digest:" ++ ob.obligationId)⟩, by simp, rfl⟩
      · have ⟨hw, oo, hoo, hblk⟩ := ih hTl
        simp only [lowerObligations]
        cases hd.discharge with
        | mechanicallyProved pd =>
            by_cases h0 : pd == 0
            · simp only [h0, ↓reduceIte]
              exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
            · simp only [h0, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hw, oo, hoo, hblk⟩
        | refuted _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | unproved _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByAssume _ =>
            exact ⟨hw, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByForeign _ _ _ =>
            exact ⟨hw, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByWaiver _ _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | unverifiedCallee _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩

/-- Unverified-callee obligation always emits a waiver and a blocking open obligation. -/
theorem lowerObligations_unverifiedCallee_emits_waiver_and_blocking (qsym : String)
    (obs : List ProofObligationRecord) (ob : ProofObligationRecord) (callee : String)
    (hMem : ob ∈ obs) (hUnc : ob.discharge = .unverifiedCallee callee) :
    (lowerObligations qsym obs).waivers ≠ [] ∧
      ∃ oo ∈ (lowerObligations qsym obs).openObs, isBlockingOpenObligation oo false = true := by
  induction obs with
  | nil => cases hMem
  | cons hd tl ih =>
      simp only [List.mem_cons] at hMem
      rcases hMem with rfl | hTl
      · simp only [lowerObligations, hUnc]
        refine ⟨by simp, ⟨qsym, .unverifiedCallee callee⟩, by simp, rfl⟩
      · have ⟨hw, oo, hoo, hblk⟩ := ih hTl
        simp only [lowerObligations]
        cases hd.discharge with
        | mechanicallyProved pd =>
            by_cases h0 : pd == 0
            · simp only [h0, ↓reduceIte]
              exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
            · simp only [h0, Bool.false_eq_true, ↓reduceIte]
              exact ⟨hw, oo, hoo, hblk⟩
        | refuted _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | unproved _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByAssume _ =>
            exact ⟨hw, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByForeign _ _ _ =>
            exact ⟨hw, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | dischargedByWaiver _ _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩
        | unverifiedCallee _ =>
            exact ⟨by simp, oo, List.mem_cons_of_mem _ hoo, hblk⟩

/-- Any refuted, unproved, zero-digest, or unverified-callee obligation forces a waiver & blocking open obligation. -/
theorem lowerObligations_refuted_or_unproved_emits_waiver_and_blocking (qsym : String)
    (obs : List ProofObligationRecord) (ob : ProofObligationRecord)
    (hMem : ob ∈ obs) (hBad : ob.discharge.isRefutedOrUnproved = true) :
    (lowerObligations qsym obs).waivers ≠ [] ∧
      ∃ oo ∈ (lowerObligations qsym obs).openObs, isBlockingOpenObligation oo false = true := by
  cases hD : ob.discharge with
  | mechanicallyProved pd =>
      simp [ObligationDischarge.isRefutedOrUnproved, hD] at hBad
      subst hBad
      exact lowerObligations_zero_digest_emits_waiver_and_blocking qsym obs ob hMem hD
  | refuted cex =>
      exact lowerObligations_refuted_emits_waiver_and_blocking qsym obs ob cex hMem hD
  | unproved why =>
      exact lowerObligations_unproved_emits_waiver_and_blocking qsym obs ob why hMem hD
  | dischargedByAssume _ =>
      simp [ObligationDischarge.isRefutedOrUnproved, hD] at hBad
  | dischargedByForeign _ _ _ =>
      simp [ObligationDischarge.isRefutedOrUnproved, hD] at hBad
  | dischargedByWaiver _ _ =>
      simp [ObligationDischarge.isRefutedOrUnproved, hD] at hBad
  | unverifiedCallee callee =>
      exact lowerObligations_unverifiedCallee_emits_waiver_and_blocking qsym obs ob callee hMem hD

/-- If lowered obligations have zero waivers, foreigns, and assumes, EVERY obligation is a non-zero mechanical proof. -/
theorem lowerObligations_clean_implies_all_sound_proved (qsym : String)
    (obs : List ProofObligationRecord)
    (hw : (lowerObligations qsym obs).waivers = [])
    (hf : (lowerObligations qsym obs).foreigns = [])
    (ha : (lowerObligations qsym obs).assumes = []) :
    ∀ ob ∈ obs, ob.discharge.isSoundMechanicalProof = true := by
  induction obs with
  | nil =>
      intro _ hMem
      cases hMem
  | cons hd tl ih =>
      intro ob hMem
      simp only [List.mem_cons] at hMem
      simp only [lowerObligations] at hw hf ha
      cases hD : hd.discharge with
      | mechanicallyProved pd =>
          simp only [hD] at hw hf ha
          by_cases h0 : pd == 0
          · simp [h0] at hw
          · simp only [h0, Bool.false_eq_true, ↓reduceIte] at hw hf ha
            rcases hMem with rfl | hTl
            · simp [ObligationDischarge.isSoundMechanicalProof, hD]
              intro hEq
              exact h0 (beq_iff_eq.mpr hEq)
            · exact ih hw hf ha ob hTl
      | refuted _ => simp [hD] at hw
      | unproved _ => simp [hD] at hw
      | dischargedByAssume _ => simp [hD] at ha
      | dischargedByForeign _ _ _ => simp [hD] at hf
      | dischargedByWaiver _ _ => simp [hD] at hw
      | unverifiedCallee _ => simp [hD] at hw

/-- Lowers callees from a `CheckedVerificationRecord`. -/
def lowerCallees (qsym : String) : List CalleeRef → List String × List OpenObligation × List UnverifiedWaiver
  | [] => ([], [], [])
  | .verifiedCallee ck :: rest =>
      let (es, os, ws) := lowerCallees qsym rest
      (qualifySymbol ck.moduleName ck.funcName :: es, os, ws)
  | .unverifiedCallee raw :: rest =>
      let (es, os, ws) := lowerCallees qsym rest
      let cn := if raw == "" then "<empty>" else raw
      (("unverified_callee:" ++ cn) :: es,
       ⟨qsym, .unverifiedCallee cn⟩ :: os,
       ⟨qsym, "unverified_callee", cn⟩ :: ws)

/-- Header & empty-obligation check (`check_record_header` in `evidence_records.zed`). -/
def checkRecordHeader (qsym : String) (rec : CheckedVerificationRecord) :
    List OpenObligation × List UnverifiedWaiver :=
  let (o1, w1) :=
    if !rec.checked then
      ([⟨qsym, .uncheckedFunction⟩], [⟨qsym, "unchecked", "unchecked"⟩])
    else if !verifyRecordEvidenceDigest rec then
      ([⟨qsym, .corruptedEvidenceDigest⟩], [⟨qsym, "corrupt_evidence", "bad"⟩])
    else
      ([], [])
  if rec.obligations.isEmpty then
    (⟨qsym, .unprovedEnsure "no_checked_obligations"⟩ :: o1,
     ⟨qsym, "missing_obligation", "empty"⟩ :: w1)
  else
    (o1, w1)

/-- Single symbol node inside a `TrustGraph` (`trust_closure.zed`). -/
structure SymbolNode where
  symbol          : String
  preSpecProp     : PreSpecProp
  callees         : List String
  assumes         : List AssumeAxiom
  foreigns        : List ForeignBoundary
  capabilities    : List CapabilityGrant
  waivers         : List UnverifiedWaiver
  zediExportHash  : Nat
  expectedZedi    : Nat
  certDigest      : Nat
  expectedCert    : Nat
  dirtyConeCached : Bool
  deriving DecidableEq, Repr

/-- Lowered checked record carrying its `SymbolNode`, open obligations, and proof counts. -/
structure LoweredRecord where
  node    : SymbolNode
  openObs : List OpenObligation
  proved  : Nat
  trust   : Nat
  deriving DecidableEq, Repr

/-- Lowers a `CheckedVerificationRecord` into a `LoweredRecord` (`lower_one_checked_record`). -/
def lowerCheckedRecord (rec : CheckedVerificationRecord) : LoweredRecord :=
  let qsym := qualifySymbol rec.key.moduleName rec.key.funcName
  let (edges, oC, wC) := lowerCallees qsym rec.callees
  let (oH, wH) := checkRecordHeader qsym rec
  let lo := lowerObligations qsym rec.obligations
  let allWaivers := wC ++ wH ++ lo.waivers
  let allOpen := oC ++ oH ++ lo.openObs
  let node : SymbolNode :=
    { symbol          := qsym
      preSpecProp     := rec.preSpecProp
      callees         := edges
      assumes         := lo.assumes
      foreigns        := lo.foreigns
      capabilities    := rec.capabilities
      waivers         := allWaivers
      zediExportHash  := 1
      expectedZedi    := 1
      certDigest      := 1
      expectedCert    := 1
      dirtyConeCached := rec.dirtyConeCached }
  ⟨node, allOpen, lo.proved, lo.trust⟩

theorem lowerCheckedRecord_refuted_or_unproved_has_waiver (rec : CheckedVerificationRecord)
    (ob : ProofObligationRecord) (hMem : ob ∈ rec.obligations)
    (hBad : ob.discharge.isRefutedOrUnproved = true) :
    (lowerCheckedRecord rec).node.waivers ≠ [] ∧
      ∃ oo ∈ (lowerCheckedRecord rec).openObs, isBlockingOpenObligation oo false = true := by
  have ⟨hw, oo, hoo, hblk⟩ :=
    lowerObligations_refuted_or_unproved_emits_waiver_and_blocking
      (qualifySymbol rec.key.moduleName rec.key.funcName) rec.obligations ob hMem hBad
  unfold lowerCheckedRecord
  dsimp only
  refine ⟨?_, oo, ?_, hblk⟩
  · intro hEmpty
    simp only [List.append_eq_nil_iff] at hEmpty
    exact hw hEmpty.2
  · exact List.mem_append_right _ hoo

theorem lowerCheckedRecord_unchecked_has_waiver (rec : CheckedVerificationRecord)
    (hUnch : rec.checked = false) :
    (lowerCheckedRecord rec).node.waivers ≠ [] ∧
      ∃ oo ∈ (lowerCheckedRecord rec).openObs, isBlockingOpenObligation oo false = true := by
  unfold lowerCheckedRecord checkRecordHeader
  simp only [hUnch, Bool.not_false, ↓reduceIte]
  split
  · refine ⟨by simp, ⟨qualifySymbol rec.key.moduleName rec.key.funcName, .uncheckedFunction⟩,
      by simp, rfl⟩
  · refine ⟨by simp, ⟨qualifySymbol rec.key.moduleName rec.key.funcName, .uncheckedFunction⟩,
      by simp, rfl⟩

theorem lowerCheckedRecord_empty_obs_has_waiver (rec : CheckedVerificationRecord)
    (hEmpty : rec.obligations = []) :
    (lowerCheckedRecord rec).node.waivers ≠ [] ∧
      ∃ oo ∈ (lowerCheckedRecord rec).openObs, isBlockingOpenObligation oo false = true := by
  unfold lowerCheckedRecord checkRecordHeader
  simp only [hEmpty, List.isEmpty_nil, ↓reduceIte]
  refine ⟨by simp, ⟨qualifySymbol rec.key.moduleName rec.key.funcName,
      .unprovedEnsure "no_checked_obligations"⟩, by simp, rfl⟩

theorem lowerCheckedRecord_corrupt_digest_has_waiver (rec : CheckedVerificationRecord)
    (hBad : verifyRecordEvidenceDigest rec = false) :
    (lowerCheckedRecord rec).node.waivers ≠ [] ∧
      ∃ oo ∈ (lowerCheckedRecord rec).openObs, isBlockingOpenObligation oo false = true := by
  unfold lowerCheckedRecord checkRecordHeader
  by_cases hCh : rec.checked
  · simp only [hCh, Bool.not_true, hBad, Bool.not_false, ↓reduceIte]
    split
    · refine ⟨by simp, ⟨qualifySymbol rec.key.moduleName rec.key.funcName,
        .corruptedEvidenceDigest⟩, by simp, rfl⟩
    · refine ⟨by simp, ⟨qualifySymbol rec.key.moduleName rec.key.funcName,
        .corruptedEvidenceDigest⟩, by simp, rfl⟩
  · simp only [hCh, Bool.not_false, ↓reduceIte]
    split
    · refine ⟨by simp, ⟨qualifySymbol rec.key.moduleName rec.key.funcName,
        .uncheckedFunction⟩, by simp, rfl⟩
    · refine ⟨by simp, ⟨qualifySymbol rec.key.moduleName rec.key.funcName,
        .uncheckedFunction⟩, by simp, rfl⟩

/-- Clean lowered record guarantees `checked = true`, valid digest, non-empty obligations,
    and every obligation is a non-zero mechanical proof. -/
theorem lowerCheckedRecord_clean_implies_sound (rec : CheckedVerificationRecord)
    (hw : (lowerCheckedRecord rec).node.waivers = [])
    (hf : (lowerCheckedRecord rec).node.foreigns = [])
    (ha : (lowerCheckedRecord rec).node.assumes = []) :
    rec.checked = true ∧
      verifyRecordEvidenceDigest rec = true ∧
      rec.obligations ≠ [] ∧
      ∀ ob ∈ rec.obligations, ob.discharge.isSoundMechanicalProof = true := by
  have hCh : rec.checked = true := by
    cases hC : rec.checked
    · exact absurd hw (lowerCheckedRecord_unchecked_has_waiver rec hC).1
    · rfl
  have hDig : verifyRecordEvidenceDigest rec = true := by
    cases hD : verifyRecordEvidenceDigest rec
    · exact absurd hw (lowerCheckedRecord_corrupt_digest_has_waiver rec hD).1
    · rfl
  have hObs : rec.obligations ≠ [] := by
    intro hE
    exact (lowerCheckedRecord_empty_obs_has_waiver rec hE).1 hw
  have hAll : ∀ ob ∈ rec.obligations, ob.discharge.isSoundMechanicalProof = true := by
    unfold lowerCheckedRecord at hw hf ha
    dsimp only at hw hf ha
    simp only [List.append_eq_nil_iff] at hw
    exact lowerObligations_clean_implies_all_sound_proved _ rec.obligations hw.2 hf ha
  exact ⟨hCh, hDig, hObs, hAll⟩

/-! ## Section 4: E21 Transitive Trust Closure & Helper Waiver Propagation -/

/-- Whole-program trust graph (`TrustGraph` in `trust_closure.zed`). -/
structure TrustGraph where
  nodes          : List SymbolNode
  manifestGrants : List String
  deriving DecidableEq, Repr

/-- Fail-closed audit error union (`AuditError` in `trust_closure.zed`). -/
inductive AuditError where
  | missingRootSymbol (sym : String)
  | missingCalleeSymbol (caller callee : String)
  | corruptedZediHash (sym : String)
  | swappedCertHash (sym : String)
  | missingCapabilityGrant (sym cap : String)
  deriving DecidableEq, Repr

/-- Node integrity verification (`verify_node_integrity` in `trust_closure.zed`). -/
def verifyNodeIntegrity (node : SymbolNode) (grants : List String) : Option AuditError :=
  if node.symbol == "" || isUnverifiedCalleeEdge node.symbol then
    some (.corruptedZediHash node.symbol)
  else if node.zediExportHash != node.expectedZedi then
    some (.corruptedZediHash node.symbol)
  else if node.certDigest != node.expectedCert then
    some (.swappedCertHash node.symbol)
  else
    match node.capabilities.find? (fun c => c.manifestCap == "" || !grants.contains c.manifestCap) with
    | some c => some (.missingCapabilityGrant node.symbol c.manifestCap)
    | none   => none

theorem verifyNodeIntegrity_rejects_unverified_edge (node : SymbolNode) (grants : List String)
    (hEdge : isUnverifiedCalleeEdge node.symbol = true) :
    verifyNodeIntegrity node grants = some (.corruptedZediHash node.symbol) := by
  unfold verifyNodeIntegrity
  simp [hEdge]

/-- E21 transitive unverified-helper waiver propagation (`propagate_unverified_helper_waivers` in `trust_closure.zed`).
    When an `@ensure`/`@spec` root (`preSpecProp ≠ .propTrue`) reaches any unverified helper (`#propTrue`)
    with no other trust evidence, injects an `UnverifiedWaiver` so the closure can NEVER be `pure_proved`. -/
def propagateUnverifiedHelperWaivers
    (rootNode : SymbolNode)
    (helperNodes : List SymbolNode)
    (assumes : List AssumeAxiom)
    (foreigns : List ForeignBoundary)
    (caps : List CapabilityGrant)
    (waivers : List UnverifiedWaiver) : List UnverifiedWaiver :=
  if !rootNode.preSpecProp.isNonTrivial
      || !assumes.isEmpty
      || !foreigns.isEmpty
      || !caps.isEmpty
      || !waivers.isEmpty then
    waivers
  else
    waivers ++
      (helperNodes.filter (fun vn => !vn.preSpecProp.isNonTrivial)).map (fun vn =>
        ⟨vn.symbol, "transitive_unverified_callee",
          "unverified helper in spec closure of " ++ rootNode.symbol⟩)

/-- Seals a verified `AuditClosure` with E21 transitive unverified-helper waiver propagation. -/
def sealAuditClosure
    (rootNode : SymbolNode)
    (helperNodes : List SymbolNode)
    (assumes : List AssumeAxiom)
    (foreigns : List ForeignBoundary)
    (caps : List CapabilityGrant)
    (waivers0 : List UnverifiedWaiver)
    (cycles bypassed digest : Nat) : AuditClosure :=
  let waivers := propagateUnverifiedHelperWaivers rootNode helperNodes assumes foreigns caps waivers0
  { rootSymbol        := rootNode.symbol
    rootPreSpecProp   := rootNode.preSpecProp
    visitedSymbols    := rootNode.symbol :: helperNodes.map (·.symbol)
    assumes           := assumes
    foreigns          := foreigns
    capabilities      := caps
    waivers           := waivers
    cyclesDetected    := cycles
    dirtyConeBypassed := bypassed
    closureDigest     := digest }

/-- E21 Theorem: an `@ensure` root (`isNonTrivial = true`) reaching any unverified `#propTrue` helper
    is NEVER classified as `pure_proved`. -/
theorem sealAuditClosure_unverified_helper_ne_pureProved
    (rootNode : SymbolNode) (helperNodes : List SymbolNode)
    (assumes : List AssumeAxiom) (foreigns : List ForeignBoundary)
    (caps : List CapabilityGrant) (waivers0 : List UnverifiedWaiver)
    (cycles bypassed digest : Nat)
    (hRoot : rootNode.preSpecProp.isNonTrivial = true)
    (hHelper : ∃ h ∈ helperNodes, h.preSpecProp = .propTrue) :
    classifyTrustTier
      (sealAuditClosure rootNode helperNodes assumes foreigns caps waivers0 cycles bypassed digest) ≠
      .pureProved := by
  intro hPure
  have ⟨hw, hf, ha, hc⟩ := (classifyTrustTier_pureProved_iff _).mp hPure
  simp only [sealAuditClosure] at hw hf ha hc
  subst hf; subst ha; subst hc
  unfold propagateUnverifiedHelperWaivers at hw
  simp only [hRoot, Bool.not_true, List.isEmpty_nil, Bool.false_or] at hw
  cases hW0 : waivers0 with
  | cons _ _ =>
      simp [hW0] at hw
  | nil =>
      simp only [hW0, List.isEmpty_nil, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
        List.nil_append, List.map_eq_nil_iff] at hw
      rcases hHelper with ⟨hn, hMem, hProp⟩
      have hInFilter : hn ∈ helperNodes.filter (fun vn => !vn.preSpecProp.isNonTrivial) := by
        rw [List.mem_filter]
        exact ⟨hMem, by simp [hProp, PreSpecProp.isNonTrivial]⟩
      rw [hw] at hInFilter
      cases hInFilter

/-- If `waivers0` is non-empty, `sealAuditClosure` ALWAYS classifies as `unverifiedWaiver` (`≠ pureProved`). -/
theorem sealAuditClosure_waivers_ne_pureProved
    (rootNode : SymbolNode) (helperNodes : List SymbolNode)
    (assumes : List AssumeAxiom) (foreigns : List ForeignBoundary)
    (caps : List CapabilityGrant) (waivers0 : List UnverifiedWaiver)
    (cycles bypassed digest : Nat)
    (hW : waivers0 ≠ []) :
    classifyTrustTier
      (sealAuditClosure rootNode helperNodes assumes foreigns caps waivers0 cycles bypassed digest) =
      .unverifiedWaiver := by
  apply classifyTrustTier_nonempty_waivers
  simp only [sealAuditClosure, propagateUnverifiedHelperWaivers]
  cases hW0 : waivers0 with
  | nil => exact absurd hW0 hW
  | cons _ _ => simp

/-- Symbol lookup in a `TrustGraph`. -/
def lookupNode (nodes : List SymbolNode) (sym : String) : Option SymbolNode :=
  nodes.find? (fun n => n.symbol == sym)

/-- Aggregates all obligations across a list of visited nodes (`root :: helpers`). -/
def collectClosureFromNodes (rootNode : SymbolNode) (helpers : List SymbolNode)
    (cycles digest : Nat) : AuditClosure :=
  let allNodes := rootNode :: helpers
  let assumes  := allNodes.flatMap (·.assumes)
  let foreigns := allNodes.flatMap (·.foreigns)
  let caps     := allNodes.flatMap (·.capabilities)
  let waivers0 := allNodes.flatMap (·.waivers)
  let bypassed := (allNodes.filter (·.dirtyConeCached)).length
  sealAuditClosure rootNode helpers assumes foreigns caps waivers0 cycles bypassed digest

/-- Any node in the visited closure carrying a waiver forces `unverifiedWaiver` (`≠ pureProved`). -/
theorem collectClosureFromNodes_any_waiver_eq_unverifiedWaiver
    (rootNode : SymbolNode) (helpers : List SymbolNode) (cycles digest : Nat)
    (nd : SymbolNode) (hMem : nd ∈ rootNode :: helpers) (hW : nd.waivers ≠ []) :
    classifyTrustTier (collectClosureFromNodes rootNode helpers cycles digest) =
      .unverifiedWaiver := by
  unfold collectClosureFromNodes
  apply sealAuditClosure_waivers_ne_pureProved
  intro hEmpty
  cases hLst : nd.waivers with
  | nil => exact absurd hLst hW
  | cons w _ =>
      have hIn : w ∈ (rootNode :: helpers).flatMap (·.waivers) := by
        rw [List.mem_flatMap]
        exact ⟨nd, hMem, by simp [hLst]⟩
      rw [hEmpty] at hIn
      cases hIn

/-- Any node in the visited closure carrying an `@assume` prevents `pure_proved`. -/
theorem collectClosureFromNodes_any_assume_ne_pureProved
    (rootNode : SymbolNode) (helpers : List SymbolNode) (cycles digest : Nat)
    (nd : SymbolNode) (hMem : nd ∈ rootNode :: helpers) (hA : nd.assumes ≠ []) :
    classifyTrustTier (collectClosureFromNodes rootNode helpers cycles digest) ≠
      .pureProved := by
  apply classifyTrustTier_assumes_ne_pureProved
  simp only [collectClosureFromNodes, sealAuditClosure]
  intro hEmpty
  cases hLst : nd.assumes with
  | nil => exact absurd hLst hA
  | cons a _ =>
      have hIn : a ∈ (rootNode :: helpers).flatMap (·.assumes) := by
        rw [List.mem_flatMap]
        exact ⟨nd, hMem, by simp [hLst]⟩
      rw [hEmpty] at hIn
      cases hIn

/-- Any node in the visited closure carrying a `@foreign` prevents `pure_proved`. -/
theorem collectClosureFromNodes_any_foreign_ne_pureProved
    (rootNode : SymbolNode) (helpers : List SymbolNode) (cycles digest : Nat)
    (nd : SymbolNode) (hMem : nd ∈ rootNode :: helpers) (hF : nd.foreigns ≠ []) :
    classifyTrustTier (collectClosureFromNodes rootNode helpers cycles digest) ≠
      .pureProved := by
  apply classifyTrustTier_foreigns_ne_pureProved
  simp only [collectClosureFromNodes, sealAuditClosure]
  intro hEmpty
  cases hLst : nd.foreigns with
  | nil => exact absurd hLst hF
  | cons f _ =>
      have hIn : f ∈ (rootNode :: helpers).flatMap (·.foreigns) := by
        rw [List.mem_flatMap]
        exact ⟨nd, hMem, by simp [hLst]⟩
      rw [hEmpty] at hIn
      cases hIn

/-- Any node in the visited closure carrying a `zed.manifest` capability prevents `pure_proved`. -/
theorem collectClosureFromNodes_any_cap_ne_pureProved
    (rootNode : SymbolNode) (helpers : List SymbolNode) (cycles digest : Nat)
    (nd : SymbolNode) (hMem : nd ∈ rootNode :: helpers) (hC : nd.capabilities ≠ []) :
    classifyTrustTier (collectClosureFromNodes rootNode helpers cycles digest) ≠
      .pureProved := by
  apply classifyTrustTier_caps_ne_pureProved
  simp only [collectClosureFromNodes, sealAuditClosure]
  intro hEmpty
  cases hLst : nd.capabilities with
  | nil => exact absurd hLst hC
  | cons c _ =>
      have hIn : c ∈ (rootNode :: helpers).flatMap (·.capabilities) := by
        rw [List.mem_flatMap]
        exact ⟨nd, hMem, by simp [hLst]⟩
      rw [hEmpty] at hIn
      cases hIn

/-- End-to-end: if any lowered checked record in the visited closure has a refuted or unproved `@ensure`,
    the closure tier is `unverifiedWaiver` (NEVER `pure_proved`, label ≠ `"pure_proved"`). -/
theorem closure_with_refuted_or_unproved_ensure_never_pureProved
    (rootRec : CheckedVerificationRecord) (helperRecs : List CheckedVerificationRecord)
    (cycles digest : Nat)
    (badRec : CheckedVerificationRecord) (hRecMem : badRec ∈ rootRec :: helperRecs)
    (ob : ProofObligationRecord) (hObMem : ob ∈ badRec.obligations)
    (hBad : ob.discharge.isRefutedOrUnproved = true) :
    let rootNode := (lowerCheckedRecord rootRec).node
    let helperNodes := helperRecs.map (fun r => (lowerCheckedRecord r).node)
    let cl := collectClosureFromNodes rootNode helperNodes cycles digest
    classifyTrustTier cl = .unverifiedWaiver ∧
      classifyTrustTier cl ≠ .pureProved ∧
      trustTierLabel (classifyTrustTier cl) ≠ "pure_proved" := by
  dsimp only
  have hNodeMem : (lowerCheckedRecord badRec).node ∈
      (lowerCheckedRecord rootRec).node :: helperRecs.map (fun r => (lowerCheckedRecord r).node) := by
    simp only [List.mem_cons] at hRecMem ⊢
    rcases hRecMem with rfl | hTl
    · exact Or.inl rfl
    · exact Or.inr (List.mem_map.mpr ⟨badRec, hTl, rfl⟩)
  have hW : (lowerCheckedRecord badRec).node.waivers ≠ [] :=
    (lowerCheckedRecord_refuted_or_unproved_has_waiver badRec ob hObMem hBad).1
  have hTier :=
    collectClosureFromNodes_any_waiver_eq_unverifiedWaiver
      (lowerCheckedRecord rootRec).node
      (helperRecs.map (fun r => (lowerCheckedRecord r).node))
      cycles digest (lowerCheckedRecord badRec).node hNodeMem hW
  refine ⟨hTier, ?_, ?_⟩
  · rw [hTier]; intro h; cases h
  · rw [hTier]; decide

/-! ## Section 5: `--no-cache` Forged Verdict Audit & Fail-Closed CLI Dispatch -/

/-- Caller-supplied cached proof verdict (`CachedProofVerdict` in `cache_verdict_audit.zed`). -/
structure CachedProofVerdict where
  symbol             : String
  claimedTier        : TrustTier
  claimedDigest      : Nat
  claimedPreSpecProp : PreSpecProp
  claimedAssumes     : Nat
  claimedForeigns    : Nat
  claimedGrants      : Nat
  claimedWaivers     : Nat
  deriving DecidableEq, Repr

/-- Discrepancy kinds (`CachedVerdictMismatchKind` in `cache_verdict_audit.zed`). -/
inductive CachedVerdictMismatchKind where
  | symbolMismatch (cached fresh : String)
  | tierMismatch (cached fresh : TrustTier)
  | digestMismatch
  | preSpecPropMismatch (cached fresh : PreSpecProp)
  | obligationCountMismatch (kind : String) (cached fresh : Nat)
  deriving DecidableEq, Repr

/-- Result of auditing a cached verdict against a fresh `--no-cache` closure. -/
structure CachedVerdictCheck where
  matched       : Bool
  cacheBypassed : Bool
  mismatches    : List CachedVerdictMismatchKind
  deriving DecidableEq, Repr

/-- Validates `cached` against a fresh `--no-cache` `AuditClosure` (`verify_cached_verdict_against_fresh`). -/
def verifyCachedVerdictAgainstFresh (cl : AuditClosure) (cached : CachedProofVerdict) :
    CachedVerdictCheck :=
  let freshTier := classifyTrustTier cl
  let m1 := if cached.symbol == cl.rootSymbol then [] else [.symbolMismatch cached.symbol cl.rootSymbol]
  let m2 := if cached.claimedTier == freshTier then m1 else .tierMismatch cached.claimedTier freshTier :: m1
  let m3 := if cached.claimedDigest == cl.closureDigest then m2 else .digestMismatch :: m2
  let m4 := if cached.claimedPreSpecProp == cl.rootPreSpecProp then m3
            else .preSpecPropMismatch cached.claimedPreSpecProp cl.rootPreSpecProp :: m3
  let m5 := if cached.claimedAssumes == cl.assumes.length then m4
            else .obligationCountMismatch "assumes" cached.claimedAssumes cl.assumes.length :: m4
  let m6 := if cached.claimedForeigns == cl.foreigns.length then m5
            else .obligationCountMismatch "foreigns" cached.claimedForeigns cl.foreigns.length :: m5
  let m7 := if cached.claimedGrants == cl.capabilities.length then m6
            else .obligationCountMismatch "grants" cached.claimedGrants cl.capabilities.length :: m6
  let m8 := if cached.claimedWaivers == cl.waivers.length then m7
            else .obligationCountMismatch "waivers" cached.claimedWaivers cl.waivers.length :: m7
  ⟨m8.isEmpty, true, m8⟩

private theorem isEmpty_cons_ite {α : Type} (b : Bool) (x : α) (xs : List α) (h : xs.isEmpty = false) :
    (if b then xs else x :: xs).isEmpty = false := by
  split <;> simp [h]

/-- A forged cached `pure_proved` verdict is ALWAYS rejected when the fresh `--no-cache` closure is not `pure_proved`. -/
theorem forged_pureProved_cache_always_rejected (cl : AuditClosure) (cached : CachedProofVerdict)
    (hClaim : cached.claimedTier = .pureProved)
    (hFresh : classifyTrustTier cl ≠ .pureProved) :
    (verifyCachedVerdictAgainstFresh cl cached).matched = false ∧
      (verifyCachedVerdictAgainstFresh cl cached).cacheBypassed = true := by
  unfold verifyCachedVerdictAgainstFresh
  dsimp only
  have hNeq : (cached.claimedTier == classifyTrustTier cl) = false := by
    rw [hClaim]
    cases hT : classifyTrustTier cl with
    | pureProved => exact absurd hT hFresh
    | capabilityGranted => rfl
    | assumedAxiom => rfl
    | foreignFfi => rfl
    | unverifiedWaiver => rfl
  let m1 : List CachedVerdictMismatchKind :=
    if cached.symbol == cl.rootSymbol then [] else [.symbolMismatch cached.symbol cl.rootSymbol]
  have hm2 : (if cached.claimedTier == classifyTrustTier cl then m1
      else CachedVerdictMismatchKind.tierMismatch cached.claimedTier (classifyTrustTier cl) :: m1).isEmpty = false := by
    simp [hNeq]
  have hm3 := isEmpty_cons_ite (cached.claimedDigest == cl.closureDigest) .digestMismatch _ hm2
  have hm4 := isEmpty_cons_ite (cached.claimedPreSpecProp == cl.rootPreSpecProp)
    (.preSpecPropMismatch cached.claimedPreSpecProp cl.rootPreSpecProp) _ hm3
  have hm5 := isEmpty_cons_ite (cached.claimedAssumes == cl.assumes.length)
    (.obligationCountMismatch "assumes" cached.claimedAssumes cl.assumes.length) _ hm4
  have hm6 := isEmpty_cons_ite (cached.claimedForeigns == cl.foreigns.length)
    (.obligationCountMismatch "foreigns" cached.claimedForeigns cl.foreigns.length) _ hm5
  have hm7 := isEmpty_cons_ite (cached.claimedGrants == cl.capabilities.length)
    (.obligationCountMismatch "grants" cached.claimedGrants cl.capabilities.length) _ hm6
  have hm8 := isEmpty_cons_ite (cached.claimedWaivers == cl.waivers.length)
    (.obligationCountMismatch "waivers" cached.claimedWaivers cl.waivers.length) _ hm7
  exact ⟨hm8, rfl⟩

/-- CLI dispatch outcome (`dispatch_proof_audit` in `trust_and_cache_dispatch.zed`). -/
structure ProofAuditCliOutcome where
  ok        : Bool
  trustTier : TrustTier
  label     : String
  deriving DecidableEq, Repr

/-- Models `dispatch_proof_audit` exit-code gating (lines 321–345 of `trust_and_cache_dispatch.zed`). -/
def dispatchProofAudit (cl : AuditClosure) (strict : Bool)
    (cachedOpt : Option CachedProofVerdict) : ProofAuditCliOutcome :=
  let tier := classifyTrustTier cl
  let cvMatched := match cachedOpt with
    | none        => true
    | some cached => (verifyCachedVerdictAgainstFresh cl cached).matched
  let untrusted := (tier == .unverifiedWaiver) || (strict && (tier != .pureProved))
  ⟨!untrusted && cvMatched, tier, trustTierLabel tier⟩

theorem dispatchProofAudit_unverifiedWaiver_fails (cl : AuditClosure) (strict : Bool)
    (cachedOpt : Option CachedProofVerdict)
    (hTier : classifyTrustTier cl = .unverifiedWaiver) :
    (dispatchProofAudit cl strict cachedOpt).ok = false ∧
      (dispatchProofAudit cl strict cachedOpt).label ≠ "pure_proved" := by
  unfold dispatchProofAudit
  simp [hTier, trustTierLabel]

theorem dispatchProofAudit_strict_non_pure_fails (cl : AuditClosure)
    (cachedOpt : Option CachedProofVerdict)
    (hNonPure : classifyTrustTier cl ≠ .pureProved) :
    (dispatchProofAudit cl true cachedOpt).ok = false := by
  unfold dispatchProofAudit
  have hNe : (classifyTrustTier cl != .pureProved) = true := by
    cases hT : classifyTrustTier cl with
    | pureProved => exact absurd hT hNonPure
    | capabilityGranted => rfl
    | assumedAxiom => rfl
    | foreignFfi => rfl
    | unverifiedWaiver => rfl
  simp [hNe]

/-- Checked-record audit outcome (`audit_checked_records` in `evidence_records.zed`). -/
inductive CheckedAuditResult where
  | ok (closure : AuditClosure) (provedCount : Nat)
  | errOpenObligations (blocking : List OpenObligation)
  | errZeroProved
  deriving DecidableEq, Repr

/-- Runs fail-closed checked-record audit over a closure of checked records (`root :: helpers`). -/
def auditCheckedRecordsClosure
    (rootRec : CheckedVerificationRecord) (helperRecs : List CheckedVerificationRecord)
    (failOnTrustOnly : Bool) (cycles digest : Nat) : CheckedAuditResult :=
  let lowered := (rootRec :: helperRecs).map lowerCheckedRecord
  let allOpen := lowered.flatMap (·.openObs)
  let blocking := allOpen.filter (fun ob => isBlockingOpenObligation ob failOnTrustOnly)
  if !blocking.isEmpty then
    .errOpenObligations blocking
  else
    let provedCount := (lowered.map (·.proved)).foldl (· + ·) 0
    if provedCount == 0 then
      .errZeroProved
    else
      let rootNode := (lowerCheckedRecord rootRec).node
      let helperNodes := helperRecs.map (fun r => (lowerCheckedRecord r).node)
      .ok (collectClosureFromNodes rootNode helperNodes cycles digest) provedCount

private theorem isBlocking_monotone (ob : OpenObligation) (failOnTrustOnly : Bool)
    (h : isBlockingOpenObligation ob false = true) :
    isBlockingOpenObligation ob failOnTrustOnly = true := by
  rcases ob with ⟨sym, k⟩
  cases k with
  | refutedEnsure _ => rfl
  | unprovedEnsure _ => rfl
  | unverifiedCallee _ => rfl
  | uncheckedFunction => rfl
  | corruptedEvidenceDigest => rfl
  | trustOnlyDischarge tag =>
      simp only [isBlockingOpenObligation, Bool.false_or] at h ⊢
      simp [h]

/-- Any refuted or unproved `@ensure` in any reachable checked record causes `auditCheckedRecordsClosure`
    to fail closed with `.errOpenObligations` (regardless of `failOnTrustOnly`), NEVER returning `.ok`. -/
theorem auditCheckedRecordsClosure_refuted_or_unproved_fails_closed
    (rootRec : CheckedVerificationRecord) (helperRecs : List CheckedVerificationRecord)
    (failOnTrustOnly : Bool) (cycles digest : Nat)
    (badRec : CheckedVerificationRecord) (hRecMem : badRec ∈ rootRec :: helperRecs)
    (ob : ProofObligationRecord) (hObMem : ob ∈ badRec.obligations)
    (hBad : ob.discharge.isRefutedOrUnproved = true) :
    ∃ blk, blk ≠ [] ∧
      auditCheckedRecordsClosure rootRec helperRecs failOnTrustOnly cycles digest =
        .errOpenObligations blk := by
  have ⟨_, oo, hoo, hblk0⟩ :=
    lowerCheckedRecord_refuted_or_unproved_has_waiver badRec ob hObMem hBad
  have hblk : isBlockingOpenObligation oo failOnTrustOnly = true :=
    isBlocking_monotone oo failOnTrustOnly hblk0
  unfold auditCheckedRecordsClosure
  dsimp only
  have hooAll : oo ∈ ((rootRec :: helperRecs).map lowerCheckedRecord).flatMap (·.openObs) := by
    rw [List.mem_flatMap]
    exact ⟨lowerCheckedRecord badRec, List.mem_map.mpr ⟨badRec, hRecMem, rfl⟩, hoo⟩
  have hooFilt : oo ∈ (((rootRec :: helperRecs).map lowerCheckedRecord).flatMap (·.openObs)).filter
      (fun o => isBlockingOpenObligation o failOnTrustOnly) := by
    rw [List.mem_filter]
    exact ⟨hooAll, hblk⟩
  have hNeNil : (((rootRec :: helperRecs).map lowerCheckedRecord).flatMap (·.openObs)).filter
      (fun o => isBlockingOpenObligation o failOnTrustOnly) ≠ [] := by
    intro hEmpty
    rw [hEmpty] at hooFilt
    cases hooFilt
  cases hF : (((rootRec :: helperRecs).map lowerCheckedRecord).flatMap (·.openObs)).filter
      (fun o => isBlockingOpenObligation o failOnTrustOnly) with
  | nil => exact absurd hF hNeNil
  | cons x xs =>
      simp only [List.isEmpty_cons, Bool.not_false, ↓reduceIte]
      exact ⟨x :: xs, by simp, rfl⟩

/-! ## Section 6: Master Soundness Theorem -/

/-- Master E21 fail-closed soundness theorem for `zedc proof --audit`:
    1. Exact biconditional characterization of `pure_proved` (`trustTierLabel = "pure_proved"` iff zero
       waivers, foreigns, assumes, and capabilities).
    2. Refuted or unproved (including zero-digest / unverified-callee) `@ensure` anywhere in a closure
       ALWAYS classifies as `unverifiedWaiver` (`≠ pure_proved`), fails CLI dispatch even when `strict = false`,
       and fails closed in `auditCheckedRecordsClosure`.
    3. Unchecked, empty-obligation, or corrupt-digest records ALWAYS emit waivers and blocking open obligations.
    4. Any `@ensure` root reaching an unverified `#propTrue` helper is NEVER `pure_proved`.
    5. Forged cached `pure_proved` verdicts are ALWAYS rejected by `--no-cache` verification. -/
theorem proof_audit_no_false_pure_proved_sound :
    -- (1) Exact characterization of pure_proved
    (∀ cl : AuditClosure,
      trustTierLabel (classifyTrustTier cl) = "pure_proved" ↔
        cl.waivers = [] ∧ cl.foreigns = [] ∧ cl.assumes = [] ∧ cl.capabilities = []) ∧
    -- (2) Refuted / unproved @ensure never yields pure_proved and fails both CLI & checked audit
    (∀ (rootRec : CheckedVerificationRecord) (helperRecs : List CheckedVerificationRecord)
       (strict failOnTrustOnly : Bool) (cachedOpt : Option CachedProofVerdict)
       (cycles digest : Nat)
       (badRec : CheckedVerificationRecord) (_ : badRec ∈ rootRec :: helperRecs)
       (ob : ProofObligationRecord) (_ : ob ∈ badRec.obligations)
       (_ : ob.discharge.isRefutedOrUnproved = true),
      let cl := collectClosureFromNodes (lowerCheckedRecord rootRec).node
                  (helperRecs.map (fun r => (lowerCheckedRecord r).node)) cycles digest
      classifyTrustTier cl = .unverifiedWaiver ∧
        trustTierLabel (classifyTrustTier cl) ≠ "pure_proved" ∧
        (dispatchProofAudit cl strict cachedOpt).ok = false ∧
        ∃ blk, blk ≠ [] ∧
          auditCheckedRecordsClosure rootRec helperRecs failOnTrustOnly cycles digest =
            .errOpenObligations blk) ∧
    -- (3) Unverified #propTrue helper under non-trivial @ensure root never yields pure_proved
    (∀ (rootNode : SymbolNode) (helperNodes : List SymbolNode)
       (assumes : List AssumeAxiom) (foreigns : List ForeignBoundary)
       (caps : List CapabilityGrant) (waivers0 : List UnverifiedWaiver)
       (cycles bypassed digest : Nat),
      rootNode.preSpecProp.isNonTrivial = true →
      (∃ h ∈ helperNodes, h.preSpecProp = .propTrue) →
      classifyTrustTier
        (sealAuditClosure rootNode helperNodes assumes foreigns caps waivers0 cycles bypassed digest) ≠
        .pureProved) ∧
    -- (4) Forged cached pure_proved is always rejected against non-pure fresh closure
    (∀ (cl : AuditClosure) (cached : CachedProofVerdict),
      cached.claimedTier = .pureProved →
      classifyTrustTier cl ≠ .pureProved →
      (verifyCachedVerdictAgainstFresh cl cached).matched = false ∧
        (verifyCachedVerdictAgainstFresh cl cached).cacheBypassed = true) ∧
    -- (5) Clean lowered record guarantees sound mechanical proof of every obligation
    (∀ (rec : CheckedVerificationRecord),
      (lowerCheckedRecord rec).node.waivers = [] →
      (lowerCheckedRecord rec).node.foreigns = [] →
      (lowerCheckedRecord rec).node.assumes = [] →
      rec.checked = true ∧
        verifyRecordEvidenceDigest rec = true ∧
        rec.obligations ≠ [] ∧
        ∀ ob ∈ rec.obligations, ob.discharge.isSoundMechanicalProof = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro cl
    rw [trustTierLabel_eq_pureProved_iff, classifyTrustTier_pureProved_iff]
  · intro rootRec helperRecs strict failOnTrustOnly cachedOpt cycles digest
      badRec hRecMem ob hObMem hBad
    dsimp only
    have ⟨hTier, _, hLbl⟩ :=
      closure_with_refuted_or_unproved_ensure_never_pureProved
        rootRec helperRecs cycles digest badRec hRecMem ob hObMem hBad
    have ⟨hCliFail, _⟩ :=
      dispatchProofAudit_unverifiedWaiver_fails _ strict cachedOpt hTier
    have hChkFail :=
      auditCheckedRecordsClosure_refuted_or_unproved_fails_closed
        rootRec helperRecs failOnTrustOnly cycles digest badRec hRecMem ob hObMem hBad
    exact ⟨hTier, hLbl, hCliFail, hChkFail⟩
  · intro rootNode helperNodes assumes foreigns caps waivers0 cycles bypassed digest hRoot hHelper
    exact sealAuditClosure_unverified_helper_ne_pureProved
      rootNode helperNodes assumes foreigns caps waivers0 cycles bypassed digest hRoot hHelper
  · intro cl cached hClaim hFresh
    exact forged_pureProved_cache_always_rejected cl cached hClaim hFresh
  · intro rec hw hf ha
    exact lowerCheckedRecord_clean_implies_sound rec hw hf ha

/-! ## Section 7: Concrete Negative-Control Refutation Theorems -/

/-- Sample refuted `@ensure` record (counterexample `x = -1`). -/
def sampleRefutedRecord : CheckedVerificationRecord :=
  { key             := ⟨"app", "checked_abs"⟩
    checked         := true
    preSpecProp     := .propLe "0" "result"
    callees         := []
    obligations     := [⟨"ensure_nonneg", .propLe "0" "result", .refuted "x = -1 => result = -1"⟩]
    capabilities    := []
    dirtyConeCached := false
    evidenceDigest  := 42
    expectedDigest  := 42 }

/-- Sample unproved `@ensure` record (SMT solver timeout). -/
def sampleUnprovedRecord : CheckedVerificationRecord :=
  { key             := ⟨"app", "nonlinear_bound"⟩
    checked         := true
    preSpecProp     := .propLe "result" "100"
    callees         := []
    obligations     := [⟨"ensure_bound", .propLe "result" "100", .unproved "smt_timeout"⟩]
    capabilities    := []
    dirtyConeCached := false
    evidenceDigest  := 99
    expectedDigest  := 99 }

/-- Sample zero-digest forged mechanical proof record. -/
def sampleZeroDigestRecord : CheckedVerificationRecord :=
  { key             := ⟨"app", "forged_zero_cert"⟩
    checked         := true
    preSpecProp     := .propEq "result" "x"
    callees         := []
    obligations     := [⟨"ensure_eq", .propEq "result" "x", .mechanicallyProved 0⟩]
    capabilities    := []
    dirtyConeCached := false
    evidenceDigest  := 77
    expectedDigest  := 77 }

/-- Negative Control 1: A buggy classifier that ignores `waivers` falsely labels a refuted `@ensure`
    closure as `"pure_proved"`, whereas `classifyTrustTier` classifies it as `"unverified_waiver"`. -/
def buggyClassifyIgnoreWaivers (cl : AuditClosure) : TrustTier :=
  if !cl.foreigns.isEmpty then .foreignFfi
  else if !cl.assumes.isEmpty then .assumedAxiom
  else if !cl.capabilities.isEmpty then .capabilityGranted
  else .pureProved

theorem refute_buggy_tier_ignoring_waivers :
    let cl := collectClosureFromNodes (lowerCheckedRecord sampleRefutedRecord).node [] 0 123
    trustTierLabel (buggyClassifyIgnoreWaivers cl) = "pure_proved" ∧
      trustTierLabel (classifyTrustTier cl) = "unverified_waiver" ∧
      trustTierLabel (classifyTrustTier cl) ≠ "pure_proved" := by
  decide

/-- Negative Control 2: A buggy sealer that skips `propagateUnverifiedHelperWaivers` falsely labels
    an `@ensure` root calling an unverified `#propTrue` helper as `pure_proved`, whereas
    `sealAuditClosure` catches it as `unverifiedWaiver`. -/
def buggySealNoHelperPropagation
    (rootNode : SymbolNode) (helperNodes : List SymbolNode)
    (assumes : List AssumeAxiom) (foreigns : List ForeignBoundary)
    (caps : List CapabilityGrant) (waivers0 : List UnverifiedWaiver)
    (cycles bypassed digest : Nat) : AuditClosure :=
  { rootSymbol        := rootNode.symbol
    rootPreSpecProp   := rootNode.preSpecProp
    visitedSymbols    := rootNode.symbol :: helperNodes.map (·.symbol)
    assumes           := assumes
    foreigns          := foreigns
    capabilities      := caps
    waivers           := waivers0
    cyclesDetected    := cycles
    dirtyConeBypassed := bypassed
    closureDigest     := digest }

def sampleEnsureRootNode : SymbolNode :=
  { symbol          := "app::checked_api"
    preSpecProp     := .propEq "result" "x"
    callees         := ["app::unverified_helper"]
    assumes         := []
    foreigns        := []
    capabilities    := []
    waivers         := []
    zediExportHash  := 11
    expectedZedi    := 11
    certDigest      := 22
    expectedCert    := 22
    dirtyConeCached := false }

def sampleUnverifiedHelperNode : SymbolNode :=
  { symbol          := "app::unverified_helper"
    preSpecProp     := .propTrue
    callees         := []
    assumes         := []
    foreigns        := []
    capabilities    := []
    waivers         := []
    zediExportHash  := 33
    expectedZedi    := 33
    certDigest      := 44
    expectedCert    := 44
    dirtyConeCached := false }

theorem refute_buggy_no_unverified_helper_propagation :
    let buggyCl := buggySealNoHelperPropagation sampleEnsureRootNode [sampleUnverifiedHelperNode]
                     [] [] [] [] 0 0 555
    let soundCl := sealAuditClosure sampleEnsureRootNode [sampleUnverifiedHelperNode]
                     [] [] [] [] 0 0 555
    classifyTrustTier buggyCl = .pureProved ∧
      classifyTrustTier soundCl = .unverifiedWaiver ∧
      classifyTrustTier soundCl ≠ .pureProved := by
  decide

/-- Negative Control 3: A buggy obligation lowerer that accepts `mechanicallyProved 0` (zero digest)
    falsely yields `pure_proved`, whereas `lowerCheckedRecord` + `collectClosureFromNodes` yields
    `unverifiedWaiver`. -/
def buggyLowerAcceptZeroDigest (qsym : String) : List ProofObligationRecord → LoweredObligations
  | [] => ⟨[], [], [], [], 0, 0⟩
  | ob :: rest =>
      let tail := buggyLowerAcceptZeroDigest qsym rest
      match ob.discharge with
      | .mechanicallyProved _ => { tail with proved := tail.proved + 1 }
      | _                     => lowerObligations qsym (ob :: rest)

theorem refute_buggy_accept_zero_proof_digest :
    let buggyLo := buggyLowerAcceptZeroDigest "app::forged_zero_cert" sampleZeroDigestRecord.obligations
    let soundCl := collectClosureFromNodes (lowerCheckedRecord sampleZeroDigestRecord).node [] 0 777
    buggyLo.waivers = [] ∧ buggyLo.proved = 1 ∧
      classifyTrustTier soundCl = .unverifiedWaiver ∧
      classifyTrustTier soundCl ≠ .pureProved := by
  decide

/-- Negative Control 4: Trusting a forged cached `pure_proved` verdict on an unproved `@ensure`
    yields a false `pure_proved`, whereas `--no-cache` verification (`verifyCachedVerdictAgainstFresh`)
    rejects it and `dispatchProofAudit` fails closed. -/
theorem refute_buggy_trust_cached_pure_verdict :
    let freshCl := collectClosureFromNodes (lowerCheckedRecord sampleUnprovedRecord).node [] 0 888
    let forgedCache : CachedProofVerdict :=
      { symbol             := "app::nonlinear_bound"
        claimedTier        := .pureProved
        claimedDigest      := 888
        claimedPreSpecProp := .propLe "result" "100"
        claimedAssumes     := 0
        claimedForeigns    := 0
        claimedGrants      := 0
        claimedWaivers     := 0 }
    forgedCache.claimedTier = .pureProved ∧
      (verifyCachedVerdictAgainstFresh freshCl forgedCache).matched = false ∧
      (verifyCachedVerdictAgainstFresh freshCl forgedCache).cacheBypassed = true ∧
      (dispatchProofAudit freshCl false (some forgedCache)).ok = false := by
  decide

/-- Negative Control 5: Non-strict (`strict = false`) CLI dispatch and `auditCheckedRecordsClosure`
    BOTH reject refuted and unproved `@ensure` functions (never allowing `pure_proved` or `ok = true`). -/
theorem refute_nonstrict_acceptance_of_refuted_and_unproved_ensure :
    let clRef := collectClosureFromNodes (lowerCheckedRecord sampleRefutedRecord).node [] 0 101
    let clUnp := collectClosureFromNodes (lowerCheckedRecord sampleUnprovedRecord).node [] 0 102
    (dispatchProofAudit clRef false none).ok = false ∧
      (dispatchProofAudit clRef false none).label ≠ "pure_proved" ∧
      (dispatchProofAudit clUnp false none).ok = false ∧
      (dispatchProofAudit clUnp false none).label ≠ "pure_proved" ∧
      (match auditCheckedRecordsClosure sampleRefutedRecord [] false 0 101 with
       | .errOpenObligations _ => true
       | _ => false) = true ∧
      (match auditCheckedRecordsClosure sampleUnprovedRecord [] false 0 102 with
       | .errOpenObligations _ => true
       | _ => false) = true := by
  decide

/-! ## Section 8: Zero-Trust Axiom Audit -/

#print axioms proof_audit_no_false_pure_proved_sound

end Zed.ProofAudit.E21NoFalsePureProved
