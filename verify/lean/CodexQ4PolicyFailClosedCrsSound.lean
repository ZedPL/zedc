/-
  Wave 72 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CodexQ4PolicyFailClosedCrsSound.lean

  CODEX Q4 Fail-Closed CRS Policy Evaluation & Strict Wipe Elimination Soundness:
  Formalizes and machine-proves the fail-closed invariants of `opt.egraph.cert.policy`,
  `verify.egraph_verify.types`, `verify.egraph_verify.eval`, and `verify.egraph_verify.rules`
  (mirrored in `zed/selfhost/opt/egraph/cert/policy.zed` and tested in
  `zed/selfhost/opt/egraph/tests/audit_codex_q4_cert_policy_fail_closed_rtg_tests.zed`):

    1. **Rewrite-Safety & Rule-Guard Wire-Tag Bijections (`CertRewriteSafety`, `CertRuleGuard`)**:
       - Canonical wire tags `0 ↔ #crsSecretSafe`, `1 ↔ #crsPublicOnly`, `2 ↔ #crsEliminatesWipe`
         and guard tags `0..=3` (`#crgAlways`, `#crgNonFloatClass`, `#crgFloatClassOnly`,
         `#crgNoWipeInMatched`).
       - Checked decoders (`certSafetyOfTagChecked`, `certGuardOfTagChecked`) reject every
         out-of-range integer tag fail-closed with `.invalidSafetyTag` (`#invalidSafetyTag`) /
         `.invalidGuardTag` (`#invalidGuardTag`) without silent fallback.
       - Unchecked decoders (`certSafetyOfTag`, `certGuardOfTag`) fail closed to the most
         restrictive class (`.crsEliminatesWipe`, `.crgNoWipeInMatched`), never downgrading
         to `.crsSecretSafe` or `.crgAlways`.
       - Checked justification constructors (`cjRuleChecked`, `cjConstFoldChecked`) propagate
         `.invalidSafetyTag` on every unknown safety tag.

    2. **Safety Lattice & `@cryptosafe` Step/Guard Verification (`safetyMax`, `checkStepSafety`, `verifyRuleGuards`)**:
       - `safetyMax` forms a total join-semilattice with bottom `.crsSecretSafe` and top
         `.crsEliminatesWipe` (commutativity, associativity, idempotence, absorption).
       - Monotonicity: raising safety severity (`a ≤ b`) never turns a rejected step into `.ok`.
       - Fail-closed end-to-end refusal: unknown safety tags passed through unchecked
         constructors are unconditionally rejected with `.egWipeElisionViolation` on any
         secret-tainted or wipe-bearing term, and unknown guard tags are unconditionally
         rejected with `.egWipeElisionViolation` on any wipe-bearing term.

    3. **CRS Wipe Rules & Strict Forbidden-Key Elimination (`wipeForbiddenKeys`, `evalCrsPolicyStep`)**:
       - Decidable CRS key-store model with forbidden-key predicate `isForbidden`.
       - `wipeForbiddenKeys` strictly eliminates every forbidden key (`lookupKey = none` and
         no surviving entry satisfies `isForbidden`), preserves every non-forbidden key
         identically, is idempotent, and is monotone under forbidden-set expansion.
       - Combined policy evaluation (`evalCrsPolicyStep`) rejects unknown safety tags with
         `.invalidSafetyTag` before any state transition (zero silent fallback) and guarantees
         that every accepted post-wipe state is strictly free of forbidden keys.

    4. **Master Composition Theorem, Concrete Positive Witnesses & Five Negative Controls**:
       - Master fail-closed theorem uniting tag rejection, `@cryptosafe` verifier refusal,
         and strict forbidden-key wipe elimination.
       - Concrete positive witnesses mirroring `audit_codex_q4_cert_policy_fail_closed_rtg_tests.zed`.
       - Five negative-control counterexample theorems proving that weakening any guard
         (permissive safety fallback, unchecked tag masking, permissive guard fallback,
         silent-fallback wipe retention, or omitting `safetyMax`) breaks soundness.

    5. **Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`)**.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexQ4PolicyFailClosedCrsSound.lean
-/

namespace ZedVerify.CodexQ4PolicyFailClosedCrsSound

/-! ## Section 1: Core Rewrite-Safety & Rule-Guard Types and Wire-Tag Decoders -/

/-- `@cryptosafe` rewrite safety class (`verify.egraph_verify.types.CertRewriteSafety`).
    Severity order: `crsSecretSafe (0) < crsPublicOnly (1) < crsEliminatesWipe (2)`. -/
inductive CertRewriteSafety where
  | crsSecretSafe     -- 0: DIT-preserving, branch-free on public and secret values
  | crsPublicOnly     -- 1: refused on any secret-tainted term
  | crsEliminatesWipe -- 2: eliminates a `Wipe` barrier; refused on secret or wipe terms
  deriving DecidableEq, Repr

/-- Structural match-time guard (`verify.egraph_verify.types.CertRuleGuard`). -/
inductive CertRuleGuard where
  | crgAlways          -- 0: no carrier/wipe restriction beyond safety and law flags
  | crgNonFloatClass   -- 1: only fires on non-float-tainted terms
  | crgFloatClassOnly  -- 2: only fires on float-tainted terms
  | crgNoWipeInMatched -- 3: refuses when any matched term carries a `Wipe` barrier
  deriving DecidableEq, Repr

/-- Checked safety tag decoding result (`CertRewriteSafety | #invalidSafetyTag`). -/
inductive SafetyTagResult where
  | ok (safety : CertRewriteSafety)
  | invalidSafetyTag
  deriving DecidableEq, Repr

/-- Checked guard tag decoding result (`CertRuleGuard | #invalidGuardTag`). -/
inductive GuardTagResult where
  | ok (guard : CertRuleGuard)
  | invalidGuardTag
  deriving DecidableEq, Repr

/-- Canonical wire tag encoding for `CertRewriteSafety` (`0..=2`). -/
def safetyTag : CertRewriteSafety → Int
  | .crsSecretSafe     => 0
  | .crsPublicOnly     => 1
  | .crsEliminatesWipe => 2

/-- Severity rank as a natural number (`0 ≤ 1 ≤ 2`). -/
def safetyRank : CertRewriteSafety → Nat
  | .crsSecretSafe     => 0
  | .crsPublicOnly     => 1
  | .crsEliminatesWipe => 2

/-- Severity ordering on `CertRewriteSafety` (`a ≤ b` means `b` is at least as restrictive). -/
def safetyLe (a b : CertRewriteSafety) : Prop :=
  safetyRank a ≤ safetyRank b

instance (a b : CertRewriteSafety) : Decidable (safetyLe a b) :=
  inferInstanceAs (Decidable (safetyRank a ≤ safetyRank b))

/-- Exact partial wire-tag decoder (`verify.egraph_verify.types.safety_from_tag`). -/
def safetyFromTag (tag : Int) : Option CertRewriteSafety :=
  if tag == 0 then some .crsSecretSafe
  else if tag == 1 then some .crsPublicOnly
  else if tag == 2 then some .crsEliminatesWipe
  else none

/-- Predicate characterizing valid canonical safety wire tags (`0`, `1`, or `2`). -/
def isValidSafetyTag (tag : Int) : Prop :=
  tag = 0 ∨ tag = 1 ∨ tag = 2

instance (tag : Int) : Decidable (isValidSafetyTag tag) :=
  inferInstanceAs (Decidable (tag = 0 ∨ tag = 1 ∨ tag = 2))

/-- Unchecked fail-closed safety decoder (`opt.egraph.cert.policy.cert_safety_of_tag`).
    Unknown tags ALWAYS fail closed to `.crsEliminatesWipe` (never `.crsSecretSafe`). -/
def certSafetyOfTag (tag : Int) : CertRewriteSafety :=
  match safetyFromTag tag with
  | none   => .crsEliminatesWipe
  | some s => s

/-- Checked fail-closed safety decoder (`opt.egraph.cert.policy.cert_safety_of_tag_checked`).
    Unknown tags ALWAYS reject with `.invalidSafetyTag` (`#invalidSafetyTag`). -/
def certSafetyOfTagChecked (tag : Int) : SafetyTagResult :=
  match safetyFromTag tag with
  | none   => .invalidSafetyTag
  | some s => .ok s

/-- Canonical wire tag encoding for `CertRuleGuard` (`0..=3`). -/
def guardTag : CertRuleGuard → Int
  | .crgAlways          => 0
  | .crgNonFloatClass   => 1
  | .crgFloatClassOnly  => 2
  | .crgNoWipeInMatched => 3

/-- Exact partial wire-tag decoder for `CertRuleGuard` (`0..=3`). -/
def guardFromTag (tag : Int) : Option CertRuleGuard :=
  if tag == 0 then some .crgAlways
  else if tag == 1 then some .crgNonFloatClass
  else if tag == 2 then some .crgFloatClassOnly
  else if tag == 3 then some .crgNoWipeInMatched
  else none

/-- Predicate characterizing valid canonical guard wire tags (`0..=3`). -/
def isValidGuardTag (tag : Int) : Prop :=
  tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3

instance (tag : Int) : Decidable (isValidGuardTag tag) :=
  inferInstanceAs (Decidable (tag = 0 ∨ tag = 1 ∨ tag = 2 ∨ tag = 3))

/-- Unchecked fail-closed guard decoder (`opt.egraph.cert.policy.cert_guard_of_tag`).
    Unknown tags ALWAYS fail closed to `.crgNoWipeInMatched` (never `.crgAlways`). -/
def certGuardOfTag (tag : Int) : CertRuleGuard :=
  match guardFromTag tag with
  | none   => .crgNoWipeInMatched
  | some g => g

/-- Checked fail-closed guard decoder (`opt.egraph.cert.policy.cert_guard_of_tag_checked`).
    Unknown tags ALWAYS reject with `.invalidGuardTag` (`#invalidGuardTag`). -/
def certGuardOfTagChecked (tag : Int) : GuardTagResult :=
  match guardFromTag tag with
  | none   => .invalidGuardTag
  | some g => .ok g

/-! ### Tag Bijection & Fail-Closed Decoding Theorems -/

theorem safetyFromTag_roundtrip (s : CertRewriteSafety) :
    safetyFromTag (safetyTag s) = some s := by
  cases s <;> rfl

theorem safetyTag_injective {a b : CertRewriteSafety}
    (h : safetyTag a = safetyTag b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [safetyTag] at h)

theorem safetyFromTag_none_iff (tag : Int) :
    safetyFromTag tag = none ↔ ¬ isValidSafetyTag tag := by
  unfold safetyFromTag isValidSafetyTag
  by_cases h0 : tag = 0
  · subst h0; decide
  · by_cases h1 : tag = 1
    · subst h1; decide
    · by_cases h2 : tag = 2
      · subst h2; decide
      · have hb0 : (tag == 0) = false := beq_false_of_ne h0
        have hb1 : (tag == 1) = false := beq_false_of_ne h1
        have hb2 : (tag == 2) = false := beq_false_of_ne h2
        simp [hb0, hb1, hb2, h0, h1, h2]

theorem certSafetyOfTagChecked_valid (s : CertRewriteSafety) :
    certSafetyOfTagChecked (safetyTag s) = .ok s := by
  unfold certSafetyOfTagChecked
  rw [safetyFromTag_roundtrip]

/-- Core CODEX Q4 invariant: every unknown safety tag rejects fail-closed with `#invalidSafetyTag`. -/
theorem certSafetyOfTagChecked_unknown_rejects (tag : Int) (h : ¬ isValidSafetyTag tag) :
    certSafetyOfTagChecked tag = .invalidSafetyTag := by
  unfold certSafetyOfTagChecked
  have hn : safetyFromTag tag = none := (safetyFromTag_none_iff tag).mpr h
  rw [hn]

theorem certSafetyOfTagChecked_invalid_iff (tag : Int) :
    certSafetyOfTagChecked tag = .invalidSafetyTag ↔ ¬ isValidSafetyTag tag := by
  constructor
  · intro h hval
    rcases hval with rfl | rfl | rfl <;> simp [certSafetyOfTagChecked, safetyFromTag] at h
  · exact certSafetyOfTagChecked_unknown_rejects tag

theorem certSafetyOfTagChecked_out_of_range_rejects (tag : Int) (h : tag < 0 ∨ tag > 2) :
    certSafetyOfTagChecked tag = .invalidSafetyTag := by
  apply certSafetyOfTagChecked_unknown_rejects
  intro hval
  rcases hval with rfl | rfl | rfl <;> omega

/-- Core CODEX Q4 invariant: unchecked safety decoder fails closed to `#crsEliminatesWipe`
    on every unknown tag, never silently falling back to `#crsSecretSafe` or `#crsPublicOnly`. -/
theorem certSafetyOfTag_unknown_fail_closed (tag : Int) (h : ¬ isValidSafetyTag tag) :
    certSafetyOfTag tag = .crsEliminatesWipe ∧
    certSafetyOfTag tag ≠ .crsSecretSafe ∧
    certSafetyOfTag tag ≠ .crsPublicOnly := by
  unfold certSafetyOfTag
  have hn : safetyFromTag tag = none := (safetyFromTag_none_iff tag).mpr h
  rw [hn]
  exact ⟨rfl, by decide, by decide⟩

theorem certSafetyOfTag_valid (s : CertRewriteSafety) :
    certSafetyOfTag (safetyTag s) = s := by
  unfold certSafetyOfTag
  rw [safetyFromTag_roundtrip]

theorem guardFromTag_roundtrip (g : CertRuleGuard) :
    guardFromTag (guardTag g) = some g := by
  cases g <;> rfl

theorem guardFromTag_none_iff (tag : Int) :
    guardFromTag tag = none ↔ ¬ isValidGuardTag tag := by
  unfold guardFromTag isValidGuardTag
  by_cases h0 : tag = 0
  · subst h0; decide
  · by_cases h1 : tag = 1
    · subst h1; decide
    · by_cases h2 : tag = 2
      · subst h2; decide
      · by_cases h3 : tag = 3
        · subst h3; decide
        · have hb0 : (tag == 0) = false := beq_false_of_ne h0
          have hb1 : (tag == 1) = false := beq_false_of_ne h1
          have hb2 : (tag == 2) = false := beq_false_of_ne h2
          have hb3 : (tag == 3) = false := beq_false_of_ne h3
          simp [hb0, hb1, hb2, hb3, h0, h1, h2, h3]

theorem certGuardOfTagChecked_unknown_rejects (tag : Int) (h : ¬ isValidGuardTag tag) :
    certGuardOfTagChecked tag = .invalidGuardTag := by
  unfold certGuardOfTagChecked
  have hn : guardFromTag tag = none := (guardFromTag_none_iff tag).mpr h
  rw [hn]

theorem certGuardOfTag_unknown_fail_closed (tag : Int) (h : ¬ isValidGuardTag tag) :
    certGuardOfTag tag = .crgNoWipeInMatched ∧
    certGuardOfTag tag ≠ .crgAlways := by
  unfold certGuardOfTag
  have hn : guardFromTag tag = none := (guardFromTag_none_iff tag).mpr h
  rw [hn]
  exact ⟨rfl, by decide⟩

/-! ## Section 2: Checked & Unchecked Certificate Justification Constructors -/

/-- Payload for `CertJustification::Rule`. -/
structure JustRule where
  ruleId  : Int
  forward : Bool
  safety  : CertRewriteSafety
  deriving DecidableEq, Repr

/-- Payload for `CertJustification::ConstantFold`. -/
structure JustConstFold where
  forward : Bool
  safety  : CertRewriteSafety
  deriving DecidableEq, Repr

/-- Atomic proof-step justification (`verify.egraph_verify.types.CertJustification`). -/
inductive CertJustification where
  | reflexivity
  | rule (payload : JustRule)
  | constFold (payload : JustConstFold)
  deriving DecidableEq, Repr

/-- Result of checked justification construction (`CertJustification | #invalidSafetyTag`). -/
inductive JustificationResult where
  | ok (just : CertJustification)
  | invalidSafetyTag
  deriving DecidableEq, Repr

/-- Unchecked `cj_rule` (`opt.egraph.cert.policy.cj_rule`). -/
def cjRule (ruleId : Int) (forward : Bool) (safetyTagRaw : Int) : CertJustification :=
  .rule { ruleId := ruleId, forward := forward, safety := certSafetyOfTag safetyTagRaw }

/-- Checked `cj_rule_checked` (`opt.egraph.cert.policy.cj_rule_checked`). -/
def cjRuleChecked (ruleId : Int) (forward : Bool) (safetyTagRaw : Int) : JustificationResult :=
  match certSafetyOfTagChecked safetyTagRaw with
  | .invalidSafetyTag => .invalidSafetyTag
  | .ok s             => .ok (.rule { ruleId := ruleId, forward := forward, safety := s })

/-- Unchecked `cj_const_fold` (`opt.egraph.cert.policy.cj_const_fold`). -/
def cjConstFold (forward : Bool) (safetyTagRaw : Int) : CertJustification :=
  .constFold { forward := forward, safety := certSafetyOfTag safetyTagRaw }

/-- Checked `cj_const_fold_checked` (`opt.egraph.cert.policy.cj_const_fold_checked`). -/
def cjConstFoldChecked (forward : Bool) (safetyTagRaw : Int) : JustificationResult :=
  match certSafetyOfTagChecked safetyTagRaw with
  | .invalidSafetyTag => .invalidSafetyTag
  | .ok s             => .ok (.constFold { forward := forward, safety := s })

theorem cjRuleChecked_unknown_rejects (ruleId : Int) (forward : Bool) (tag : Int)
    (h : ¬ isValidSafetyTag tag) :
    cjRuleChecked ruleId forward tag = .invalidSafetyTag := by
  unfold cjRuleChecked
  rw [certSafetyOfTagChecked_unknown_rejects tag h]

theorem cjConstFoldChecked_unknown_rejects (forward : Bool) (tag : Int)
    (h : ¬ isValidSafetyTag tag) :
    cjConstFoldChecked forward tag = .invalidSafetyTag := by
  unfold cjConstFoldChecked
  rw [certSafetyOfTagChecked_unknown_rejects tag h]

theorem cjRule_unknown_fail_closed (ruleId : Int) (forward : Bool) (tag : Int)
    (h : ¬ isValidSafetyTag tag) :
    cjRule ruleId forward tag =
      .rule { ruleId := ruleId, forward := forward, safety := .crsEliminatesWipe } := by
  unfold cjRule
  rw [(certSafetyOfTag_unknown_fail_closed tag h).1]

theorem cjConstFold_unknown_fail_closed (forward : Bool) (tag : Int)
    (h : ¬ isValidSafetyTag tag) :
    cjConstFold forward tag =
      .constFold { forward := forward, safety := .crsEliminatesWipe } := by
  unfold cjConstFold
  rw [(certSafetyOfTag_unknown_fail_closed tag h).1]

/-! ## Section 3: Safety Join-Semilattice & `@cryptosafe` Step/Guard Verification -/

/-- Stricter (maximum) safety classification (`verify.egraph_verify.types.safety_max`). -/
def safetyMax (a b : CertRewriteSafety) : CertRewriteSafety :=
  if safetyRank a ≥ safetyRank b then a else b

theorem safetyMax_comm (a b : CertRewriteSafety) :
    safetyMax a b = safetyMax b a := by
  cases a <;> cases b <;> rfl

theorem safetyMax_assoc (a b c : CertRewriteSafety) :
    safetyMax (safetyMax a b) c = safetyMax a (safetyMax b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem safetyMax_idem (a : CertRewriteSafety) :
    safetyMax a a = a := by
  cases a <;> rfl

theorem safetyMax_bot_left (a : CertRewriteSafety) :
    safetyMax .crsSecretSafe a = a := by
  cases a <;> rfl

theorem safetyMax_top_left (a : CertRewriteSafety) :
    safetyMax .crsEliminatesWipe a = .crsEliminatesWipe := by
  cases a <;> rfl

theorem safetyMax_top_right (a : CertRewriteSafety) :
    safetyMax a .crsEliminatesWipe = .crsEliminatesWipe := by
  cases a <;> rfl

theorem safetyLe_max_left (a b : CertRewriteSafety) :
    safetyLe a (safetyMax a b) := by
  cases a <;> cases b <;> decide

theorem safetyLe_max_right (a b : CertRewriteSafety) :
    safetyLe b (safetyMax a b) := by
  cases a <;> cases b <;> decide

/-- Verification error variants mirrored from `verify.egraph_verify.error`. -/
inductive StepError where
  | unauthorizedLawFlags (requiredBit actualBits : Nat)
  | secretViolation
  | wipeElisionViolation
  | floatTaintViolation
  deriving DecidableEq, Repr

/-- Result of `checkStepSafety` and `verifyRuleGuards`. -/
inductive StepCheckRes where
  | ok
  | err (e : StepError)
  deriving DecidableEq, Repr

/-- Abstract per-step term analysis summary for `(lhs, rhs)` in `StepVerifyCtx`. -/
structure StepFacts where
  eitherSecret : Bool -- term or union-find class of `lhs`/`rhs` is `#stSecret`
  eitherWipe   : Bool -- `lhs` or `rhs` carries a `Wipe` barrier
  anyFloat     : Bool -- term or union-find class of `lhs`/`rhs` is float-tainted
  activeFlags  : Nat  -- authorized 4-bit law-flag bitmask
  deriving DecidableEq, Repr

/-- Rule metadata checked by `verify_rule_guards`. -/
structure RuleMeta where
  safety          : CertRewriteSafety
  guard           : CertRuleGuard
  hasFlag         : Bool
  requiredFlagBit : Nat
  deriving DecidableEq, Repr

/-- `@cryptosafe` step safety verifier (`verify.egraph_verify.eval.check_step_safety`). -/
def checkStepSafety (facts : StepFacts) (safety : CertRewriteSafety) : StepCheckRes :=
  match safety with
  | .crsSecretSafe => .ok
  | .crsPublicOnly =>
      if facts.eitherSecret then .err .secretViolation else .ok
  | .crsEliminatesWipe =>
      if facts.eitherSecret || facts.eitherWipe then .err .wipeElisionViolation else .ok

/-- Law-flag bit containment check (`law_flags_contains`). -/
def lawFlagsContains (activeBits requiredBit : Nat) : Bool :=
  (activeBits &&& requiredBit) == requiredBit

/-- Full rule-guard verifier (`verify.egraph_verify.rules.verify_rule_guards`). -/
def verifyRuleGuards (facts : StepFacts) (claimedSafety : CertRewriteSafety)
    (metaInfo : RuleMeta) : StepCheckRes :=
  if metaInfo.hasFlag && !lawFlagsContains facts.activeFlags metaInfo.requiredFlagBit then
    .err (.unauthorizedLawFlags metaInfo.requiredFlagBit facts.activeFlags)
  else
    let eff := safetyMax claimedSafety metaInfo.safety
    match checkStepSafety facts eff with
    | .err e => .err e
    | .ok =>
        match metaInfo.guard with
        | .crgAlways          => .ok
        | .crgNonFloatClass   => if facts.anyFloat then .err .floatTaintViolation else .ok
        | .crgFloatClassOnly  => if !facts.anyFloat then .err .floatTaintViolation else .ok
        | .crgNoWipeInMatched => if facts.eitherWipe then .err .wipeElisionViolation else .ok

/-- Monotonicity of `checkStepSafety`: if a stricter class `b` accepts (`a ≤ b`),
    then the weaker class `a` would also have accepted (equivalently, raising severity
    never weakens rejection). -/
theorem checkStepSafety_monotone (facts : StepFacts) {a b : CertRewriteSafety}
    (hle : safetyLe a b) (hok : checkStepSafety facts b = .ok) :
    checkStepSafety facts a = .ok := by
  cases a <;> cases b <;> simp [safetyLe, safetyRank, checkStepSafety] at hle hok ⊢
  · exact hok
  · exact hok.1
  · exact hok

/-- Contrapositive monotonicity: any step rejected under `a` is also rejected under `b ≥ a`. -/
theorem checkStepSafety_reject_monotone (facts : StepFacts) {a b : CertRewriteSafety}
    (hle : safetyLe a b) (hrej : checkStepSafety facts a ≠ .ok) :
    checkStepSafety facts b ≠ .ok := by
  intro hok
  exact hrej (checkStepSafety_monotone facts hle hok)

/-- End-to-end CODEX Q4 fail-closed refusal: any unknown safety tag decoded via
    `certSafetyOfTag` is rejected with `.wipeElisionViolation` whenever either term
    is secret-tainted or carries a `Wipe` barrier. -/
theorem unknown_safety_tag_refused_by_checkStepSafety (facts : StepFacts) (tag : Int)
    (hbad : ¬ isValidSafetyTag tag)
    (hcrit : facts.eitherSecret = true ∨ facts.eitherWipe = true) :
    checkStepSafety facts (certSafetyOfTag tag) = .err .wipeElisionViolation := by
  rw [(certSafetyOfTag_unknown_fail_closed tag hbad).1]
  unfold checkStepSafety
  rcases hcrit with hsec | hwipe
  · simp [hsec]
  · simp [hwipe]

/-- End-to-end CODEX Q4 fail-closed refusal in `verifyRuleGuards`: an unknown claimed
    safety tag can NEVER pass `verifyRuleGuards` on a secret or wipe-bearing term,
    regardless of how permissive `metaInfo.safety` is. -/
theorem unknown_safety_tag_refused_by_verifyRuleGuards (facts : StepFacts)
    (tag : Int) (metaInfo : RuleMeta)
    (hbad : ¬ isValidSafetyTag tag)
    (hcrit : facts.eitherSecret = true ∨ facts.eitherWipe = true) :
    verifyRuleGuards facts (certSafetyOfTag tag) metaInfo ≠ .ok := by
  unfold verifyRuleGuards
  rw [(certSafetyOfTag_unknown_fail_closed tag hbad).1]
  rw [safetyMax_top_left]
  by_cases hflag : metaInfo.hasFlag && !lawFlagsContains facts.activeFlags metaInfo.requiredFlagBit
  · simp [hflag]
  · simp only [hflag, Bool.false_eq_true, ↓reduceIte]
    have hstep : checkStepSafety facts .crsEliminatesWipe = .err .wipeElisionViolation := by
      unfold checkStepSafety
      rcases hcrit with hsec | hwipe
      · simp [hsec]
      · simp [hwipe]
    rw [hstep]
    simp

/-- End-to-end CODEX Q4 guard fail-closed refusal: an unknown guard tag decoded via
    `certGuardOfTag` can NEVER pass `verifyRuleGuards` on a wipe-bearing term. -/
theorem unknown_guard_tag_refused_by_verifyRuleGuards (facts : StepFacts)
    (claimed : CertRewriteSafety) (ruleSafety : CertRewriteSafety)
    (hasFlag : Bool) (reqBit : Nat) (guardTagRaw : Int)
    (hbad : ¬ isValidGuardTag guardTagRaw)
    (hwipe : facts.eitherWipe = true) :
    verifyRuleGuards facts claimed
      { safety := ruleSafety
        guard := certGuardOfTag guardTagRaw
        hasFlag := hasFlag
        requiredFlagBit := reqBit } ≠ .ok := by
  unfold verifyRuleGuards
  rw [(certGuardOfTag_unknown_fail_closed guardTagRaw hbad).1]
  by_cases hflag : hasFlag && !lawFlagsContains facts.activeFlags reqBit
  · simp [hflag]
  · simp only [hflag, Bool.false_eq_true, ↓reduceIte]
    cases hcs : checkStepSafety facts (safetyMax claimed ruleSafety)
    · simp [hwipe]
    · simp

/-! ## Section 4: CRS Wipe Rules & Strict Forbidden-Key Elimination -/

/-- A single key-value entry in a CRS policy state store. -/
structure CrsEntry where
  key : Nat
  val : Int
  deriving DecidableEq, Repr

/-- CRS key store represented as an ordered association list of `(key, val)` entries. -/
abbrev CrsStore := List CrsEntry

/-- Decidable key lookup in a `CrsStore` (first matching key). -/
def lookupKey (store : CrsStore) (k : Nat) : Option Int :=
  match store with
  | []      => none
  | e :: es => if e.key == k then some e.val else lookupKey es k

/-- Strict CRS wipe rule: filters out every entry whose key satisfies `isForbidden`,
    leaving no forbidden keys behind and never silently falling back to the input store. -/
def wipeForbiddenKeys (isForbidden : Nat → Bool) (store : CrsStore) : CrsStore :=
  match store with
  | []      => []
  | e :: es =>
      if isForbidden e.key then
        wipeForbiddenKeys isForbidden es
      else
        e :: wipeForbiddenKeys isForbidden es

/-- Predicate asserting that a `CrsStore` contains zero forbidden keys. -/
def storeHasNoForbiddenKeys (isForbidden : Nat → Bool) (store : CrsStore) : Prop :=
  ∀ e ∈ store, isForbidden e.key = false

/-- Decidable Boolean checker matching `storeHasNoForbiddenKeys`. -/
def checkNoForbiddenKeys (isForbidden : Nat → Bool) (store : CrsStore) : Bool :=
  match store with
  | []      => true
  | e :: es => !isForbidden e.key && checkNoForbiddenKeys isForbidden es

theorem checkNoForbiddenKeys_iff (isForbidden : Nat → Bool) (store : CrsStore) :
    checkNoForbiddenKeys isForbidden store = true ↔
      storeHasNoForbiddenKeys isForbidden store := by
  induction store with
  | nil =>
      constructor
      · intro _ e he
        cases he
      · intro _
        rfl
  | cons e es ih =>
      unfold checkNoForbiddenKeys storeHasNoForbiddenKeys
      constructor
      · intro h x hx
        simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact h.1
        · exact ih.mp h.2 x hmem
      · intro h
        simp only [Bool.and_eq_true, Bool.not_eq_true']
        refine ⟨h e (List.mem_cons_self), ih.mpr ?_⟩
        intro x hx
        exact h x (List.mem_cons_of_mem e hx)

/-- Strict elimination theorem (membership form): no entry in `wipeForbiddenKeys`
    ever satisfies `isForbidden`. -/
theorem wipeForbiddenKeys_no_forbidden_mem (isForbidden : Nat → Bool) (store : CrsStore) :
    storeHasNoForbiddenKeys isForbidden (wipeForbiddenKeys isForbidden store) := by
  induction store with
  | nil =>
      intro e he
      cases he
  | cons e es ih =>
      unfold wipeForbiddenKeys
      cases hf : isForbidden e.key
      · intro x hx
        simp only [Bool.false_eq_true, ↓reduceIte] at hx
        rcases List.mem_cons.mp hx with rfl | hmem
        · exact hf
        · exact ih x hmem
      · simp only [↓reduceIte]
        exact ih

/-- Strict elimination theorem (lookup form): looking up any forbidden key in the
    post-wipe store unconditionally returns `none`. -/
theorem wipeForbiddenKeys_eliminates_lookup (isForbidden : Nat → Bool) (store : CrsStore)
    (k : Nat) (hforb : isForbidden k = true) :
    lookupKey (wipeForbiddenKeys isForbidden store) k = none := by
  induction store with
  | nil => rfl
  | cons e es ih =>
      unfold wipeForbiddenKeys
      cases hf : isForbidden e.key
      · simp only [Bool.false_eq_true, ↓reduceIte, lookupKey]
        have hne : e.key ≠ k := by
          intro heq
          rw [heq] at hf
          rw [hforb] at hf
          cases hf
        have hbeq : (e.key == k) = false := beq_false_of_ne hne
        simp [hbeq, ih]
      · simp only [↓reduceIte]
        exact ih

/-- Exact preservation theorem: every non-forbidden key keeps its exact lookup value
    across `wipeForbiddenKeys`. -/
theorem wipeForbiddenKeys_preserves_allowed (isForbidden : Nat → Bool) (store : CrsStore)
    (k : Nat) (hallow : isForbidden k = false) :
    lookupKey (wipeForbiddenKeys isForbidden store) k = lookupKey store k := by
  induction store with
  | nil => rfl
  | cons e es ih =>
      unfold wipeForbiddenKeys
      cases hf : isForbidden e.key
      · simp only [Bool.false_eq_true, ↓reduceIte, lookupKey]
        by_cases heq : e.key = k
        · subst heq
          simp
        · have hbeq : (e.key == k) = false := beq_false_of_ne heq
          simp [hbeq, ih]
      · simp only [↓reduceIte, lookupKey]
        have hne : e.key ≠ k := by
          intro heq
          rw [heq] at hf
          rw [hallow] at hf
          cases hf
        have hbeq : (e.key == k) = false := beq_false_of_ne hne
        simp [hbeq, ih]

/-- Idempotence of CRS forbidden-key wiping. -/
theorem wipeForbiddenKeys_idempotent (isForbidden : Nat → Bool) (store : CrsStore) :
    wipeForbiddenKeys isForbidden (wipeForbiddenKeys isForbidden store) =
      wipeForbiddenKeys isForbidden store := by
  induction store with
  | nil => rfl
  | cons e es ih =>
      cases hf : isForbidden e.key
      · simp [wipeForbiddenKeys, hf, ih]
      · simp only [wipeForbiddenKeys, hf, ↓reduceIte]
        exact ih

/-- Length contraction: wiping never adds entries to the store. -/
theorem wipeForbiddenKeys_length_le (isForbidden : Nat → Bool) (store : CrsStore) :
    (wipeForbiddenKeys isForbidden store).length ≤ store.length := by
  induction store with
  | nil => exact Nat.le_refl 0
  | cons e es ih =>
      unfold wipeForbiddenKeys
      cases isForbidden e.key
      · simp only [Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.succ_le_succ ih
      · simp only [↓reduceIte, List.length_cons]
        exact Nat.le_trans ih (Nat.le_succ _)

/-- Monotonicity under forbidden-set expansion: enlarging the forbidden predicate
    never resurrects a previously forbidden key. -/
theorem wipeForbiddenKeys_monotone_forbidden
    (f1 f2 : Nat → Bool) (store : CrsStore)
    (hsub : ∀ k, f1 k = true → f2 k = true)
    (k : Nat) (hf1 : f1 k = true) :
    lookupKey (wipeForbiddenKeys f2 store) k = none :=
  wipeForbiddenKeys_eliminates_lookup f2 store k (hsub k hf1)

/-! ## Section 5: Combined Fail-Closed CRS Policy Evaluator & Master Soundness Theorem -/

/-- Outcome of end-to-end CODEX Q4 CRS policy evaluation + strict key wipe. -/
inductive CrsPolicyEvalResult where
  | accepted (safety : CertRewriteSafety) (wipedStore : CrsStore)
  | invalidSafetyTag
  | invalidGuardTag
  | stepRejected (err : StepError)
  deriving DecidableEq, Repr

/-- Complete fail-closed CODEX Q4 CRS policy evaluator:
    1. Strictly decodes `safetyTagRaw` — rejects with `.invalidSafetyTag` on any unknown tag.
    2. Strictly decodes `guardTagRaw` — rejects with `.invalidGuardTag` on any unknown tag.
    3. Enforces `verifyRuleGuards` using `safetyMax` (never downgrading rule severity).
    4. Strictly applies `wipeForbiddenKeys` to eliminate all forbidden keys with zero fallback. -/
def evalCrsPolicyStep
    (facts : StepFacts)
    (safetyTagRaw : Int)
    (guardTagRaw : Int)
    (ruleSafety : CertRewriteSafety)
    (hasFlag : Bool)
    (requiredFlagBit : Nat)
    (isForbidden : Nat → Bool)
    (store : CrsStore) : CrsPolicyEvalResult :=
  match certSafetyOfTagChecked safetyTagRaw with
  | .invalidSafetyTag => .invalidSafetyTag
  | .ok claimedSafety =>
      match certGuardOfTagChecked guardTagRaw with
      | .invalidGuardTag => .invalidGuardTag
      | .ok guard =>
          let metaInfo : RuleMeta :=
            { safety := ruleSafety
              guard := guard
              hasFlag := hasFlag
              requiredFlagBit := requiredFlagBit }
          match verifyRuleGuards facts claimedSafety metaInfo with
          | .err e => .stepRejected e
          | .ok    => .accepted (safetyMax claimedSafety ruleSafety)
                                (wipeForbiddenKeys isForbidden store)

/-- Fail-closed tag gate: any unknown safety tag ALWAYS returns `.invalidSafetyTag`
    immediately, regardless of guard tags, term facts, or store contents. -/
theorem evalCrsPolicyStep_unknown_safety_tag_rejects
    (facts : StepFacts) (safetyTagRaw guardTagRaw : Int)
    (ruleSafety : CertRewriteSafety) (hasFlag : Bool) (reqBit : Nat)
    (isForbidden : Nat → Bool) (store : CrsStore)
    (hbad : ¬ isValidSafetyTag safetyTagRaw) :
    evalCrsPolicyStep facts safetyTagRaw guardTagRaw ruleSafety hasFlag reqBit isForbidden store =
      .invalidSafetyTag := by
  unfold evalCrsPolicyStep
  rw [certSafetyOfTagChecked_unknown_rejects safetyTagRaw hbad]

/-- Fail-closed guard gate: a valid safety tag paired with an unknown guard tag
    ALWAYS returns `.invalidGuardTag`. -/
theorem evalCrsPolicyStep_unknown_guard_tag_rejects
    (facts : StepFacts) (s : CertRewriteSafety) (guardTagRaw : Int)
    (ruleSafety : CertRewriteSafety) (hasFlag : Bool) (reqBit : Nat)
    (isForbidden : Nat → Bool) (store : CrsStore)
    (hbad : ¬ isValidGuardTag guardTagRaw) :
    evalCrsPolicyStep facts (safetyTag s) guardTagRaw ruleSafety hasFlag reqBit isForbidden store =
      .invalidGuardTag := by
  unfold evalCrsPolicyStep
  rw [certSafetyOfTagChecked_valid s]
  rw [certGuardOfTagChecked_unknown_rejects guardTagRaw hbad]

/-- Master CODEX Q4 Soundness Theorem:
    Whenever `evalCrsPolicyStep` accepts with `(effSafety, outStore)`:
      1. `safetyTagRaw` is a valid canonical tag (`0`, `1`, or `2`) and `guardTagRaw` is valid (`0..=3`).
      2. `effSafety` dominates `ruleSafety` (`safetyLe ruleSafety effSafety`) and passes `checkStepSafety`.
      3. `outStore` contains ZERO forbidden keys (both membership-wise and lookup-wise).
      4. Every non-forbidden key in `store` is preserved with its exact value in `outStore`. -/
theorem evalCrsPolicyStep_master_sound
    (facts : StepFacts) (safetyTagRaw guardTagRaw : Int)
    (ruleSafety : CertRewriteSafety) (hasFlag : Bool) (reqBit : Nat)
    (isForbidden : Nat → Bool) (store : CrsStore)
    (effSafety : CertRewriteSafety) (outStore : CrsStore)
    (hacc : evalCrsPolicyStep facts safetyTagRaw guardTagRaw ruleSafety hasFlag reqBit isForbidden store =
            .accepted effSafety outStore) :
    isValidSafetyTag safetyTagRaw ∧
    isValidGuardTag guardTagRaw ∧
    safetyLe ruleSafety effSafety ∧
    checkStepSafety facts effSafety = .ok ∧
    storeHasNoForbiddenKeys isForbidden outStore ∧
    (∀ k, isForbidden k = true → lookupKey outStore k = none) ∧
    (∀ k, isForbidden k = false → lookupKey outStore k = lookupKey store k) := by
  unfold evalCrsPolicyStep at hacc
  cases hs : certSafetyOfTagChecked safetyTagRaw with
  | invalidSafetyTag =>
      simp [hs] at hacc
  | ok claimed =>
      simp only [hs] at hacc
      cases hg : certGuardOfTagChecked guardTagRaw with
      | invalidGuardTag =>
          simp [hg] at hacc
      | ok guard =>
          simp only [hg] at hacc
          cases hv : verifyRuleGuards facts claimed
              { safety := ruleSafety, guard := guard, hasFlag := hasFlag, requiredFlagBit := reqBit } with
          | err e =>
              simp [hv] at hacc
          | ok =>
              simp only [hv, CrsPolicyEvalResult.accepted.injEq] at hacc
              rcases hacc with ⟨heff, hout⟩
              subst heff
              subst hout
              have hvalS : isValidSafetyTag safetyTagRaw :=
                Decidable.byContradiction fun hnot => by
                  have hinv := certSafetyOfTagChecked_unknown_rejects safetyTagRaw hnot
                  rw [hs] at hinv
                  cases hinv
              have hvalG : isValidGuardTag guardTagRaw :=
                Decidable.byContradiction fun hnot => by
                  have hinv := certGuardOfTagChecked_unknown_rejects guardTagRaw hnot
                  rw [hg] at hinv
                  cases hinv
              have hcs : checkStepSafety facts (safetyMax claimed ruleSafety) = .ok := by
                unfold verifyRuleGuards at hv
                by_cases hf : hasFlag && !lawFlagsContains facts.activeFlags reqBit
                · simp [hf] at hv
                · simp only [hf, Bool.false_eq_true, ↓reduceIte] at hv
                  cases hcheck : checkStepSafety facts (safetyMax claimed ruleSafety) with
                  | ok => rfl
                  | err e => simp [hcheck] at hv
              refine ⟨hvalS, hvalG, safetyLe_max_right claimed ruleSafety, hcs,
                      wipeForbiddenKeys_no_forbidden_mem isForbidden store,
                      fun k hk => wipeForbiddenKeys_eliminates_lookup isForbidden store k hk,
                      fun k hk => wipeForbiddenKeys_preserves_allowed isForbidden store k hk⟩

/-! ## Section 6: Concrete Decidable Positive Witnesses -/

/-- Positive Witness 1: Valid and adversarial safety tags match
    `audit_codex_q4_cert_policy_fail_closed_rtg_tests.zed::test_q4_safety_tag_fail_closed_boundaries`. -/
theorem witness_pos1_safety_tag_boundaries :
    certSafetyOfTag 0 = .crsSecretSafe ∧
    certSafetyOfTag 1 = .crsPublicOnly ∧
    certSafetyOfTag 2 = .crsEliminatesWipe ∧
    certSafetyOfTagChecked 0 = .ok .crsSecretSafe ∧
    certSafetyOfTagChecked 1 = .ok .crsPublicOnly ∧
    certSafetyOfTagChecked 2 = .ok .crsEliminatesWipe ∧
    ([-1000000, -99, -1, 3, 4, 255, 999999] : List Int).all
      (fun t => certSafetyOfTag t == .crsEliminatesWipe &&
                certSafetyOfTagChecked t == .invalidSafetyTag) = true := by
  decide

/-- Positive Witness 2: Valid and adversarial guard tags match
    `test_q4_guard_tag_fail_closed_boundaries`. -/
theorem witness_pos2_guard_tag_boundaries :
    certGuardOfTag 0 = .crgAlways ∧
    certGuardOfTag 1 = .crgNonFloatClass ∧
    certGuardOfTag 2 = .crgFloatClassOnly ∧
    certGuardOfTag 3 = .crgNoWipeInMatched ∧
    ([-1000000, -99, -1, 4, 99, 999999] : List Int).all
      (fun t => certGuardOfTag t == .crgNoWipeInMatched &&
                certGuardOfTagChecked t == .invalidGuardTag) = true := by
  decide

/-- Positive Witness 3: Checked & unchecked justification constructors reject unknown tags. -/
theorem witness_pos3_justifications_fail_closed :
    cjRuleChecked 7 true 0 = .ok (.rule { ruleId := 7, forward := true, safety := .crsSecretSafe }) ∧
    cjRuleChecked 10 true (-1) = .invalidSafetyTag ∧
    cjRuleChecked 11 false 3 = .invalidSafetyTag ∧
    cjConstFoldChecked true 2 = .ok (.constFold { forward := true, safety := .crsEliminatesWipe }) ∧
    cjConstFoldChecked true (-1) = .invalidSafetyTag ∧
    cjConstFoldChecked true 999 = .invalidSafetyTag ∧
    cjRule 10 true (-1) = .rule { ruleId := 10, forward := true, safety := .crsEliminatesWipe } ∧
    cjConstFold false 42 = .constFold { forward := false, safety := .crsEliminatesWipe } := by
  decide

/-- Concrete CRS key store and forbidden-key predicate for end-to-end wipe witnesses. -/
def sampleForbidden (k : Nat) : Bool :=
  k == 100 || k == 200 || k == 300

def sampleStore : CrsStore :=
  [ { key := 10,  val := 42 }
  , { key := 100, val := 9999 }
  , { key := 20,  val := -7 }
  , { key := 200, val := 8888 }
  , { key := 300, val := 7777 }
  , { key := 30,  val := 123 }
  ]

def sampleSecretFacts : StepFacts :=
  { eitherSecret := true, eitherWipe := false, anyFloat := false, activeFlags := 3 }

def sampleWipeFacts : StepFacts :=
  { eitherSecret := false, eitherWipe := true, anyFloat := false, activeFlags := 3 }

/-- Positive Witness 4: End-to-end `evalCrsPolicyStep` accepts valid `@cryptosafe` step
    and strictly wipes all forbidden keys while preserving allowed keys; rejects unknown tag
    with `#invalidSafetyTag`. -/
theorem witness_pos4_eval_policy_and_strict_wipe :
    evalCrsPolicyStep sampleSecretFacts 0 0 .crsSecretSafe true 1 sampleForbidden sampleStore =
      .accepted .crsSecretSafe
        [ { key := 10, val := 42 }, { key := 20, val := -7 }, { key := 30, val := 123 } ] ∧
    checkNoForbiddenKeys sampleForbidden (wipeForbiddenKeys sampleForbidden sampleStore) = true ∧
    lookupKey (wipeForbiddenKeys sampleForbidden sampleStore) 100 = none ∧
    lookupKey (wipeForbiddenKeys sampleForbidden sampleStore) 200 = none ∧
    lookupKey (wipeForbiddenKeys sampleForbidden sampleStore) 300 = none ∧
    lookupKey (wipeForbiddenKeys sampleForbidden sampleStore) 10 = some 42 ∧
    evalCrsPolicyStep sampleSecretFacts (-99) 0 .crsSecretSafe true 1 sampleForbidden sampleStore =
      .invalidSafetyTag := by
  decide

/-! ## Section 7: Negative-Control Counterexample Theorems (Guards Cannot Be Weakened) -/

/-- Weakened safety decoder that silently falls back to `.crsSecretSafe` on unknown tags
    (the historical pre-Q4 bug). -/
def buggyWeakSafetyOfTag (tag : Int) : CertRewriteSafety :=
  match safetyFromTag tag with
  | none   => .crsSecretSafe
  | some s => s

/-- Negative Control 1: Weakening `certSafetyOfTag` to fall back to `.crsSecretSafe`
    causes an unknown adversarial tag (`-99`) to be accepted (`.ok`) on BOTH secret-tainted
    and wipe-bearing terms, whereas the fail-closed Q4 decoder rejects both with
    `.wipeElisionViolation`. -/
theorem control_neg1_weak_safety_fallback_allows_secret_and_wipe_leak :
    checkStepSafety sampleSecretFacts (buggyWeakSafetyOfTag (-99)) = .ok ∧
    checkStepSafety sampleWipeFacts (buggyWeakSafetyOfTag (-99)) = .ok ∧
    checkStepSafety sampleSecretFacts (certSafetyOfTag (-99)) = .err .wipeElisionViolation ∧
    checkStepSafety sampleWipeFacts (certSafetyOfTag (-99)) = .err .wipeElisionViolation := by
  decide

/-- Weakened checked decoder that silently maps unknown tags to `.ok .crsPublicOnly`
    instead of rejecting with `.invalidSafetyTag`. -/
def buggySilentFallbackChecked (tag : Int) : SafetyTagResult :=
  match safetyFromTag tag with
  | none   => .ok .crsPublicOnly
  | some s => .ok s

/-- Negative Control 2: Replacing `#invalidSafetyTag` rejection with a silent default
    accepts out-of-range tag `3` as valid, violating fail-closed tag rejection. -/
theorem control_neg2_silent_fallback_masks_invalid_safety_tag :
    buggySilentFallbackChecked 3 = .ok .crsPublicOnly ∧
    buggySilentFallbackChecked 3 ≠ .invalidSafetyTag ∧
    certSafetyOfTagChecked 3 = .invalidSafetyTag := by
  decide

/-- Weakened guard decoder that silently falls back to `.crgAlways` on unknown tags. -/
def buggyWeakGuardOfTag (tag : Int) : CertRuleGuard :=
  match guardFromTag tag with
  | none   => .crgAlways
  | some g => g

/-- Negative Control 3: Weakening `certGuardOfTag` to fall back to `.crgAlways`
    allows an unknown guard tag (`99`) to pass `verifyRuleGuards` on a wipe-bearing term,
    whereas the fail-closed Q4 guard decoder rejects it with `.wipeElisionViolation`. -/
theorem control_neg3_weak_guard_fallback_allows_wipe_elision :
    verifyRuleGuards sampleWipeFacts .crsSecretSafe
      { safety := .crsSecretSafe
        guard := buggyWeakGuardOfTag 99
        hasFlag := true
        requiredFlagBit := 1 } = .ok ∧
    verifyRuleGuards sampleWipeFacts .crsSecretSafe
      { safety := .crsSecretSafe
        guard := certGuardOfTag 99
        hasFlag := true
        requiredFlagBit := 1 } = .err .wipeElisionViolation := by
  decide

/-- Weakened CRS wipe policy that silently falls back to returning the original un-wiped
    `store` whenever an unknown safety tag is encountered. -/
def buggySilentFallbackWipe (safetyTagRaw : Int) (isForbidden : Nat → Bool)
    (store : CrsStore) : CrsStore :=
  match safetyFromTag safetyTagRaw with
  | none   => store
  | some _ => wipeForbiddenKeys isForbidden store

/-- Negative Control 4: A CRS wipe rule with silent fallback on unknown safety tag `999`
    retains forbidden keys (`100`, `200`, `300`) in the output store, whereas strict Q4
    evaluation rejects with `.invalidSafetyTag` and strict wiping eliminates all of them. -/
theorem control_neg4_silent_fallback_wipe_retains_forbidden_keys :
    lookupKey (buggySilentFallbackWipe 999 sampleForbidden sampleStore) 100 = some 9999 ∧
    checkNoForbiddenKeys sampleForbidden
      (buggySilentFallbackWipe 999 sampleForbidden sampleStore) = false ∧
    evalCrsPolicyStep sampleSecretFacts 999 0 .crsSecretSafe true 1 sampleForbidden sampleStore =
      .invalidSafetyTag ∧
    lookupKey (wipeForbiddenKeys sampleForbidden sampleStore) 100 = none := by
  decide

/-- Weakened `verifyRuleGuards` that trusts `claimedSafety` alone instead of taking
    `safetyMax claimedSafety metaInfo.safety`. -/
def buggyVerifyRuleGuardsNoMax (facts : StepFacts) (claimedSafety : CertRewriteSafety)
    (metaInfo : RuleMeta) : StepCheckRes :=
  if metaInfo.hasFlag && !lawFlagsContains facts.activeFlags metaInfo.requiredFlagBit then
    .err (.unauthorizedLawFlags metaInfo.requiredFlagBit facts.activeFlags)
  else
    checkStepSafety facts claimedSafety

/-- Negative Control 5: Omitting `safetyMax` allows a certificate claiming `.crsSecretSafe`
    on a `.crsEliminatesWipe` rule to bypass `@cryptosafe` rejection on a secret term,
    whereas `verifyRuleGuards` rejects it with `.wipeElisionViolation`. -/
theorem control_neg5_dropping_safetyMax_allows_claimed_downgrade :
    buggyVerifyRuleGuardsNoMax sampleSecretFacts .crsSecretSafe
      { safety := .crsEliminatesWipe
        guard := .crgAlways
        hasFlag := true
        requiredFlagBit := 1 } = .ok ∧
    verifyRuleGuards sampleSecretFacts .crsSecretSafe
      { safety := .crsEliminatesWipe
        guard := .crgAlways
        hasFlag := true
        requiredFlagBit := 1 } = .err .wipeElisionViolation := by
  decide

end ZedVerify.CodexQ4PolicyFailClosedCrsSound

/-! ## Section 8: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CodexQ4PolicyFailClosedCrsSound.certSafetyOfTagChecked_unknown_rejects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexQ4PolicyFailClosedCrsSound.certSafetyOfTagChecked_unknown_rejects

/-- info: 'ZedVerify.CodexQ4PolicyFailClosedCrsSound.certSafetyOfTag_unknown_fail_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexQ4PolicyFailClosedCrsSound.certSafetyOfTag_unknown_fail_closed

/-- info: 'ZedVerify.CodexQ4PolicyFailClosedCrsSound.unknown_safety_tag_refused_by_verifyRuleGuards' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexQ4PolicyFailClosedCrsSound.unknown_safety_tag_refused_by_verifyRuleGuards

/-- info: 'ZedVerify.CodexQ4PolicyFailClosedCrsSound.wipeForbiddenKeys_eliminates_lookup' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexQ4PolicyFailClosedCrsSound.wipeForbiddenKeys_eliminates_lookup

/-- info: 'ZedVerify.CodexQ4PolicyFailClosedCrsSound.wipeForbiddenKeys_preserves_allowed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexQ4PolicyFailClosedCrsSound.wipeForbiddenKeys_preserves_allowed

/-- info: 'ZedVerify.CodexQ4PolicyFailClosedCrsSound.evalCrsPolicyStep_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexQ4PolicyFailClosedCrsSound.evalCrsPolicyStep_master_sound

/-- info: 'ZedVerify.CodexQ4PolicyFailClosedCrsSound.control_neg1_weak_safety_fallback_allows_secret_and_wipe_leak' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexQ4PolicyFailClosedCrsSound.control_neg1_weak_safety_fallback_allows_secret_and_wipe_leak

/-- info: 'ZedVerify.CodexQ4PolicyFailClosedCrsSound.control_neg4_silent_fallback_wipe_retains_forbidden_keys' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CodexQ4PolicyFailClosedCrsSound.control_neg4_silent_fallback_wipe_retains_forbidden_keys
