/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proof:
  Codex C3 Proof-Audit Transitive Trust Closure Soundness

  Formalizes and machine-proves:
    "Proof-audit graph closure rejects any function whose transitive dependency
     cone reaches an unverified or tampered callee."

  Mirrors:
    - `zed/selfhost/verify/proof_audit/trust_closure.zed`
    - `zed/selfhost/verify/proof_audit/cache_verdict_audit.zed`

  Standalone (zero imports beyond Lean 4 `Init`), zero-trust checked with:
    lean --trust=0 -DwarningAsError=true verify/lean/CodexC3ProofAuditTransitiveTrustSound.lean
-/

namespace ZedVerify.CodexC3ProofAuditTransitiveTrustSound

/-! ## Section 1: Symbols, Verification States, Framed Certificates & Call Graph -/

/-- Unique numeric identifier for a qualified function symbol (`module::fn`). -/
abbrev SymId := Nat

/-- Verification status recorded for a function node in the proof-audit graph. -/
inductive VerifyState where
  | verified          : VerifyState
  | unverified        : VerifyState
  | externalUnchecked : VerifyState
  deriving DecidableEq, Repr

/-- Framed canonical certificate payload committing to `(sym, bodyDigest, specDigest, callees)`. -/
abbrev CertDigest := List Nat

/-- A node in the proof-audit call graph. -/
structure AuditNode where
  sym         : SymId
  verifyState : VerifyState
  bodyDigest  : Nat
  specDigest  : Nat
  certDigest  : CertDigest
  callees     : List SymId
  deriving DecidableEq, Repr

/-- Call graph represented as a list of audit nodes. -/
abbrev CallGraph := List AuditNode

/-- Deterministic lookup of the first audit node matching symbol `s`. -/
def lookupNode : CallGraph → SymId → Option AuditNode
  | [], _ => none
  | n :: rest, s => if n.sym == s then some n else lookupNode rest s

/-- Canonical framed certificate commitment for an `AuditNode`.
    Length-prefixed framing guarantees injectivity over `(sym, bodyDigest, specDigest, callees)`. -/
def expectedCert (n : AuditNode) : CertDigest :=
  n.sym :: n.bodyDigest :: n.specDigest :: n.callees.length :: n.callees

/-- Construct a cleanly signed (untampered) `AuditNode`. -/
def mkSignedNode (sym : SymId) (st : VerifyState) (bodyDigest specDigest : Nat)
    (callees : List SymId) : AuditNode :=
  let base : AuditNode := {
    sym := sym
    verifyState := st
    bodyDigest := bodyDigest
    specDigest := specDigest
    certDigest := []
    callees := callees
  }
  { base with certDigest := expectedCert base }

/-- A node is tampered iff its recorded `certDigest` diverges from its canonical `expectedCert`. -/
def isTampered (n : AuditNode) : Bool :=
  !(n.certDigest == expectedCert n)

/-- A node is locally trusted iff it is `.verified` and its certificate is untampered. -/
def isVerifiedIntact (n : AuditNode) : Bool :=
  (n.verifyState == .verified) && !(isTampered n)

/-- Fail-closed rejection reasons produced by proof-audit closure. -/
inductive RejectReason where
  | missingSymbol           (s : SymId)
  | unverifiedCallee        (s : SymId)
  | externalUncheckedCallee (s : SymId)
  | tamperedCertificate     (s : SymId)
  | fuelExhausted           (s : SymId)
  deriving DecidableEq, Repr

/-- Local node audit check: tampering is checked first, then verification status. -/
def checkNodeLocal (n : AuditNode) : Option RejectReason :=
  if isTampered n then
    some (.tamperedCertificate n.sym)
  else
    match n.verifyState with
    | .verified          => none
    | .unverified        => some (.unverifiedCallee n.sym)
    | .externalUnchecked => some (.externalUncheckedCallee n.sym)

/-! ## Section 2: Certificate Injectivity & Tamper Invalidation Theorems -/

/-- **Theorem 1 (Framed Certificate Injectivity)**:
    Two nodes have identical `expectedCert` commitments if and only if their symbol,
    body digest, specification digest, and callee list all match identically. -/
theorem expectedCert_injective (n1 n2 : AuditNode)
    (h : expectedCert n1 = expectedCert n2) :
    n1.sym = n2.sym ∧
    n1.bodyDigest = n2.bodyDigest ∧
    n1.specDigest = n2.specDigest ∧
    n1.callees = n2.callees := by
  unfold expectedCert at h
  injection h with hSym h1
  injection h1 with hBody h2
  injection h2 with hSpec h3
  injection h3 with _ hCallees
  exact ⟨hSym, hBody, hSpec, hCallees⟩

/-- **Theorem 2 (Local Audit Equivalence)**:
    `checkNodeLocal n = none` holds if and only if `isVerifiedIntact n = true`. -/
theorem checkNodeLocal_none_iff_verifiedIntact (n : AuditNode) :
    checkNodeLocal n = none ↔ isVerifiedIntact n = true := by
  unfold checkNodeLocal isVerifiedIntact
  cases hT : isTampered n with
  | true =>
    simp
  | false =>
    cases hS : n.verifyState <;> simp

/-- **Theorem 3 (Body-Digest Tampering Always Fails Closed)**:
    Mutating `bodyDigest` to any distinct value without re-signing `certDigest`
    forces `isTampered = true` and `checkNodeLocal = some (.tamperedCertificate n.sym)`. -/
theorem tamper_body_invalidates_cert (n : AuditNode) (newBody : Nat)
    (hIntact : isTampered n = false)
    (hDiff : newBody ≠ n.bodyDigest) :
    let n' := { n with bodyDigest := newBody }
    isTampered n' = true ∧
    checkNodeLocal n' = some (.tamperedCertificate n.sym) := by
  have hCertEq : n.certDigest = expectedCert n := by
    unfold isTampered at hIntact
    simp only [Bool.not_eq_false', beq_iff_eq] at hIntact
    exact hIntact
  have hNeq : n.certDigest ≠ expectedCert { n with bodyDigest := newBody } := by
    intro hEq
    rw [hCertEq] at hEq
    have hInj := expectedCert_injective n { n with bodyDigest := newBody } hEq
    exact hDiff hInj.2.1.symm
  have hTamp : isTampered { n with bodyDigest := newBody } = true := by
    unfold isTampered
    simp [hNeq]
  refine ⟨hTamp, ?_⟩
  unfold checkNodeLocal
  simp [hTamp]

/-- **Theorem 4 (Spec-Digest Tampering Always Fails Closed)**:
    Mutating `specDigest` to any distinct value without re-signing `certDigest`
    forces `isTampered = true` and `checkNodeLocal = some (.tamperedCertificate n.sym)`. -/
theorem tamper_spec_invalidates_cert (n : AuditNode) (newSpec : Nat)
    (hIntact : isTampered n = false)
    (hDiff : newSpec ≠ n.specDigest) :
    let n' := { n with specDigest := newSpec }
    isTampered n' = true ∧
    checkNodeLocal n' = some (.tamperedCertificate n.sym) := by
  have hCertEq : n.certDigest = expectedCert n := by
    unfold isTampered at hIntact
    simp only [Bool.not_eq_false', beq_iff_eq] at hIntact
    exact hIntact
  have hNeq : n.certDigest ≠ expectedCert { n with specDigest := newSpec } := by
    intro hEq
    rw [hCertEq] at hEq
    have hInj := expectedCert_injective n { n with specDigest := newSpec } hEq
    exact hDiff hInj.2.2.1.symm
  have hTamp : isTampered { n with specDigest := newSpec } = true := by
    unfold isTampered
    simp [hNeq]
  refine ⟨hTamp, ?_⟩
  unfold checkNodeLocal
  simp [hTamp]

/-- **Theorem 5 (Callee-List Tampering Always Fails Closed)**:
    Altering a node's `callees` list without re-signing `certDigest`
    forces `isTampered = true` and `checkNodeLocal = some (.tamperedCertificate n.sym)`. -/
theorem tamper_callees_invalidates_cert (n : AuditNode) (newCallees : List SymId)
    (hIntact : isTampered n = false)
    (hDiff : newCallees ≠ n.callees) :
    let n' := { n with callees := newCallees }
    isTampered n' = true ∧
    checkNodeLocal n' = some (.tamperedCertificate n.sym) := by
  have hCertEq : n.certDigest = expectedCert n := by
    unfold isTampered at hIntact
    simp only [Bool.not_eq_false', beq_iff_eq] at hIntact
    exact hIntact
  have hNeq : n.certDigest ≠ expectedCert { n with callees := newCallees } := by
    intro hEq
    rw [hCertEq] at hEq
    have hInj := expectedCert_injective n { n with callees := newCallees } hEq
    exact hDiff hInj.2.2.2.symm
  have hTamp : isTampered { n with callees := newCallees } = true := by
    unfold isTampered
    simp [hNeq]
  refine ⟨hTamp, ?_⟩
  unfold checkNodeLocal
  simp [hTamp]

/-! ## Section 3: Relational Transitive Dependency Cone -/

/-- Direct call edge `u → v` in `g`: `u` resolves to a node whose `callees` list contains `v`. -/
def DirectEdge (g : CallGraph) (u v : SymId) : Prop :=
  ∃ n, lookupNode g u = some n ∧ v ∈ n.callees

/-- Reflexive-transitive closure of `DirectEdge` (the transitive dependency cone). -/
inductive Reaches (g : CallGraph) : SymId → SymId → Prop where
  | refl (u : SymId) : Reaches g u u
  | step {u v w : SymId} : DirectEdge g u v → Reaches g v w → Reaches g u w

/-- Transitivity of `Reaches`. -/
theorem Reaches.trans {g : CallGraph} {u v w : SymId}
    (h1 : Reaches g u v) (h2 : Reaches g v w) : Reaches g u w := by
  induction h1 with
  | refl _ => exact h2
  | step hEdge _ ih => exact .step hEdge (ih h2)

/-- A symbol `s` is untrusted ("bad") in `g` if it is missing from `g` or fails `checkNodeLocal`
    (i.e. unverified, external-unchecked, or tampered). -/
def NodeBad (g : CallGraph) (s : SymId) : Prop :=
  lookupNode g s = none ∨ ∃ n, lookupNode g s = some n ∧ checkNodeLocal n ≠ none

/-- Every node in `root`'s transitive dependency cone exists, is `.verified`, and is untampered. -/
def ConeClean (g : CallGraph) (root : SymId) : Prop :=
  ∀ v, Reaches g root v → ∃ n, lookupNode g v = some n ∧ isVerifiedIntact n = true

/-- `root`'s transitive dependency cone reaches at least one bad (missing, unverified, or tampered) node. -/
def ConeReachesBad (g : CallGraph) (root : SymId) : Prop :=
  ∃ v, Reaches g root v ∧ NodeBad g v

/-! ## Section 4: Executable Fail-Closed Proof-Audit Graph Closure -/

/-- Verdict returned by executable proof-audit closure. -/
inductive AuditVerdict where
  | accepted (visited : List SymId)
  | rejected (reason : RejectReason)
  deriving DecidableEq, Repr

/-- Boolean predicate checking whether a verdict accepted the function. -/
def isAccepted : AuditVerdict → Bool
  | .accepted _ => true
  | .rejected _ => false

/-- Fuel-bounded worklist graph closure with explicit `visited` set (handles arbitrary cycles
    and fails closed with `.fuelExhausted` if fuel reaches 0 while work remains). -/
def auditWorklist (g : CallGraph) : Nat → List SymId → List SymId → AuditVerdict
  | _, [], visited => .accepted visited
  | 0, s :: _, _ => .rejected (.fuelExhausted s)
  | fuel + 1, s :: worklist, visited =>
    if s ∈ visited then
      auditWorklist g fuel worklist visited
    else
      match lookupNode g s with
      | none => .rejected (.missingSymbol s)
      | some n =>
        match checkNodeLocal n with
        | some reason => .rejected reason
        | none => auditWorklist g fuel (n.callees ++ worklist) (s :: visited)

/-- Entry point for auditing a function `root` in call graph `g` with traversal budget `fuel`. -/
def auditFunction (g : CallGraph) (fuel : Nat) (root : SymId) : AuditVerdict :=
  auditWorklist g fuel [root] []

/-! ## Section 5: Core Closure Invariant & Positive Soundness Theorems -/

/-- Worklist invariant: every node already in `visited` exists in `g`, is verified and intact,
    and every one of its direct callees is either already in `visited` or queued in `worklist`. -/
def WorklistInv (g : CallGraph) (visited worklist : List SymId) : Prop :=
  ∀ u, u ∈ visited →
    ∃ n, lookupNode g u = some n ∧
         isVerifiedIntact n = true ∧
         ∀ c, c ∈ n.callees → c ∈ visited ∨ c ∈ worklist

/-- Core inductive soundness lemma for `auditWorklist`:
    whenever `auditWorklist g fuel worklist visited = .accepted finalVisited` starting from a
    valid `WorklistInv`, every node in `visited` and `worklist` lands in `finalVisited`, and
    `finalVisited` is a closed set of verified, untampered nodes. -/
theorem auditWorklist_accepted_inv (g : CallGraph) (fuel : Nat)
    (worklist visited finalVisited : List SymId)
    (hInv : WorklistInv g visited worklist)
    (hAcc : auditWorklist g fuel worklist visited = .accepted finalVisited) :
    (∀ x, x ∈ visited → x ∈ finalVisited) ∧
    (∀ x, x ∈ worklist → x ∈ finalVisited) ∧
    (∀ u, u ∈ finalVisited →
      ∃ n, lookupNode g u = some n ∧
           isVerifiedIntact n = true ∧
           ∀ c, c ∈ n.callees → c ∈ finalVisited) := by
  induction fuel generalizing worklist visited with
  | zero =>
    cases worklist with
    | nil =>
      simp only [auditWorklist, AuditVerdict.accepted.injEq] at hAcc
      subst hAcc
      refine ⟨fun _ hx => hx, (fun _ hx => nomatch hx), ?_⟩
      intro u hu
      obtain ⟨n, hLook, hOk, hClosed⟩ := hInv u hu
      refine ⟨n, hLook, hOk, fun c hc => ?_⟩
      cases hClosed c hc with
      | inl hV => exact hV
      | inr hW => cases hW
    | cons s ws =>
      simp [auditWorklist] at hAcc
  | succ f ih =>
    cases worklist with
    | nil =>
      simp only [auditWorklist, AuditVerdict.accepted.injEq] at hAcc
      subst hAcc
      refine ⟨fun _ hx => hx, (fun _ hx => nomatch hx), ?_⟩
      intro u hu
      obtain ⟨n, hLook, hOk, hClosed⟩ := hInv u hu
      refine ⟨n, hLook, hOk, fun c hc => ?_⟩
      cases hClosed c hc with
      | inl hV => exact hV
      | inr hW => cases hW
    | cons s ws =>
      simp only [auditWorklist] at hAcc
      by_cases hMem : s ∈ visited
      · simp only [hMem, ↓reduceIte] at hAcc
        have hInv' : WorklistInv g visited ws := by
          intro u hu
          obtain ⟨n, hLook, hOk, hClosed⟩ := hInv u hu
          refine ⟨n, hLook, hOk, fun c hc => ?_⟩
          cases hClosed c hc with
          | inl hV => exact Or.inl hV
          | inr hW =>
            cases List.mem_cons.mp hW with
            | inl hEq => exact Or.inl (hEq ▸ hMem)
            | inr hWs => exact Or.inr hWs
        obtain ⟨hSubV, hSubW, hFinal⟩ := ih ws visited hInv' hAcc
        refine ⟨hSubV, ?_, hFinal⟩
        intro x hx
        cases List.mem_cons.mp hx with
        | inl hEq => exact hSubV x (hEq ▸ hMem)
        | inr hWs => exact hSubW x hWs
      · simp only [hMem, ↓reduceIte] at hAcc
        cases hLook : lookupNode g s with
        | none =>
          rw [hLook] at hAcc
          simp at hAcc
        | some n =>
          rw [hLook] at hAcc
          dsimp only at hAcc
          cases hChk : checkNodeLocal n with
          | some reason =>
            rw [hChk] at hAcc
            simp at hAcc
          | none =>
            rw [hChk] at hAcc
            dsimp only at hAcc
            have hOkN : isVerifiedIntact n = true :=
              (checkNodeLocal_none_iff_verifiedIntact n).mp hChk
            have hInv' : WorklistInv g (s :: visited) (n.callees ++ ws) := by
              intro u hu
              cases List.mem_cons.mp hu with
              | inl hEq =>
                subst hEq
                exact ⟨n, hLook, hOkN, fun c hc => Or.inr (List.mem_append_left ws hc)⟩
              | inr hOld =>
                obtain ⟨nu, hLookU, hOkU, hClosedU⟩ := hInv u hOld
                refine ⟨nu, hLookU, hOkU, fun c hc => ?_⟩
                cases hClosedU c hc with
                | inl hV => exact Or.inl (List.mem_cons_of_mem s hV)
                | inr hW =>
                  cases List.mem_cons.mp hW with
                  | inl hEq => exact Or.inl (hEq ▸ List.mem_cons_self)
                  | inr hWs => exact Or.inr (List.mem_append_right n.callees hWs)
            obtain ⟨hSubV, hSubW, hFinal⟩ := ih (n.callees ++ ws) (s :: visited) hInv' hAcc
            refine ⟨fun x hx => hSubV x (List.mem_cons_of_mem s hx), ?_, hFinal⟩
            intro x hx
            cases List.mem_cons.mp hx with
            | inl hEq => exact hSubV x (hEq ▸ List.mem_cons_self)
            | inr hWs => exact hSubW x (List.mem_append_right n.callees hWs)

/-- Helper: any closed set containing `u` contains every `v` reachable from `u`. -/
theorem closed_set_contains_reaches {g : CallGraph} {S : List SymId}
    (hClosed : ∀ u, u ∈ S →
      ∃ n, lookupNode g u = some n ∧
           isVerifiedIntact n = true ∧
           ∀ c, c ∈ n.callees → c ∈ S)
    {u v : SymId} (hu : u ∈ S) (hReach : Reaches g u v) :
    v ∈ S := by
  induction hReach with
  | refl _ => exact hu
  | step hEdge _ ih =>
    obtain ⟨n1, hLook1, hCallee⟩ := hEdge
    obtain ⟨n2, hLook2, _, hStep⟩ := hClosed _ hu
    rw [hLook1] at hLook2
    injection hLook2 with hEq
    subst hEq
    exact ih (hStep _ hCallee)

/-- **Theorem 6 (Core Positive Soundness — Transitive Cone Cleanliness)**:
    If `auditFunction g fuel root = .accepted visited`, then `root ∈ visited`, every node
    reachable from `root` lies in `visited`, and `ConeClean g root` holds (every transitive
    callee exists, is `.verified`, and has an intact, untampered certificate). -/
theorem auditFunction_accepted_implies_cone_clean (g : CallGraph) (fuel : Nat)
    (root : SymId) (visited : List SymId)
    (hAcc : auditFunction g fuel root = .accepted visited) :
    root ∈ visited ∧
    (∀ v, Reaches g root v → v ∈ visited) ∧
    ConeClean g root := by
  have hEmptyInv : WorklistInv g [] [root] := fun _ h => nomatch h
  obtain ⟨_, hSubW, hFinal⟩ := auditWorklist_accepted_inv g fuel [root] [] visited hEmptyInv hAcc
  have hRootMem : root ∈ visited := hSubW root List.mem_cons_self
  have hAllMem : ∀ v, Reaches g root v → v ∈ visited :=
    fun _ hR => closed_set_contains_reaches hFinal hRootMem hR
  refine ⟨hRootMem, hAllMem, ?_⟩
  intro v hReach
  obtain ⟨n, hLook, hOk, _⟩ := hFinal v (hAllMem v hReach)
  exact ⟨n, hLook, hOk⟩

/-- **Theorem 7 (Sub-Cone Closure Soundness)**:
    Acceptance of `root` implies `ConeClean g v` for every intermediate or cyclic node `v`
    reachable from `root`. -/
theorem auditFunction_accepted_implies_subcone_clean (g : CallGraph) (fuel : Nat)
    (root v : SymId) (visited : List SymId)
    (hAcc : auditFunction g fuel root = .accepted visited)
    (hReach : Reaches g root v) :
    ConeClean g v := by
  obtain ⟨_, _, hClean⟩ := auditFunction_accepted_implies_cone_clean g fuel root visited hAcc
  intro w hVW
  exact hClean w (Reaches.trans hReach hVW)

/-! ## Section 6: Fail-Closed Rejection Theorems (Unverified, Tampered, Missing, Zero-Fuel) -/

/-- **Theorem 8 (Master Fail-Closed Rejection Theorem)**:
    If `root`'s transitive dependency cone reaches ANY bad node (missing, unverified,
    external-unchecked, or tampered), then `auditFunction g fuel root` MUST reject for
    every fuel budget `fuel`. -/
theorem auditFunction_rejects_any_bad_in_cone (g : CallGraph) (fuel : Nat) (root : SymId)
    (hBad : ConeReachesBad g root) :
    ∃ reason, auditFunction g fuel root = .rejected reason := by
  cases hRes : auditFunction g fuel root with
  | rejected r => exact ⟨r, rfl⟩
  | accepted visited =>
    exfalso
    obtain ⟨_, _, hClean⟩ := auditFunction_accepted_implies_cone_clean g fuel root visited hRes
    obtain ⟨v, hReach, hNodeBad⟩ := hBad
    obtain ⟨n, hLook, hOk⟩ := hClean v hReach
    cases hNodeBad with
    | inl hNone =>
      rw [hNone] at hLook
      cases hLook
    | inr hFail =>
      obtain ⟨n', hLook', hChkNe⟩ := hFail
      rw [hLook] at hLook'
      injection hLook' with hEq
      subst hEq
      have hChkNone : checkNodeLocal n = none :=
        (checkNodeLocal_none_iff_verifiedIntact n).mpr hOk
      exact hChkNe hChkNone

/-- **Theorem 9 (Transitive Unverified Callee Rejection)**:
    If any callee `v` in `root`'s transitive dependency cone has `verifyState ≠ .verified`
    (either `.unverified` or `.externalUnchecked`), proof-audit closure rejects `root`. -/
theorem auditFunction_rejects_unverified_in_cone (g : CallGraph) (fuel : Nat)
    (root v : SymId) (n : AuditNode)
    (hReach : Reaches g root v)
    (hLook : lookupNode g v = some n)
    (hUnver : n.verifyState ≠ .verified) :
    isAccepted (auditFunction g fuel root) = false := by
  have hChkNe : checkNodeLocal n ≠ none := by
    intro hNone
    have hOk := (checkNodeLocal_none_iff_verifiedIntact n).mp hNone
    unfold isVerifiedIntact at hOk
    simp only [Bool.and_eq_true, beq_iff_eq] at hOk
    exact hUnver hOk.1
  obtain ⟨r, hRej⟩ := auditFunction_rejects_any_bad_in_cone g fuel root
    ⟨v, hReach, Or.inr ⟨n, hLook, hChkNe⟩⟩
  rw [hRej]
  rfl

/-- **Theorem 10 (Transitive Tampered Callee Rejection)**:
    If any callee `v` in `root`'s transitive dependency cone has `isTampered n = true`
    (even when `n.verifyState = .verified`), proof-audit closure rejects `root`. -/
theorem auditFunction_rejects_tampered_in_cone (g : CallGraph) (fuel : Nat)
    (root v : SymId) (n : AuditNode)
    (hReach : Reaches g root v)
    (hLook : lookupNode g v = some n)
    (hTamp : isTampered n = true) :
    isAccepted (auditFunction g fuel root) = false := by
  have hChkNe : checkNodeLocal n ≠ none := by
    unfold checkNodeLocal
    simp [hTamp]
  obtain ⟨r, hRej⟩ := auditFunction_rejects_any_bad_in_cone g fuel root
    ⟨v, hReach, Or.inr ⟨n, hLook, hChkNe⟩⟩
  rw [hRej]
  rfl

/-- **Theorem 11 (Transitive Dangling/Missing Callee Rejection)**:
    If any callee `v` in `root`'s transitive dependency cone is absent from `g`,
    proof-audit closure rejects `root`. -/
theorem auditFunction_rejects_missing_in_cone (g : CallGraph) (fuel : Nat)
    (root v : SymId)
    (hReach : Reaches g root v)
    (hMiss : lookupNode g v = none) :
    isAccepted (auditFunction g fuel root) = false := by
  obtain ⟨r, hRej⟩ := auditFunction_rejects_any_bad_in_cone g fuel root
    ⟨v, hReach, Or.inl hMiss⟩
  rw [hRej]
  rfl

/-- **Theorem 12 (Zero-Fuel Fail-Closed Guarantee)**:
    Exhausting traversal fuel never silently accepts a function. -/
theorem auditFunction_fail_closed_zero_fuel (g : CallGraph) (root : SymId) :
    auditFunction g 0 root = .rejected (.fuelExhausted root) := rfl

/-! ## Section 7: End-to-End Graph Tampering Propagation Theorem -/

/-- Tamper with the `bodyDigest` of symbol `target` in `g` without re-signing its certificate. -/
def tamperNodeBody (g : CallGraph) (target : SymId) (newBody : Nat) : CallGraph :=
  g.map fun n => if n.sym == target then { n with bodyDigest := newBody } else n

theorem lookupNode_tamperNodeBody (g : CallGraph) (target s : SymId) (newBody : Nat) :
    lookupNode (tamperNodeBody g target newBody) s =
      (lookupNode g s).map (fun n => if n.sym == target then { n with bodyDigest := newBody } else n) := by
  induction g with
  | nil => rfl
  | cons n rest ih =>
    unfold tamperNodeBody lookupNode
    cases hT : (n.sym == target) <;> cases hS : (n.sym == s)
    · simp only [List.map_cons, hT, Bool.false_eq_true, ↓reduceIte, hS]
      exact ih
    · simp only [List.map_cons, hT, Bool.false_eq_true, ↓reduceIte, hS, Option.map_some]
    · simp only [List.map_cons, hT, ↓reduceIte, hS, Bool.false_eq_true]
      exact ih
    · simp only [List.map_cons, hT, ↓reduceIte, hS, Option.map_some]

theorem lookupNode_sym_eq (g : CallGraph) (s : SymId) (n : AuditNode)
    (h : lookupNode g s = some n) : n.sym = s := by
  induction g with
  | nil => simp [lookupNode] at h
  | cons m rest ih =>
    unfold lookupNode at h
    cases hEq : (m.sym == s) with
    | true =>
      simp only [hEq, ↓reduceIte, Option.some.injEq] at h
      subst h
      exact beq_iff_eq.mp hEq
    | false =>
      simp only [hEq, Bool.false_eq_true, ↓reduceIte] at h
      exact ih h

theorem reaches_preserved_by_tamperNodeBody (g : CallGraph) (target : SymId) (newBody : Nat)
    {u v : SymId} (hReach : Reaches g u v) :
    Reaches (tamperNodeBody g target newBody) u v := by
  induction hReach with
  | refl a => exact .refl a
  | step hEdge _ ih =>
    obtain ⟨n, hLook, hCal⟩ := hEdge
    refine .step ?_ ih
    refine ⟨if n.sym == target then { n with bodyDigest := newBody } else n, ?_, ?_⟩
    · rw [lookupNode_tamperNodeBody, hLook]
      rfl
    · cases hT : (n.sym == target) <;> simp [hCal]

/-- **Theorem 13 (End-to-End Post-Tamper Rejection)**:
    Tampering with the `bodyDigest` of ANY intact node `target` anywhere in `root`'s
    transitive dependency cone guarantees that `auditFunction` rejects `root` on the
    tampered graph for every fuel budget `fuel`. -/
theorem tampering_reachable_body_rejects_root (g : CallGraph) (fuel : Nat)
    (root target : SymId) (n : AuditNode) (newBody : Nat)
    (hReach : Reaches g root target)
    (hLook : lookupNode g target = some n)
    (hIntact : isTampered n = false)
    (hDiff : newBody ≠ n.bodyDigest) :
    isAccepted (auditFunction (tamperNodeBody g target newBody) fuel root) = false := by
  have hSym : n.sym = target := lookupNode_sym_eq g target n hLook
  have hReach' : Reaches (tamperNodeBody g target newBody) root target :=
    reaches_preserved_by_tamperNodeBody g target newBody hReach
  have hLook' : lookupNode (tamperNodeBody g target newBody) target =
      some { n with bodyDigest := newBody } := by
    rw [lookupNode_tamperNodeBody, hLook]
    simp [hSym]
  have hTamp' : isTampered { n with bodyDigest := newBody } = true :=
    (tamper_body_invalidates_cert n newBody hIntact hDiff).1
  exact auditFunction_rejects_tampered_in_cone
    (tamperNodeBody g target newBody) fuel root target { n with bodyDigest := newBody }
    hReach' hLook' hTamp'

/-! ## Section 8: Constructive Fail-Closed Negative Controls & Positive Witnesses -/

/-- Naive (buggy) shallow checker that inspects only `root` and its immediate callees,
    ignoring transitive dependencies at depth ≥ 2. -/
def naiveShallowAudit (g : CallGraph) (root : SymId) : Bool :=
  match lookupNode g root with
  | none => false
  | some n =>
    isVerifiedIntact n &&
    n.callees.all fun c =>
      match lookupNode g c with
      | none => false
      | some cn => isVerifiedIntact cn

/-- Naive (buggy) state-only closure that checks `verifyState == .verified` but skips
    certificate tamper verification (`isTampered`). -/
def naiveStateOnlyWorklist (g : CallGraph) : Nat → List SymId → List SymId → Bool
  | _, [], _ => true
  | 0, _ :: _, _ => false
  | fuel + 1, s :: ws, visited =>
    if s ∈ visited then
      naiveStateOnlyWorklist g fuel ws visited
    else
      match lookupNode g s with
      | none => false
      | some n =>
        (n.verifyState == .verified) &&
        naiveStateOnlyWorklist g fuel (n.callees ++ ws) (s :: visited)

def symMain : SymId := 1
def symAuth : SymId := 2
def symParser : SymId := 3
def symUnverified : SymId := 4
def symTampered : SymId := 5
def symExternal : SymId := 6
def symMissing : SymId := 99

/-- **Negative Control 1 (Deep Unverified Callee Caught; Shallow Checker Fooled)**:
    In the 4-node chain `main → auth → parser → unverified`, the shallow checker falsely
    returns `true`, while `auditFunction` rejects with `.rejected (.unverifiedCallee symUnverified)`. -/
theorem negControl_shallow_misses_deep_unverified :
    let g : CallGraph := [
      mkSignedNode symMain .verified 101 201 [symAuth],
      mkSignedNode symAuth .verified 102 202 [symParser],
      mkSignedNode symParser .verified 103 203 [symUnverified],
      mkSignedNode symUnverified .unverified 104 204 []
    ]
    naiveShallowAudit g symMain = true ∧
    auditFunction g 16 symMain = .rejected (.unverifiedCallee symUnverified) := by decide

/-- **Negative Control 2 (Deep Tampered Callee Caught; State-Only Checker Fooled)**:
    In `main → auth → tampered`, `tampered` is marked `.verified` but its `bodyDigest` was
    mutated (`105 → 999`) without re-signing. The state-only closure falsely returns `true`,
    while `auditFunction` rejects with `.rejected (.tamperedCertificate symTampered)`. -/
theorem negControl_state_only_misses_deep_tampered :
    let cleanLeaf := mkSignedNode symTampered .verified 105 205 []
    let badLeaf := { cleanLeaf with bodyDigest := 999 }
    let g : CallGraph := [
      mkSignedNode symMain .verified 101 201 [symAuth],
      mkSignedNode symAuth .verified 102 202 [symTampered],
      badLeaf
    ]
    naiveStateOnlyWorklist g 16 [symMain] [] = true ∧
    auditFunction g 16 symMain = .rejected (.tamperedCertificate symTampered) := by decide

/-- **Negative Control 3 (Cyclic Graph Reaching Unverified Branch Terminates & Rejects)**:
    Mutual recursion `main ↔ auth` with a side branch `auth → unverified` terminates cleanly
    and rejects with `.rejected (.unverifiedCallee symUnverified)`. -/
theorem negControl_cycle_with_unverified_branch_rejected :
    let g : CallGraph := [
      mkSignedNode symMain .verified 101 201 [symAuth],
      mkSignedNode symAuth .verified 102 202 [symMain, symUnverified],
      mkSignedNode symUnverified .unverified 104 204 []
    ]
    auditFunction g 16 symMain = .rejected (.unverifiedCallee symUnverified) := by decide

/-- **Negative Control 4 (Transitive External-Unchecked FFI Callee Rejected)**:
    `main → auth → externalUnchecked` is rejected with `.rejected (.externalUncheckedCallee symExternal)`. -/
theorem negControl_external_unchecked_rejected :
    let g : CallGraph := [
      mkSignedNode symMain .verified 101 201 [symAuth],
      mkSignedNode symAuth .verified 102 202 [symExternal],
      mkSignedNode symExternal .externalUnchecked 106 206 []
    ]
    auditFunction g 16 symMain = .rejected (.externalUncheckedCallee symExternal) := by decide

/-- **Negative Control 5 (Transitive Missing/Dangling Callee Rejected)**:
    `main → auth → symMissing` (where `symMissing` is absent from `g`) is rejected with
    `.rejected (.missingSymbol symMissing)`. -/
theorem negControl_missing_callee_rejected :
    let g : CallGraph := [
      mkSignedNode symMain .verified 101 201 [symAuth],
      mkSignedNode symAuth .verified 102 202 [symMissing]
    ]
    auditFunction g 16 symMain = .rejected (.missingSymbol symMissing) := by decide

/-- **Positive Witness (Clean Cyclic Call Graph Accepted)**:
    Mutual recursion `main ↔ auth` where every node is `.verified` and untampered
    terminates and is accepted by `auditFunction`. -/
theorem witness_clean_cyclic_graph_accepted :
    let g : CallGraph := [
      mkSignedNode symMain .verified 101 201 [symAuth],
      mkSignedNode symAuth .verified 102 202 [symMain]
    ]
    isAccepted (auditFunction g 16 symMain) = true := by decide

/-! ## Section 9: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.expectedCert_injective' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.expectedCert_injective

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.tamper_body_invalidates_cert' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.tamper_body_invalidates_cert

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_accepted_implies_cone_clean' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_accepted_implies_cone_clean

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_rejects_any_bad_in_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_rejects_any_bad_in_cone

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_rejects_unverified_in_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_rejects_unverified_in_cone

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_rejects_tampered_in_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_rejects_tampered_in_cone

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_rejects_missing_in_cone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.auditFunction_rejects_missing_in_cone

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.tampering_reachable_body_rejects_root' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.tampering_reachable_body_rejects_root

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.negControl_shallow_misses_deep_unverified' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.negControl_shallow_misses_deep_unverified

/--
info: 'ZedVerify.CodexC3ProofAuditTransitiveTrustSound.negControl_state_only_misses_deep_tampered' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CodexC3ProofAuditTransitiveTrustSound.negControl_state_only_misses_deep_tampered

end ZedVerify.CodexC3ProofAuditTransitiveTrustSound
