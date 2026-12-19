/-
  Zero-Trust Lean 4 Proof of Per-Touched-Function Local RC Audit Soundness
  in `verify_combined_cert` (`crates/zed-verify/src/cert_replay.rs`,
  `crates/zed-verify/src/fuse_check/{audit,unique_alias}.rs`).

  Formally proves with zero `sorry`, zero custom `axiom`, and 1:1
  `#guard_msgs in #print axioms` guards:
  1. Exact decomposition of module-level Perceus RC balance + unique-alias
     disjointness into per-function predicates across all `FuncId`s, and
     frame invariance under inter-function call-signature preservation.
  2. Single-step and arbitrary-length mixed `Law` + `Fusion` + `DomainFact`
     certificate chain soundness when untouched functions (`f ∉ touched(k)`)
     retain identical α-invariant per-function digests and only `touched(k)`
     undergoes local RC balance + unique-alias disjointness verification.
  3. Universal and concrete fail-closed counterexample rejection theorems for
     mutated functions outside `touched(k)`, unbalanced functions (leak,
     double-free, unique-alias conflict) inside `touched(k)`, signature
     mutations breaking untouched callers, and corrupt mid-chain steps.
-/

namespace ZedVerify.CombinedCertLocalRc

/-! ## Section 1: ZIR Module, Signature Table, Perceus RC & Unique-Alias Model -/

abbrev FuncId := Nat
abbrev Digest := Nat

/-- Parameter ownership mode mirroring `zed_zir::OwnershipMode`. -/
inductive OwnershipMode where
  | owned
  | borrowed
  deriving Repr, DecidableEq

/-- Inter-function call signature mirroring `check_function_signatures` and `ModuleRcPlan`. -/
structure FuncSig where
  exported : Bool
  paramModes : List OwnershipMode
  resultArity : Nat
  deriving Repr, DecidableEq

/-- Local Perceus RC event inside a function body. -/
inductive RcEvent where
  | alloc
  | dup
  | drop
  | directCall (callee : FuncId) (argModes : List OwnershipMode)
  deriving Repr, DecidableEq

/-- Execution-order-aware use site of an `AliasClass::Unique` value. -/
structure UniqueUse where
  valId : Nat
  pathId : Nat
  pos : Nat
  isConsuming : Bool
  viaBorrowedCall : Option FuncId
  deriving Repr, DecidableEq

/-- Canonical function body representation (α-equivalence class representative). -/
structure FuncDef where
  sig : FuncSig
  rcEvents : List RcEvent
  uniqueUses : List UniqueUse
  deriving Repr, DecidableEq

/-- ZIR module with entry point, explicit function domain, and per-function lookup. -/
structure ZirModule where
  entry : Option FuncId
  funcIds : List FuncId
  funcs : FuncId → Option FuncDef

/-- Module-wide inter-function call signature table. -/
abbrev SigTable := FuncId → Option FuncSig

/-- Extracts the inter-function call signature table of `m`. -/
def moduleSigs (m : ZirModule) : SigTable :=
  fun fid => (m.funcs fid).map (·.sig)

/-- Domain closure: `m.funcs` is `none` outside `m.funcIds`. -/
def sigsClosed (m : ZirModule) : Prop :=
  ∀ fid, fid ∉ m.funcIds → m.funcs fid = none

/-- Exact inter-function call signature preservation between two modules. -/
def sigsPreserved (mBefore mAfter : ZirModule) : Prop :=
  ∀ fid, moduleSigs mBefore fid = moduleSigs mAfter fid

/-- Checks that a single `RcEvent` respects callee `OwnershipMode` signatures in `sigs`. -/
def rcEventCallOk (sigs : SigTable) : RcEvent → Bool
  | .directCall callee argModes =>
    match sigs callee with
    | some csig => decide (csig.paramModes = argModes)
    | none => false
  | _ => true

/-- Checks all direct-call ownership contracts in `evs` against `sigs`. -/
def rcEventsCallsOk (sigs : SigTable) (evs : List RcEvent) : Bool :=
  evs.all (rcEventCallOk sigs)

/-- Single Perceus live-object counter transition; fails closed (`none`) on double-free underflow. -/
def rcTraceStep (live : Nat) : RcEvent → Option Nat
  | .alloc => some (live + 1)
  | .dup => some (live + 1)
  | .drop =>
    match live with
    | 0 => none
    | n + 1 => some n
  | .directCall _ _ => some live

/-- Executes a function's Perceus RC event trace starting at `live`. -/
def rcTraceRun (live : Nat) : List RcEvent → Option Nat
  | [] => some live
  | ev :: rest =>
    match rcTraceStep live ev with
    | none => none
    | some live' => rcTraceRun live' rest

/-- Local Perceus RC conservation: zero underflow and `live_objects() == 0` at exit. -/
def funcRcDeltaBalanced (f : FuncDef) : Bool :=
  rcTraceRun 0 f.rcEvents == some 0

/-- Per-function Perceus RC balance predicate parameterized by `sigs`. -/
def funcRcBalanced (sigs : SigTable) (f : FuncDef) : Bool :=
  rcEventsCallsOk sigs f.rcEvents && funcRcDeltaBalanced f

/-- Checks that any borrowed-call unique use targets a callee with a `borrowed` parameter. -/
def useCalleeBorrowOk (sigs : SigTable) (u : UniqueUse) : Bool :=
  match u.viaBorrowedCall with
  | none => true
  | some callee =>
    match sigs callee with
    | some csig => csig.paramModes.contains OwnershipMode.borrowed
    | none => false

/-- Execution-order-aware conflict between two uses of the same `AliasClass::Unique` value. -/
def usesConflict (u1 u2 : UniqueUse) : Bool :=
  (u1.valId == u2.valId) && (u1.pathId == u2.pathId) &&
  ((u1.isConsuming && u2.isConsuming && (u1.pos != u2.pos)) ||
   (!u1.isConsuming && u2.isConsuming && decide (u1.pos ≥ u2.pos)))

/-- Per-function unique-alias disjointness predicate parameterized by `sigs`. -/
def funcUniqueAliasDisjoint (sigs : SigTable) (f : FuncDef) : Bool :=
  f.uniqueUses.all (useCalleeBorrowOk sigs) &&
  f.uniqueUses.all (fun u1 => f.uniqueUses.all (fun u2 => !usesConflict u1 u2))

/-- Combined per-function Perceus RC balance + unique-alias disjointness audit. -/
def funcAuditOk (sigs : SigTable) (f : FuncDef) : Bool :=
  funcRcBalanced sigs f && funcUniqueAliasDisjoint sigs f

/-- Executable per-function audit lookup at `fid`. -/
def checkFuncAt (sigs : SigTable) (m : ZirModule) (fid : FuncId) : Bool :=
  match m.funcs fid with
  | none => false
  | some f => funcAuditOk sigs f

/-- Executable whole-module Perceus RC + unique-alias audit across all `m.funcIds`. -/
def checkModuleRcB (m : ZirModule) : Bool :=
  m.funcIds.all (checkFuncAt (moduleSigs m) m)

/-- Module-level Perceus RC balance predicate. -/
def moduleRcBalanced (m : ZirModule) : Prop :=
  ∀ fid ∈ m.funcIds, ∀ f, m.funcs fid = some f → funcRcBalanced (moduleSigs m) f = true

/-- Module-level unique-alias disjointness predicate. -/
def moduleUniqueAliasDisjoint (m : ZirModule) : Prop :=
  ∀ fid ∈ m.funcIds, ∀ f, m.funcs fid = some f → funcUniqueAliasDisjoint (moduleSigs m) f = true

/-- Full-module Perceus RC safety: module-level RC balance + unique-alias disjointness. -/
def moduleFullRcSafe (m : ZirModule) : Prop :=
  moduleRcBalanced m ∧ moduleUniqueAliasDisjoint m

/-! ## Section 2: Requirement 1 — Decomposition & Signature-Preservation Invariance -/

/-- Theorem 1: Module-level Perceus RC safety decomposes identically into the conjunction
    of per-function RC balance + unique-alias disjointness across all `FuncId`s. -/
theorem module_rc_decomposes_per_func (m : ZirModule) :
    moduleFullRcSafe m ↔
      ∀ fid ∈ m.funcIds, ∀ f, m.funcs fid = some f → funcAuditOk (moduleSigs m) f = true := by
  unfold moduleFullRcSafe moduleRcBalanced moduleUniqueAliasDisjoint funcAuditOk
  constructor
  · rintro ⟨hRc, hUa⟩ fid hMem f hf
    simp [hRc fid hMem f hf, hUa fid hMem f hf]
  · intro hAll
    refine ⟨?_, ?_⟩
    · intro fid hMem f hf
      have h := hAll fid hMem f hf
      simp only [Bool.and_eq_true] at h
      exact h.1
    · intro fid hMem f hf
      have h := hAll fid hMem f hf
      simp only [Bool.and_eq_true] at h
      exact h.2

/-- Theorem 2: Executable `checkModuleRcB` holds iff every `fid ∈ m.funcIds` is defined
    and passes `funcAuditOk (moduleSigs m)`. -/
theorem check_module_rc_iff_all_funcs (m : ZirModule) :
    checkModuleRcB m = true ↔
      ∀ fid ∈ m.funcIds, ∃ f, m.funcs fid = some f ∧ funcAuditOk (moduleSigs m) f = true := by
  unfold checkModuleRcB checkFuncAt
  rw [List.all_eq_true]
  constructor
  · intro h fid hMem
    have hf := h fid hMem
    cases hEq : m.funcs fid with
    | none => simp [hEq] at hf
    | some f =>
      simp [hEq] at hf
      exact ⟨f, rfl, hf⟩
  · intro h fid hMem
    rcases h fid hMem with ⟨f, hEq, hOk⟩
    simp [hEq, hOk]

/-- Theorem 3: Preserving inter-function call signatures preserves `funcRcBalanced`
    identically for every function `f`. -/
theorem sigs_preserved_rc_balance_invariant (m1 m2 : ZirModule)
    (hSig : sigsPreserved m1 m2) (f : FuncDef) :
    funcRcBalanced (moduleSigs m1) f = funcRcBalanced (moduleSigs m2) f := by
  have hFun : moduleSigs m1 = moduleSigs m2 := funext hSig
  rw [hFun]

/-- Theorem 4: Preserving inter-function call signatures preserves `funcUniqueAliasDisjoint`
    identically for every function `f`. -/
theorem sigs_preserved_unique_alias_invariant (m1 m2 : ZirModule)
    (hSig : sigsPreserved m1 m2) (f : FuncDef) :
    funcUniqueAliasDisjoint (moduleSigs m1) f = funcUniqueAliasDisjoint (moduleSigs m2) f := by
  have hFun : moduleSigs m1 = moduleSigs m2 := funext hSig
  rw [hFun]

/-- Theorem 5: Preserving inter-function call signatures preserves combined `funcAuditOk`
    identically for every function `f`. -/
theorem sigs_preserved_func_audit_invariant (m1 m2 : ZirModule)
    (hSig : sigsPreserved m1 m2) (f : FuncDef) :
    funcAuditOk (moduleSigs m1) f = funcAuditOk (moduleSigs m2) f := by
  unfold funcAuditOk
  rw [sigs_preserved_rc_balance_invariant m1 m2 hSig f,
      sigs_preserved_unique_alias_invariant m1 m2 hSig f]

/-! ## Section 3: Requirement 2 — Local Per-Touched-Function Audit & Mixed Cert Chains -/

/-- Certificate step kinds mirroring `StepJustification` (`Law`, `Fusion`, `DomainFact`). -/
inductive StepKind where
  | law
  | fusion
  | domainFact
  deriving Repr, DecidableEq

/-- One rewrite step in a `VerifyCert` carrying its `touched(k)` function set. -/
structure CertStep where
  kind : StepKind
  touched : List FuncId
  deriving Repr, DecidableEq

/-- Collision-free α-invariant per-function digest soundness (`alpha_hash_funcs`). -/
def DigestSound (digestFn : FuncDef → Digest) : Prop :=
  ∀ f1 f2, digestFn f1 = digestFn f2 → f1 = f2

/-- Checks whether `fid` has an identical per-function digest across `mBefore` and `mAfter`. -/
def sameFuncDigest (digestFn : FuncDef → Digest) (mBefore mAfter : ZirModule)
    (fid : FuncId) : Bool :=
  match mBefore.funcs fid, mAfter.funcs fid with
  | some f1, some f2 => decide (digestFn f1 = digestFn f2)
  | none, none => true
  | _, _ => false

/-- Checks that inter-function call signatures match on every `fid ∈ fids`. -/
def sigsPreservedOn (mBefore mAfter : ZirModule) (fids : List FuncId) : Bool :=
  fids.all (fun fid => decide (moduleSigs mBefore fid = moduleSigs mAfter fid))

/-- Executable per-step local RC verifier mirroring `verify_combined_cert`:
    checks entry/domain preservation, signature preservation, α-identical per-function
    digests for all `fid ∉ touched(k)`, and local RC + unique-alias audit ONLY on `touched(k)`. -/
def checkLocalStepB (digestFn : FuncDef → Digest) (mBefore mAfter : ZirModule)
    (step : CertStep) : Bool :=
  decide (mAfter.entry = mBefore.entry) &&
  decide (mAfter.funcIds = mBefore.funcIds) &&
  sigsPreservedOn mBefore mAfter mAfter.funcIds &&
  mAfter.funcIds.all (fun fid =>
    if step.touched.contains fid then
      checkFuncAt (moduleSigs mAfter) mAfter fid
    else
      sameFuncDigest digestFn mBefore mAfter fid)

/-- Executable verifier for an arbitrarily long mixed `Law` + `Fusion` + `DomainFact` chain. -/
def checkCertChainB (digestFn : FuncDef → Digest) :
    ZirModule → List (CertStep × ZirModule) → Bool
  | _, [] => true
  | cur, (step, next) :: rest =>
    checkLocalStepB digestFn cur next step && checkCertChainB digestFn next rest

/-- Returns the final module at the end of a certificate chain. -/
def chainFinalModule (m0 : ZirModule) : List (CertStep × ZirModule) → ZirModule
  | [] => m0
  | (_, next) :: rest => chainFinalModule next rest

/-- Domain-closure invariant across every module snapshot in a certificate chain. -/
def chainAllClosed : ZirModule → List (CertStep × ZirModule) → Prop
  | m, [] => sigsClosed m
  | m, (_, next) :: rest => sigsClosed m ∧ chainAllClosed next rest

/-- Theorem 6: On domain-closed modules with identical `funcIds`, `sigsPreservedOn` implies
    global `sigsPreserved` across all `FuncId`s. -/
theorem sigs_preserved_all_of_closed (mBefore mAfter : ZirModule)
    (hCb : sigsClosed mBefore) (hCa : sigsClosed mAfter)
    (hIds : mAfter.funcIds = mBefore.funcIds)
    (hOn : sigsPreservedOn mBefore mAfter mAfter.funcIds = true) :
    sigsPreserved mBefore mAfter := by
  intro fid
  by_cases hMem : fid ∈ mAfter.funcIds
  · unfold sigsPreservedOn at hOn
    rw [List.all_eq_true] at hOn
    exact of_decide_eq_true (hOn fid hMem)
  · have hMemB : fid ∉ mBefore.funcIds := by rw [← hIds]; exact hMem
    unfold moduleSigs
    rw [hCb fid hMemB, hCa fid hMem]

/-- Theorem 7 (Single-Step Local RC Audit Soundness): If `mBefore` is full-module RC safe
    and step `k` passes `checkLocalStepB` (auditing RC + unique-alias ONLY on `touched(k)`
    and checking per-function digests on `f ∉ touched(k)`), then `mAfter` is full-module RC safe. -/
theorem local_step_preserves_full_rc_safe (digestFn : FuncDef → Digest)
    (hSound : DigestSound digestFn)
    (mBefore mAfter : ZirModule) (step : CertStep)
    (hCb : sigsClosed mBefore) (hCa : sigsClosed mAfter)
    (hSafe : moduleFullRcSafe mBefore)
    (hStep : checkLocalStepB digestFn mBefore mAfter step = true) :
    moduleFullRcSafe mAfter := by
  unfold checkLocalStepB at hStep
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hStep
  rcases hStep with ⟨⟨⟨_hEntry, hIds⟩, hSigOn⟩, hBody⟩
  have hSig : sigsPreserved mBefore mAfter :=
    sigs_preserved_all_of_closed mBefore mAfter hCb hCa hIds hSigOn
  rw [module_rc_decomposes_per_func] at hSafe ⊢
  intro fid hMem fAfter hfAfter
  have hCheck := hBody fid hMem
  by_cases hT : step.touched.contains fid = true
  · simp only [hT, ↓reduceIte, checkFuncAt, hfAfter] at hCheck
    exact hCheck
  · simp only [hT, Bool.false_eq_true, ↓reduceIte, sameFuncDigest, hfAfter] at hCheck
    cases hfBefore : mBefore.funcs fid with
    | none => simp [hfBefore] at hCheck
    | some fBefore =>
      simp only [hfBefore, decide_eq_true_eq] at hCheck
      have hEq : fBefore = fAfter := hSound fBefore fAfter hCheck
      subst hEq
      have hMemB : fid ∈ mBefore.funcIds := hIds ▸ hMem
      have hOkBefore := hSafe fid hMemB fBefore hfBefore
      rw [← sigs_preserved_func_audit_invariant mBefore mAfter hSig fBefore]
      exact hOkBefore

/-- Theorem 8 (`DomainFact` Zero-Reaudit Specialization): A `DomainFact` step with
    `touched = []` requires zero per-function RC re-audits and preserves full-module RC safety. -/
theorem domain_fact_empty_touched_preserves_rc_safe (digestFn : FuncDef → Digest)
    (hSound : DigestSound digestFn)
    (mBefore mAfter : ZirModule)
    (hCb : sigsClosed mBefore) (hCa : sigsClosed mAfter)
    (hSafe : moduleFullRcSafe mBefore)
    (hStep : checkLocalStepB digestFn mBefore mAfter ⟨.domainFact, []⟩ = true) :
    moduleFullRcSafe mAfter :=
  local_step_preserves_full_rc_safe digestFn hSound mBefore mAfter ⟨.domainFact, []⟩
    hCb hCa hSafe hStep

/-- Theorem 9 (Main Chain Theorem): Across arbitrarily long mixed `Law` + `Fusion` + `DomainFact`
    certificate chains, verifying local RC balance + unique-alias disjointness only on
    `touched(k)` at each step preserves full-module Perceus RC safety end-to-end. -/
theorem cert_chain_preserves_full_rc_safe (digestFn : FuncDef → Digest)
    (hSound : DigestSound digestFn)
    (chain : List (CertStep × ZirModule)) :
    ∀ m0 : ZirModule,
      chainAllClosed m0 chain →
      moduleFullRcSafe m0 →
      checkCertChainB digestFn m0 chain = true →
      moduleFullRcSafe (chainFinalModule m0 chain) := by
  induction chain with
  | nil =>
    intro m0 _ hSafe _
    exact hSafe
  | cons hd tl ih =>
    rcases hd with ⟨step, mNext⟩
    intro m0 hClosed hSafe hChain
    rcases hClosed with ⟨hC0, hCTl⟩
    have hCNext : sigsClosed mNext := by
      cases tl with
      | nil => exact hCTl
      | cons _ _ => exact hCTl.1
    simp only [checkCertChainB, Bool.and_eq_true] at hChain
    have hSafeNext : moduleFullRcSafe mNext :=
      local_step_preserves_full_rc_safe digestFn hSound m0 mNext step hC0 hCNext hSafe hChain.1
    exact ih mNext hCTl hSafeNext hChain.2

/-- Theorem 10: Every verified mixed certificate chain preserves `entry`, `funcIds`, and the
    entire inter-function call signature table from `m0` to `chainFinalModule m0 chain`. -/
theorem cert_chain_preserves_sigs_and_entry (digestFn : FuncDef → Digest)
    (chain : List (CertStep × ZirModule)) :
    ∀ m0 : ZirModule,
      chainAllClosed m0 chain →
      checkCertChainB digestFn m0 chain = true →
      (chainFinalModule m0 chain).entry = m0.entry ∧
      (chainFinalModule m0 chain).funcIds = m0.funcIds ∧
      sigsPreserved m0 (chainFinalModule m0 chain) := by
  induction chain with
  | nil =>
    intro m0 _ _
    exact ⟨rfl, rfl, fun _ => rfl⟩
  | cons hd tl ih =>
    rcases hd with ⟨step, mNext⟩
    intro m0 hClosed hChain
    rcases hClosed with ⟨hC0, hCTl⟩
    have hCNext : sigsClosed mNext := by
      cases tl with
      | nil => exact hCTl
      | cons _ _ => exact hCTl.1
    simp only [checkCertChainB, Bool.and_eq_true] at hChain
    have hStep := hChain.1
    unfold checkLocalStepB at hStep
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hStep
    rcases hStep with ⟨⟨⟨hEntry1, hIds1⟩, hSigOn1⟩, _⟩
    have hSig1 : sigsPreserved m0 mNext :=
      sigs_preserved_all_of_closed m0 mNext hC0 hCNext hIds1 hSigOn1
    rcases ih mNext hCTl hChain.2 with ⟨hEntry2, hIds2, hSig2⟩
    refine ⟨hEntry2.trans hEntry1, hIds2.trans hIds1, fun fid => (hSig1 fid).trans (hSig2 fid)⟩

/-- Theorem 11: Verified certificate chains compose sequentially via `List.append`. -/
theorem cert_chain_append_compose (digestFn : FuncDef → Digest)
    (c1 c2 : List (CertStep × ZirModule)) :
    ∀ m0 : ZirModule,
      checkCertChainB digestFn m0 c1 = true →
      checkCertChainB digestFn (chainFinalModule m0 c1) c2 = true →
      checkCertChainB digestFn m0 (c1 ++ c2) = true := by
  induction c1 with
  | nil =>
    intro m0 _ h2
    exact h2
  | cons hd tl ih =>
    rcases hd with ⟨step, mNext⟩
    intro m0 h1 h2
    simp only [List.cons_append, checkCertChainB, Bool.and_eq_true] at h1 ⊢
    exact ⟨h1.1, ih mNext h1.2 h2⟩

/-! ## Section 4: Requirement 3 — Universal & Concrete Fail-Closed Rejection Theorems -/

/-- Theorem 12 (Universal Untouched Mutation Rejection): Any mutated function `fid ∉ touched(k)`
    with a changed per-function digest is rejected fail-closed (`checkLocalStepB = false`). -/
theorem reject_mutated_untouched_func (digestFn : FuncDef → Digest)
    (mBefore mAfter : ZirModule) (step : CertStep) (fid : FuncId)
    (hMem : fid ∈ mAfter.funcIds)
    (hUntouched : step.touched.contains fid = false)
    (hMut : sameFuncDigest digestFn mBefore mAfter fid = false) :
    checkLocalStepB digestFn mBefore mAfter step = false := by
  unfold checkLocalStepB
  have hAllFalse :
      mAfter.funcIds.all (fun id =>
        if step.touched.contains id then
          checkFuncAt (moduleSigs mAfter) mAfter id
        else
          sameFuncDigest digestFn mBefore mAfter id) = false := by
    rw [List.all_eq_false]
    refine ⟨fid, hMem, ?_⟩
    rw [hUntouched]
    simp [hMut]
  rw [hAllFalse, Bool.and_false]

/-- Theorem 13 (Universal Touched Unbalanced Rejection): Any function `fid ∈ touched(k)`
    that fails Perceus RC balance is rejected fail-closed (`checkLocalStepB = false`). -/
theorem reject_unbalanced_touched_func (digestFn : FuncDef → Digest)
    (mBefore mAfter : ZirModule) (step : CertStep) (fid : FuncId) (f : FuncDef)
    (hMem : fid ∈ mAfter.funcIds)
    (hTouched : step.touched.contains fid = true)
    (hf : mAfter.funcs fid = some f)
    (hUnbal : funcRcBalanced (moduleSigs mAfter) f = false) :
    checkLocalStepB digestFn mBefore mAfter step = false := by
  unfold checkLocalStepB
  have hAllFalse :
      mAfter.funcIds.all (fun id =>
        if step.touched.contains id then
          checkFuncAt (moduleSigs mAfter) mAfter id
        else
          sameFuncDigest digestFn mBefore mAfter id) = false := by
    rw [List.all_eq_false]
    refine ⟨fid, hMem, ?_⟩
    rw [hTouched]
    simp [checkFuncAt, hf, funcAuditOk, hUnbal]
  rw [hAllFalse, Bool.and_false]

/-- Theorem 14 (Universal Touched Unique-Alias Conflict Rejection): Any function `fid ∈ touched(k)`
    with a unique-alias conflict is rejected fail-closed (`checkLocalStepB = false`). -/
theorem reject_touched_unique_alias_conflict (digestFn : FuncDef → Digest)
    (mBefore mAfter : ZirModule) (step : CertStep) (fid : FuncId) (f : FuncDef)
    (hMem : fid ∈ mAfter.funcIds)
    (hTouched : step.touched.contains fid = true)
    (hf : mAfter.funcs fid = some f)
    (hConf : funcUniqueAliasDisjoint (moduleSigs mAfter) f = false) :
    checkLocalStepB digestFn mBefore mAfter step = false := by
  unfold checkLocalStepB
  have hAllFalse :
      mAfter.funcIds.all (fun id =>
        if step.touched.contains id then
          checkFuncAt (moduleSigs mAfter) mAfter id
        else
          sameFuncDigest digestFn mBefore mAfter id) = false := by
    rw [List.all_eq_false]
    refine ⟨fid, hMem, ?_⟩
    rw [hTouched]
    simp [checkFuncAt, hf, funcAuditOk, hConf]
  rw [hAllFalse, Bool.and_false]

/-- Theorem 15 (Universal Signature Mutation Rejection): Any inter-function signature change
    on `fid ∈ mAfter.funcIds` is rejected fail-closed (`checkLocalStepB = false`). -/
theorem reject_signature_mutation (digestFn : FuncDef → Digest)
    (mBefore mAfter : ZirModule) (step : CertStep) (fid : FuncId)
    (hMem : fid ∈ mAfter.funcIds)
    (hSigDiff : moduleSigs mBefore fid ≠ moduleSigs mAfter fid) :
    checkLocalStepB digestFn mBefore mAfter step = false := by
  unfold checkLocalStepB
  have hSigFalse : sigsPreservedOn mBefore mAfter mAfter.funcIds = false := by
    unfold sigsPreservedOn
    rw [List.all_eq_false]
    exact ⟨fid, hMem, by simp [hSigDiff]⟩
  rw [hSigFalse, Bool.and_false, Bool.false_and]

/-! ### Concrete Counterexample Fixtures & Executable Rejection Proofs -/

/-- Simple structural tag digest for concrete counterexample fixtures (injective on fixture set). -/
def fixtureDigest (f : FuncDef) : Digest :=
  f.rcEvents.length * 100 + f.uniqueUses.length * 10 + f.sig.paramModes.length

def sigBorrow1 : FuncSig := ⟨true, [.borrowed], 1⟩
def sigOwned1 : FuncSig := ⟨true, [.owned], 1⟩

def fnBalanced0 : FuncDef :=
  ⟨sigBorrow1, [.alloc, .drop], [⟨1, 0, 0, false, none⟩, ⟨1, 0, 1, true, none⟩]⟩

def fnBalanced0Rewritten : FuncDef :=
  ⟨sigBorrow1, [.alloc, .dup, .drop, .drop], [⟨1, 0, 0, true, none⟩]⟩

def fnCaller1 : FuncDef :=
  ⟨sigBorrow1, [.alloc, .directCall 0 [.borrowed], .drop], [⟨2, 0, 0, false, some 0⟩, ⟨2, 0, 1, true, none⟩]⟩

def fnMutated1 : FuncDef :=
  ⟨sigBorrow1, [.alloc, .dup, .drop, .drop], []⟩

def fnLeaking0 : FuncDef :=
  ⟨sigBorrow1, [.alloc], []⟩

def fnDoubleFree0 : FuncDef :=
  ⟨sigBorrow1, [.alloc, .drop, .drop], []⟩

def fnAliasConflict0 : FuncDef :=
  ⟨sigBorrow1, [.alloc, .drop], [⟨7, 0, 0, true, none⟩, ⟨7, 0, 1, true, none⟩]⟩

def fnSigChanged0 : FuncDef :=
  ⟨sigOwned1, [.alloc, .drop], []⟩

def mkTwoFuncMod (f0 f1 : FuncDef) : ZirModule :=
  ⟨some 0, [0, 1], fun fid => if fid = 0 then some f0 else if fid = 1 then some f1 else none⟩

/-- Theorem 16 (Concrete Counterexample 1): Mutating `f1 ∉ touched(k) = [0]` is rejected
    fail-closed by `checkLocalStepB`. -/
theorem neg_concrete_mutated_untouched_rejected :
    checkLocalStepB fixtureDigest
      (mkTwoFuncMod fnBalanced0 fnCaller1)
      (mkTwoFuncMod fnBalanced0Rewritten fnMutated1)
      ⟨.law, [0]⟩ = false := by
  decide

/-- Theorem 17 (Concrete Counterexample 2): An RC leak (`alloc` without `drop`) inside
    `f0 ∈ touched(k) = [0]` is rejected fail-closed by `checkLocalStepB`. -/
theorem neg_concrete_touched_rc_leak_rejected :
    checkLocalStepB fixtureDigest
      (mkTwoFuncMod fnBalanced0 fnCaller1)
      (mkTwoFuncMod fnLeaking0 fnCaller1)
      ⟨.fusion, [0]⟩ = false := by
  decide

/-- Theorem 18 (Concrete Counterexample 3): A Perceus double-free (`alloc, drop, drop`) inside
    `f0 ∈ touched(k) = [0]` is rejected fail-closed by `checkLocalStepB`. -/
theorem neg_concrete_touched_double_free_rejected :
    checkLocalStepB fixtureDigest
      (mkTwoFuncMod fnBalanced0 fnCaller1)
      (mkTwoFuncMod fnDoubleFree0 fnCaller1)
      ⟨.fusion, [0]⟩ = false := by
  decide

/-- Theorem 19 (Concrete Counterexample 4): Two consuming uses of `AliasClass::Unique` value `7`
    on path `0` inside `f0 ∈ touched(k) = [0]` are rejected fail-closed by `checkLocalStepB`. -/
theorem neg_concrete_touched_unique_alias_conflict_rejected :
    checkLocalStepB fixtureDigest
      (mkTwoFuncMod fnBalanced0 fnCaller1)
      (mkTwoFuncMod fnAliasConflict0 fnCaller1)
      ⟨.law, [0]⟩ = false := by
  decide

/-- Theorem 20 (Concrete Counterexample 5 — Necessity of Signature Preservation):
    Mutating `f0`'s signature from `[.borrowed]` to `[.owned]` breaks untouched caller `f1`'s
    RC balance AND is rejected fail-closed by `checkLocalStepB`. -/
theorem neg_concrete_sig_change_breaks_untouched_caller :
    let m0 := mkTwoFuncMod fnBalanced0 fnCaller1
    let mBad := mkTwoFuncMod fnSigChanged0 fnCaller1
    checkLocalStepB fixtureDigest m0 mBad ⟨.law, [0]⟩ = false ∧
    funcRcBalanced (moduleSigs mBad) fnCaller1 = false := by
  decide

/-- Theorem 21 (Concrete Mixed Chain — Positive Control + Mid-Chain Corruption Rejection):
    An honest 3-step mixed `[.law, .fusion, .domainFact]` chain passes `checkCertChainB`,
    while a corrupt mid-chain `.fusion` step mutating untouched `f1` is rejected fail-closed. -/
theorem neg_concrete_mixed_chain_rejects_corrupt_step :
    let m0 := mkTwoFuncMod fnBalanced0 fnCaller1
    let m1 := mkTwoFuncMod fnBalanced0Rewritten fnCaller1
    let m2 := mkTwoFuncMod fnBalanced0 fnCaller1
    let mCorrupt := mkTwoFuncMod fnBalanced0Rewritten fnMutated1
    checkCertChainB fixtureDigest m0
      [(⟨.law, [0]⟩, m1), (⟨.fusion, [0]⟩, m2), (⟨.domainFact, []⟩, m2)] = true ∧
    checkCertChainB fixtureDigest m0
      [(⟨.law, [0]⟩, m1), (⟨.fusion, [0]⟩, mCorrupt), (⟨.domainFact, []⟩, mCorrupt)] = false := by
  decide

/-! ## Section 5: 1:1 Zero-Trust Axiom Guards (21 Theorems) -/

/-- info: 'ZedVerify.CombinedCertLocalRc.module_rc_decomposes_per_func' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.module_rc_decomposes_per_func

/-- info: 'ZedVerify.CombinedCertLocalRc.check_module_rc_iff_all_funcs' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.check_module_rc_iff_all_funcs

/-- info: 'ZedVerify.CombinedCertLocalRc.sigs_preserved_rc_balance_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.sigs_preserved_rc_balance_invariant

/-- info: 'ZedVerify.CombinedCertLocalRc.sigs_preserved_unique_alias_invariant' depends on axioms: [Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.sigs_preserved_unique_alias_invariant

/-- info: 'ZedVerify.CombinedCertLocalRc.sigs_preserved_func_audit_invariant' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.sigs_preserved_func_audit_invariant

/--
info: 'ZedVerify.CombinedCertLocalRc.sigs_preserved_all_of_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.sigs_preserved_all_of_closed

/--
info: 'ZedVerify.CombinedCertLocalRc.local_step_preserves_full_rc_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.local_step_preserves_full_rc_safe

/--
info: 'ZedVerify.CombinedCertLocalRc.domain_fact_empty_touched_preserves_rc_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.domain_fact_empty_touched_preserves_rc_safe

/--
info: 'ZedVerify.CombinedCertLocalRc.cert_chain_preserves_full_rc_safe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.cert_chain_preserves_full_rc_safe

/--
info: 'ZedVerify.CombinedCertLocalRc.cert_chain_preserves_sigs_and_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.cert_chain_preserves_sigs_and_entry

/-- info: 'ZedVerify.CombinedCertLocalRc.cert_chain_append_compose' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.cert_chain_append_compose

/-- info: 'ZedVerify.CombinedCertLocalRc.reject_mutated_untouched_func' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.reject_mutated_untouched_func

/--
info: 'ZedVerify.CombinedCertLocalRc.reject_unbalanced_touched_func' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.reject_unbalanced_touched_func

/--
info: 'ZedVerify.CombinedCertLocalRc.reject_touched_unique_alias_conflict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.reject_touched_unique_alias_conflict

/-- info: 'ZedVerify.CombinedCertLocalRc.reject_signature_mutation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.reject_signature_mutation

/-- info: 'ZedVerify.CombinedCertLocalRc.neg_concrete_mutated_untouched_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.neg_concrete_mutated_untouched_rejected

/-- info: 'ZedVerify.CombinedCertLocalRc.neg_concrete_touched_rc_leak_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.neg_concrete_touched_rc_leak_rejected

/-- info: 'ZedVerify.CombinedCertLocalRc.neg_concrete_touched_double_free_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.neg_concrete_touched_double_free_rejected

/-- info: 'ZedVerify.CombinedCertLocalRc.neg_concrete_touched_unique_alias_conflict_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.neg_concrete_touched_unique_alias_conflict_rejected

/-- info: 'ZedVerify.CombinedCertLocalRc.neg_concrete_sig_change_breaks_untouched_caller' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.neg_concrete_sig_change_breaks_untouched_caller

/-- info: 'ZedVerify.CombinedCertLocalRc.neg_concrete_mixed_chain_rejects_corrupt_step' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CombinedCertLocalRc.neg_concrete_mixed_chain_rejects_corrupt_step

end ZedVerify.CombinedCertLocalRc
