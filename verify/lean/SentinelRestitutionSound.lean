/-
  ZedVerify.SentinelRestitutionSound — Zero-trust Lean 4 (`--trust=0`) soundness proofs
  for Zed's explicit `@sentinel` failure-handling discipline (`zed/selfhost/check/sentinel_lint.zed`,
  `design/04-type-system-and-verification/03-checking-and-narrowing.md` §4) and its
  erasure-transparent integration with `OutcomeDisjointRestitution` (`zed/selfhost/verify/outcome_disjoint_verify.zed`):
  1. Carrier & refined-domain partition: `isDisjointFailureAtom` vs `leafOverlapsOk` are
     mutually exclusive; same-carrier refined domains (e.g. `int[10..=30]` vs `-1`) still
     register as overlapping.
  2. Return-leaf spine lint (`lintArmBody`):
     - Disjoint domain-atom rewrites emit 0 warnings unannotated and `W_REDUNDANT_SENTINEL`
       when annotated with `@sentinel`.
     - Covered in-domain `@sentinel` leaves (per-leaf or enclosing conditional/block) emit 0 warnings.
     - Any live uncovered leaf overlapping `T_ok` is guaranteed to emit `W_SILENT_SENTINEL`
       (no silent in-domain swallowing).
  3. Degenerate identity-unwrap `match` anti-bypass (`checkMatchSentinel`) catches unannotated
     overlapping leaves while excluding non-degenerate transforming `match`es.
  4. Fail-closed placement tracker (`SentinelTracker`): every `@sentinel` outside a legal
     failure-handler return position emits hard error `E_MISPLACED_SENTINEL`.
  5. Zero-cost `@sentinel` erasure parity and `OutcomeDisjointRestitution` bridge:
     - `@sentinel` erases identically at runtime with 0 behavioral delta and preserves `rc = 1`
       in-place reuse / untouched-tag restitution (`SlotState.live v 1`, net RC delta = 0).
     - Disjoint domain-atom rewrites cleanly separate failure values from `T_ok` while
       preserving balanced ownership (`rc = 0` after error-arm drop, `rc = 1` on `Ok`).
  6. Fail-closed negative controls for all lint rules and non-untouched restitution UAF.

  All proofs use Lean 4 core only (`lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.SentinelRestitutionSound

/-! ## Section 1: Type Carrier / Atom Model (`is_disjoint_failure_atom` & `leaf_overlaps_ok`) -/

/-- Semantic type summary tracking non-atom runtime carrier bitmask, atom tag set,
    and refined non-atom value set (optional finite `[lo, hi]` interval for `int` subdomains). -/
structure Ty where
  /-- Non-atom carrier bitmask (bit 0 = int, bit 1 = bool, bit 2 = str, bit 3 = arr, ...). -/
  nonAtomCarriers : Nat
  /-- Failure/domain atom tag IDs present in this type. -/
  atoms           : List Nat
  /-- Optional closed integer subdomain `[lo, hi]` when narrowed (e.g. `[10..=30]` or `[-1..=-1]`). -/
  intInterval     : Option (Int × Int) := none
  deriving DecidableEq, Repr

/-- Empty bottom type `Never`. -/
def Ty.never : Ty := { nonAtomCarriers := 0, atoms := [], intInterval := none }

/-- Non-empty pure failure-atom type `#tag`. -/
def Ty.atom (tag : Nat) : Ty := { nonAtomCarriers := 0, atoms := [tag], intInterval := none }

/-- Unrefined `int` type (carrier bit 0 = `1`). -/
def Ty.intTy : Ty := { nonAtomCarriers := 1, atoms := [], intInterval := none }

/-- Refined integer interval type `int[lo..=hi]` (still carries `int` carrier bit 0 = `1`). -/
def Ty.intRange (lo hi : Int) : Ty :=
  { nonAtomCarriers := 1, atoms := [], intInterval := some (lo, hi) }

/-- Boolean type `bool` (carrier bit 1 = `2`). -/
def Ty.boolTy : Ty := { nonAtomCarriers := 2, atoms := [], intInterval := none }

/-- Array type `[T]` (carrier bit 3 = `8`). -/
def Ty.arrTy : Ty := { nonAtomCarriers := 8, atoms := [], intInterval := none }

/-- Type union combining carrier masks and atom tag lists. -/
def Ty.union (a b : Ty) : Ty :=
  { nonAtomCarriers := a.nonAtomCarriers ||| b.nonAtomCarriers
    atoms := a.atoms ++ b.atoms
    intInterval := none }

/-- Strips all atom tags from a type, yielding the non-atom success domain `T_ok`. -/
def Ty.withoutAtoms (t : Ty) : Ty :=
  { nonAtomCarriers := t.nonAtomCarriers, atoms := [], intInterval := t.intInterval }

/-- Extracts only the atom portion of a type. -/
def Ty.extractAtoms (t : Ty) : Ty :=
  { nonAtomCarriers := 0, atoms := t.atoms, intInterval := none }

/-- Tests whether `t` is the bottom type `Never`. -/
def Ty.isNever (t : Ty) : Bool :=
  t.nonAtomCarriers == 0 && t.atoms.isEmpty

/-- Tests whether `t` is a non-empty pure atom (or union of atoms). -/
def Ty.isPureAtom (t : Ty) : Bool :=
  !t.isNever && t.nonAtomCarriers == 0

/-- Atom-tag set disjointness predicate. -/
def atomsDisjoint (xs ys : List Nat) : Bool :=
  xs.all (fun a => !ys.contains a)

/-- Non-atom carrier overlap test (`(a.nonAtomCarriers & b.nonAtomCarriers) != 0`). -/
def shareNonAtomCarrier (a b : Ty) : Bool :=
  (a.nonAtomCarriers &&& b.nonAtomCarriers) != 0

/-- Set-theoretic disjointness of two types (including narrowed `int` intervals). -/
def tySetDisjoint (a b : Ty) : Bool :=
  let atomsOk := atomsDisjoint a.atoms b.atoms
  let nonAtomOk :=
    if !shareNonAtomCarrier a b then true
    else if a.nonAtomCarriers == 1 && b.nonAtomCarriers == 1 then
      match a.intInterval, b.intInterval with
      | some (lo1, hi1), some (lo2, hi2) => decide (hi1 < lo2 ∨ hi2 < lo1)
      | _, _ => false
    else false
  atomsOk && nonAtomOk

/-- Mirrors `sentinel_lint::is_disjoint_failure_atom`: `true` iff `leaf` is a non-empty
    pure atom (or union of atoms) whose tags are disjoint from `okTy`. -/
def isDisjointFailureAtom (leaf okTy : Ty) : Bool :=
  leaf.isPureAtom && atomsDisjoint leaf.atoms okTy.atoms

/-- Mirrors `sentinel_lint::leaf_overlaps_ok`: `true` iff `leaf` is non-`Never`,
    `okTy` is non-`Never`, `leaf` is NOT a disjoint failure atom, and `leaf` overlaps
    `okTy` either set-theoretically OR by sharing a non-atom runtime carrier. -/
def leafOverlapsOk (leaf okTy : Ty) : Bool :=
  if leaf.isNever || okTy.isNever || isDisjointFailureAtom leaf okTy then
    false
  else
    !tySetDisjoint leaf okTy || shareNonAtomCarrier leaf okTy

/-- Theorem 1 (Mutual Exclusion): No return leaf can be both a disjoint failure atom
    and an overlapping in-domain leaf. -/
theorem disjoint_atom_and_overlap_mutex (leaf okTy : Ty) :
    ¬ (isDisjointFailureAtom leaf okTy = true ∧ leafOverlapsOk leaf okTy = true) := by
  intro ⟨hdisj, hov⟩
  unfold leafOverlapsOk at hov
  simp [hdisj] at hov
/--
info: 'ZedVerify.SentinelRestitutionSound.disjoint_atom_and_overlap_mutex' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.disjoint_atom_and_overlap_mutex

/-- Theorem 2 (Disjoint Atom Separation): If `isDisjointFailureAtom leaf okTy = true`,
    then `leaf` shares zero non-atom carriers with `okTy`, is set-disjoint from `okTy`,
    and shares zero atom tags with `okTy`. -/
theorem disjoint_failure_atom_separates_domain (leaf okTy : Ty)
    (h : isDisjointFailureAtom leaf okTy = true) :
    leaf.nonAtomCarriers = 0 ∧
    shareNonAtomCarrier leaf okTy = false ∧
    tySetDisjoint leaf okTy = true ∧
    ∀ tag ∈ leaf.atoms, okTy.atoms.contains tag = false := by
  unfold isDisjointFailureAtom Ty.isPureAtom atomsDisjoint at h
  simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, Bool.not_eq_true'] at h
  rcases h with ⟨⟨_, hna⟩, hat⟩
  have hsh : shareNonAtomCarrier leaf okTy = false := by
    simp [shareNonAtomCarrier, hna]
  refine ⟨hna, hsh, ?_, hat⟩
  unfold tySetDisjoint atomsDisjoint
  simp only [hsh, Bool.not_false, ↓reduceIte, Bool.and_true]
  exact List.all_eq_true.mpr (fun a ha => by rw [hat a ha]; rfl)
/--
info: 'ZedVerify.SentinelRestitutionSound.disjoint_failure_atom_separates_domain' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.SentinelRestitutionSound.disjoint_failure_atom_separates_domain

/-- Theorem 3 (Same-Carrier Refined Domain Catch): Any two non-`Never` types that share a
    non-atom carrier (even if set-theoretically disjoint, e.g. `int[10..=30]` vs `-1`)
    satisfy `leafOverlapsOk = true`. -/
theorem shared_non_atom_carrier_overlaps (leaf okTy : Ty)
    (hL : leaf.isNever = false) (hO : okTy.isNever = false)
    (hShare : shareNonAtomCarrier leaf okTy = true) :
    leafOverlapsOk leaf okTy = true := by
  have hNotPure : isDisjointFailureAtom leaf okTy = false := by
    unfold isDisjointFailureAtom Ty.isPureAtom
    have hnz : leaf.nonAtomCarriers ≠ 0 := by
      intro hz
      simp [shareNonAtomCarrier, hz] at hShare
    simp [beq_false_of_ne hnz]
  unfold leafOverlapsOk
  simp [hL, hO, hNotPure, hShare]
/--
info: 'ZedVerify.SentinelRestitutionSound.shared_non_atom_carrier_overlaps' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.SentinelRestitutionSound.shared_non_atom_carrier_overlaps

/-! ## Section 2: Return-Leaf Spine Linter & Runtime Erasure Parity -/

/-- Diagnostics emitted by Zed's `@sentinel` lint pass. -/
inductive SentinelDiag where
  | silentSentinel
  | redundantSentinel
  | misplacedSentinel
  deriving DecidableEq, Repr

/-- Runtime values for `@sentinel` erasure parity proofs. -/
inductive Val where
  | int (n : Int)
  | atom (tag : Nat)
  | handle (addr : Nat)
  deriving DecidableEq, Repr

/-- Structured failure-handler arm body mirroring `walk_arm_body` AST nodes. -/
inductive ArmExpr where
  | leaf (ty : Ty) (dead : Bool) (val : Val)
  | sentinel (siteId : Nat) (ty : Ty) (dead : Bool) (inner : ArmExpr)
  | otherAnnot (dead : Bool) (inner : ArmExpr)
  | ifBranch (cond : Bool) (dead : Bool) (thenE elseE : ArmExpr)
  | blockTail (dead : Bool) (tail : ArmExpr)
  deriving DecidableEq, Repr

/-- Erased expression produced by elaboration/lowering (all `@sentinel` annotations stripped). -/
inductive ErasedArmExpr where
  | leaf (val : Val)
  | ifBranch (cond : Bool) (thenE elseE : ErasedArmExpr)
  deriving DecidableEq, Repr

/-- Elaboration erasure of `@sentinel` and block/annotation wrappers. -/
def eraseSentinel : ArmExpr → ErasedArmExpr
  | .leaf _ _ v => .leaf v
  | .sentinel _ _ _ inner => eraseSentinel inner
  | .otherAnnot _ inner => eraseSentinel inner
  | .ifBranch c _ t e => .ifBranch c (eraseSentinel t) (eraseSentinel e)
  | .blockTail _ tail => eraseSentinel tail

/-- Direct evaluation of a source `ArmExpr`. -/
def evalArm : ArmExpr → Val
  | .leaf _ _ v => v
  | .sentinel _ _ _ inner => evalArm inner
  | .otherAnnot _ inner => evalArm inner
  | .ifBranch c _ t e => if c then evalArm t else evalArm e
  | .blockTail _ tail => evalArm tail

/-- Evaluation of the elaborated/erased expression. -/
def evalErased : ErasedArmExpr → Val
  | .leaf v => v
  | .ifBranch c t e => if c then evalErased t else evalErased e

/-- Theorem 4 (Zero-Cost Erasure Parity): Stripping `@sentinel` preserves exact runtime
    semantics for every failure-handler expression tree. -/
theorem sentinel_erasure_exact (e : ArmExpr) :
    evalErased (eraseSentinel e) = evalArm e := by
  induction e with
  | leaf _ _ _ => rfl
  | sentinel _ _ _ inner ih => exact ih
  | otherAnnot _ inner ih => exact ih
  | ifBranch c _ t e iht ihe =>
      simp only [eraseSentinel, evalErased, evalArm, iht, ihe]
  | blockTail _ tail ih => exact ih
/--
info: 'ZedVerify.SentinelRestitutionSound.sentinel_erasure_exact' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.sentinel_erasure_exact

/-- Mirrors `sentinel_lint::walk_arm_body`: walks every return leaf along the control-flow
    spine, collecting diagnostics (`W_SILENT_SENTINEL` and `W_REDUNDANT_SENTINEL`) and
    recording legal `@sentinel` site IDs. -/
def walkArmBody (okTy : Ty) (covered markOnly : Bool) : ArmExpr → List SentinelDiag × List Nat
  | .leaf ty dead _ =>
      if !(covered || dead) && leafOverlapsOk ty okTy then ([.silentSentinel], [])
      else ([], [])
  | .sentinel sid ty dead inner =>
      let res := walkArmBody okTy true markOnly inner
      let head := if !markOnly && !dead && isDisjointFailureAtom ty okTy
                  then [.redundantSentinel] else []
      (head ++ res.1, sid :: res.2)
  | .otherAnnot dead inner =>
      walkArmBody okTy (covered || dead) markOnly inner
  | .ifBranch _ dead t e =>
      let rt := walkArmBody okTy (covered || dead) markOnly t
      let re := walkArmBody okTy (covered || dead) markOnly e
      (rt.1 ++ re.1, rt.2 ++ re.2)
  | .blockTail dead tail =>
      walkArmBody okTy (covered || dead) markOnly tail

/-- Predicate: `e` contains a live, uncovered return leaf whose type overlaps `okTy`. -/
def hasLiveUncoveredOverlap (okTy : Ty) (covered : Bool) : ArmExpr → Prop
  | .leaf ty dead _ => covered = false ∧ dead = false ∧ leafOverlapsOk ty okTy = true
  | .sentinel _ _ _ inner => hasLiveUncoveredOverlap okTy true inner
  | .otherAnnot dead inner => hasLiveUncoveredOverlap okTy (covered || dead) inner
  | .ifBranch _ dead t e =>
      hasLiveUncoveredOverlap okTy (covered || dead) t ∨
      hasLiveUncoveredOverlap okTy (covered || dead) e
  | .blockTail dead tail => hasLiveUncoveredOverlap okTy (covered || dead) tail

/-- Predicate: `e` has no live `@sentinel` wrapping a disjoint failure atom. -/
def noRedundantSentinel (okTy : Ty) : ArmExpr → Prop
  | .leaf _ _ _ => True
  | .sentinel _ ty dead inner =>
      (dead = false → isDisjointFailureAtom ty okTy = false) ∧ noRedundantSentinel okTy inner
  | .otherAnnot _ inner => noRedundantSentinel okTy inner
  | .ifBranch _ _ t e => noRedundantSentinel okTy t ∧ noRedundantSentinel okTy e
  | .blockTail _ tail => noRedundantSentinel okTy tail

/-- Predicate: every return leaf in `e` is an unannotated disjoint failure atom
    (no `@sentinel` nodes anywhere on the return spine). -/
def allDisjointAtomRewrites (okTy : Ty) : ArmExpr → Prop
  | .leaf ty _ _ => isDisjointFailureAtom ty okTy = true
  | .sentinel _ _ _ _ => False
  | .otherAnnot _ inner => allDisjointAtomRewrites okTy inner
  | .ifBranch _ _ t e => allDisjointAtomRewrites okTy t ∧ allDisjointAtomRewrites okTy e
  | .blockTail _ tail => allDisjointAtomRewrites okTy tail

/-- Theorem 5 (No Silent Swallowing — Soundness & Completeness of `W_SILENT_SENTINEL`):
    `W_SILENT_SENTINEL` is emitted by `walkArmBody` (with `markOnly = false`) if and only if
    there exists a live, uncovered return leaf whose type overlaps `okTy`. -/
theorem walkArmBody_silent_iff (okTy : Ty) (covered : Bool) (e : ArmExpr) :
    SentinelDiag.silentSentinel ∈ (walkArmBody okTy covered false e).1 ↔
      hasLiveUncoveredOverlap okTy covered e := by
  induction e generalizing covered with
  | leaf ty dead _ =>
      unfold walkArmBody hasLiveUncoveredOverlap
      cases covered <;> cases dead <;> cases hov : leafOverlapsOk ty okTy <;> simp
  | sentinel sid ty dead inner ih =>
      unfold walkArmBody hasLiveUncoveredOverlap
      simp only [List.mem_append, ih true]
      cases dead <;> cases isDisjointFailureAtom ty okTy <;> simp
  | otherAnnot dead inner ih =>
      exact ih (covered || dead)
  | ifBranch _ dead t e iht ihe =>
      unfold walkArmBody hasLiveUncoveredOverlap
      simp only [List.mem_append, iht (covered || dead), ihe (covered || dead)]
  | blockTail dead tail ih =>
      exact ih (covered || dead)
/--
info: 'ZedVerify.SentinelRestitutionSound.walkArmBody_silent_iff' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.walkArmBody_silent_iff

/-- Theorem 6 (Disjoint Domain-Atom Rewrites Emit Zero Warnings): Any failure arm whose
    return spine consists solely of unannotated disjoint domain-atom rewrites emits `[]`. -/
theorem disjoint_atom_rewrites_zero_diags (okTy : Ty) (covered : Bool) (e : ArmExpr)
    (hall : allDisjointAtomRewrites okTy e) :
    (walkArmBody okTy covered false e).1 = [] := by
  induction e generalizing covered with
  | leaf ty dead _ =>
      unfold allDisjointAtomRewrites at hall
      have hnot : leafOverlapsOk ty okTy = false := by
        unfold leafOverlapsOk; simp [hall]
      simp [walkArmBody, hnot]
  | sentinel _ _ _ _ => exact False.elim hall
  | otherAnnot dead inner ih => exact ih (covered || dead) hall
  | ifBranch _ dead t e iht ihe =>
      dsimp only [walkArmBody]
      rw [iht (covered || dead) hall.1, ihe (covered || dead) hall.2]; rfl
  | blockTail dead tail ih => exact ih (covered || dead) hall
/--
info: 'ZedVerify.SentinelRestitutionSound.disjoint_atom_rewrites_zero_diags' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.disjoint_atom_rewrites_zero_diags

/-- Theorem 7 (Covered `@sentinel` Arm Emits Zero Warnings): Wrapping a failure-arm body in
    `@sentinel` (or covering every live overlapping leaf) with no redundant `@sentinel` on
    disjoint failure atoms emits zero warnings (`[]`). -/
theorem covered_arm_zero_diags (okTy : Ty) (covered : Bool) (e : ArmExpr)
    (hNoUncov : ¬ hasLiveUncoveredOverlap okTy covered e)
    (hNoRedund : noRedundantSentinel okTy e) :
    (walkArmBody okTy covered false e).1 = [] := by
  induction e generalizing covered with
  | leaf ty dead _ =>
      unfold hasLiveUncoveredOverlap at hNoUncov
      unfold walkArmBody
      cases covered <;> cases dead <;> cases hov : leafOverlapsOk ty okTy <;> simp_all
  | sentinel sid ty dead inner ih =>
      unfold noRedundantSentinel at hNoRedund
      unfold hasLiveUncoveredOverlap at hNoUncov
      dsimp only [walkArmBody]
      have hInner := ih true hNoUncov hNoRedund.2
      rw [hInner]
      cases dead with
      | true => simp
      | false => simp [hNoRedund.1 rfl]
  | otherAnnot dead inner ih =>
      exact ih (covered || dead) hNoUncov hNoRedund
  | ifBranch _ dead t e iht ihe =>
      unfold hasLiveUncoveredOverlap at hNoUncov
      unfold noRedundantSentinel at hNoRedund
      dsimp only [walkArmBody]
      have ht := iht (covered || dead) (fun h => hNoUncov (Or.inl h)) hNoRedund.1
      have he := ihe (covered || dead) (fun h => hNoUncov (Or.inr h)) hNoRedund.2
      rw [ht, he]; rfl
  | blockTail dead tail ih =>
      exact ih (covered || dead) hNoUncov hNoRedund
/--
info: 'ZedVerify.SentinelRestitutionSound.covered_arm_zero_diags' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.covered_arm_zero_diags

/-- Theorem 8 (Redundant `@sentinel` Detection): Wrapping any live disjoint failure-atom
    expression in `@sentinel` always emits `W_REDUNDANT_SENTINEL`. -/
theorem redundant_sentinel_emitted (okTy ty : Ty) (sid : Nat) (inner : ArmExpr)
    (hdisj : isDisjointFailureAtom ty okTy = true) :
    SentinelDiag.redundantSentinel ∈
      (walkArmBody okTy false false (.sentinel sid ty false inner)).1 := by
  simp [walkArmBody, hdisj]
/--
info: 'ZedVerify.SentinelRestitutionSound.redundant_sentinel_emitted' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.redundant_sentinel_emitted

/-- Theorem 9 (Whole-Conditional `@sentinel` Coverage): Wrapping any conditional/block arm
    in `@sentinel` covers all nested overlapping leaves (zero `W_SILENT_SENTINEL`). -/
theorem whole_sentinel_covers_all_leaves (okTy ty : Ty) (sid : Nat) (dead : Bool) (inner : ArmExpr) :
    SentinelDiag.silentSentinel ∉
      (walkArmBody okTy false false (.sentinel sid ty dead inner)).1 := by
  rw [walkArmBody_silent_iff]
  have hcov : ∀ (e : ArmExpr), ¬ hasLiveUncoveredOverlap okTy true e := by
    intro e
    induction e with
    | leaf _ _ _ => simp [hasLiveUncoveredOverlap]
    | sentinel _ _ _ _ ih => exact ih
    | otherAnnot _ _ ih => simpa [hasLiveUncoveredOverlap] using ih
    | ifBranch _ _ _ _ iht ihe =>
        simp only [hasLiveUncoveredOverlap, Bool.true_or, not_or]; exact ⟨iht, ihe⟩
    | blockTail _ _ ih => simpa [hasLiveUncoveredOverlap] using ih
  exact hcov inner
/--
info: 'ZedVerify.SentinelRestitutionSound.whole_sentinel_covers_all_leaves' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.whole_sentinel_covers_all_leaves

/-! ## Section 3: Degenerate Identity-Unwrap `match` Anti-Bypass & Placement Tracker -/

/-- Kind of a reachable `match` arm for `check_match_sentinel`. -/
inductive MatchArmKind where
  | identityPassthrough
  | failureAtom (body : ArmExpr)
  | transforming
  deriving DecidableEq, Repr

/-- Classifies whether a `match` over `scrutTy` is a degenerate identity-unwrap `match`
    (non-empty `okTy`, non-empty failure atoms, exactly 1 unguarded `x -> x` arm, and
    >=1 failure-atom arm, with no transforming arms). -/
def isDegenerateMatch (scrutTy : Ty) (arms : List MatchArmKind) : Bool :=
  let okTy := scrutTy.withoutAtoms
  let failAtoms := scrutTy.extractAtoms
  if okTy.isNever || failAtoms.isNever then false
  else
    let idCount := arms.count .identityPassthrough
    let hasTransform := arms.any (fun a => a == .transforming)
    let hasFail := arms.any (fun a => match a with | .failureAtom _ => true | _ => false)
    idCount == 1 && !hasTransform && hasFail

/-- Runs `walkArmBody` over all failure arms of a degenerate identity-unwrap `match`. -/
def checkMatchSentinel (scrutTy : Ty) (arms : List MatchArmKind) : List SentinelDiag × List Nat :=
  if isDegenerateMatch scrutTy arms then
    let okTy := scrutTy.withoutAtoms
    arms.foldl (fun (accD, accL) arm =>
      match arm with
      | .failureAtom body =>
          let (d, l) := walkArmBody okTy false false body
          (accD ++ d, accL ++ l)
      | _ => (accD, accL)) ([], [])
  else ([], [])

/-- Mirrors `SentinelTracker::emit_misplaced`: every seen `@sentinel` site ID not in
    `legalSites` emits hard error `E_MISPLACED_SENTINEL`. -/
def emitMisplaced (seen legalSites : List Nat) : List (Nat × SentinelDiag) :=
  seen.filterMap (fun sid => if legalSites.contains sid then none else some (sid, .misplacedSentinel))

/-- Theorem 10 (Degenerate `match` Anti-Bypass Soundness): On a 2-arm degenerate unwrap
    `match scrut { #err -> body, x -> x }` (in either arm order), `checkMatchSentinel` emits
    the exact same diagnostics as `else #err -> body`. -/
theorem degenerate_match_equiv_else (scrutTy : Ty) (body : ArmExpr)
    (hOk : scrutTy.withoutAtoms.isNever = false)
    (hFail : scrutTy.extractAtoms.isNever = false) :
    checkMatchSentinel scrutTy [.failureAtom body, .identityPassthrough] =
      walkArmBody scrutTy.withoutAtoms false false body ∧
    checkMatchSentinel scrutTy [.identityPassthrough, .failureAtom body] =
      walkArmBody scrutTy.withoutAtoms false false body := by
  have hdeg1 : isDegenerateMatch scrutTy [.failureAtom body, .identityPassthrough] = true := by
    simp [isDegenerateMatch, hOk, hFail]
  have hdeg2 : isDegenerateMatch scrutTy [.identityPassthrough, .failureAtom body] = true := by
    simp [isDegenerateMatch, hOk, hFail]
  simp [checkMatchSentinel, hdeg1, hdeg2]
/--
info: 'ZedVerify.SentinelRestitutionSound.degenerate_match_equiv_else' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.SentinelRestitutionSound.degenerate_match_equiv_else

/-- Theorem 11 (Non-Degenerate `match` Exclusion): Any `match` with a transforming arm
    (`v -> v + 1`) is never classified as degenerate and emits zero sentinel warnings. -/
theorem transforming_match_not_degenerate (scrutTy : Ty) (arms : List MatchArmKind)
    (ht : MatchArmKind.transforming ∈ arms) :
    isDegenerateMatch scrutTy arms = false ∧ checkMatchSentinel scrutTy arms = ([], []) := by
  have hany : arms.any (fun a => a == .transforming) = true :=
    List.any_eq_true.mpr ⟨.transforming, ht, by decide⟩
  have hdeg : isDegenerateMatch scrutTy arms = false := by
    dsimp only [isDegenerateMatch]
    split
    · rfl
    · simp [hany]
  exact ⟨hdeg, by simp [checkMatchSentinel, hdeg]⟩
/--
info: 'ZedVerify.SentinelRestitutionSound.transforming_match_not_degenerate' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.transforming_match_not_degenerate

/-- Theorem 12 (Fail-Closed Placement Soundness): A `@sentinel` site `sid ∈ seen` emits
    `E_MISPLACED_SENTINEL` if and only if `sid` is NOT in `legalSites`. -/
theorem misplaced_sentinel_iff_not_legal (seen legalSites : List Nat) (sid : Nat) :
    (sid, SentinelDiag.misplacedSentinel) ∈ emitMisplaced seen legalSites ↔
      sid ∈ seen ∧ legalSites.contains sid = false := by
  unfold emitMisplaced
  simp only [List.mem_filterMap, List.contains_iff_mem]
  constructor
  · rintro ⟨x, hx, hres⟩
    by_cases hmem : x ∈ legalSites
    · simp [hmem] at hres
    · simp only [hmem, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at hres
      exact ⟨hres.1 ▸ hx, hres.1 ▸ decide_eq_false hmem⟩
  · rintro ⟨hmem, hnot⟩
    have hnotm : sid ∉ legalSites := fun h => by
      have hc : legalSites.contains sid = true := List.contains_iff_mem.mpr h
      rw [hnot] at hc; cases hc
    exact ⟨sid, hmem, by simp [hnotm]⟩
/--
info: 'ZedVerify.SentinelRestitutionSound.misplaced_sentinel_iff_not_legal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.SentinelRestitutionSound.misplaced_sentinel_iff_not_legal

/-! ## Section 4: Integration with `OutcomeDisjointRestitution` (RC=1 Reuse + Ownership) -/

/-- Heap slot ownership state mirroring `ZedVerify.OutcomeDisjointRestitution.SlotState`. -/
inductive RcSlot where
  | live (val : Nat) (rc : Nat)
  | freed
  | corrupted
  deriving DecidableEq, Repr

/-- Runtime result of a fallible collection mutator (`Ok(v')` or `Err(tag)`). -/
inductive MutOutcome where
  | ok (newVal : Nat)
  | err (tag : Nat)
  deriving DecidableEq, Repr

/-- Static outcome summary mirroring `ZedVerify.OutcomeDisjointRestitution.OutcomeSummary`. -/
structure MutSummary where
  possibleAtoms    : List Nat
  mayReturnUnknown : Bool
  deriving DecidableEq, Repr

/-- Outcome-disjoint restitution gate for default arms. -/
def canRestitute (s : MutSummary) (covered untouched : List Nat) : Bool :=
  !s.mayReturnUnknown &&
  s.possibleAtoms.all (fun t => covered.contains t || untouched.contains t)

/-- Executes a uniquely-owned (`rc = 1`) fallible mutator (`xs.set(i, v)`). -/
def execMut (untouched : List Nat) (slot : RcSlot) (out : MutOutcome) : RcSlot :=
  match slot, out with
  | .live _ 1, .ok v' => .live v' 1
  | .live v 1, .err tag => if untouched.contains tag then .live v 1 else .freed
  | _, _ => .corrupted

/-- Ownership restitution on error arm (`rc >= 1` required; restituting `freed` = UAF). -/
def restitute (slot : RcSlot) : RcSlot :=
  match slot with
  | .live v rc => if rc ≥ 1 then .live v rc else .corrupted
  | .freed => .corrupted
  | .corrupted => .corrupted

/-- Error-arm handling strategy: either `@sentinel` in-domain fallback returning restituted
    `xs`, or disjoint domain-atom rewrite (`#invalidIndex`) dropping `xs` cleanly. -/
inductive ElseFallbackMode where
  | sentinelRestituteXs (siteId : Nat) (okTy : Ty)
  | disjointAtomRewrite (atomTag : Nat) (okTy : Ty)
  deriving DecidableEq, Repr

/-- Combined execution returning `(resultingSlot, returnedVal, emittedLintDiags)`. -/
def execElseWithDiscipline
    (untouched : List Nat) (v : Nat) (out : MutOutcome) (mode : ElseFallbackMode) :
    RcSlot × Val × List SentinelDiag :=
  let post := execMut untouched (.live v 1) out
  match out, mode with
  | .ok v', _ => (post, .handle v', [])
  | .err _, .sentinelRestituteXs sid okTy =>
      let arm := ArmExpr.sentinel sid okTy false (.leaf okTy false (.handle v))
      let (diags, _) := walkArmBody okTy false false arm
      (restitute post, evalErased (eraseSentinel arm), diags)
  | .err _, .disjointAtomRewrite tag okTy =>
      let arm := ArmExpr.leaf (Ty.atom tag) false (.atom tag)
      let (diags, _) := walkArmBody okTy false false arm
      -- Disjoint domain-atom rewrite does not return `xs`, so a live untouched slot is dropped once.
      let finalSlot := match post with
        | .live _ 1 => RcSlot.freed
        | other => other
      (finalSlot, evalErased (eraseSentinel arm), diags)

/-- Theorem 13 (`@sentinel xs` Restitution Soundness): For `xs.set(i, v) else #outOfBounds -> @sentinel xs`
    with non-atom collection type `okTy` (`okTy.nonAtomCarriers ≠ 0`) and untouched error tag:
    1. On `Ok(v')`: in-place reuse keeps `live v' 1` with 0 copies and 0 lint warnings.
    2. On `Err(tag)` (`tag ∈ untouched`): `@sentinel` erases with zero runtime cost, restitutes
       exact `live v 1` (no UAF, no leak), returns `.handle v`, and emits 0 lint warnings. -/
theorem sentinel_restitute_xs_sound
    (untouched : List Nat) (v v' tag sid : Nat) (okTy : Ty)
    (hNonAtom : okTy.nonAtomCarriers ≠ 0)
    (hunt : untouched.contains tag = true) :
    execElseWithDiscipline untouched v (.ok v') (.sentinelRestituteXs sid okTy) =
      (.live v' 1, .handle v', []) ∧
    execElseWithDiscipline untouched v (.err tag) (.sentinelRestituteXs sid okTy) =
      (.live v 1, .handle v, []) := by
  have hNotAtom : isDisjointFailureAtom okTy okTy = false := by
    simp [isDisjointFailureAtom, Ty.isPureAtom, beq_false_of_ne hNonAtom]
  have hmem : tag ∈ untouched := List.contains_iff_mem.mp hunt
  refine ⟨rfl, ?_⟩
  simp [execElseWithDiscipline, execMut, hmem, restitute, eraseSentinel, evalErased,
    walkArmBody, hNotAtom]
/--
info: 'ZedVerify.SentinelRestitutionSound.sentinel_restitute_xs_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.SentinelRestitutionSound.sentinel_restitute_xs_sound

/-- Theorem 14 (Disjoint Domain-Atom Rewrite Ownership & Lint Soundness): For
    `xs.set(i, v) else #outOfBounds -> #invalidIndex` where `tag` is disjoint from `okTy`:
    1. On `Ok(v')`: in-place reuse keeps `live v' 1` with 0 warnings.
    2. On `Err(errTag)`: `xs` is cleanly freed (`RcSlot.freed`, 0 leaks, no UAF), `.atom atomTag`
       is returned outside `okTy`, and 0 lint warnings are emitted without needing `@sentinel`. -/
theorem disjoint_atom_rewrite_ownership_sound
    (untouched : List Nat) (v v' errTag atomTag : Nat) (okTy : Ty)
    (hFresh : okTy.atoms.contains atomTag = false) :
    execElseWithDiscipline untouched v (.ok v') (.disjointAtomRewrite atomTag okTy) =
      (.live v' 1, .handle v', []) ∧
    execElseWithDiscipline untouched v (.err errTag) (.disjointAtomRewrite atomTag okTy) =
      (.freed, .atom atomTag, []) := by
  have hNotMem : atomTag ∉ okTy.atoms := by
    intro hm
    have hc : okTy.atoms.contains atomTag = true := List.contains_iff_mem.mpr hm
    rw [hFresh] at hc; cases hc
  have hDisj : isDisjointFailureAtom (Ty.atom atomTag) okTy = true := by
    simp [isDisjointFailureAtom, Ty.isPureAtom, Ty.isNever, Ty.atom, atomsDisjoint, hNotMem]
  have hNoOv : leafOverlapsOk (Ty.atom atomTag) okTy = false := by
    simp [leafOverlapsOk, hDisj]
  refine ⟨rfl, ?_⟩
  by_cases hmem : errTag ∈ untouched <;>
    simp [execElseWithDiscipline, execMut, hmem, eraseSentinel, evalErased, walkArmBody, hNoOv]
/--
info: 'ZedVerify.SentinelRestitutionSound.disjoint_atom_rewrite_ownership_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.SentinelRestitutionSound.disjoint_atom_rewrite_ownership_sound

/-! ## Section 5: Fail-Closed Negative Controls -/

/-- Negative Control 1: Refined in-domain literal `[10..=30]` with unannotated `-1`
    is set-disjoint (`tySetDisjoint = true`) yet shares the `int` carrier, so
    `walkArmBody` fails closed with `W_SILENT_SENTINEL`. -/
theorem neg_refined_same_carrier_silent_sentinel :
    let okTy := Ty.intRange 10 30
    let leafTy := Ty.intRange (-1) (-1)
    tySetDisjoint leafTy okTy = true ∧
    shareNonAtomCarrier leafTy okTy = true ∧
    leafOverlapsOk leafTy okTy = true ∧
    (walkArmBody okTy false false (.leaf leafTy false (.int (-1)))).1 = [.silentSentinel] := by
  decide
/--
info: 'ZedVerify.SentinelRestitutionSound.neg_refined_same_carrier_silent_sentinel' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.neg_refined_same_carrier_silent_sentinel

/-- Negative Control 2: Half-annotated conditional `if c then @sentinel -1 else 999`
    catches the single uncovered overlapping branch with `W_SILENT_SENTINEL`. -/
theorem neg_half_annotated_if_catches_uncovered_branch :
    let arm := ArmExpr.ifBranch false false
      (.sentinel 1 Ty.intTy false (.leaf Ty.intTy false (.int (-1))))
      (.leaf Ty.intTy false (.int 999))
    (walkArmBody Ty.intTy false false arm).1 = [.silentSentinel] := by
  decide
/--
info: 'ZedVerify.SentinelRestitutionSound.neg_half_annotated_if_catches_uncovered_branch' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.neg_half_annotated_if_catches_uncovered_branch

/-- Negative Control 3: Applying `@sentinel` to a disjoint domain failure atom `#userNotFound`
    triggers `W_REDUNDANT_SENTINEL`. -/
theorem neg_redundant_sentinel_on_disjoint_atom :
    let arm := ArmExpr.sentinel 7 (Ty.atom 42) false (.leaf (Ty.atom 42) false (.atom 42))
    (walkArmBody Ty.intTy false false arm).1 = [.redundantSentinel] := by
  decide
/--
info: 'ZedVerify.SentinelRestitutionSound.neg_redundant_sentinel_on_disjoint_atom' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.neg_redundant_sentinel_on_disjoint_atom

/-- Negative Control 4: Placing `@sentinel` outside any legal failure-handler position
    triggers hard error `E_MISPLACED_SENTINEL`. -/
theorem neg_misplaced_sentinel_hard_error :
    emitMisplaced [10, 20] [10] = [(20, .misplacedSentinel)] := by
  decide
/--
info: 'ZedVerify.SentinelRestitutionSound.neg_misplaced_sentinel_hard_error' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.neg_misplaced_sentinel_hard_error

/-- Negative Control 5: Degenerate identity-unwrap `match xs[i] { #outOfBounds -> -1, x -> x }`
    cannot bypass `W_SILENT_SENTINEL`, whereas transforming `match` emits `[]`. -/
theorem neg_degenerate_match_catches_bypass :
    let scrut := Ty.union Ty.intTy (Ty.atom 1)
    let badBody := ArmExpr.leaf Ty.intTy false (.int (-1))
    (checkMatchSentinel scrut [.failureAtom badBody, .identityPassthrough]).1 = [.silentSentinel] ∧
    (checkMatchSentinel scrut [.failureAtom badBody, .transforming]).1 = [] := by
  decide
/--
info: 'ZedVerify.SentinelRestitutionSound.neg_degenerate_match_catches_bypass' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.neg_degenerate_match_catches_bypass

/-- Negative Control 6: Attempting `@sentinel` restitution on a consuming (non-untouched)
    error tag corrupts the freed slot (UAF); `canRestitute` rejects it fail-closed. -/
theorem neg_sentinel_restitute_consuming_tag_uaf :
    let s : MutSummary := { possibleAtoms := [1, 2], mayReturnUnknown := false }
    let untouched : List Nat := [1]
    canRestitute s [1] untouched = false ∧
    (execElseWithDiscipline untouched 77 (.err 2) (.sentinelRestituteXs 3 Ty.arrTy)).1 =
      .corrupted := by
  decide
/--
info: 'ZedVerify.SentinelRestitutionSound.neg_sentinel_restitute_consuming_tag_uaf' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.SentinelRestitutionSound.neg_sentinel_restitute_consuming_tag_uaf

end ZedVerify.SentinelRestitutionSound
