/-
  CLAUDE S53 Tagged-Union Unwrap Guard & Exhaustive Tag-Check Soundness
  (`verify/lean/Stage1TaggedUnionUnwrapExhaustiveSound.lean`).

  Models:
  1. Stage 1 tagged-union ABI (`TaggedUnion = { tag : Nat, payloadPtr : Ptr }`):
     `tag == 0` carries a valid live heap payload pointer (`Ptr.valid addr`);
     non-zero failure atoms (`#outOfBounds` -> 1, `#divByZero` -> 2, `#notFound` -> 3,
     `#custom k` -> k + 4) carry a `NULL` payload pointer (`Ptr.null`).
  2. Trace- and fault-instrumented operational semantics (`execTrace` / `exec`) for lowered
     unwrap & tag-dispatch IR (`UnwrapProg`), separating clean results (`okVal`, `failTag`,
     `trap`) from memory-safety faults (`nullDerefFault`, `danglingDerefFault`).
  3. Path-sensitive static tag-guard verifier (`verifyGuarded`) tracking `TagKnowledge`,
     proving every payload dereference is strictly preceded by a `tag == 0` check and no
     `NULL` or dangling payload dereference is reachable on `#outOfBounds`, `#divByZero`,
     `#notFound`, or any well-formed tagged union.
  4. Exhaustive tag-check dispatch (`ExhaustiveMatch`), multi-step chained unwrap pipelines,
     S53 guard-elision soundness, and negative counterexample/rejection theorems.

  Standalone zero-trust Lean 4.36 proof (pure Lean 4 core + `Init`, zero external imports,
  standard core axioms only).
-/

namespace ZedVerify.Stage1TaggedUnionUnwrapExhaustiveSound

/-! === PART 1: FAILURE ATOMS, TAGGED-UNION ABI, AND WELL-FORMEDNESS === -/

/-- Stage 1 runtime failure atoms carried by non-zero union tags. -/
inductive FailAtom where
  | outOfBounds
  | divByZero
  | notFound
  | custom (code : Nat)
  deriving DecidableEq, Repr

namespace FailAtom

/-- Canonical non-zero ABI tag encoding (`0` is strictly reserved for valid payloads). -/
def toTag : FailAtom → Nat
  | .outOfBounds => 1
  | .divByZero   => 2
  | .notFound    => 3
  | .custom code => code + 4

/-- Core Stage 1 failure atoms targeted by S53 unwrap safety. -/
def coreAtoms : List FailAtom :=
  [.outOfBounds, .divByZero, .notFound]

/-- Theorem 1: Every failure atom encodes to a strictly non-zero tag. -/
theorem toTag_ne_zero (a : FailAtom) : a.toTag ≠ 0 := by
  cases a with
  | outOfBounds => decide
  | divByZero => decide
  | notFound => decide
  | custom code => simp [toTag]

/-- Theorem 2: Distinct failure atoms never collide on ABI tags. -/
theorem toTag_injective {a b : FailAtom} (h : a.toTag = b.toTag) : a = b := by
  cases a <;> cases b <;> simp [toTag] at h
  all_goals first | rfl | omega | (subst h; rfl)

end FailAtom

/-- Low-level payload pointer in a Stage 1 tagged union struct. -/
inductive Ptr where
  | null
  | valid (addr : Nat)
  deriving DecidableEq, Repr

/-- Heap mapping valid payload addresses to scalar `Int` payloads. -/
abbrev Heap := Nat → Option Int

/-- Stage 1 runtime tagged-union representation `{ tag : Nat, payloadPtr : Ptr }`. -/
structure TaggedUnion where
  tag        : Nat
  payloadPtr : Ptr
  deriving DecidableEq, Repr

namespace TaggedUnion

/-- Construct a valid payload tagged union (`tag == 0`, live pointer). -/
def ok (addr : Nat) : TaggedUnion :=
  { tag := 0, payloadPtr := .valid addr }

/-- Construct a failure-atom tagged union (`tag != 0`, `NULL` payload pointer). -/
def fail (a : FailAtom) : TaggedUnion :=
  { tag := a.toTag, payloadPtr := .null }

/-- Well-formedness invariant of the Stage 1 tagged-union ABI relative to heap `h`:
    `tag == 0` implies a live non-null payload pointer; `tag != 0` implies `Ptr.null`. -/
def WellFormed (h : Heap) (u : TaggedUnion) : Prop :=
  if u.tag = 0 then
    ∃ addr v, u.payloadPtr = .valid addr ∧ h addr = some v
  else
    u.payloadPtr = .null

/-- Theorem 3: A valid payload union at a live heap address is well-formed. -/
theorem wellFormed_ok {h : Heap} {addr : Nat} {v : Int} (hlive : h addr = some v) :
    WellFormed h (ok addr) := by
  simp [WellFormed, ok]
  exact ⟨v, hlive⟩

/-- Theorem 4: Every failure-atom tagged union is well-formed in any heap. -/
theorem wellFormed_fail (h : Heap) (a : FailAtom) :
    WellFormed h (fail a) := by
  simp [WellFormed, fail, FailAtom.toTag_ne_zero a]

/-- Theorem 5: Any well-formed tagged union with a non-zero tag has a `NULL` payload pointer. -/
theorem wellFormed_nonzero_ptr_null {h : Heap} {u : TaggedUnion}
    (hwf : WellFormed h u) (hne : u.tag ≠ 0) :
    u.payloadPtr = .null := by
  simp [WellFormed, hne] at hwf
  exact hwf

/-- Theorem 6: Any well-formed tagged union with `tag == 0` has a live non-null payload. -/
theorem wellFormed_zero_live {h : Heap} {u : TaggedUnion}
    (hwf : WellFormed h u) (hz : u.tag = 0) :
    ∃ addr v, u.payloadPtr = .valid addr ∧ h addr = some v := by
  simp [WellFormed, hz] at hwf
  rcases hwf with ⟨addr, hptr, v, hlive⟩
  exact ⟨addr, v, hptr, hlive⟩

end TaggedUnion

/-! === PART 2: UNWRAP IR, EXECUTION TRACES, AND FAULT-INSTRUMENTED SEMANTICS === -/

/-- Lowered Stage 1 IR for tagged-union unwrap and tag-dispatch sequences. -/
inductive UnwrapProg where
  | derefPayload
  | checkTagEqZero (onOk : UnwrapProg) (onFail : UnwrapProg)
  | checkTagEq     (expected : Nat) (onMatch : UnwrapProg) (onMiss : UnwrapProg)
  | propagateTag
  | fallbackVal    (v : Int)
  | trapTagMismatch
  deriving DecidableEq, Repr

/-- Execution trace events recording every tag check and payload dereference. -/
inductive TraceStep where
  | checkTagZero (observedTag : Nat)
  | checkTag     (expected : Nat) (observedTag : Nat)
  | deref        (ptr : Ptr)
  | retOk        (v : Int)
  | retFail      (tag : Nat)
  | retTrap      (tag : Nat)
  deriving DecidableEq, Repr

/-- Fault-instrumented result of executing an `UnwrapProg`. -/
inductive ExecResult where
  | okVal              (v : Int)
  | failTag            (tag : Nat)
  | trap               (tag : Nat)
  | nullDerefFault
  | danglingDerefFault
  deriving DecidableEq, Repr

namespace ExecResult

/-- A result is memory-safe (`isClean`) iff no NULL or dangling dereference occurred. -/
def isClean : ExecResult → Bool
  | .okVal _            => true
  | .failTag _          => true
  | .trap _             => true
  | .nullDerefFault     => false
  | .danglingDerefFault => false

end ExecResult

/-- Trace- and fault-instrumented operational semantics for `UnwrapProg`. -/
def execTrace (h : Heap) (u : TaggedUnion) : UnwrapProg → List TraceStep × ExecResult
  | .derefPayload =>
    match u.payloadPtr with
    | .null => ([.deref .null], .nullDerefFault)
    | .valid addr =>
      match h addr with
      | some v => ([.deref (.valid addr), .retOk v], .okVal v)
      | none   => ([.deref (.valid addr)], .danglingDerefFault)
  | .checkTagEqZero onOk onFail =>
    let res := if u.tag == 0 then execTrace h u onOk else execTrace h u onFail
    (.checkTagZero u.tag :: res.1, res.2)
  | .checkTagEq expected onMatch onMiss =>
    let res := if u.tag == expected then execTrace h u onMatch else execTrace h u onMiss
    (.checkTag expected u.tag :: res.1, res.2)
  | .propagateTag =>
    ([.retFail u.tag], .failTag u.tag)
  | .fallbackVal v =>
    ([.retOk v], .okVal v)
  | .trapTagMismatch =>
    ([.retTrap u.tag], .trap u.tag)

/-- Result-only projection of `execTrace`. -/
def exec (h : Heap) (u : TaggedUnion) (p : UnwrapProg) : ExecResult :=
  (execTrace h u p).2

/-- Trace-only projection of `execTrace`. -/
def traceOf (h : Heap) (u : TaggedUnion) (p : UnwrapProg) : List TraceStep :=
  (execTrace h u p).1

/-- Predicate: a trace step is a payload dereference. -/
def TraceStep.isDeref : TraceStep → Bool
  | .deref _ => true
  | _        => false

/-- Predicate: a trace step is an explicit check verifying `tag == 0` succeeded. -/
def TraceStep.isTagZeroPass : TraceStep → Bool
  | .checkTagZero 0 => true
  | .checkTag 0 0   => true
  | _               => false

/-- Predicate: a trace contains zero payload dereferences. -/
def noDerefInTrace (tr : List TraceStep) : Prop :=
  ∀ s ∈ tr, s.isDeref = false

/-- Predicate: every `TraceStep.deref` in `tr` is strictly preceded by a `tag == 0` check
    observing `0`. -/
def everyDerefGuardedByZeroCheck : List TraceStep → Prop
  | [] => True
  | s :: rest =>
    if s.isTagZeroPass then True
    else s.isDeref = false ∧ everyDerefGuardedByZeroCheck rest

/-- Theorem 7: A trace with no dereferences vacuously satisfies `everyDerefGuardedByZeroCheck`. -/
theorem noDeref_implies_everyDerefGuarded :
    ∀ {tr : List TraceStep}, noDerefInTrace tr → everyDerefGuardedByZeroCheck tr
  | [], _ => trivial
  | s :: rest, hnd => by
    unfold everyDerefGuardedByZeroCheck
    by_cases hp : s.isTagZeroPass = true
    · simp [hp]
    · simp [hp]
      refine ⟨hnd s (List.Mem.head rest), ?_⟩
      exact noDeref_implies_everyDerefGuarded (fun x hx => hnd x (List.Mem.tail s hx))

/-! === PART 3: STATIC TAG-GUARD VERIFIER (`TagKnowledge` & `verifyGuarded`) === -/

/-- Path-sensitive static knowledge about `u.tag` along a control-flow branch. -/
inductive TagKnowledge where
  | unknown
  | knownZero
  | knownNonZero
  | knownTag (k : Nat)
  deriving DecidableEq, Repr

namespace TagKnowledge

/-- Semantic meaning of `TagKnowledge` on a runtime tag `t`. -/
def holds : TagKnowledge → Nat → Prop
  | .unknown,      _ => True
  | .knownZero,    t => t = 0
  | .knownNonZero, t => t ≠ 0
  | .knownTag k,   t => t = k

/-- Decidable check: does `tk` statically guarantee `tag == 0`? -/
def provesZero : TagKnowledge → Bool
  | .knownZero  => true
  | .knownTag 0 => true
  | _           => false

/-- Theorem 8: `provesZero` is sound with respect to `TagKnowledge.holds`. -/
theorem provesZero_sound {tk : TagKnowledge} {t : Nat}
    (hp : tk.provesZero = true) (hh : tk.holds t) : t = 0 := by
  cases tk with
  | unknown => simp [provesZero] at hp
  | knownZero => exact hh
  | knownNonZero => simp [provesZero] at hp
  | knownTag k =>
    cases k with
    | zero => exact hh
    | succ _ => simp [provesZero] at hp

end TagKnowledge

/-- Static tag-guard verifier for `UnwrapProg`.
    Requires `tk.provesZero = true` before any `derefPayload`. -/
def verifyGuarded (tk : TagKnowledge) : UnwrapProg → Bool
  | .derefPayload => tk.provesZero
  | .checkTagEqZero onOk onFail =>
    verifyGuarded .knownZero onOk && verifyGuarded .knownNonZero onFail
  | .checkTagEq expected onMatch onMiss =>
    let missTk := if expected == 0 then .knownNonZero else tk
    verifyGuarded (.knownTag expected) onMatch && verifyGuarded missTk onMiss
  | .propagateTag => true
  | .fallbackVal _ => true
  | .trapTagMismatch => true

/-! === PART 4: CORE SOUNDNESS THEOREMS (GUARD, TRACE ORDER, NO-NULL-DEREF) === -/

/-- Theorem 9 (Memory-Safety / Fault-Freedom Soundness):
    Any statically verified unwrap program executed on a well-formed tagged union under
    valid `TagKnowledge` produces a clean result (no NULL or dangling dereference). -/
theorem verifyGuarded_sound_clean {h : Heap} {u : TaggedUnion} (tk : TagKnowledge)
    {p : UnwrapProg}
    (hwf : TaggedUnion.WellFormed h u)
    (htk : tk.holds u.tag)
    (hver : verifyGuarded tk p = true) :
    (exec h u p).isClean = true := by
  induction p generalizing tk with
  | derefPayload =>
    have hz : u.tag = 0 := TagKnowledge.provesZero_sound hver htk
    rcases TaggedUnion.wellFormed_zero_live hwf hz with ⟨addr, v, hptr, hlive⟩
    simp [exec, execTrace, hptr, hlive, ExecResult.isClean]
  | checkTagEqZero onOk onFail ihOk ihFail =>
    simp [verifyGuarded, Bool.and_eq_true] at hver
    rcases hver with ⟨hOk, hFail⟩
    unfold exec execTrace
    by_cases hz : u.tag = 0
    · simp [hz]; exact ihOk .knownZero hz hOk
    · simp [hz]; exact ihFail .knownNonZero hz hFail
  | checkTagEq expected onMatch onMiss ihMatch ihMiss =>
    simp [verifyGuarded, Bool.and_eq_true] at hver
    rcases hver with ⟨hMatch, hMiss⟩
    unfold exec execTrace
    by_cases heq : u.tag = expected
    · simp [heq]; exact ihMatch (.knownTag expected) heq hMatch
    · simp [heq]
      by_cases hexp : expected = 0
      · subst hexp; simp at hMiss; exact ihMiss .knownNonZero heq hMiss
      · simp [hexp] at hMiss; exact ihMiss tk htk hMiss
  | propagateTag => simp [exec, execTrace, ExecResult.isClean]
  | fallbackVal _ => simp [exec, execTrace, ExecResult.isClean]
  | trapTagMismatch => simp [exec, execTrace, ExecResult.isClean]

/-- Theorem 10 (No NULL Payload Dereference):
    No verified unwrap program can ever trigger `ExecResult.nullDerefFault`. -/
theorem verifyGuarded_no_null_deref {h : Heap} {u : TaggedUnion} {p : UnwrapProg}
    (hwf : TaggedUnion.WellFormed h u)
    (hver : verifyGuarded .unknown p = true) :
    exec h u p ≠ .nullDerefFault := by
  have hclean := verifyGuarded_sound_clean .unknown hwf trivial hver
  intro hcontra; rw [hcontra] at hclean; simp [ExecResult.isClean] at hclean

/-- Theorem 11 (No Dangling Payload Dereference):
    No verified unwrap program can ever trigger `ExecResult.danglingDerefFault`. -/
theorem verifyGuarded_no_dangling_deref {h : Heap} {u : TaggedUnion} {p : UnwrapProg}
    (hwf : TaggedUnion.WellFormed h u)
    (hver : verifyGuarded .unknown p = true) :
    exec h u p ≠ .danglingDerefFault := by
  have hclean := verifyGuarded_sound_clean .unknown hwf trivial hver
  intro hcontra; rw [hcontra] at hclean; simp [ExecResult.isClean] at hclean

/-- Helper: When `tk.provesZero = false` and `tk.holds u.tag`, a verified program strictly
    checks `tag == 0` before any `TraceStep.deref`. -/
theorem verifyGuarded_trace_order_aux {h : Heap} {u : TaggedUnion} (tk : TagKnowledge)
    {p : UnwrapProg}
    (htk : tk.holds u.tag)
    (hnotz : tk.provesZero = false)
    (hver : verifyGuarded tk p = true) :
    everyDerefGuardedByZeroCheck (traceOf h u p) := by
  induction p generalizing tk with
  | derefPayload => simp [verifyGuarded, hnotz] at hver
  | checkTagEqZero onOk onFail ihOk ihFail =>
    simp [verifyGuarded, Bool.and_eq_true] at hver
    rcases hver with ⟨_, hFail⟩
    unfold traceOf execTrace
    by_cases hz : u.tag = 0
    · simp [hz, everyDerefGuardedByZeroCheck, TraceStep.isTagZeroPass]
    · simp [hz, everyDerefGuardedByZeroCheck, TraceStep.isTagZeroPass, TraceStep.isDeref]
      exact ihFail .knownNonZero hz rfl hFail
  | checkTagEq expected onMatch onMiss ihMatch ihMiss =>
    simp [verifyGuarded, Bool.and_eq_true] at hver
    rcases hver with ⟨hMatch, hMiss⟩
    unfold traceOf execTrace
    by_cases heq : u.tag = expected
    · by_cases hexp : expected = 0
      · subst hexp; simp [heq, everyDerefGuardedByZeroCheck, TraceStep.isTagZeroPass]
      · simp [heq, hexp, everyDerefGuardedByZeroCheck, TraceStep.isTagZeroPass, TraceStep.isDeref]
        have hpz : (TagKnowledge.knownTag expected).provesZero = false := by
          cases expected with
          | zero => contradiction
          | succ _ => rfl
        exact ihMatch (.knownTag expected) heq hpz hMatch
    · have hpass : (TraceStep.checkTag expected u.tag).isTagZeroPass = false := by
        cases expected with
        | zero =>
          cases ht : u.tag with
          | zero => exact absurd ht heq
          | succ _ => rfl
        | succ _ => rfl
      simp [heq, everyDerefGuardedByZeroCheck, hpass, TraceStep.isDeref]
      by_cases hexp : expected = 0
      · subst hexp; simp at hMiss; exact ihMiss .knownNonZero heq rfl hMiss
      · simp [hexp] at hMiss; exact ihMiss tk htk hnotz hMiss
  | propagateTag =>
    simp [traceOf, execTrace, everyDerefGuardedByZeroCheck, TraceStep.isTagZeroPass, TraceStep.isDeref]
  | fallbackVal _ =>
    simp [traceOf, execTrace, everyDerefGuardedByZeroCheck, TraceStep.isTagZeroPass, TraceStep.isDeref]
  | trapTagMismatch =>
    simp [traceOf, execTrace, everyDerefGuardedByZeroCheck, TraceStep.isTagZeroPass, TraceStep.isDeref]

/-- Theorem 12 (Every Unwrap Checks `tag == 0` Before Payload Dereference):
    For any top-level verified program, every `TraceStep.deref` in its execution trace is
    strictly preceded by a `tag == 0` check observing `0`. -/
theorem every_deref_preceded_by_tag_zero_check {h : Heap} {u : TaggedUnion} {p : UnwrapProg}
    (hver : verifyGuarded .unknown p = true) :
    everyDerefGuardedByZeroCheck (traceOf h u p) :=
  verifyGuarded_trace_order_aux .unknown trivial rfl hver

/-- Helper: If `u.tag ≠ 0` and `tk.holds u.tag`, a verified program never emits
    `TraceStep.deref` anywhere in its trace. -/
theorem verifyGuarded_nonzero_no_deref_aux {h : Heap} {u : TaggedUnion} (tk : TagKnowledge)
    {p : UnwrapProg}
    (hne : u.tag ≠ 0)
    (htk : tk.holds u.tag)
    (hver : verifyGuarded tk p = true) :
    noDerefInTrace (traceOf h u p) := by
  induction p generalizing tk with
  | derefPayload =>
    exact absurd (TagKnowledge.provesZero_sound hver htk) hne
  | checkTagEqZero onOk onFail _ ihFail =>
    simp [verifyGuarded, Bool.and_eq_true] at hver
    rcases hver with ⟨_, hFail⟩
    intro s hs
    simp [traceOf, execTrace, hne] at hs
    rcases hs with rfl | htail
    · rfl
    · exact ihFail .knownNonZero hne hFail s htail
  | checkTagEq expected onMatch onMiss ihMatch ihMiss =>
    simp [verifyGuarded, Bool.and_eq_true] at hver
    rcases hver with ⟨hMatch, hMiss⟩
    intro s hs
    by_cases heq : u.tag = expected
    · simp [traceOf, execTrace, heq] at hs
      rcases hs with rfl | htail
      · rfl
      · exact ihMatch (.knownTag expected) heq hMatch s htail
    · simp [traceOf, execTrace, heq] at hs
      rcases hs with rfl | htail
      · rfl
      · by_cases hexp : expected = 0
        · subst hexp; simp at hMiss; exact ihMiss .knownNonZero hne hMiss s htail
        · simp [hexp] at hMiss; exact ihMiss tk htk hMiss s htail
  | propagateTag => intro s hs; simp [traceOf, execTrace] at hs; subst hs; rfl
  | fallbackVal _ => intro s hs; simp [traceOf, execTrace] at hs; subst hs; rfl
  | trapTagMismatch => intro s hs; simp [traceOf, execTrace] at hs; subst hs; rfl

/-- Theorem 13 (Non-Zero Tags Never Dereference Payload):
    Whenever `u.tag ≠ 0`, any verified unwrap program performs zero payload dereferences. -/
theorem nonzero_tag_never_derefs {h : Heap} {u : TaggedUnion} {p : UnwrapProg}
    (hne : u.tag ≠ 0)
    (hver : verifyGuarded .unknown p = true) :
    noDerefInTrace (traceOf h u p) :=
  verifyGuarded_nonzero_no_deref_aux .unknown hne trivial hver

/-- Theorem 14 (All Failure Atoms: No NULL Dereference & Zero Deref Steps):
    For any failure atom `a`, executing a verified program on `TaggedUnion.fail a`
    never triggers `nullDerefFault` and performs zero payload dereferences. -/
theorem all_fail_atoms_no_null_deref (h : Heap) (a : FailAtom) {p : UnwrapProg}
    (hver : verifyGuarded .unknown p = true) :
    exec h (TaggedUnion.fail a) p ≠ .nullDerefFault ∧
      noDerefInTrace (traceOf h (TaggedUnion.fail a) p) :=
  ⟨verifyGuarded_no_null_deref (TaggedUnion.wellFormed_fail h a) hver,
   nonzero_tag_never_derefs (FailAtom.toTag_ne_zero a) hver⟩

/-- Theorem 15 (`#outOfBounds` No-NULL-Deref):
    No NULL payload dereference is reachable on `#outOfBounds`. -/
theorem outOfBounds_no_null_deref (h : Heap) {p : UnwrapProg}
    (hver : verifyGuarded .unknown p = true) :
    exec h (TaggedUnion.fail .outOfBounds) p ≠ .nullDerefFault ∧
      noDerefInTrace (traceOf h (TaggedUnion.fail .outOfBounds) p) :=
  all_fail_atoms_no_null_deref h .outOfBounds hver

/-- Theorem 16 (`#divByZero` No-NULL-Deref):
    No NULL payload dereference is reachable on `#divByZero`. -/
theorem divByZero_no_null_deref (h : Heap) {p : UnwrapProg}
    (hver : verifyGuarded .unknown p = true) :
    exec h (TaggedUnion.fail .divByZero) p ≠ .nullDerefFault ∧
      noDerefInTrace (traceOf h (TaggedUnion.fail .divByZero) p) :=
  all_fail_atoms_no_null_deref h .divByZero hver

/-- Theorem 17 (`#notFound` No-NULL-Deref):
    No NULL payload dereference is reachable on `#notFound`. -/
theorem notFound_no_null_deref (h : Heap) {p : UnwrapProg}
    (hver : verifyGuarded .unknown p = true) :
    exec h (TaggedUnion.fail .notFound) p ≠ .nullDerefFault ∧
      noDerefInTrace (traceOf h (TaggedUnion.fail .notFound) p) :=
  all_fail_atoms_no_null_deref h .notFound hver

/-! === PART 5: CANONICAL SAFE UNWRAPS & EXHAUSTIVE TAG-CHECK DISPATCH === -/

/-- Canonical safe unwrap with failure-atom propagation (`unwrap?`). -/
def safeUnwrapPropagate : UnwrapProg :=
  .checkTagEqZero .derefPayload .propagateTag

/-- Canonical safe unwrap with fallback scalar value (`unwrap_or d`). -/
def safeUnwrapOrElse (d : Int) : UnwrapProg :=
  .checkTagEqZero .derefPayload (.fallbackVal d)

/-- Theorem 18: `safeUnwrapPropagate` passes static verification, extracts live `ok`
    payloads, and preserves every failure atom tag verbatim without dereferencing. -/
theorem safeUnwrapPropagate_sound (h : Heap) :
    verifyGuarded .unknown safeUnwrapPropagate = true ∧
      (∀ addr v, h addr = some v → exec h (TaggedUnion.ok addr) safeUnwrapPropagate = .okVal v) ∧
      (∀ a : FailAtom, exec h (TaggedUnion.fail a) safeUnwrapPropagate = .failTag a.toTag) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro addr v hlive; simp [exec, execTrace, safeUnwrapPropagate, TaggedUnion.ok, hlive]
  · intro a; simp [exec, execTrace, safeUnwrapPropagate, TaggedUnion.fail, FailAtom.toTag_ne_zero a]

/-- Theorem 19: `safeUnwrapOrElse d` passes static verification, extracts live `ok`
    payloads, and returns `d` on `#outOfBounds`, `#divByZero`, `#notFound`, and all atoms. -/
theorem safeUnwrapOrElse_sound (h : Heap) (d : Int) :
    verifyGuarded .unknown (safeUnwrapOrElse d) = true ∧
      (∀ addr v, h addr = some v → exec h (TaggedUnion.ok addr) (safeUnwrapOrElse d) = .okVal v) ∧
      (∀ a : FailAtom, exec h (TaggedUnion.fail a) (safeUnwrapOrElse d) = .okVal d) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro addr v hlive; simp [exec, execTrace, safeUnwrapOrElse, TaggedUnion.ok, hlive]
  · intro a; simp [exec, execTrace, safeUnwrapOrElse, TaggedUnion.fail, FailAtom.toTag_ne_zero a]

/-- High-level Stage 1 tagged-union match with `okArm`, failure arms, and optional default. -/
structure ExhaustiveMatch where
  okArm      : UnwrapProg
  failArms   : List (FailAtom × UnwrapProg)
  defaultArm : Option UnwrapProg
  deriving DecidableEq, Repr

/-- Check whether `failArms` contains an explicit arm for failure atom `a`. -/
def hasFailArm (a : FailAtom) : List (FailAtom × UnwrapProg) → Bool
  | [] => false
  | (b, _) :: rest => (b == a) || hasFailArm a rest

/-- Static exhaustiveness check for a required set of failure atoms `required`. -/
def isExhaustive (required : List FailAtom) (m : ExhaustiveMatch) : Bool :=
  match m.defaultArm with
  | some _ => true
  | none   => required.all (fun a => hasFailArm a m.failArms)

/-- Lower failure-atom arms into a sequential `checkTagEq` dispatch chain. -/
def lowerFailArms : List (FailAtom × UnwrapProg) → Option UnwrapProg → UnwrapProg
  | [], some defArm => defArm
  | [], none        => .trapTagMismatch
  | (a, body) :: rest, defArm =>
    .checkTagEq a.toTag body (lowerFailArms rest defArm)

/-- Lower an `ExhaustiveMatch` into `UnwrapProg`, always guarding `okArm` with `tag == 0`. -/
def lowerExhaustiveMatch (m : ExhaustiveMatch) : UnwrapProg :=
  .checkTagEqZero m.okArm (lowerFailArms m.failArms m.defaultArm)

/-- All arms in `failArms` and `defaultArm` are guarded under non-zero tag knowledge. -/
def failArmsGuarded (arms : List (FailAtom × UnwrapProg)) (defArm : Option UnwrapProg) : Bool :=
  arms.all (fun ab => verifyGuarded (.knownTag ab.1.toTag) ab.2) &&
    match defArm with
    | some d => verifyGuarded .knownNonZero d
    | none   => true

/-- Helper: `lowerFailArms` passes `verifyGuarded .knownNonZero` whenever all arms are guarded. -/
theorem lowerFailArms_verifyGuarded {arms : List (FailAtom × UnwrapProg)}
    {defArm : Option UnwrapProg}
    (hguard : failArmsGuarded arms defArm = true) :
    verifyGuarded .knownNonZero (lowerFailArms arms defArm) = true := by
  induction arms with
  | nil =>
    cases defArm with
    | none => rfl
    | some d => simp [failArmsGuarded] at hguard; exact hguard
  | cons hd tl ih =>
    rcases hd with ⟨a, body⟩
    simp [failArmsGuarded, Bool.and_eq_true] at hguard
    rcases hguard with ⟨⟨hbody, htl⟩, hdef⟩
    have hne : a.toTag ≠ 0 := FailAtom.toTag_ne_zero a
    simp [lowerFailArms, verifyGuarded, hne, hbody]
    apply ih
    simp [failArmsGuarded, hdef]
    exact htl

/-- Theorem 20 (Exhaustive Match Lowering Guard Soundness):
    Lowering any well-guarded `ExhaustiveMatch` produces a statically verified `UnwrapProg`
    that checks `tag == 0` before any dereference and never causes a NULL dereference. -/
theorem lowerExhaustiveMatch_guarded {m : ExhaustiveMatch}
    (hok : verifyGuarded .knownZero m.okArm = true)
    (hfail : failArmsGuarded m.failArms m.defaultArm = true) :
    verifyGuarded .unknown (lowerExhaustiveMatch m) = true := by
  simp [lowerExhaustiveMatch, verifyGuarded, hok, lowerFailArms_verifyGuarded hfail]

/-- Predicate: execution result is not a tag-mismatch trap. -/
def isNonTrap : ExecResult → Bool
  | .trap _ => false
  | _       => true

/-- Helper: if `hasFailArm a arms = true` and every arm body is non-trapping on `a`, then
    `lowerFailArms arms defArm` does not trap on `TaggedUnion.fail a`. -/
theorem lowerFailArms_covered_no_trap (h : Heap) (a : FailAtom)
    {arms : List (FailAtom × UnwrapProg)} {defArm : Option UnwrapProg}
    (hcov : hasFailArm a arms = true)
    (hnotrap : ∀ b body, (b, body) ∈ arms →
      isNonTrap (exec h (TaggedUnion.fail a) body) = true) :
    isNonTrap (exec h (TaggedUnion.fail a) (lowerFailArms arms defArm)) = true := by
  induction arms with
  | nil => simp [hasFailArm] at hcov
  | cons hd tl ih =>
    rcases hd with ⟨b, body⟩
    unfold lowerFailArms exec execTrace
    by_cases htag : a.toTag = b.toTag
    · have hcond : ((TaggedUnion.fail a).tag == b.toTag) = true := by
        simp [TaggedUnion.fail, htag]
      rw [hcond]; simp only [ite_true]
      exact hnotrap b body (List.Mem.head tl)
    · have hcond : ((TaggedUnion.fail a).tag == b.toTag) = false := by
        simp [TaggedUnion.fail, htag]
      rw [hcond]; simp only [Bool.false_eq_true, ite_false]
      have hne : b ≠ a := fun heq => htag (congrArg FailAtom.toTag heq.symm)
      simp [hasFailArm, hne] at hcov
      exact ih hcov (fun c cbody hmem => hnotrap c cbody (List.Mem.tail (b, body) hmem))

/-- Theorem 21 (Exhaustive Match Completeness on Core Failure Atoms):
    If `isExhaustive FailAtom.coreAtoms m = true` and all failure/default arm bodies are
    non-trapping, then executing `lowerExhaustiveMatch m` on `#outOfBounds`, `#divByZero`,
    or `#notFound` neither traps nor NULL-dereferences. -/
theorem exhaustiveMatch_core_atoms_no_trap (h : Heap) {m : ExhaustiveMatch}
    (hexh : isExhaustive FailAtom.coreAtoms m = true)
    (hok : verifyGuarded .knownZero m.okArm = true)
    (hfail : failArmsGuarded m.failArms m.defaultArm = true)
    (hnotrapArms : ∀ a ∈ FailAtom.coreAtoms, ∀ b body, (b, body) ∈ m.failArms →
      isNonTrap (exec h (TaggedUnion.fail a) body) = true)
    (hnotrapDef : ∀ a ∈ FailAtom.coreAtoms, ∀ d, m.defaultArm = some d →
      isNonTrap (exec h (TaggedUnion.fail a) d) = true) :
    ∀ a ∈ FailAtom.coreAtoms,
      exec h (TaggedUnion.fail a) (lowerExhaustiveMatch m) ≠ .nullDerefFault ∧
      isNonTrap (exec h (TaggedUnion.fail a) (lowerExhaustiveMatch m)) = true := by
  intro a ha
  have hver := lowerExhaustiveMatch_guarded hok hfail
  refine ⟨(all_fail_atoms_no_null_deref h a hver).1, ?_⟩
  unfold lowerExhaustiveMatch exec execTrace
  have hnz : ((TaggedUnion.fail a).tag == 0) = false := by
    simp [TaggedUnion.fail, FailAtom.toTag_ne_zero a]
  rw [hnz]; simp only [Bool.false_eq_true, ite_false]
  cases hdef : m.defaultArm with
  | none =>
    simp [isExhaustive, hdef, List.all_eq_true] at hexh
    exact lowerFailArms_covered_no_trap h a (hexh a ha) (hnotrapArms a ha)
  | some d =>
    have haux : ∀ arms : List (FailAtom × UnwrapProg),
        (∀ b body, (b, body) ∈ arms → isNonTrap (exec h (TaggedUnion.fail a) body) = true) →
        isNonTrap (exec h (TaggedUnion.fail a) (lowerFailArms arms (some d))) = true := by
      intro arms
      induction arms with
      | nil => intro _; exact hnotrapDef a ha d hdef
      | cons hd tl ih =>
        intro hmem
        rcases hd with ⟨b, body⟩
        unfold lowerFailArms exec execTrace
        by_cases htag : a.toTag = b.toTag
        · have hcond : ((TaggedUnion.fail a).tag == b.toTag) = true := by
            simp [TaggedUnion.fail, htag]
          rw [hcond]; simp only [ite_true]
          exact hmem b body (List.Mem.head tl)
        · have hcond : ((TaggedUnion.fail a).tag == b.toTag) = false := by
            simp [TaggedUnion.fail, htag]
          rw [hcond]; simp only [Bool.false_eq_true, ite_false]
          exact ih (fun c cbody hc => hmem c cbody (List.Mem.tail (b, body) hc))
    exact haux m.failArms (hnotrapArms a ha)

/-! === PART 6: MULTI-STEP CHAINED UNWRAP PIPELINES & S53 GUARD-ELISION GATE === -/

/-- A multi-step unwrap pipeline stage: extracts an `ok` scalar and feeds `nextUnion`,
    or short-circuits immediately on any failure atom. -/
structure PipelineStep where
  prog      : UnwrapProg
  nextUnion : Int → TaggedUnion

/-- Execute a pipeline of unwrap stages, short-circuiting on failure, trap, or fault. -/
def execPipeline (h : Heap) : TaggedUnion → List PipelineStep → ExecResult
  | u, [] => exec h u safeUnwrapPropagate
  | u, step :: rest =>
    match exec h u step.prog with
    | .okVal v            => execPipeline h (step.nextUnion v) rest
    | .failTag t          => .failTag t
    | .trap t             => .trap t
    | .nullDerefFault     => .nullDerefFault
    | .danglingDerefFault => .danglingDerefFault

/-- Theorem 22 (Multi-Step Pipeline End-to-End Fault-Freedom):
    If every stage in a pipeline is statically verified (`verifyGuarded .unknown`) and
    every transition produces a well-formed tagged union, then the entire pipeline is
    free of NULL and dangling dereferences. -/
theorem execPipeline_sound_clean (h : Heap) :
    ∀ (steps : List PipelineStep) (u : TaggedUnion),
      TaggedUnion.WellFormed h u →
      (∀ st ∈ steps, verifyGuarded .unknown st.prog = true ∧
        ∀ v, TaggedUnion.WellFormed h (st.nextUnion v)) →
      (execPipeline h u steps).isClean = true
  | [], u, hwf, _ =>
    verifyGuarded_sound_clean .unknown hwf trivial (safeUnwrapPropagate_sound h).1
  | step :: rest, u, hwf, hall => by
    have hstep := hall step (List.Mem.head rest)
    have hclean := verifyGuarded_sound_clean .unknown hwf trivial hstep.1
    unfold execPipeline
    cases hres : exec h u step.prog with
    | okVal v =>
      exact execPipeline_sound_clean h rest (step.nextUnion v) (hstep.2 v)
        (fun st hst => hall st (List.Mem.tail step hst))
    | failTag _ => rfl
    | trap _ => rfl
    | nullDerefFault => rw [hres] at hclean; simp [ExecResult.isClean] at hclean
    | danglingDerefFault => rw [hres] at hclean; simp [ExecResult.isClean] at hclean

/-- Theorem 23 (Pipeline Short-Circuit Preservation on Failure Atoms):
    Starting a pipeline on any failure atom `a` with `safeUnwrapPropagate` immediately
    short-circuits to `.failTag a.toTag` without running later stages. -/
theorem execPipeline_short_circuit_fail (h : Heap) (a : FailAtom)
    (nextU : Int → TaggedUnion) (rest : List PipelineStep) :
    execPipeline h (TaggedUnion.fail a)
      ({ prog := safeUnwrapPropagate, nextUnion := nextU } :: rest) = .failTag a.toTag := by
  have hprop := (safeUnwrapPropagate_sound h).2.2 a
  simp [execPipeline, hprop]

/-- S53 Guard-Elision Proof Witness: a static proof certificate asserting `u.tag = 0`. -/
inductive S53TagProof where
  | provenZero
  | unproven
  deriving DecidableEq, Repr

/-- S53-gated unwrap lowering: elides `tag == 0` ONLY with `S53TagProof.provenZero`. -/
def s53LowerUnwrap : S53TagProof → UnwrapProg
  | .provenZero => .derefPayload
  | .unproven   => safeUnwrapPropagate

/-- Semantic validity of an `S53TagProof` certificate on runtime union `u`. -/
def S53TagProof.valid (u : TaggedUnion) : S53TagProof → Prop
  | .provenZero => u.tag = 0
  | .unproven   => True

/-- Theorem 24 (S53 Guarded vs. Elided Equivalence on Valid Payloads):
    On any well-formed `ok` payload, guarded `safeUnwrapPropagate` and elided `derefPayload`
    produce the exact same `.okVal v` result. -/
theorem s53_guarded_eq_elided_on_ok {h : Heap} {addr : Nat} {v : Int}
    (hlive : h addr = some v) :
    exec h (TaggedUnion.ok addr) safeUnwrapPropagate =
      exec h (TaggedUnion.ok addr) .derefPayload := by
  simp [exec, execTrace, safeUnwrapPropagate, TaggedUnion.ok, hlive]

/-- Theorem 25 (S53 Guard-Elision Soundness Under Valid Certificate):
    `s53LowerUnwrap cert` is always memory-safe whenever `u` is well-formed and
    `cert.valid u` holds. -/
theorem s53LowerUnwrap_sound {h : Heap} {u : TaggedUnion} {cert : S53TagProof}
    (hwf : TaggedUnion.WellFormed h u)
    (hval : cert.valid u) :
    (exec h u (s53LowerUnwrap cert)).isClean = true := by
  cases cert with
  | provenZero => exact verifyGuarded_sound_clean .knownZero hwf hval rfl
  | unproven   => exact verifyGuarded_sound_clean .unknown hwf trivial rfl

/-! === PART 7: NEGATIVE CONTROLS & COUNTEREXAMPLE REJECTION THEOREMS === -/

/-- Theorem 26 (Negative Control — Unguarded Deref Rejected):
    Raw `derefPayload` without a `tag == 0` check is rejected by `verifyGuarded .unknown`. -/
theorem unguarded_deref_rejected :
    verifyGuarded .unknown .derefPayload = false := rfl

/-- Theorem 27 (Negative Counterexample — Unguarded Deref NULL-Faults on `#outOfBounds`): -/
theorem unguarded_deref_null_faults_on_outOfBounds (h : Heap) :
    exec h (TaggedUnion.fail .outOfBounds) .derefPayload = .nullDerefFault := rfl

/-- Theorem 28 (Negative Counterexample — Unguarded Deref NULL-Faults on `#divByZero`): -/
theorem unguarded_deref_null_faults_on_divByZero (h : Heap) :
    exec h (TaggedUnion.fail .divByZero) .derefPayload = .nullDerefFault := rfl

/-- Theorem 29 (Negative Counterexample — Unguarded Deref NULL-Faults on `#notFound`): -/
theorem unguarded_deref_null_faults_on_notFound (h : Heap) :
    exec h (TaggedUnion.fail .notFound) .derefPayload = .nullDerefFault := rfl

/-- Buggy program with inverted `tag == 0` branch polarity (dereferences on `tag != 0`!). -/
def invertedGuardProg : UnwrapProg :=
  .checkTagEqZero .propagateTag .derefPayload

/-- Theorem 30 (Negative Control — Inverted Guard Rejected & Faults):
    `invertedGuardProg` is rejected by `verifyGuarded .unknown` and triggers
    `nullDerefFault` on `#outOfBounds`. -/
theorem inverted_guard_rejected_and_faults (h : Heap) :
    verifyGuarded .unknown invertedGuardProg = false ∧
      exec h (TaggedUnion.fail .outOfBounds) invertedGuardProg = .nullDerefFault :=
  ⟨rfl, rfl⟩

/-- Buggy program checking `tag == 1` (`#outOfBounds`) instead of `tag == 0` before deref. -/
def wrongTagGuardProg : UnwrapProg :=
  .checkTagEq 1 .derefPayload .propagateTag

/-- Theorem 31 (Negative Control — Wrong-Tag Guard Rejected & Faults):
    `wrongTagGuardProg` is rejected by `verifyGuarded .unknown` and triggers
    `nullDerefFault` on `#outOfBounds`. -/
theorem wrong_tag_guard_rejected_and_faults (h : Heap) :
    verifyGuarded .unknown wrongTagGuardProg = false ∧
      exec h (TaggedUnion.fail .outOfBounds) wrongTagGuardProg = .nullDerefFault :=
  ⟨rfl, rfl⟩

/-- Buggy program checking only `#divByZero` (`tag == 2`) and dereferencing on miss. -/
def partialTagCheckProg : UnwrapProg :=
  .checkTagEq 2 .propagateTag .derefPayload

/-- Theorem 32 (Negative Control — Partial Tag Check Rejected & Faults on `#notFound`): -/
theorem partial_tag_check_rejected_and_faults (h : Heap) :
    verifyGuarded .unknown partialTagCheckProg = false ∧
      exec h (TaggedUnion.fail .notFound) partialTagCheckProg = .nullDerefFault :=
  ⟨rfl, rfl⟩

/-- Non-exhaustive match covering `#outOfBounds` and `#divByZero` but omitting `#notFound`. -/
def missingNotFoundMatch : ExhaustiveMatch :=
  { okArm      := .derefPayload
    failArms   := [(.outOfBounds, .fallbackVal (-1)), (.divByZero, .fallbackVal (-2))]
    defaultArm := none }

/-- Theorem 33 (Negative Control — Non-Exhaustive Match Missing `#notFound` Rejected): -/
theorem non_exhaustive_missing_notFound_rejected (h : Heap) :
    isExhaustive FailAtom.coreAtoms missingNotFoundMatch = false ∧
      exec h (TaggedUnion.fail .notFound) (lowerExhaustiveMatch missingNotFoundMatch) = .trap 3 :=
  ⟨rfl, rfl⟩

/-- Non-exhaustive match covering `#outOfBounds` and `#notFound` but omitting `#divByZero`. -/
def missingDivByZeroMatch : ExhaustiveMatch :=
  { okArm      := .derefPayload
    failArms   := [(.outOfBounds, .fallbackVal (-1)), (.notFound, .fallbackVal (-3))]
    defaultArm := none }

/-- Theorem 34 (Negative Control — Non-Exhaustive Match Missing `#divByZero` Rejected): -/
theorem non_exhaustive_missing_divByZero_rejected (h : Heap) :
    isExhaustive FailAtom.coreAtoms missingDivByZeroMatch = false ∧
      exec h (TaggedUnion.fail .divByZero) (lowerExhaustiveMatch missingDivByZeroMatch) = .trap 2 :=
  ⟨rfl, rfl⟩

/-- Theorem 35 (Negative Control — Unsound S53 Elision Without Certificate):
    Eliding the guard (`s53LowerUnwrap .provenZero`) on an actual failure atom violates
    `S53TagProof.valid` and immediately triggers `nullDerefFault` for `#outOfBounds`,
    `#divByZero`, and `#notFound`. -/
theorem unsound_s53_elision_counterexample (h : Heap) :
    ¬ S53TagProof.valid (TaggedUnion.fail .outOfBounds) .provenZero ∧
      exec h (TaggedUnion.fail .outOfBounds) (s53LowerUnwrap .provenZero) = .nullDerefFault ∧
      exec h (TaggedUnion.fail .divByZero) (s53LowerUnwrap .provenZero) = .nullDerefFault ∧
      exec h (TaggedUnion.fail .notFound) (s53LowerUnwrap .provenZero) = .nullDerefFault := by
  refine ⟨?_, rfl, rfl, rfl⟩
  simp [S53TagProof.valid, TaggedUnion.fail, FailAtom.toTag]

end ZedVerify.Stage1TaggedUnionUnwrapExhaustiveSound
