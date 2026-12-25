/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  `OptFallback` Diagnostic Remark Purity & Zero Codegen Perturbation Soundness

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/OptFallbackPurityNoCodegenSound.lean
  Mirrors:
    - `zed/selfhost/opt/fallback_ledger/types.zed`
        (11-class `FallbackLoss`, `FallbackCause`, `OptFallback`, `FallbackLedger`,
         `loss_rank`, `fallback_cmp`, `fallback_eq`)
    - `zed/selfhost/opt/fallback_ledger/reasons.zed`
        (13-variant `FallbackReason`, `LocatedFallback`, `opt_notes_schema_version`)
    - `zed/selfhost/opt/fallback_ledger/collector.zed`
        (`ledger_empty`, `ledger_record`, `insert_sorted_unique`,
         `sort_and_dedup_fallbacks`, commutative deterministic `ledger_merge`)
    - `zed/selfhost/opt/fallback_ledger/pass_collect.zed`
        (fusion, UMP/RC-specialize, SIMD vectorization, SROA side-channel collectors)
    - `zed/selfhost/driver/pe_clone_budget.zed`
        (partial-evaluation clone-budget gate emitting `#outgrown` / `#peCloneBudgetCap`)
    - `zed/selfhost/driver/agent_opt_notes.zed`
        (`--opt-notes` text / `zed.opt_notes.v1` JSON / MCP `zed_opt_notes` projections)

  Core Theorem Statement:
    `OptFallback` diagnostic remark emission NEVER alters:
      (1) emitted optimized ZIR (`optIr`),
      (2) lowered machine IR (`machIr`),
      (3) emitted machine-code / ELF object bytes (`machineBytes`),
      (4) compilation acceptance (`accepted`), even under `--deny-warnings` and `--strict`,
      (5) observable runtime execution semantics (`evalModule`), or
      (6) non-remark compiler diagnostics (errors, warnings, notes).
    Moreover, when remark emission and `--opt-notes` are disabled, zero `OptFallback`
    entries and zero `Severity.remark` diagnostic items are allocated.

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs covering:

    Part 1 — `FallbackLoss` (11 Classes), `FallbackReason` (13 Cliffs), `OptFallback`,
             Strict Total Order `fallbackCmp`, and Deterministic Bounded `FallbackLedger`
    Part 2 — Diagnostic Severity Lattice, Acceptance Policy (`--deny-warnings`, `--strict`),
             Remark Isolation, and Read-Only `--opt-notes` / MCP Projections
    Part 3 — Typed ZIR SSA/CFG Representation and Deterministic Operational Semantics
    Part 4 — Compositional Multi-Pass Optimizer with Side-Channel `OptFallback` Emission
             (Carrier Fusion, RC Specialize, SIMD Vectorize, SROA, PE Clone-Budget Gate)
    Part 5 — Pure Low-ZIR Lowering and Concrete x86-64 / ELF Machine-Byte Encoder
    Part 6 — End-to-End Compiler Driver (`compileFull`) and Master No-Codegen Purity Theorems
    Part 7 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`decide`) & Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/OptFallbackPurityNoCodegenSound.lean
-/

namespace ZedVerify.OptFallbackPurityNoCodegenSound

/-! ============================================================================
    Part 1: `FallbackLoss` (11 Classes), `FallbackReason` (13 Cliffs),
            `OptFallback`, Strict Total Order, & Bounded `FallbackLedger`
    ============================================================================ -/

/-- Enclosing function identifier in a `ZirModule`. -/
abbrev FuncId := Nat

/-- Canonical optimizer pass identifier. -/
abbrev PassId := Nat

/-- Source byte offset. -/
abbrev ByteOff := Nat

/-- Logical source file identifier. -/
abbrev FileId := Nat

/-- All 11 optimizer/codegen decline classes mirroring `FallbackLoss` in `types.zed`. -/
inductive FallbackLoss where
  | onePass
  | unsimplified
  | partlySimplified
  | plainFrame
  | unspecialized
  | sharedRc
  | outgrown
  | calledExternal
  | boundsDynamic
  | simdDeclined
  | fusionDeclined
  deriving Repr, DecidableEq, BEq

/-- Canonical deterministic rank (`0..=10`) matching `loss_rank` in `types.zed`. -/
def lossRank : FallbackLoss → Nat
  | .onePass          => 0
  | .unsimplified     => 1
  | .partlySimplified => 2
  | .plainFrame       => 3
  | .unspecialized    => 4
  | .sharedRc         => 5
  | .outgrown         => 6
  | .calledExternal   => 7
  | .boundsDynamic    => 8
  | .simdDeclined     => 9
  | .fusionDeclined   => 10

/-- Inverse decoding of `lossRank` on `0..=10`. -/
def lossFromRank : Nat → Option FallbackLoss
  | 0  => some .onePass
  | 1  => some .unsimplified
  | 2  => some .partlySimplified
  | 3  => some .plainFrame
  | 4  => some .unspecialized
  | 5  => some .sharedRc
  | 6  => some .outgrown
  | 7  => some .calledExternal
  | 8  => some .boundsDynamic
  | 9  => some .simdDeclined
  | 10 => some .fusionDeclined
  | _  => none

theorem lossRank_lt_11 (l : FallbackLoss) : lossRank l < 11 := by
  cases l <;> decide

theorem lossFromRank_lossRank (l : FallbackLoss) : lossFromRank (lossRank l) = some l := by
  cases l <;> rfl

theorem lossRank_injective {a b : FallbackLoss} (h : lossRank a = lossRank b) : a = b := by
  have h1 := congrArg lossFromRank h
  rw [lossFromRank_lossRank, lossFromRank_lossRank] at h1
  exact Option.some.inj h1

/-- All 13 structured decline cliffs mirroring `FallbackReason` in `reasons.zed`. -/
inductive FallbackReason where
  | pvecRootUnprovenFlatTag
  | fusionStreamDeclined
  | slpPackDeclined
  | umpCowRcGtOne
  | umpElseHandleCapture
  | atomBitsSaturation
  | peCloneBudgetCap
  | sroaSkipped
  | simdLoopDeclined
  | parForkDeclined
  | boundsCheckDynamic
  | externalCallOpaque
  | custom (tag : Nat)
  deriving Repr, DecidableEq, BEq

/-- Canonical integer rank map matching `REASON_RANK` (`0..=11`) and `CUSTOM_REASON_RANK` (`12`). -/
def reasonRank : FallbackReason → Nat
  | .pvecRootUnprovenFlatTag => 0
  | .fusionStreamDeclined    => 1
  | .slpPackDeclined         => 2
  | .umpCowRcGtOne           => 3
  | .umpElseHandleCapture    => 4
  | .atomBitsSaturation      => 5
  | .peCloneBudgetCap        => 6
  | .sroaSkipped             => 7
  | .simdLoopDeclined        => 8
  | .parForkDeclined         => 9
  | .boundsCheckDynamic      => 10
  | .externalCallOpaque      => 11
  | .custom _                => 12

/-- Secondary tag discriminator for `.custom` reasons (`0` for built-ins). -/
def reasonCustomTag : FallbackReason → Nat
  | .custom t => t
  | _         => 0

/-- Maps each structured cliff reason to its coarse `FallbackLoss` category. -/
def reasonToLoss : FallbackReason → FallbackLoss
  | .pvecRootUnprovenFlatTag => .unsimplified
  | .fusionStreamDeclined    => .fusionDeclined
  | .slpPackDeclined         => .simdDeclined
  | .umpCowRcGtOne           => .sharedRc
  | .umpElseHandleCapture    => .sharedRc
  | .atomBitsSaturation      => .partlySimplified
  | .peCloneBudgetCap        => .outgrown
  | .sroaSkipped             => .plainFrame
  | .simdLoopDeclined        => .simdDeclined
  | .parForkDeclined         => .unspecialized
  | .boundsCheckDynamic      => .boundsDynamic
  | .externalCallOpaque      => .calledExternal
  | .custom _                => .unsimplified

theorem reasonRank_le_12 (r : FallbackReason) : reasonRank r ≤ 12 := by
  cases r <;> simp [reasonRank]

theorem reason_eq_of_rank_and_tag {a b : FallbackReason}
    (hr : reasonRank a = reasonRank b) (ht : reasonCustomTag a = reasonCustomTag b) : a = b := by
  cases a <;> cases b <;> simp [reasonRank, reasonCustomTag] at hr ht ⊢
  exact ht

/-- Pass identifier and structured decline reason mirroring `FallbackCause`. -/
structure FallbackCause where
  passId     : PassId
  reason     : FallbackReason
  detailHash : Nat
  deriving Repr, DecidableEq, BEq

/-- One structured optimizer fallback telemetry entry mirroring `OptFallback`. -/
structure OptFallback where
  funcId    : FuncId
  spanStart : ByteOff
  spanEnd   : ByteOff
  loss      : FallbackLoss
  cause     : FallbackCause
  deriving Repr, DecidableEq, BEq

/-- Source-located fallback entry mirroring `LocatedFallback` in `reasons.zed`. -/
structure LocatedFallback where
  fileId : FileId
  line   : Nat
  col    : Nat
  entry  : OptFallback
  deriving Repr, DecidableEq, BEq

/-- Lexicographic composition of two `Ordering` comparisons. -/
def ordThen (o1 o2 : Ordering) : Ordering :=
  match o1 with
  | .eq => o2
  | x   => x

/-- Reversing an `Ordering` result (`.lt ↔ .gt`, `.eq ↔ .eq`). -/
def ordSwap : Ordering → Ordering
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

/-- Three-way `Nat` comparator returning `.lt`, `.eq`, or `.gt`. -/
def cmpNat (a b : Nat) : Ordering :=
  if a < b then .lt else if a > b then .gt else .eq

theorem ordSwap_ordThen (o1 o2 : Ordering) :
    ordSwap (ordThen o1 o2) = ordThen (ordSwap o1) (ordSwap o2) := by
  cases o1 <;> cases o2 <;> rfl

theorem ordThen_eq_iff (o1 o2 : Ordering) :
    ordThen o1 o2 = .eq ↔ o1 = .eq ∧ o2 = .eq := by
  cases o1 <;> cases o2 <;> simp [ordThen]

theorem cmpNat_refl (a : Nat) : cmpNat a a = .eq := by
  simp [cmpNat]

theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat
  constructor
  · intro h
    split at h
    · cases h
    · split at h
      · cases h
      · omega
  · intro h
    subst h
    simp

theorem cmpNat_swap (a b : Nat) : cmpNat b a = ordSwap (cmpNat a b) := by
  unfold cmpNat
  by_cases h1 : a < b
  · have h2 : ¬ (b < a) := by omega
    simp [h1, h2, ordSwap]
  · by_cases h2 : a > b
    · simp [h1, h2, ordSwap]
    · have h3 : a = b := by omega
      subst h3
      simp [ordSwap]

private theorem ordThen_lt_trans {o1 o2 p1 p2 q1 q2 : Ordering}
    (h1 : ordThen o1 o2 = .lt) (h2 : ordThen p1 p2 = .lt)
    (ht1 : o1 = .lt → p1 = .lt → q1 = .lt)
    (heqL : o1 = .lt → p1 = .eq → q1 = .lt)
    (heqR : o1 = .eq → p1 = .lt → q1 = .lt)
    (heqBoth : o1 = .eq → p1 = .eq → q1 = .eq ∧ (o2 = .lt → p2 = .lt → q2 = .lt)) :
    ordThen q1 q2 = .lt := by
  cases ho1 : o1 <;> cases hp1 : p1 <;> simp [ho1, hp1, ordThen] at h1 h2
  · rw [ht1 ho1 hp1]; rfl
  · rw [heqL ho1 hp1]; rfl
  · rw [heqR ho1 hp1]; rfl
  · obtain ⟨hq1, hq2⟩ := heqBoth ho1 hp1
    rw [hq1]
    exact hq2 h1 h2

theorem cmpNat_lt_iff (a b : Nat) : cmpNat a b = .lt ↔ a < b := by
  unfold cmpNat
  constructor
  · intro h
    split at h
    · assumption
    · split at h <;> cases h
  · intro h
    simp [h]

theorem cmpNat_trans {a b c : Nat} (h1 : cmpNat a b = .lt) (h2 : cmpNat b c = .lt) :
    cmpNat a c = .lt := by
  rw [cmpNat_lt_iff] at h1 h2 ⊢
  omega

/-- Total comparator for `FallbackReason`. -/
def cmpReason (a b : FallbackReason) : Ordering :=
  ordThen (cmpNat (reasonRank a) (reasonRank b))
          (cmpNat (reasonCustomTag a) (reasonCustomTag b))

theorem cmpReason_refl (a : FallbackReason) : cmpReason a a = .eq := by
  simp [cmpReason, cmpNat_refl, ordThen]

theorem cmpReason_eq_iff (a b : FallbackReason) : cmpReason a b = .eq ↔ a = b := by
  unfold cmpReason
  rw [ordThen_eq_iff, cmpNat_eq_iff, cmpNat_eq_iff]
  constructor
  · rintro ⟨hr, ht⟩
    exact reason_eq_of_rank_and_tag hr ht
  · intro h
    subst h
    exact ⟨rfl, rfl⟩

theorem cmpReason_swap (a b : FallbackReason) : cmpReason b a = ordSwap (cmpReason a b) := by
  unfold cmpReason
  rw [ordSwap_ordThen]
  congr 1
  · exact cmpNat_swap _ _
  · exact cmpNat_swap _ _

theorem cmpReason_trans {a b c : FallbackReason}
    (h1 : cmpReason a b = .lt) (h2 : cmpReason b c = .lt) : cmpReason a c = .lt := by
  unfold cmpReason at h1 h2 ⊢
  apply ordThen_lt_trans h1 h2
  · exact fun x y => cmpNat_trans x y
  · intro x y; rw [cmpNat_eq_iff] at y; rw [← y]; exact x
  · intro x y; rw [cmpNat_eq_iff] at x; rw [x]; exact y
  · intro x y
    rw [cmpNat_eq_iff] at x y
    exact ⟨by rw [x, y, cmpNat_refl], fun u v => cmpNat_trans u v⟩

/-- Total comparator for `FallbackCause`. -/
def cmpCause (a b : FallbackCause) : Ordering :=
  ordThen (cmpNat a.passId b.passId)
    (ordThen (cmpReason a.reason b.reason)
             (cmpNat a.detailHash b.detailHash))

theorem cmpCause_refl (a : FallbackCause) : cmpCause a a = .eq := by
  simp [cmpCause, cmpNat_refl, cmpReason_refl, ordThen]

theorem cmpCause_eq_iff (a b : FallbackCause) : cmpCause a b = .eq ↔ a = b := by
  cases a; cases b
  unfold cmpCause
  simp [ordThen_eq_iff, cmpNat_eq_iff, cmpReason_eq_iff]

theorem cmpCause_swap (a b : FallbackCause) : cmpCause b a = ordSwap (cmpCause a b) := by
  unfold cmpCause
  rw [ordSwap_ordThen, ordSwap_ordThen]
  congr 1
  · exact cmpNat_swap _ _
  · congr 1
    · exact cmpReason_swap _ _
    · exact cmpNat_swap _ _

theorem cmpCause_trans {a b c : FallbackCause}
    (h1 : cmpCause a b = .lt) (h2 : cmpCause b c = .lt) : cmpCause a c = .lt := by
  unfold cmpCause at h1 h2 ⊢
  apply ordThen_lt_trans h1 h2
  · exact fun x y => cmpNat_trans x y
  · intro x y; rw [cmpNat_eq_iff] at y; rw [← y]; exact x
  · intro x y; rw [cmpNat_eq_iff] at x; rw [x]; exact y
  · intro x y
    rw [cmpNat_eq_iff] at x y
    refine ⟨by rw [x, y, cmpNat_refl], fun h1' h2' => ?_⟩
    apply ordThen_lt_trans h1' h2'
    · exact fun u v => cmpReason_trans u v
    · intro u v; rw [cmpReason_eq_iff] at v; rw [← v]; exact u
    · intro u v; rw [cmpReason_eq_iff] at u; rw [u]; exact v
    · intro u v
      rw [cmpReason_eq_iff] at u v
      exact ⟨by rw [u, v, cmpReason_refl], fun r s => cmpNat_trans r s⟩

/-- Total canonical comparator for `OptFallback` mirroring `fallback_cmp` in `types.zed`:
    orders by `(funcId, spanStart, spanEnd, lossRank, cause)`. -/
def fallbackCmp (a b : OptFallback) : Ordering :=
  ordThen (cmpNat a.funcId b.funcId)
    (ordThen (cmpNat a.spanStart b.spanStart)
      (ordThen (cmpNat a.spanEnd b.spanEnd)
        (ordThen (cmpNat (lossRank a.loss) (lossRank b.loss))
                 (cmpCause a.cause b.cause))))

/-- Boolean equality via `fallbackCmp`, mirroring `fallback_eq`. -/
def fallbackEq (a b : OptFallback) : Bool :=
  fallbackCmp a b == .eq

theorem fallbackCmp_refl (a : OptFallback) : fallbackCmp a a = .eq := by
  simp [fallbackCmp, cmpNat_refl, cmpCause_refl, ordThen]

theorem fallbackCmp_eq_iff (a b : OptFallback) : fallbackCmp a b = .eq ↔ a = b := by
  cases a; cases b
  unfold fallbackCmp
  simp [ordThen_eq_iff, cmpNat_eq_iff, cmpCause_eq_iff]
  intro _ _ _ _
  exact ⟨lossRank_injective, congrArg lossRank⟩

theorem fallbackEq_iff (a b : OptFallback) : fallbackEq a b = true ↔ a = b := by
  unfold fallbackEq
  simp [fallbackCmp_eq_iff]

theorem fallbackCmp_swap (a b : OptFallback) : fallbackCmp b a = ordSwap (fallbackCmp a b) := by
  unfold fallbackCmp
  rw [ordSwap_ordThen, ordSwap_ordThen, ordSwap_ordThen, ordSwap_ordThen]
  congr 1
  · exact cmpNat_swap _ _
  · congr 1
    · exact cmpNat_swap _ _
    · congr 1
      · exact cmpNat_swap _ _
      · congr 1
        · exact cmpNat_swap _ _
        · exact cmpCause_swap _ _

theorem fallbackCmp_lt_implies_gt {a b : OptFallback} (h : fallbackCmp a b = .lt) :
    fallbackCmp b a = .gt := by
  rw [fallbackCmp_swap, h]
  rfl

theorem fallbackCmp_irrefl (a : OptFallback) : fallbackCmp a a ≠ .lt := by
  rw [fallbackCmp_refl]
  decide

theorem fallbackCmp_trans {a b c : OptFallback}
    (h1 : fallbackCmp a b = .lt) (h2 : fallbackCmp b c = .lt) :
    fallbackCmp a c = .lt := by
  unfold fallbackCmp at h1 h2 ⊢
  apply ordThen_lt_trans h1 h2
  · exact fun x y => cmpNat_trans x y
  · intro x y; rw [cmpNat_eq_iff] at y; rw [← y]; exact x
  · intro x y; rw [cmpNat_eq_iff] at x; rw [x]; exact y
  · intro x y
    rw [cmpNat_eq_iff] at x y
    refine ⟨by rw [x, y, cmpNat_refl], fun h1' h2' => ?_⟩
    apply ordThen_lt_trans h1' h2'
    · exact fun u v => cmpNat_trans u v
    · intro u v; rw [cmpNat_eq_iff] at v; rw [← v]; exact u
    · intro u v; rw [cmpNat_eq_iff] at u; rw [u]; exact v
    · intro u v
      rw [cmpNat_eq_iff] at u v
      refine ⟨by rw [u, v, cmpNat_refl], fun h1'' h2'' => ?_⟩
      apply ordThen_lt_trans h1'' h2''
      · exact fun r s => cmpNat_trans r s
      · intro r s; rw [cmpNat_eq_iff] at s; rw [← s]; exact r
      · intro r s; rw [cmpNat_eq_iff] at r; rw [r]; exact s
      · intro r s
        rw [cmpNat_eq_iff] at r s
        refine ⟨by rw [r, s, cmpNat_refl], fun h1''' h2''' => ?_⟩
        apply ordThen_lt_trans h1''' h2'''
        · exact fun p q => cmpNat_trans p q
        · intro p q; rw [cmpNat_eq_iff] at q; rw [← q]; exact p
        · intro p q; rw [cmpNat_eq_iff] at p; rw [p]; exact q
        · intro p q
          rw [cmpNat_eq_iff] at p q
          exact ⟨by rw [p, q, cmpNat_refl], fun hc1 hc2 => cmpCause_trans hc1 hc2⟩

/-- Bounded fallback ledger mirroring `FallbackLedger` in `types.zed`. -/
structure FallbackLedger where
  entries       : List OptFallback
  cap           : Nat
  totalRecorded : Nat
  truncated     : Bool
  deriving Repr, DecidableEq, BEq

/-- Empty ledger with capacity `cap`, mirroring `ledger_empty`. -/
def ledgerEmpty (cap : Nat) : FallbackLedger :=
  { entries := [], cap := cap, totalRecorded := 0, truncated := false }

/-- Record a single `OptFallback` entry, enforcing `cap` and `truncated`,
    mirroring `ledger_record` in `collector.zed`. -/
def ledgerRecord (l : FallbackLedger) (entry : OptFallback) : FallbackLedger :=
  let nextTotal := l.totalRecorded + 1
  if l.entries.length < l.cap then
    { l with entries := l.entries ++ [entry], totalRecorded := nextTotal }
  else
    { l with totalRecorded := nextTotal, truncated := true }

/-- Insert `item` into a strictly ascending `fallbackCmp`-sorted list, deduplicating matches. -/
def insertSortedUnique (item : OptFallback) : List OptFallback → List OptFallback
  | [] => [item]
  | x :: xs =>
    match fallbackCmp item x with
    | .lt => item :: x :: xs
    | .eq => x :: xs
    | .gt => x :: insertSortedUnique item xs

/-- Canonically sort and deduplicate a list of `OptFallback` entries. -/
def sortAndDedup : List OptFallback → List OptFallback
  | []      => []
  | x :: xs => insertSortedUnique x (sortAndDedup xs)

/-- Deterministic merge of two `FallbackLedger`s using `max a.cap b.cap`,
    mirroring `ledger_merge` in `collector.zed`. -/
def ledgerMerge (a b : FallbackLedger) : FallbackLedger :=
  let effCap := max a.cap b.cap
  let canonical := sortAndDedup (a.entries ++ b.entries)
  let kept := canonical.take effCap
  let isTrunc := a.truncated || b.truncated || (canonical.length > effCap)
  { entries := kept
    cap := effCap
    totalRecorded := a.totalRecorded + b.totalRecorded
    truncated := isTrunc }

/-- Strictly ascending invariant under `fallbackCmp`. -/
def SortedStrict : List OptFallback → Prop
  | []      => True
  | x :: xs => (∀ y ∈ xs, fallbackCmp x y = .lt) ∧ SortedStrict xs

theorem mem_insertSortedUnique (item y : OptFallback) (xs : List OptFallback) :
    y ∈ insertSortedUnique item xs ↔ y = item ∨ y ∈ xs := by
  induction xs with
  | nil => simp [insertSortedUnique]
  | cons x xs ih =>
    unfold insertSortedUnique
    cases hcmp : fallbackCmp item x
    · simp only [List.mem_cons]
    · have heq : item = x := (fallbackCmp_eq_iff item x).mp hcmp
      subst heq
      simp only [List.mem_cons]
      constructor
      · intro h; exact Or.inr h
      · intro h
        cases h with
        | inl h1 => exact Or.inl h1
        | inr h2 => exact h2
    · simp only [List.mem_cons, ih]
      constructor
      · intro h
        cases h with
        | inl h1 => exact Or.inr (Or.inl h1)
        | inr h2 =>
          cases h2 with
          | inl h3 => exact Or.inl h3
          | inr h4 => exact Or.inr (Or.inr h4)
      · intro h
        cases h with
        | inl h1 => exact Or.inr (Or.inl h1)
        | inr h2 =>
          cases h2 with
          | inl h3 => exact Or.inl h3
          | inr h4 => exact Or.inr (Or.inr h4)

theorem insertSortedUnique_sorted (item : OptFallback) (xs : List OptFallback)
    (hs : SortedStrict xs) : SortedStrict (insertSortedUnique item xs) := by
  induction xs with
  | nil =>
    simp [insertSortedUnique, SortedStrict]
  | cons x xs ih =>
    obtain ⟨hHead, hTail⟩ := hs
    unfold insertSortedUnique
    cases hcmp : fallbackCmp item x
    · refine ⟨?_, hHead, hTail⟩
      intro y hy
      cases List.mem_cons.mp hy with
      | inl hyx => rw [hyx]; exact hcmp
      | inr hyxs => exact fallbackCmp_trans hcmp (hHead y hyxs)
    · exact ⟨hHead, hTail⟩
    · refine ⟨?_, ih hTail⟩
      intro y hy
      rw [mem_insertSortedUnique] at hy
      cases hy with
      | inl hyi =>
        rw [hyi]
        have hswap := fallbackCmp_swap item x
        rw [hcmp] at hswap
        exact hswap
      | inr hyxs => exact hHead y hyxs

theorem sortAndDedup_sorted (xs : List OptFallback) : SortedStrict (sortAndDedup xs) := by
  induction xs with
  | nil => trivial
  | cons x xs ih => exact insertSortedUnique_sorted x (sortAndDedup xs) ih

theorem mem_sortAndDedup (y : OptFallback) (xs : List OptFallback) :
    y ∈ sortAndDedup xs ↔ y ∈ xs := by
  induction xs with
  | nil => simp [sortAndDedup]
  | cons x xs ih =>
    simp [sortAndDedup, mem_insertSortedUnique, ih]

theorem sortedStrict_ext {xs ys : List OptFallback}
    (hxs : SortedStrict xs) (hys : SortedStrict ys)
    (hMem : ∀ z, z ∈ xs ↔ z ∈ ys) : xs = ys := by
  induction xs generalizing ys with
  | nil =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      have hIn : y ∈ ([] : List OptFallback) := (hMem y).mpr (by simp)
      cases hIn
  | cons x xs ih =>
    cases ys with
    | nil =>
      have hIn : x ∈ ([] : List OptFallback) := (hMem x).mp (by simp)
      cases hIn
    | cons y ys =>
      obtain ⟨hxHead, hxTail⟩ := hxs
      obtain ⟨hyHead, hyTail⟩ := hys
      have hxIn : x ∈ y :: ys := (hMem x).mp (by simp)
      have hyIn : y ∈ x :: xs := (hMem y).mpr (by simp)
      have hxy : x = y := by
        cases List.mem_cons.mp hxIn with
        | inl h => exact h
        | inr hxys =>
          cases List.mem_cons.mp hyIn with
          | inl h => exact h.symm
          | inr hyxs =>
            have hlt1 : fallbackCmp y x = .lt := hyHead x hxys
            have hlt2 : fallbackCmp x y = .lt := hxHead y hyxs
            have hgt : fallbackCmp y x = .gt := fallbackCmp_lt_implies_gt hlt2
            rw [hlt1] at hgt
            cases hgt
      subst hxy
      congr 1
      apply ih hxTail hyTail
      intro z
      constructor
      · intro hz
        have hzIn : z ∈ x :: ys := (hMem z).mp (List.mem_cons_of_mem x hz)
        cases List.mem_cons.mp hzIn with
        | inl hzx =>
          subst hzx
          exact absurd (hxHead z hz) (fallbackCmp_irrefl z)
        | inr hzys => exact hzys
      · intro hz
        have hzIn : z ∈ x :: xs := (hMem z).mpr (List.mem_cons_of_mem x hz)
        cases List.mem_cons.mp hzIn with
        | inl hzx =>
          subst hzx
          exact absurd (hyHead z hz) (fallbackCmp_irrefl z)
        | inr hzxs => exact hzxs

theorem sortAndDedup_mem_invariant {xs ys : List OptFallback}
    (hMem : ∀ z, z ∈ xs ↔ z ∈ ys) : sortAndDedup xs = sortAndDedup ys := by
  apply sortedStrict_ext (sortAndDedup_sorted xs) (sortAndDedup_sorted ys)
  intro z
  rw [mem_sortAndDedup, mem_sortAndDedup]
  exact hMem z

theorem sortAndDedup_idempotent (xs : List OptFallback) :
    sortAndDedup (sortAndDedup xs) = sortAndDedup xs := by
  apply sortAndDedup_mem_invariant
  intro z
  exact mem_sortAndDedup z xs

theorem ledgerMerge_comm (a b : FallbackLedger) : ledgerMerge a b = ledgerMerge b a := by
  unfold ledgerMerge
  have hSort : sortAndDedup (a.entries ++ b.entries) = sortAndDedup (b.entries ++ a.entries) := by
    apply sortAndDedup_mem_invariant
    intro z
    simp [List.mem_append, Or.comm]
  have hCap : max a.cap b.cap = max b.cap a.cap := Nat.max_comm a.cap b.cap
  have hTot : a.totalRecorded + b.totalRecorded = b.totalRecorded + a.totalRecorded :=
    Nat.add_comm a.totalRecorded b.totalRecorded
  rw [hSort, hCap, hTot]
  congr 1
  cases a.truncated <;> cases b.truncated <;> simp

theorem ledgerRecord_cap_bound (l : FallbackLedger) (e : OptFallback)
    (hBound : l.entries.length ≤ l.cap) :
    (ledgerRecord l e).entries.length ≤ (ledgerRecord l e).cap := by
  unfold ledgerRecord
  by_cases h : l.entries.length < l.cap
  · simp only [h, ↓reduceIte, List.length_append, List.length_singleton]
    omega
  · simp only [h, ↓reduceIte]
    exact hBound

theorem ledgerMerge_cap_bound (a b : FallbackLedger) :
    (ledgerMerge a b).entries.length ≤ (ledgerMerge a b).cap := by
  unfold ledgerMerge
  simp only [List.length_take]
  exact Nat.min_le_left _ _

theorem ledgerRecord_total (l : FallbackLedger) (e : OptFallback) :
    (ledgerRecord l e).totalRecorded = l.totalRecorded + 1 := by
  unfold ledgerRecord
  by_cases h : l.entries.length < l.cap <;> simp [h]

theorem ledgerMerge_total (a b : FallbackLedger) :
    (ledgerMerge a b).totalRecorded = a.totalRecorded + b.totalRecorded := by
  rfl

theorem ledgerRecord_preserves_cap (l : FallbackLedger) (e : OptFallback) :
    (ledgerRecord l e).cap = l.cap := by
  unfold ledgerRecord
  by_cases h : l.entries.length < l.cap <;> simp [h]

/-! ============================================================================
    Part 2: Diagnostic Severity Lattice, Compilation Acceptance Policy,
            Remark Isolation, & Read-Only `--opt-notes` / MCP Projections
    ============================================================================ -/

/-- Compiler diagnostic severity lattice (`Error > Warning > Note > Remark`). -/
inductive Severity where
  | error
  | warning
  | note
  | remark
  deriving Repr, DecidableEq, BEq

/-- Output format for `--opt-notes` / MCP `zed_opt_notes` projections. -/
inductive OptNotesFormat where
  | optNotesText
  | optNotesJsonV1
  | optNotesMcp
  deriving Repr, DecidableEq, BEq

/-- Side-channel remark emission and `--opt-notes` query configuration.
    None of these fields may ever influence IR, machine bytes, or compilation acceptance. -/
structure RemarkEmissionCfg where
  emitRemarks          : Bool
  optNotesEnabled      : Bool
  optNotesFormat       : OptNotesFormat
  ledgerCap            : Nat
  filterPass           : Option PassId
  filterLoss           : Option FallbackLoss
  strictOptNotesReport : Bool
  deriving Repr, DecidableEq, BEq

/-- Whether the side-channel `OptFallback` collector is active. -/
def RemarkEmissionCfg.isActive (cfg : RemarkEmissionCfg) : Bool :=
  cfg.emitRemarks || cfg.optNotesEnabled

/-- Default silent configuration (remarks off, `--opt-notes` off, zero cap). -/
def RemarkEmissionCfg.silent : RemarkEmissionCfg :=
  { emitRemarks := false
    optNotesEnabled := false
    optNotesFormat := .optNotesText
    ledgerCap := 0
    filterPass := none
    filterLoss := none
    strictOptNotesReport := false }

/-- Compiler diagnostic policy controlling acceptance (`--deny-warnings`, `--strict`)
    paired with the orthogonal remark emission configuration. -/
structure DiagPolicy where
  denyWarnings : Bool
  strictMode   : Bool
  remarkCfg    : RemarkEmissionCfg
  deriving Repr, DecidableEq, BEq

/-- Two diagnostic policies agree on acceptance-relevant flags iff they have identical
    `denyWarnings` and `strictMode` (regardless of `remarkCfg`). -/
def DiagPolicy.sameAcceptancePolicy (p1 p2 : DiagPolicy) : Prop :=
  p1.denyWarnings = p2.denyWarnings ∧ p1.strictMode = p2.strictMode

/-- Single diagnostic item stored in the compiler's `DiagBag`. -/
structure DiagEntry where
  severity  : Severity
  code      : Nat
  spanStart : ByteOff
  spanEnd   : ByteOff
  funcId    : FuncId
  deriving Repr, DecidableEq, BEq

/-- Compiler diagnostic bag. -/
abbrev DiagBag := List DiagEntry

/-- Whether a severity blocks compilation under `pol`.
    `Severity.error` always blocks; `Severity.warning` blocks under `--deny-warnings`
    or `--strict`; `Severity.note` and `Severity.remark` NEVER block. -/
def isBlockingSeverity (pol : DiagPolicy) : Severity → Bool
  | .error   => true
  | .warning => pol.denyWarnings || pol.strictMode
  | .note    => false
  | .remark  => false

/-- Whether a single diagnostic entry blocks compilation under `pol`. -/
def isBlockingEntry (pol : DiagPolicy) (d : DiagEntry) : Bool :=
  isBlockingSeverity pol d.severity

/-- Count of `Severity.error` items in `bag`. -/
def errorCount (bag : DiagBag) : Nat :=
  (bag.filter (fun d => d.severity == .error)).length

/-- Count of `Severity.warning` items in `bag`. -/
def warningCount (bag : DiagBag) : Nat :=
  (bag.filter (fun d => d.severity == .warning)).length

/-- Count of `Severity.note` items in `bag`. -/
def noteCount (bag : DiagBag) : Nat :=
  (bag.filter (fun d => d.severity == .note)).length

/-- Count of `Severity.remark` items in `bag`. -/
def remarkCount (bag : DiagBag) : Nat :=
  (bag.filter (fun d => d.severity == .remark)).length

/-- Filter out all `Severity.remark` items, retaining errors, warnings, and notes. -/
def nonRemarks (bag : DiagBag) : DiagBag :=
  bag.filter (fun d => d.severity != .remark)

/-- Retain only `Severity.remark` items. -/
def onlyRemarks (bag : DiagBag) : DiagBag :=
  bag.filter (fun d => d.severity == .remark)

/-- Whether `bag` contains at least one blocking diagnostic under `pol`. -/
def hasBlockingDiag (pol : DiagPolicy) (bag : DiagBag) : Bool :=
  bag.any (isBlockingEntry pol)

/-- Compilation acceptance predicate: accepted iff no diagnostic in `bag` blocks under `pol`. -/
def isCompileAccepted (pol : DiagPolicy) (bag : DiagBag) : Bool :=
  !(hasBlockingDiag pol bag)

/-- Lower an `OptFallback` telemetry record into a `DiagEntry`.
    By construction, ALWAYS emits `Severity.remark`. -/
def optFallbackToDiag (e : OptFallback) : DiagEntry :=
  { severity  := .remark
    code      := 9000 + lossRank e.loss
    spanStart := e.spanStart
    spanEnd   := e.spanEnd
    funcId    := e.funcId }

/-- Emit all entries of a `FallbackLedger` into `bag` strictly as `Severity.remark` items. -/
def emitLedgerRemarks (bag : DiagBag) (l : FallbackLedger) : DiagBag :=
  bag ++ l.entries.map optFallbackToDiag

theorem isBlockingSeverity_remark_false (pol : DiagPolicy) :
    isBlockingSeverity pol .remark = false := rfl

theorem isBlockingSeverity_remarkCfg_irrelevant {p1 p2 : DiagPolicy}
    (h : p1.sameAcceptancePolicy p2) (s : Severity) :
    isBlockingSeverity p1 s = isBlockingSeverity p2 s := by
  obtain ⟨h1, h2⟩ := h
  cases s <;> simp [isBlockingSeverity, h1, h2]

theorem isBlockingEntry_optFallbackToDiag_false (pol : DiagPolicy) (e : OptFallback) :
    isBlockingEntry pol (optFallbackToDiag e) = false := rfl

theorem map_optFallbackToDiag_filter_nonRemark (es : List OptFallback)
    (p : Severity → Bool) (hp : p .remark = false) :
    (es.map optFallbackToDiag).filter (fun d => p d.severity) = [] := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [optFallbackToDiag, hp, ih]

theorem emitLedgerRemarks_preserves_errorCount (bag : DiagBag) (l : FallbackLedger) :
    errorCount (emitLedgerRemarks bag l) = errorCount bag := by
  unfold errorCount emitLedgerRemarks
  rw [List.filter_append]
  have hNil : (l.entries.map optFallbackToDiag).filter (fun d => d.severity == .error) = [] :=
    map_optFallbackToDiag_filter_nonRemark l.entries (fun s => s == .error) rfl
  rw [hNil, List.append_nil]

theorem emitLedgerRemarks_preserves_warningCount (bag : DiagBag) (l : FallbackLedger) :
    warningCount (emitLedgerRemarks bag l) = warningCount bag := by
  unfold warningCount emitLedgerRemarks
  rw [List.filter_append]
  have hNil : (l.entries.map optFallbackToDiag).filter (fun d => d.severity == .warning) = [] :=
    map_optFallbackToDiag_filter_nonRemark l.entries (fun s => s == .warning) rfl
  rw [hNil, List.append_nil]

theorem emitLedgerRemarks_preserves_noteCount (bag : DiagBag) (l : FallbackLedger) :
    noteCount (emitLedgerRemarks bag l) = noteCount bag := by
  unfold noteCount emitLedgerRemarks
  rw [List.filter_append]
  have hNil : (l.entries.map optFallbackToDiag).filter (fun d => d.severity == .note) = [] :=
    map_optFallbackToDiag_filter_nonRemark l.entries (fun s => s == .note) rfl
  rw [hNil, List.append_nil]

theorem emitLedgerRemarks_preserves_nonRemarks (bag : DiagBag) (l : FallbackLedger) :
    nonRemarks (emitLedgerRemarks bag l) = nonRemarks bag := by
  unfold nonRemarks emitLedgerRemarks
  rw [List.filter_append]
  have hNil : (l.entries.map optFallbackToDiag).filter (fun d => d.severity != .remark) = [] :=
    map_optFallbackToDiag_filter_nonRemark l.entries (fun s => s != .remark) rfl
  rw [hNil, List.append_nil]

theorem emitLedgerRemarks_remarkCount (bag : DiagBag) (l : FallbackLedger) :
    remarkCount (emitLedgerRemarks bag l) = remarkCount bag + l.entries.length := by
  unfold remarkCount emitLedgerRemarks
  rw [List.filter_append, List.length_append]
  congr 1
  induction l.entries with
  | nil => rfl
  | cons e es ih =>
    simp only [List.map_cons, List.filter_cons, optFallbackToDiag]
    have hEq : (Severity.remark == Severity.remark) = true := rfl
    simp only [hEq, ↓reduceIte, List.length_cons]
    rw [ih]

theorem any_blocking_optFallbackToDiag_false (pol : DiagPolicy) (es : List OptFallback) :
    (es.map optFallbackToDiag).any (isBlockingEntry pol) = false := by
  induction es with
  | nil => rfl
  | cons e es ih =>
    simp [isBlockingEntry_optFallbackToDiag_false, ih]

theorem emitLedgerRemarks_preserves_hasBlockingDiag (pol : DiagPolicy) (bag : DiagBag)
    (l : FallbackLedger) :
    hasBlockingDiag pol (emitLedgerRemarks bag l) = hasBlockingDiag pol bag := by
  unfold hasBlockingDiag emitLedgerRemarks
  rw [List.any_append, any_blocking_optFallbackToDiag_false, Bool.or_false]

/-- Core Acceptance Purity Theorem: emitting ANY `FallbackLedger` as diagnostic remarks
    NEVER alters compilation acceptance under ANY `DiagPolicy` (including `--deny-warnings`
    and `--strict`). -/
theorem emitLedgerRemarks_preserves_acceptance (pol : DiagPolicy) (bag : DiagBag)
    (l : FallbackLedger) :
    isCompileAccepted pol (emitLedgerRemarks bag l) = isCompileAccepted pol bag := by
  unfold isCompileAccepted
  rw [emitLedgerRemarks_preserves_hasBlockingDiag]

theorem isCompileAccepted_remarkCfg_irrelevant {p1 p2 : DiagPolicy}
    (h : p1.sameAcceptancePolicy p2) (bag : DiagBag) :
    isCompileAccepted p1 bag = isCompileAccepted p2 bag := by
  unfold isCompileAccepted hasBlockingDiag
  have hEq : bag.any (isBlockingEntry p1) = bag.any (isBlockingEntry p2) := by
    induction bag with
    | nil => rfl
    | cons d ds ih =>
      simp only [List.any_cons]
      rw [show isBlockingEntry p1 d = isBlockingEntry p2 d from
            isBlockingSeverity_remarkCfg_irrelevant h d.severity, ih]
  rw [hEq]

theorem emitLedgerRemarks_empty_id (bag : DiagBag) (cap : Nat) :
    emitLedgerRemarks bag (ledgerEmpty cap) = bag := by
  simp [emitLedgerRemarks, ledgerEmpty]

/-- Read-only `--opt-notes` / MCP `zed_opt_notes` report projection mirroring `OptNotesReport`
    in `agent_opt_notes.zed`. Purely observational — never feeds back into compilation. -/
structure OptNotesProjection where
  schemaVersion    : Nat
  format           : OptNotesFormat
  filteredEntries  : List OptFallback
  totalObserved    : Nat
  truncated        : Bool
  strictGatePassed : Bool
  deriving Repr, DecidableEq, BEq

/-- Filter predicate matching `OptNotesQuery` in `agent_opt_notes.zed`. -/
def matchesOptNotesFilter (cfg : RemarkEmissionCfg) (e : OptFallback) : Bool :=
  let passOk := match cfg.filterPass with
    | none    => true
    | some pid => e.cause.passId == pid
  let lossOk := match cfg.filterLoss with
    | none    => true
    | some ls => e.loss == ls
  passOk && lossOk

/-- Pure read-only projection of a `FallbackLedger` into an `OptNotesProjection` (`schemaVersion = 1`). -/
def projectOptNotes (cfg : RemarkEmissionCfg) (l : FallbackLedger) : OptNotesProjection :=
  let filt := l.entries.filter (matchesOptNotesFilter cfg)
  let passed := if cfg.strictOptNotesReport then filt.isEmpty else true
  { schemaVersion    := 1
    format           := cfg.optNotesFormat
    filteredEntries  := filt
    totalObserved    := l.totalRecorded
    truncated        := l.truncated
    strictGatePassed := passed }

theorem projectOptNotes_schema_v1 (cfg : RemarkEmissionCfg) (l : FallbackLedger) :
    (projectOptNotes cfg l).schemaVersion = 1 := rfl

theorem projectOptNotes_empty_passes_strict (cfg : RemarkEmissionCfg) (cap : Nat) :
    (projectOptNotes cfg (ledgerEmpty cap)).strictGatePassed = true := by
  unfold projectOptNotes ledgerEmpty
  cases cfg.strictOptNotesReport <;> rfl

/-! ============================================================================
    Part 3: Typed ZIR SSA/CFG Representation & Deterministic Operational Semantics
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Basic block identifier within a function CFG. -/
abbrev BlockId := Nat

/-- Stack/struct allocation slot identifier. -/
abbrev SlotId := Nat

/-- External/FFI symbol identifier. -/
abbrev ExternId := Nat

/-- Core ZIR operations covering scalar arithmetic, bounds-checked arrays,
    SIMD lanes, Perceus RC operations, aggregate allocations, calls, and fusion steps. -/
inductive ZirOp where
  | constInt    (v : Int)
  | add         (lhs rhs : VReg)
  | sub         (lhs rhs : VReg)
  | mul         (lhs rhs : VReg)
  | mov         (src : VReg)
  | arrayLoad   (base idx : VReg) (checked : Bool)
  | vecAdd4     (lhs rhs : VReg)
  | rcInc       (obj : VReg) (unique : Bool) (elseCaptured : Bool)
  | rcDec       (obj : VReg) (unique : Bool)
  | allocStruct (slot : SlotId) (initVal : VReg) (scalarized : Bool) (escapes : Bool)
  | callDirect  (callee : FuncId) (arg : VReg) (specialized : Bool) (cloneCost : Nat)
  | callExternal (ext : ExternId) (arg : VReg)
  | fuseStep    (producer consumer : VReg) (fused : Bool) (fanout : Nat)
  deriving Repr, DecidableEq, BEq

/-- Control-flow terminator at the end of a ZIR basic block. -/
inductive ZirTerm where
  | ret  (r : VReg)
  | jmp  (target : BlockId)
  | brIf (cond : VReg) (tTarget fTarget : BlockId)
  deriving Repr, DecidableEq, BEq

/-- Single ZIR SSA instruction with source byte span anchor. -/
structure ZirInst where
  dst       : VReg
  op        : ZirOp
  spanStart : ByteOff
  spanEnd   : ByteOff
  deriving Repr, DecidableEq, BEq

/-- Single ZIR basic block. -/
structure ZirBlock where
  id    : BlockId
  insts : List ZirInst
  term  : ZirTerm
  deriving Repr, DecidableEq, BEq

/-- Single ZIR function with specialization clone budget and SIMD eligibility metadata. -/
structure ZirFunc where
  id           : FuncId
  spanStart    : ByteOff
  spanEnd      : ByteOff
  entry        : BlockId
  blocks       : List ZirBlock
  cloneBudget  : Nat
  simdEligible : Bool
  deriving Repr, DecidableEq, BEq

/-- Complete ZIR compilation unit (module). -/
structure ZirModule where
  funcs    : List ZirFunc
  mainFunc : FuncId
  deriving Repr, DecidableEq, BEq

/-- Concrete finite register file for executable and formal ZIR semantics. -/
abbrev RegFile := List (VReg × Int)

/-- Concrete finite heap/slot memory for executable and formal ZIR semantics. -/
abbrev HeapMem := List (Nat × Int)

/-- Look up virtual register `r` in `rf` (defaulting to `0`). -/
def regGet : RegFile → VReg → Int
  | [], _ => 0
  | (k, v) :: rest, r => if k == r then v else regGet rest r

/-- Update virtual register `r` to `v` in `rf`. -/
def regSet (rf : RegFile) (r : VReg) (v : Int) : RegFile :=
  (r, v) :: rf

/-- Look up address `addr` in `h` (defaulting to `0`). -/
def heapGet : HeapMem → Nat → Int
  | [], _ => 0
  | (k, v) :: rest, addr => if k == addr then v else heapGet rest addr

/-- Store `v` at address `addr` in `h`. -/
def heapSet (h : HeapMem) (addr : Nat) (v : Int) : HeapMem :=
  (addr, v) :: h

theorem regGet_regSet_same (rf : RegFile) (r : VReg) (v : Int) :
    regGet (regSet rf r v) r = v := by
  simp [regSet, regGet]

theorem regGet_regSet_other (rf : RegFile) (r1 r2 : VReg) (v : Int) (h : r1 ≠ r2) :
    regGet (regSet rf r1 v) r2 = regGet rf r2 := by
  have hne : (r1 == r2) = false := beq_false_of_ne h
  simp [regSet, regGet, hne]

theorem heapGet_heapSet_same (h : HeapMem) (a : Nat) (v : Int) :
    heapGet (heapSet h a v) a = v := by
  simp [heapSet, heapGet]

/-- Execution state for ZIR operational semantics. -/
structure ExecState where
  regs    : RegFile
  heap    : HeapMem
  rcDelta : Int
  trace   : List Int
  deriving Repr, DecidableEq, BEq

/-- Empty initial execution state. -/
def ExecState.empty : ExecState :=
  { regs := [], heap := [], rcDelta := 0, trace := [] }

/-- Deterministic big-step evaluation of one `ZirOp`. -/
def evalOp (st : ExecState) : ZirOp → Int × ExecState
  | .constInt v => (v, st)
  | .add a b => (regGet st.regs a + regGet st.regs b, st)
  | .sub a b => (regGet st.regs a - regGet st.regs b, st)
  | .mul a b => (regGet st.regs a * regGet st.regs b, st)
  | .mov a => (regGet st.regs a, st)
  | .arrayLoad base idx _checked =>
    let addr := (regGet st.regs base + regGet st.regs idx).toNat
    (heapGet st.heap addr, st)
  | .vecAdd4 a b => (regGet st.regs a + regGet st.regs b, st)
  | .rcInc obj unique _elseCap =>
    let v := regGet st.regs obj
    let d : Int := if unique then 0 else 1
    (v, { st with rcDelta := st.rcDelta + d })
  | .rcDec obj unique =>
    let v := regGet st.regs obj
    let d : Int := if unique then 0 else -1
    (v, { st with rcDelta := st.rcDelta + d })
  | .allocStruct slot initVal _scalarized _escapes =>
    let v := regGet st.regs initVal
    (v, { st with heap := heapSet st.heap slot v })
  | .callDirect callee arg _spec _cost =>
    let v := regGet st.regs arg
    let res := v + Int.ofNat callee
    (res, { st with trace := st.trace ++ [res] })
  | .callExternal ext arg =>
    let v := regGet st.regs arg
    let res := v + Int.ofNat ext + 100
    (res, { st with trace := st.trace ++ [res] })
  | .fuseStep p c _fused _fanout =>
    (regGet st.regs p + regGet st.regs c, st)

/-- Execute a single ZIR instruction, binding `inst.dst`. -/
def evalInst (st : ExecState) (inst : ZirInst) : ExecState :=
  let (v, st') := evalOp st inst.op
  { st' with regs := regSet st'.regs inst.dst v }

/-- Execute a sequence of ZIR instructions in order. -/
def evalInsts : ExecState → List ZirInst → ExecState
  | st, []      => st
  | st, i :: is => evalInsts (evalInst st i) is

theorem evalInsts_nil (st : ExecState) : evalInsts st [] = st := rfl

theorem evalInsts_append (st : ExecState) (xs ys : List ZirInst) :
    evalInsts st (xs ++ ys) = evalInsts (evalInsts st xs) ys := by
  induction xs generalizing st with
  | nil => rfl
  | cons x xs ih => exact ih (evalInst st x)

/-- Look up a basic block by `BlockId`. -/
def findBlock : List ZirBlock → BlockId → Option ZirBlock
  | [], _ => none
  | b :: bs, bid => if b.id == bid then some b else findBlock bs bid

/-- Look up a function by `FuncId`. -/
def findFunc : List ZirFunc → FuncId → Option ZirFunc
  | [], _ => none
  | f :: fs, fid => if f.id == fid then some f else findFunc fs fid

/-- Fuel-indexed deterministic CFG evaluator for a `ZirFunc`. -/
def evalFuncFuel : Nat → ZirFunc → BlockId → ExecState → Option (Int × ExecState)
  | 0, _, _, _ => none
  | fuel + 1, f, bid, st =>
    match findBlock f.blocks bid with
    | none => none
    | some blk =>
      let st' := evalInsts st blk.insts
      match blk.term with
      | .ret r => some (regGet st'.regs r, st')
      | .jmp target => evalFuncFuel fuel f target st'
      | .brIf cond tTarget fTarget =>
        let nextBid := if regGet st'.regs cond != 0 then tTarget else fTarget
        evalFuncFuel fuel f nextBid st'

/-- Fuel-indexed deterministic module evaluator starting at `m.mainFunc`. -/
def evalModule (fuel : Nat) (m : ZirModule) (st : ExecState) : Option (Int × ExecState) :=
  match findFunc m.funcs m.mainFunc with
  | none => none
  | some f => evalFuncFuel fuel f f.entry st

theorem evalModule_congr {fuel : Nat} {m1 m2 : ZirModule} {st : ExecState} (h : m1 = m2) :
    evalModule fuel m1 st = evalModule fuel m2 st := by
  rw [h]

/-! ============================================================================
    Part 4: Compositional Multi-Pass Optimizer with Side-Channel `OptFallback`
            Emission (Carrier Fusion, RC Specialize, Vectorize, SROA, PE Budget)
    ============================================================================ -/

/-- Canonical pass IDs mirroring `zed/selfhost/opt/fallback_ledger/pass_collect.zed`
    and `zed/selfhost/driver/pe_clone_budget.zed`. -/
def PASS_CARRIER_FUSE    : PassId := 1
def PASS_RC_SPECIALIZE   : PassId := 2
def PASS_VECTORIZE       : PassId := 3
def PASS_SROA            : PassId := 4
def PASS_PE_CLONE_BUDGET : PassId := 5

/-- Conditionally record `entry` into `l` iff `cfg.isActive = true`.
    When remarks and `--opt-notes` are disabled, this is a zero-allocation identity. -/
def recordIfActive (cfg : RemarkEmissionCfg) (l : FallbackLedger) (entry : OptFallback) :
    FallbackLedger :=
  if cfg.isActive then ledgerRecord l entry else l

theorem recordIfActive_silent {cfg : RemarkEmissionCfg} (h : cfg.isActive = false)
    (l : FallbackLedger) (e : OptFallback) :
    recordIfActive cfg l e = l := by
  simp [recordIfActive, h]

theorem recordIfActive_cap_bound (cfg : RemarkEmissionCfg) (l : FallbackLedger) (e : OptFallback)
    (hBound : l.entries.length ≤ l.cap) :
    (recordIfActive cfg l e).entries.length ≤ (recordIfActive cfg l e).cap := by
  unfold recordIfActive
  cases cfg.isActive
  · exact hBound
  · exact ledgerRecord_cap_bound l e hBound

theorem recordIfActive_preserves_cap (cfg : RemarkEmissionCfg) (l : FallbackLedger)
    (e : OptFallback) :
    (recordIfActive cfg l e).cap = l.cap := by
  unfold recordIfActive
  cases cfg.isActive
  · rfl
  · exact ledgerRecord_preserves_cap l e

/-- Signature of an instrumented optimizer pass: transforms a `ZirModule` while
    optionally recording `OptFallback` remarks into a side-channel `FallbackLedger`. -/
abbrev OptPassFn := RemarkEmissionCfg → ZirModule → FallbackLedger → (ZirModule × FallbackLedger)

/-- Structural IR-Purity and Side-Channel Contract for an optimizer pass:
    1. Emitted `ZirModule` is completely invariant to `RemarkEmissionCfg` and initial `FallbackLedger`.
    2. When `cfg.isActive = false`, the ledger is untouched (zero-allocation overhead).
    3. Ledger capacity bound `entries.length ≤ cap` is preserved.
    4. Ledger `cap` field is preserved. -/
structure PassIRPure (p : OptPassFn) : Prop where
  irInvariant :
    ∀ (cfg1 cfg2 : RemarkEmissionCfg) (m : ZirModule) (l1 l2 : FallbackLedger),
      (p cfg1 m l1).1 = (p cfg2 m l2).1
  silentNoOp :
    ∀ (cfg : RemarkEmissionCfg) (m : ZirModule) (l : FallbackLedger),
      cfg.isActive = false → (p cfg m l).2 = l
  capBoundPreserved :
    ∀ (cfg : RemarkEmissionCfg) (m : ZirModule) (l : FallbackLedger),
      l.entries.length ≤ l.cap → (p cfg m l).2.entries.length ≤ (p cfg m l).2.cap
  capPreserved :
    ∀ (cfg : RemarkEmissionCfg) (m : ZirModule) (l : FallbackLedger),
      (p cfg m l).2.cap = l.cap

/-- Sequential composition of two instrumented optimizer passes. -/
def composePass (p1 p2 : OptPassFn) : OptPassFn :=
  fun cfg m l =>
    let (m1, l1) := p1 cfg m l
    p2 cfg m1 l1

/-- Run a list of instrumented optimizer passes in sequence. -/
def runPipeline : List OptPassFn → OptPassFn
  | [] => fun _ m l => (m, l)
  | p :: ps => composePass p (runPipeline ps)

theorem idPass_irPure : PassIRPure (fun _ m l => (m, l)) where
  irInvariant := fun _ _ _ _ _ => rfl
  silentNoOp := fun _ _ _ _ => rfl
  capBoundPreserved := fun _ _ _ h => h
  capPreserved := fun _ _ _ => rfl

theorem composePass_irPure {p1 p2 : OptPassFn}
    (hp1 : PassIRPure p1) (hp2 : PassIRPure p2) :
    PassIRPure (composePass p1 p2) where
  irInvariant := by
    intro cfg1 cfg2 m l1 l2
    unfold composePass
    dsimp only
    have h1 : (p1 cfg1 m l1).1 = (p1 cfg2 m l2).1 := hp1.irInvariant cfg1 cfg2 m l1 l2
    rw [h1]
    exact hp2.irInvariant cfg1 cfg2 (p1 cfg2 m l2).1 (p1 cfg1 m l1).2 (p1 cfg2 m l2).2
  silentNoOp := by
    intro cfg m l hSil
    unfold composePass
    dsimp only
    have h1 : (p1 cfg m l).2 = l := hp1.silentNoOp cfg m l hSil
    have h2 : (p2 cfg (p1 cfg m l).1 (p1 cfg m l).2).2 = (p1 cfg m l).2 :=
      hp2.silentNoOp cfg (p1 cfg m l).1 (p1 cfg m l).2 hSil
    rw [h2, h1]
  capBoundPreserved := by
    intro cfg m l hBound
    unfold composePass
    dsimp only
    exact hp2.capBoundPreserved cfg (p1 cfg m l).1 (p1 cfg m l).2
      (hp1.capBoundPreserved cfg m l hBound)
  capPreserved := by
    intro cfg m l
    unfold composePass
    dsimp only
    rw [hp2.capPreserved cfg (p1 cfg m l).1 (p1 cfg m l).2, hp1.capPreserved cfg m l]

theorem runPipeline_irPure (passes : List OptPassFn)
    (hAll : ∀ p ∈ passes, PassIRPure p) :
    PassIRPure (runPipeline passes) := by
  induction passes with
  | nil => exact idPass_irPure
  | cons p ps ih =>
    apply composePass_irPure
    · exact hAll p (by simp)
    · exact ih (fun q hq => hAll q (List.mem_cons_of_mem p hq))

/-! ### Generic Pure-IR / Side-Channel Instruction Pass Builder -/

/-- Pure instruction-level map over a block (no ledger, no `RemarkEmissionCfg`). -/
def mapBlockInsts (tx : ZirFunc → ZirInst → ZirInst) (f : ZirFunc) (b : ZirBlock) : ZirBlock :=
  { b with insts := b.insts.map (tx f) }

/-- Pure instruction-level map over a function. -/
def mapFuncInsts (tx : ZirFunc → ZirInst → ZirInst) (f : ZirFunc) : ZirFunc :=
  { f with blocks := f.blocks.map (mapBlockInsts tx f) }

/-- Pure instruction-level map over a module. -/
def mapModuleInsts (tx : ZirFunc → ZirInst → ZirInst) (m : ZirModule) : ZirModule :=
  { m with funcs := m.funcs.map (mapFuncInsts tx) }

/-- Side-channel instruction list runner: applies `tx` to each instruction and optionally
    records an `OptFallback` produced by `fb` when `cfg.isActive = true`. -/
def runInstsSideChannel (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (f : ZirFunc) :
    List ZirInst → FallbackLedger → (List ZirInst × FallbackLedger)
  | [], l => ([], l)
  | inst :: rest, l =>
    let inst' := tx f inst
    let l1 := match fb f inst with
      | none => l
      | some e => recordIfActive cfg l e
    let (rest', l2) := runInstsSideChannel tx fb cfg f rest l1
    (inst' :: rest', l2)

/-- Side-channel block list runner. -/
def runBlocksSideChannel (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (f : ZirFunc) :
    List ZirBlock → FallbackLedger → (List ZirBlock × FallbackLedger)
  | [], l => ([], l)
  | blk :: rest, l =>
    let (insts', l1) := runInstsSideChannel tx fb cfg f blk.insts l
    let blk' := { blk with insts := insts' }
    let (rest', l2) := runBlocksSideChannel tx fb cfg f rest l1
    (blk' :: rest', l2)

/-- Side-channel function list runner. -/
def runFuncsSideChannel (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) :
    List ZirFunc → FallbackLedger → (List ZirFunc × FallbackLedger)
  | [], l => ([], l)
  | f :: rest, l =>
    let (blocks', l1) := runBlocksSideChannel tx fb cfg f f.blocks l
    let f' := { f with blocks := blocks' }
    let (rest', l2) := runFuncsSideChannel tx fb cfg rest l1
    (f' :: rest', l2)

/-- Build an instrumented `OptPassFn` from a pure instruction transform `tx` and a
    side-channel fallback emitter `fb`. -/
def mkSideChannelInstPass (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback) : OptPassFn :=
  fun cfg m l =>
    let (funcs', l') := runFuncsSideChannel tx fb cfg m.funcs l
    ({ m with funcs := funcs' }, l')

theorem runInstsSideChannel_fst (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (f : ZirFunc) (insts : List ZirInst) (l : FallbackLedger) :
    (runInstsSideChannel tx fb cfg f insts l).1 = insts.map (tx f) := by
  induction insts generalizing l with
  | nil => rfl
  | cons inst rest ih =>
    unfold runInstsSideChannel
    simp only [List.map_cons]
    rw [ih]

theorem runInstsSideChannel_silent (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (hSil : cfg.isActive = false)
    (f : ZirFunc) (insts : List ZirInst) (l : FallbackLedger) :
    (runInstsSideChannel tx fb cfg f insts l).2 = l := by
  induction insts generalizing l with
  | nil => rfl
  | cons inst rest ih =>
    unfold runInstsSideChannel
    cases fb f inst with
    | none => exact ih l
    | some e =>
      simp only [recordIfActive_silent hSil]
      exact ih l

theorem runInstsSideChannel_cap_bound (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (f : ZirFunc) (insts : List ZirInst) (l : FallbackLedger)
    (hBound : l.entries.length ≤ l.cap) :
    (runInstsSideChannel tx fb cfg f insts l).2.entries.length ≤
      (runInstsSideChannel tx fb cfg f insts l).2.cap := by
  induction insts generalizing l with
  | nil => exact hBound
  | cons inst rest ih =>
    unfold runInstsSideChannel
    cases fb f inst with
    | none => exact ih l hBound
    | some e => exact ih (recordIfActive cfg l e) (recordIfActive_cap_bound cfg l e hBound)

theorem runInstsSideChannel_cap (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (f : ZirFunc) (insts : List ZirInst) (l : FallbackLedger) :
    (runInstsSideChannel tx fb cfg f insts l).2.cap = l.cap := by
  induction insts generalizing l with
  | nil => rfl
  | cons inst rest ih =>
    unfold runInstsSideChannel
    cases fb f inst with
    | none => exact ih l
    | some e =>
      rw [ih (recordIfActive cfg l e), recordIfActive_preserves_cap]

theorem runBlocksSideChannel_fst (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (f : ZirFunc) (blks : List ZirBlock) (l : FallbackLedger) :
    (runBlocksSideChannel tx fb cfg f blks l).1 = blks.map (mapBlockInsts tx f) := by
  induction blks generalizing l with
  | nil => rfl
  | cons blk rest ih =>
    unfold runBlocksSideChannel mapBlockInsts
    simp only [List.map_cons]
    congr 1
    · congr 1
      exact runInstsSideChannel_fst tx fb cfg f blk.insts l
    · exact ih _

theorem runBlocksSideChannel_silent (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (hSil : cfg.isActive = false)
    (f : ZirFunc) (blks : List ZirBlock) (l : FallbackLedger) :
    (runBlocksSideChannel tx fb cfg f blks l).2 = l := by
  induction blks generalizing l with
  | nil => rfl
  | cons blk rest ih =>
    unfold runBlocksSideChannel
    simp only []
    rw [ih, runInstsSideChannel_silent tx fb cfg hSil f blk.insts l]

theorem runBlocksSideChannel_cap_bound (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (f : ZirFunc) (blks : List ZirBlock) (l : FallbackLedger)
    (hBound : l.entries.length ≤ l.cap) :
    (runBlocksSideChannel tx fb cfg f blks l).2.entries.length ≤
      (runBlocksSideChannel tx fb cfg f blks l).2.cap := by
  induction blks generalizing l with
  | nil => exact hBound
  | cons blk rest ih =>
    unfold runBlocksSideChannel
    exact ih _ (runInstsSideChannel_cap_bound tx fb cfg f blk.insts l hBound)

theorem runBlocksSideChannel_cap (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (f : ZirFunc) (blks : List ZirBlock) (l : FallbackLedger) :
    (runBlocksSideChannel tx fb cfg f blks l).2.cap = l.cap := by
  induction blks generalizing l with
  | nil => rfl
  | cons blk rest ih =>
    unfold runBlocksSideChannel
    rw [ih, runInstsSideChannel_cap]

theorem runFuncsSideChannel_fst (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (funcs : List ZirFunc) (l : FallbackLedger) :
    (runFuncsSideChannel tx fb cfg funcs l).1 = funcs.map (mapFuncInsts tx) := by
  induction funcs generalizing l with
  | nil => rfl
  | cons f rest ih =>
    unfold runFuncsSideChannel mapFuncInsts
    simp only [List.map_cons]
    congr 1
    · congr 1
      exact runBlocksSideChannel_fst tx fb cfg f f.blocks l
    · exact ih _

theorem runFuncsSideChannel_silent (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (hSil : cfg.isActive = false)
    (funcs : List ZirFunc) (l : FallbackLedger) :
    (runFuncsSideChannel tx fb cfg funcs l).2 = l := by
  induction funcs generalizing l with
  | nil => rfl
  | cons f rest ih =>
    unfold runFuncsSideChannel
    simp only []
    rw [ih, runBlocksSideChannel_silent tx fb cfg hSil f f.blocks l]

theorem runFuncsSideChannel_cap_bound (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (funcs : List ZirFunc) (l : FallbackLedger)
    (hBound : l.entries.length ≤ l.cap) :
    (runFuncsSideChannel tx fb cfg funcs l).2.entries.length ≤
      (runFuncsSideChannel tx fb cfg funcs l).2.cap := by
  induction funcs generalizing l with
  | nil => exact hBound
  | cons f rest ih =>
    unfold runFuncsSideChannel
    exact ih _ (runBlocksSideChannel_cap_bound tx fb cfg f f.blocks l hBound)

theorem runFuncsSideChannel_cap (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (funcs : List ZirFunc) (l : FallbackLedger) :
    (runFuncsSideChannel tx fb cfg funcs l).2.cap = l.cap := by
  induction funcs generalizing l with
  | nil => rfl
  | cons f rest ih =>
    unfold runFuncsSideChannel
    rw [ih, runBlocksSideChannel_cap]

theorem mkSideChannelInstPass_ir_eq_pureMap (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback)
    (cfg : RemarkEmissionCfg) (m : ZirModule) (l : FallbackLedger) :
    (mkSideChannelInstPass tx fb cfg m l).1 = mapModuleInsts tx m := by
  unfold mkSideChannelInstPass mapModuleInsts
  simp only []
  congr 1
  exact runFuncsSideChannel_fst tx fb cfg m.funcs l

theorem mkSideChannelInstPass_irPure (tx : ZirFunc → ZirInst → ZirInst)
    (fb : ZirFunc → ZirInst → Option OptFallback) :
    PassIRPure (mkSideChannelInstPass tx fb) where
  irInvariant := by
    intro cfg1 cfg2 m l1 l2
    rw [mkSideChannelInstPass_ir_eq_pureMap, mkSideChannelInstPass_ir_eq_pureMap]
  silentNoOp := by
    intro cfg m l hSil
    unfold mkSideChannelInstPass
    exact runFuncsSideChannel_silent tx fb cfg hSil m.funcs l
  capBoundPreserved := by
    intro cfg m l hBound
    unfold mkSideChannelInstPass
    exact runFuncsSideChannel_cap_bound tx fb cfg m.funcs l hBound
  capPreserved := by
    intro cfg m l
    unfold mkSideChannelInstPass
    exact runFuncsSideChannel_cap tx fb cfg m.funcs l

/-! ### 5 Concrete Production-Mirrored Optimizer Passes -/

/-- Pass 1 (`carrier_fuse`): fuses `fuseStep` when `fanout ≤ 1`; otherwise declines
    fusion and emits `#fusionDeclined` / `#fusionStreamDeclined`. -/
def txCarrierFuse (_f : ZirFunc) (inst : ZirInst) : ZirInst :=
  match inst.op with
  | .fuseStep p c false fanout =>
    if fanout ≤ 1 then { inst with op := .fuseStep p c true fanout } else inst
  | _ => inst

def fbCarrierFuse (f : ZirFunc) (inst : ZirInst) : Option OptFallback :=
  match inst.op with
  | .fuseStep _ _ false fanout =>
    if fanout ≤ 1 then none
    else some
      { funcId    := f.id
        spanStart := inst.spanStart
        spanEnd   := inst.spanEnd
        loss      := .fusionDeclined
        cause     := { passId := PASS_CARRIER_FUSE, reason := .fusionStreamDeclined, detailHash := fanout } }
  | _ => none

def passCarrierFuse : OptPassFn := mkSideChannelInstPass txCarrierFuse fbCarrierFuse

/-- Pass 2 (`rc_specialize`): specializes `rcInc` when not `elseCaptured`; otherwise
    emits `#sharedRc` / `#umpElseHandleCapture`. Non-unique `rcDec` emits `#umpCowRcGtOne`. -/
def txRcSpecialize (_f : ZirFunc) (inst : ZirInst) : ZirInst :=
  match inst.op with
  | .rcInc obj false false => { inst with op := .rcInc obj true false }
  | _ => inst

def fbRcSpecialize (f : ZirFunc) (inst : ZirInst) : Option OptFallback :=
  match inst.op with
  | .rcInc _ false true =>
    some
      { funcId    := f.id
        spanStart := inst.spanStart
        spanEnd   := inst.spanEnd
        loss      := .sharedRc
        cause     := { passId := PASS_RC_SPECIALIZE, reason := .umpElseHandleCapture, detailHash := inst.dst } }
  | .rcDec _ false =>
    some
      { funcId    := f.id
        spanStart := inst.spanStart
        spanEnd   := inst.spanEnd
        loss      := .sharedRc
        cause     := { passId := PASS_RC_SPECIALIZE, reason := .umpCowRcGtOne, detailHash := inst.dst } }
  | _ => none

def passRcSpecialize : OptPassFn := mkSideChannelInstPass txRcSpecialize fbRcSpecialize

/-- Pass 3 (`vectorize`): promotes `add` to `vecAdd4` when `f.simdEligible = true`;
    otherwise preserves scalar `add` and emits `#simdDeclined` / `#simdLoopDeclined`. -/
def txVectorize (f : ZirFunc) (inst : ZirInst) : ZirInst :=
  match inst.op with
  | .add a b =>
    if f.simdEligible then { inst with op := .vecAdd4 a b } else inst
  | _ => inst

def fbVectorize (f : ZirFunc) (inst : ZirInst) : Option OptFallback :=
  match inst.op with
  | .add _ _ =>
    if f.simdEligible then none
    else some
      { funcId    := f.id
        spanStart := inst.spanStart
        spanEnd   := inst.spanEnd
        loss      := .simdDeclined
        cause     := { passId := PASS_VECTORIZE, reason := .simdLoopDeclined, detailHash := inst.dst } }
  | _ => none

def passVectorize : OptPassFn := mkSideChannelInstPass txVectorize fbVectorize

/-- Pass 4 (`sroa`): scalarizes non-escaping `allocStruct`; when `escapes = true`,
    retains plain frame and emits `#plainFrame` / `#sroaSkipped`. -/
def txSroa (_f : ZirFunc) (inst : ZirInst) : ZirInst :=
  match inst.op with
  | .allocStruct slot initVal false false =>
    { inst with op := .allocStruct slot initVal true false }
  | _ => inst

def fbSroa (f : ZirFunc) (inst : ZirInst) : Option OptFallback :=
  match inst.op with
  | .allocStruct slot _ false true =>
    some
      { funcId    := f.id
        spanStart := inst.spanStart
        spanEnd   := inst.spanEnd
        loss      := .plainFrame
        cause     := { passId := PASS_SROA, reason := .sroaSkipped, detailHash := slot } }
  | _ => none

def passSroa : OptPassFn := mkSideChannelInstPass txSroa fbSroa

/-- Pass 5 (`pe_clone_budget`): stateful clone-budget gate mirroring `pe_clone_budget.zed`!
    Specializes `callDirect` while `cost ≤ remBudget`, deducting `cost` from `remBudget`.
    When over budget, leaves `specialized = false` and records `#outgrown` / `#peCloneBudgetCap`.
    Also records `#calledExternal` on `callExternal` and `#boundsDynamic` on checked `arrayLoad`. -/
def runPeInsts (cfg : RemarkEmissionCfg) (fid : FuncId) :
    Nat → List ZirInst → FallbackLedger → (List ZirInst × Nat × FallbackLedger)
  | rem, [], l => ([], rem, l)
  | rem, inst :: rest, l =>
    match inst.op with
    | .callDirect callee arg false cost =>
      if cost ≤ rem then
        let inst' := { inst with op := .callDirect callee arg true cost }
        let (rest', rem', l') := runPeInsts cfg fid (rem - cost) rest l
        (inst' :: rest', rem', l')
      else
        let entry : OptFallback :=
          { funcId    := fid
            spanStart := inst.spanStart
            spanEnd   := inst.spanEnd
            loss      := .outgrown
            cause     := { passId := PASS_PE_CLONE_BUDGET, reason := .peCloneBudgetCap, detailHash := cost } }
        let l1 := recordIfActive cfg l entry
        let (rest', rem', l') := runPeInsts cfg fid rem rest l1
        (inst :: rest', rem', l')
    | .callExternal ext _ =>
      let entry : OptFallback :=
        { funcId    := fid
          spanStart := inst.spanStart
          spanEnd   := inst.spanEnd
          loss      := .calledExternal
          cause     := { passId := PASS_PE_CLONE_BUDGET, reason := .externalCallOpaque, detailHash := ext } }
      let l1 := recordIfActive cfg l entry
      let (rest', rem', l') := runPeInsts cfg fid rem rest l1
      (inst :: rest', rem', l')
    | .arrayLoad _ _ true =>
      let entry : OptFallback :=
        { funcId    := fid
          spanStart := inst.spanStart
          spanEnd   := inst.spanEnd
          loss      := .boundsDynamic
          cause     := { passId := PASS_PE_CLONE_BUDGET, reason := .boundsCheckDynamic, detailHash := inst.dst } }
      let l1 := recordIfActive cfg l entry
      let (rest', rem', l') := runPeInsts cfg fid rem rest l1
      (inst :: rest', rem', l')
    | _ =>
      let (rest', rem', l') := runPeInsts cfg fid rem rest l
      (inst :: rest', rem', l')

/-- Pure reference clone-budget instruction transform (no `cfg`, no `FallbackLedger`). -/
def runPeInstsPure : Nat → List ZirInst → (List ZirInst × Nat)
  | rem, [] => ([], rem)
  | rem, inst :: rest =>
    match inst.op with
    | .callDirect callee arg false cost =>
      if cost ≤ rem then
        let inst' := { inst with op := .callDirect callee arg true cost }
        let (rest', rem') := runPeInstsPure (rem - cost) rest
        (inst' :: rest', rem')
      else
        let (rest', rem') := runPeInstsPure rem rest
        (inst :: rest', rem')
    | _ =>
      let (rest', rem') := runPeInstsPure rem rest
      (inst :: rest', rem')

theorem runPeInsts_ir_and_rem (cfg : RemarkEmissionCfg) (fid : FuncId)
    (rem : Nat) (insts : List ZirInst) (l : FallbackLedger) :
    (runPeInsts cfg fid rem insts l).1 = (runPeInstsPure rem insts).1 ∧
    (runPeInsts cfg fid rem insts l).2.1 = (runPeInstsPure rem insts).2 := by
  induction insts generalizing rem l with
  | nil => exact ⟨rfl, rfl⟩
  | cons inst rest ih =>
    unfold runPeInsts runPeInstsPure
    cases inst.op with
    | callDirect callee arg spec cost =>
      cases spec with
      | false =>
        by_cases hle : cost ≤ rem
        · simp only [hle, ↓reduceIte]
          obtain ⟨h1, h2⟩ := ih (rem - cost) l
          exact ⟨by rw [h1], h2⟩
        · simp only [hle, ↓reduceIte]
          obtain ⟨h1, h2⟩ := ih rem (recordIfActive cfg l _)
          exact ⟨by rw [h1], h2⟩
      | true =>
        dsimp only
        obtain ⟨h1, h2⟩ := ih rem l
        exact ⟨by rw [h1], h2⟩
    | callExternal ext arg =>
      dsimp only
      obtain ⟨h1, h2⟩ := ih rem (recordIfActive cfg l _)
      exact ⟨by rw [h1], h2⟩
    | arrayLoad base idx checked =>
      cases checked with
      | true =>
        dsimp only
        obtain ⟨h1, h2⟩ := ih rem (recordIfActive cfg l _)
        exact ⟨by rw [h1], h2⟩
      | false =>
        dsimp only
        obtain ⟨h1, h2⟩ := ih rem l
        exact ⟨by rw [h1], h2⟩
    | constInt _ | add _ _ | sub _ _ | mul _ _ | mov _ | vecAdd4 _ _
    | rcInc _ _ _ | rcDec _ _ | allocStruct _ _ _ _ | fuseStep _ _ _ _ =>
      dsimp only
      obtain ⟨h1, h2⟩ := ih rem l
      exact ⟨by rw [h1], h2⟩

theorem runPeInsts_silent (cfg : RemarkEmissionCfg) (hSil : cfg.isActive = false)
    (fid : FuncId) (rem : Nat) (insts : List ZirInst) (l : FallbackLedger) :
    (runPeInsts cfg fid rem insts l).2.2 = l := by
  induction insts generalizing rem l with
  | nil => rfl
  | cons inst rest ih =>
    unfold runPeInsts
    cases inst.op with
    | callDirect callee arg spec cost =>
      cases spec with
      | false =>
        by_cases hle : cost ≤ rem
        · simp only [hle, ↓reduceIte]; exact ih (rem - cost) l
        · simp only [hle, ↓reduceIte, recordIfActive_silent hSil]; exact ih rem l
      | true => exact ih rem l
    | callExternal ext arg =>
      simp only [recordIfActive_silent hSil]; exact ih rem l
    | arrayLoad base idx checked =>
      cases checked with
      | true => simp only [recordIfActive_silent hSil]; exact ih rem l
      | false => exact ih rem l
    | constInt _ | add _ _ | sub _ _ | mul _ _ | mov _ | vecAdd4 _ _
    | rcInc _ _ _ | rcDec _ _ | allocStruct _ _ _ _ | fuseStep _ _ _ _ =>
      exact ih rem l

theorem runPeInsts_cap_bound (cfg : RemarkEmissionCfg) (fid : FuncId)
    (rem : Nat) (insts : List ZirInst) (l : FallbackLedger)
    (hBound : l.entries.length ≤ l.cap) :
    (runPeInsts cfg fid rem insts l).2.2.entries.length ≤
      (runPeInsts cfg fid rem insts l).2.2.cap := by
  induction insts generalizing rem l with
  | nil => exact hBound
  | cons inst rest ih =>
    unfold runPeInsts
    cases inst.op with
    | callDirect callee arg spec cost =>
      cases spec with
      | false =>
        by_cases hle : cost ≤ rem
        · simp only [hle, ↓reduceIte]; exact ih (rem - cost) l hBound
        · simp only [hle, ↓reduceIte]
          exact ih rem _ (recordIfActive_cap_bound cfg l _ hBound)
      | true => exact ih rem l hBound
    | callExternal ext arg =>
      exact ih rem _ (recordIfActive_cap_bound cfg l _ hBound)
    | arrayLoad base idx checked =>
      cases checked with
      | true => exact ih rem _ (recordIfActive_cap_bound cfg l _ hBound)
      | false => exact ih rem l hBound
    | constInt _ | add _ _ | sub _ _ | mul _ _ | mov _ | vecAdd4 _ _
    | rcInc _ _ _ | rcDec _ _ | allocStruct _ _ _ _ | fuseStep _ _ _ _ =>
      exact ih rem l hBound

theorem runPeInsts_cap (cfg : RemarkEmissionCfg) (fid : FuncId)
    (rem : Nat) (insts : List ZirInst) (l : FallbackLedger) :
    (runPeInsts cfg fid rem insts l).2.2.cap = l.cap := by
  induction insts generalizing rem l with
  | nil => rfl
  | cons inst rest ih =>
    unfold runPeInsts
    cases inst.op with
    | callDirect callee arg spec cost =>
      cases spec with
      | false =>
        by_cases hle : cost ≤ rem
        · simp only [hle, ↓reduceIte]; exact ih (rem - cost) l
        · simp only [hle, ↓reduceIte]
          rw [ih rem _, recordIfActive_preserves_cap]
      | true => exact ih rem l
    | callExternal ext arg =>
      rw [ih rem _, recordIfActive_preserves_cap]
    | arrayLoad base idx checked =>
      cases checked with
      | true => rw [ih rem _, recordIfActive_preserves_cap]
      | false => exact ih rem l
    | constInt _ | add _ _ | sub _ _ | mul _ _ | mov _ | vecAdd4 _ _
    | rcInc _ _ _ | rcDec _ _ | allocStruct _ _ _ _ | fuseStep _ _ _ _ =>
      exact ih rem l

def runPeBlocks (cfg : RemarkEmissionCfg) (fid : FuncId) :
    Nat → List ZirBlock → FallbackLedger → (List ZirBlock × Nat × FallbackLedger)
  | rem, [], l => ([], rem, l)
  | rem, blk :: rest, l =>
    let (insts', rem1, l1) := runPeInsts cfg fid rem blk.insts l
    let blk' := { blk with insts := insts' }
    let (rest', rem2, l2) := runPeBlocks cfg fid rem1 rest l1
    (blk' :: rest', rem2, l2)

def runPeBlocksPure : Nat → List ZirBlock → (List ZirBlock × Nat)
  | rem, [] => ([], rem)
  | rem, blk :: rest =>
    let (insts', rem1) := runPeInstsPure rem blk.insts
    let blk' := { blk with insts := insts' }
    let (rest', rem2) := runPeBlocksPure rem1 rest
    (blk' :: rest', rem2)

theorem runPeBlocks_ir_and_rem (cfg : RemarkEmissionCfg) (fid : FuncId)
    (rem : Nat) (blks : List ZirBlock) (l : FallbackLedger) :
    (runPeBlocks cfg fid rem blks l).1 = (runPeBlocksPure rem blks).1 ∧
    (runPeBlocks cfg fid rem blks l).2.1 = (runPeBlocksPure rem blks).2 := by
  induction blks generalizing rem l with
  | nil => exact ⟨rfl, rfl⟩
  | cons blk rest ih =>
    unfold runPeBlocks runPeBlocksPure
    dsimp only
    obtain ⟨hi1, hi2⟩ := runPeInsts_ir_and_rem cfg fid rem blk.insts l
    obtain ⟨hr1, hr2⟩ := ih (runPeInsts cfg fid rem blk.insts l).2.1
                            (runPeInsts cfg fid rem blk.insts l).2.2
    rw [hi2] at hr1 hr2
    exact ⟨by rw [hi1, hi2, hr1], by rw [hi2, hr2]⟩

theorem runPeBlocks_silent (cfg : RemarkEmissionCfg) (hSil : cfg.isActive = false)
    (fid : FuncId) (rem : Nat) (blks : List ZirBlock) (l : FallbackLedger) :
    (runPeBlocks cfg fid rem blks l).2.2 = l := by
  induction blks generalizing rem l with
  | nil => rfl
  | cons blk rest ih =>
    unfold runPeBlocks
    simp only []
    rw [ih, runPeInsts_silent cfg hSil fid rem blk.insts l]

theorem runPeBlocks_cap_bound (cfg : RemarkEmissionCfg) (fid : FuncId)
    (rem : Nat) (blks : List ZirBlock) (l : FallbackLedger)
    (hBound : l.entries.length ≤ l.cap) :
    (runPeBlocks cfg fid rem blks l).2.2.entries.length ≤
      (runPeBlocks cfg fid rem blks l).2.2.cap := by
  induction blks generalizing rem l with
  | nil => exact hBound
  | cons blk rest ih =>
    unfold runPeBlocks
    exact ih _ _ (runPeInsts_cap_bound cfg fid rem blk.insts l hBound)

theorem runPeBlocks_cap (cfg : RemarkEmissionCfg) (fid : FuncId)
    (rem : Nat) (blks : List ZirBlock) (l : FallbackLedger) :
    (runPeBlocks cfg fid rem blks l).2.2.cap = l.cap := by
  induction blks generalizing rem l with
  | nil => rfl
  | cons blk rest ih =>
    unfold runPeBlocks
    rw [ih, runPeInsts_cap]

def runPeFuncs (cfg : RemarkEmissionCfg) :
    List ZirFunc → FallbackLedger → (List ZirFunc × FallbackLedger)
  | [], l => ([], l)
  | f :: rest, l =>
    let (blks', _, l1) := runPeBlocks cfg f.id f.cloneBudget f.blocks l
    let f' := { f with blocks := blks' }
    let (rest', l2) := runPeFuncs cfg rest l1
    (f' :: rest', l2)

def runPeFuncsPure : List ZirFunc → List ZirFunc
  | [] => []
  | f :: rest =>
    let (blks', _) := runPeBlocksPure f.cloneBudget f.blocks
    { f with blocks := blks' } :: runPeFuncsPure rest

theorem runPeFuncs_fst (cfg : RemarkEmissionCfg) (funcs : List ZirFunc) (l : FallbackLedger) :
    (runPeFuncs cfg funcs l).1 = runPeFuncsPure funcs := by
  induction funcs generalizing l with
  | nil => rfl
  | cons f rest ih =>
    unfold runPeFuncs runPeFuncsPure
    simp only []
    have h1 := (runPeBlocks_ir_and_rem cfg f.id f.cloneBudget f.blocks l).1
    rw [h1, ih]

theorem runPeFuncs_silent (cfg : RemarkEmissionCfg) (hSil : cfg.isActive = false)
    (funcs : List ZirFunc) (l : FallbackLedger) :
    (runPeFuncs cfg funcs l).2 = l := by
  induction funcs generalizing l with
  | nil => rfl
  | cons f rest ih =>
    unfold runPeFuncs
    simp only []
    rw [ih, runPeBlocks_silent cfg hSil f.id f.cloneBudget f.blocks l]

theorem runPeFuncs_cap_bound (cfg : RemarkEmissionCfg) (funcs : List ZirFunc) (l : FallbackLedger)
    (hBound : l.entries.length ≤ l.cap) :
    (runPeFuncs cfg funcs l).2.entries.length ≤ (runPeFuncs cfg funcs l).2.cap := by
  induction funcs generalizing l with
  | nil => exact hBound
  | cons f rest ih =>
    unfold runPeFuncs
    exact ih _ (runPeBlocks_cap_bound cfg f.id f.cloneBudget f.blocks l hBound)

theorem runPeFuncs_cap (cfg : RemarkEmissionCfg) (funcs : List ZirFunc) (l : FallbackLedger) :
    (runPeFuncs cfg funcs l).2.cap = l.cap := by
  induction funcs generalizing l with
  | nil => rfl
  | cons f rest ih =>
    unfold runPeFuncs
    rw [ih, runPeBlocks_cap]

/-- Pass 5: complete PE clone-budget gate pass (`OptPassFn`). -/
def passPeCloneBudget : OptPassFn :=
  fun cfg m l =>
    let (funcs', l') := runPeFuncs cfg m.funcs l
    ({ m with funcs := funcs' }, l')

theorem passCarrierFuse_irPure : PassIRPure passCarrierFuse :=
  mkSideChannelInstPass_irPure txCarrierFuse fbCarrierFuse

theorem passRcSpecialize_irPure : PassIRPure passRcSpecialize :=
  mkSideChannelInstPass_irPure txRcSpecialize fbRcSpecialize

theorem passVectorize_irPure : PassIRPure passVectorize :=
  mkSideChannelInstPass_irPure txVectorize fbVectorize

theorem passSroa_irPure : PassIRPure passSroa :=
  mkSideChannelInstPass_irPure txSroa fbSroa

theorem passPeCloneBudget_irPure : PassIRPure passPeCloneBudget where
  irInvariant := by
    intro cfg1 cfg2 m l1 l2
    unfold passPeCloneBudget
    simp only [runPeFuncs_fst]
  silentNoOp := by
    intro cfg m l hSil
    unfold passPeCloneBudget
    exact runPeFuncs_silent cfg hSil m.funcs l
  capBoundPreserved := by
    intro cfg m l hBound
    unfold passPeCloneBudget
    exact runPeFuncs_cap_bound cfg m.funcs l hBound
  capPreserved := by
    intro cfg m l
    unfold passPeCloneBudget
    exact runPeFuncs_cap cfg m.funcs l

/-- Full 5-pass `zedc` optimizer pipeline:
    `carrier_fuse → rc_specialize → vectorize → sroa → pe_clone_budget`. -/
def zedOptPasses : List OptPassFn :=
  [passCarrierFuse, passRcSpecialize, passVectorize, passSroa, passPeCloneBudget]

def zedOptPipeline : OptPassFn :=
  runPipeline zedOptPasses

theorem zedOptPipeline_irPure : PassIRPure zedOptPipeline := by
  apply runPipeline_irPure
  intro p hp
  simp only [zedOptPasses, List.mem_cons, List.not_mem_nil, or_false] at hp
  rcases hp with rfl | rfl | rfl | rfl | rfl
  · exact passCarrierFuse_irPure
  · exact passRcSpecialize_irPure
  · exact passVectorize_irPure
  · exact passSroa_irPure
  · exact passPeCloneBudget_irPure

/-- Corollary: `zedOptPipeline` produces the exact same `ZirModule` across ANY two
    `RemarkEmissionCfg`s and ANY two starting `FallbackLedger`s. -/
theorem zedOptPipeline_ir_invariant (cfg1 cfg2 : RemarkEmissionCfg) (m : ZirModule)
    (l1 l2 : FallbackLedger) :
    (zedOptPipeline cfg1 m l1).1 = (zedOptPipeline cfg2 m l2).1 :=
  zedOptPipeline_irPure.irInvariant cfg1 cfg2 m l1 l2

/-- Corollary: when remarks and `--opt-notes` are disabled, `zedOptPipeline` leaves
    the `FallbackLedger` completely untouched (zero allocations). -/
theorem zedOptPipeline_silent_zero_alloc (cfg : RemarkEmissionCfg) (hSil : cfg.isActive = false)
    (m : ZirModule) (cap : Nat) :
    (zedOptPipeline cfg m (ledgerEmpty cap)).2 = ledgerEmpty cap :=
  zedOptPipeline_irPure.silentNoOp cfg m (ledgerEmpty cap) hSil

/-- Corollary: `zedOptPipeline` always enforces the `FallbackLedger` capacity invariant. -/
theorem zedOptPipeline_cap_bound (cfg : RemarkEmissionCfg) (m : ZirModule) (cap : Nat) :
    (zedOptPipeline cfg m (ledgerEmpty cap)).2.entries.length ≤ cap := by
  have h1 := zedOptPipeline_irPure.capBoundPreserved cfg m (ledgerEmpty cap) (by simp [ledgerEmpty])
  have h2 := zedOptPipeline_irPure.capPreserved cfg m (ledgerEmpty cap)
  rw [h2] at h1
  exact h1

/-- Parallel two-shard worker optimization: splits a module's functions into two shards,
    optimizes each shard independently, and merges ledgers via `ledgerMerge`. -/
def optimizeTwoShards (cfg : RemarkEmissionCfg) (mA mB : ZirModule) (cap : Nat) :
    (ZirModule × ZirModule × FallbackLedger) :=
  let (irA, lA) := zedOptPipeline cfg mA (ledgerEmpty cap)
  let (irB, lB) := zedOptPipeline cfg mB (ledgerEmpty cap)
  (irA, irB, ledgerMerge lA lB)

/-- Parallel worker order-independence: swapping worker shard execution order produces
    identical IR for both shards AND the exact same canonical `FallbackLedger`. -/
theorem optimizeTwoShards_comm_ledger (cfg : RemarkEmissionCfg) (mA mB : ZirModule) (cap : Nat) :
    (optimizeTwoShards cfg mA mB cap).2.2 = (optimizeTwoShards cfg mB mA cap).2.2 := by
  unfold optimizeTwoShards
  exact ledgerMerge_comm _ _

/-! ============================================================================
    Part 5: Pure Low-ZIR Lowering & Concrete x86-64 / ELF Machine-Byte Encoder
    ============================================================================ -/

/-- Physical machine register index (`0..15`, modeling x86-64 GPRs RAX..R15). -/
abbrev PhysReg := Nat

/-- Lowered machine instruction representation (post register-allocation). -/
inductive MachInst where
  | movImm         (rd : PhysReg) (imm : Int)
  | addReg         (rd rs1 rs2 : PhysReg)
  | subReg         (rd rs1 rs2 : PhysReg)
  | mulReg         (rd rs1 rs2 : PhysReg)
  | movReg         (rd rs : PhysReg)
  | loadMem        (rd base idx : PhysReg) (checked : Bool)
  | vaddps         (rd rs1 rs2 : PhysReg)
  | rcBump         (rd : PhysReg) (delta : Int)
  | stackSlot      (rd : PhysReg) (slot : Nat) (scalarized : Bool)
  | callDirectMach (rd : PhysReg) (callee : FuncId) (arg : PhysReg) (specialized : Bool)
  | callExternMach (rd : PhysReg) (ext : ExternId) (arg : PhysReg)
  | jmpRel         (target : BlockId)
  | jnzRel         (cond : PhysReg) (tTarget fTarget : BlockId)
  | retOp          (r : PhysReg)
  | nop
  deriving Repr, DecidableEq, BEq

/-- Lowered machine basic block. -/
structure MachBlock where
  id    : BlockId
  insts : List MachInst
  deriving Repr, DecidableEq, BEq

/-- Lowered machine function. -/
structure MachFunc where
  id     : FuncId
  entry  : BlockId
  blocks : List MachBlock
  deriving Repr, DecidableEq, BEq

/-- Lowered machine module ready for binary encoding. -/
structure MachModule where
  funcs    : List MachFunc
  mainFunc : FuncId
  deriving Repr, DecidableEq, BEq

/-- Deterministic register allocation mapping virtual registers into 16 physical GPRs. -/
def allocPhysReg (r : VReg) : PhysReg := r % 16

/-- Pure lowering of one `ZirInst` into a `MachInst`.
    Structurally blind to `FallbackLedger` and `RemarkEmissionCfg`. -/
def lowerInst (inst : ZirInst) : MachInst :=
  let rd := allocPhysReg inst.dst
  match inst.op with
  | .constInt v => .movImm rd v
  | .add a b => .addReg rd (allocPhysReg a) (allocPhysReg b)
  | .sub a b => .subReg rd (allocPhysReg a) (allocPhysReg b)
  | .mul a b => .mulReg rd (allocPhysReg a) (allocPhysReg b)
  | .mov a => .movReg rd (allocPhysReg a)
  | .arrayLoad base idx checked =>
    .loadMem rd (allocPhysReg base) (allocPhysReg idx) checked
  | .vecAdd4 a b => .vaddps rd (allocPhysReg a) (allocPhysReg b)
  | .rcInc _obj unique _elseCap => .rcBump rd (if unique then 0 else 1)
  | .rcDec _obj unique => .rcBump rd (if unique then 0 else -1)
  | .allocStruct slot _init scalarized _escapes => .stackSlot rd slot scalarized
  | .callDirect callee arg spec _cost =>
    .callDirectMach rd callee (allocPhysReg arg) spec
  | .callExternal ext arg => .callExternMach rd ext (allocPhysReg arg)
  | .fuseStep p c _fused _fanout => .addReg rd (allocPhysReg p) (allocPhysReg c)

/-- Pure lowering of a block terminator. -/
def lowerTerm : ZirTerm → MachInst
  | .ret r => .retOp (allocPhysReg r)
  | .jmp target => .jmpRel target
  | .brIf cond tTarget fTarget => .jnzRel (allocPhysReg cond) tTarget fTarget

/-- Pure lowering of a `ZirBlock`. -/
def lowerBlock (b : ZirBlock) : MachBlock :=
  { id := b.id, insts := b.insts.map lowerInst ++ [lowerTerm b.term] }

/-- Pure lowering of a `ZirFunc`. -/
def lowerFunc (f : ZirFunc) : MachFunc :=
  { id := f.id, entry := f.entry, blocks := f.blocks.map lowerBlock }

/-- Pure lowering of an entire `ZirModule` into a `MachModule`. -/
def lowerZirToMach (m : ZirModule) : MachModule :=
  { funcs := m.funcs.map lowerFunc, mainFunc := m.mainFunc }

/-- Machine byte (`0..255`), proved `< 256` for all emitted bytes. -/
abbrev Byte := Nat

/-- Encode a `Nat` low byte (`0..255`). -/
def byteOfNat (n : Nat) : Byte := n % 256

theorem byteOfNat_lt_256 (n : Nat) : byteOfNat n < 256 :=
  Nat.mod_lt n (by decide)

/-- Encode a 16-bit unsigned integer in little-endian order. -/
def encodeU16LE (n : Nat) : List Byte :=
  [byteOfNat n, byteOfNat (n / 256)]

/-- Encode a signed integer as a 4-byte little-endian sign-magnitude byte sequence. -/
def encodeI32LE (v : Int) : List Byte :=
  let mag := v.natAbs
  let signByte : Byte := if v < 0 then 0x80 else 0x00
  [byteOfNat mag, byteOfNat (mag / 256), byteOfNat (mag / 65536), signByte]

/-- Concrete deterministic x86-64-style instruction byte encoder. -/
def encodeMachInst : MachInst → List Byte
  | .movImm rd imm => [0x48, 0xc7, byteOfNat (0xc0 + rd)] ++ encodeI32LE imm
  | .addReg rd rs1 rs2 => [0x48, 0x01, byteOfNat (rd * 16 + rs1), byteOfNat rs2]
  | .subReg rd rs1 rs2 => [0x48, 0x29, byteOfNat (rd * 16 + rs1), byteOfNat rs2]
  | .mulReg rd rs1 rs2 => [0x48, 0x0f, 0xaf, byteOfNat (rd * 16 + rs1), byteOfNat rs2]
  | .movReg rd rs => [0x48, 0x89, byteOfNat (rd * 16 + rs)]
  | .loadMem rd base idx checked =>
    [if checked then 0x8b else 0x8a, byteOfNat rd, byteOfNat base, byteOfNat idx]
  | .vaddps rd rs1 rs2 => [0xc5, 0xf8, 0x58, byteOfNat (rd * 16 + rs1), byteOfNat rs2]
  | .rcBump rd delta =>
    if delta == 0 then [0x66, 0x90]
    else [0x48, 0x83, byteOfNat rd] ++ encodeI32LE delta
  | .stackSlot rd slot scalarized =>
    [if scalarized then 0x8d else 0x89, byteOfNat rd] ++ encodeU16LE slot
  | .callDirectMach rd callee arg spec =>
    [if spec then 0xe8 else 0xe9, byteOfNat rd, byteOfNat arg] ++ encodeU16LE callee
  | .callExternMach rd ext arg =>
    [0xff, 0x15, byteOfNat rd, byteOfNat arg] ++ encodeU16LE ext
  | .jmpRel target => [0xeb] ++ encodeU16LE target
  | .jnzRel cond tTarget fTarget =>
    [0x0f, 0x85, byteOfNat cond] ++ encodeU16LE tTarget ++ encodeU16LE fTarget
  | .retOp r => [0x48, 0x89, byteOfNat r, 0xc3]
  | .nop => [0x90]

/-- Encode all instructions in a `MachBlock`. -/
def encodeMachBlock (b : MachBlock) : List Byte :=
  encodeU16LE b.id ++ (b.insts.flatMap encodeMachInst)

/-- Encode all blocks in a `MachFunc`. -/
def encodeMachFunc (f : MachFunc) : List Byte :=
  encodeU16LE f.id ++ encodeU16LE f.entry ++ (f.blocks.flatMap encodeMachBlock)

/-- Standard 8-byte ELF64 little-endian header magic prefix. -/
def elfHeaderMagic : List Byte :=
  [0x7f, 0x45, 0x4c, 0x46, 0x02, 0x01, 0x01, 0x00]

/-- Pure deterministic ELF64 machine-byte image encoder. -/
def encodeElfImage (mm : MachModule) : List Byte :=
  elfHeaderMagic ++ encodeU16LE mm.mainFunc ++ (mm.funcs.flatMap encodeMachFunc)

theorem encodeElfImage_starts_with_elf_magic (mm : MachModule) :
    (encodeElfImage mm).take 8 = elfHeaderMagic := by
  unfold encodeElfImage elfHeaderMagic
  rfl

theorem encodeElfImage_length_ge_8 (mm : MachModule) :
    8 ≤ (encodeElfImage mm).length := by
  unfold encodeElfImage elfHeaderMagic
  simp only [List.length_append, List.length_cons, List.length_nil]
  omega

theorem lowerZirToMach_congr {m1 m2 : ZirModule} (h : m1 = m2) :
    lowerZirToMach m1 = lowerZirToMach m2 := by
  rw [h]

theorem encodeElfImage_congr {mm1 mm2 : MachModule} (h : mm1 = mm2) :
    encodeElfImage mm1 = encodeElfImage mm2 := by
  rw [h]

theorem lowerZirToMach_remark_invariant (cfg1 cfg2 : RemarkEmissionCfg)
    (m : ZirModule) (l1 l2 : FallbackLedger) :
    lowerZirToMach (zedOptPipeline cfg1 m l1).1 =
    lowerZirToMach (zedOptPipeline cfg2 m l2).1 :=
  lowerZirToMach_congr (zedOptPipeline_ir_invariant cfg1 cfg2 m l1 l2)

theorem encodeElfImage_remark_invariant (cfg1 cfg2 : RemarkEmissionCfg)
    (m : ZirModule) (l1 l2 : FallbackLedger) :
    encodeElfImage (lowerZirToMach (zedOptPipeline cfg1 m l1).1) =
    encodeElfImage (lowerZirToMach (zedOptPipeline cfg2 m l2).1) :=
  encodeElfImage_congr (lowerZirToMach_remark_invariant cfg1 cfg2 m l1 l2)

theorem encodeElfImage_byte_at_invariant (cfg1 cfg2 : RemarkEmissionCfg)
    (m : ZirModule) (l1 l2 : FallbackLedger) (idx : Nat) :
    (encodeElfImage (lowerZirToMach (zedOptPipeline cfg1 m l1).1))[idx]? =
    (encodeElfImage (lowerZirToMach (zedOptPipeline cfg2 m l2).1))[idx]? := by
  rw [encodeElfImage_remark_invariant cfg1 cfg2 m l1 l2]

/-! ============================================================================
    Part 6: End-to-End Compiler Driver (`compileFull`) & Master Purity Theorems
    ============================================================================ -/

/-- Complete compiler invocation input. -/
structure CompileInput where
  mod        : ZirModule
  frontDiags : DiagBag
  policy     : DiagPolicy
  deriving Repr, DecidableEq, BEq

/-- Two compiler inputs have identical source IR, frontend diagnostics, and acceptance policy
    (`--deny-warnings` / `--strict`), differing ONLY in `RemarkEmissionCfg`. -/
def CompileInput.sameCodeAndPolicy (i1 i2 : CompileInput) : Prop :=
  i1.mod = i2.mod ∧
  i1.frontDiags = i2.frontDiags ∧
  i1.policy.sameAcceptancePolicy i2.policy

/-- Complete compilation output artifact. -/
structure CompileArtifact where
  accepted       : Bool
  optIr          : ZirModule
  machIr         : MachModule
  machineBytes   : List Byte
  finalDiags     : DiagBag
  fallbackLedger : FallbackLedger
  optNotes       : OptNotesProjection
  deriving Repr, DecidableEq, BEq

/-- End-to-end deterministic compiler driver:
    1. Runs the 5-pass optimizer pipeline with side-channel `OptFallback` collection.
    2. Canonicalizes the `FallbackLedger` (when active; preserves zero-alloc empty ledger when silent).
    3. Emits `OptFallback` entries into `finalDiags` strictly as `Severity.remark`.
    4. Evaluates compilation acceptance (`isCompileAccepted`).
    5. Lowers `optIr` to `machIr` and encodes `machineBytes` (ELF64 image when accepted).
    6. Projects the read-only `--opt-notes` / MCP report. -/
def compileFull (inp : CompileInput) : CompileArtifact :=
  let rcfg := inp.policy.remarkCfg
  let initLedger := ledgerEmpty rcfg.ledgerCap
  let (optIr, rawLedger) := zedOptPipeline rcfg inp.mod initLedger
  let canonLedger :=
    if rcfg.isActive then ledgerMerge rawLedger (ledgerEmpty rcfg.ledgerCap) else rawLedger
  let finalDiags := emitLedgerRemarks inp.frontDiags canonLedger
  let accepted := isCompileAccepted inp.policy finalDiags
  let machIr := lowerZirToMach optIr
  let machineBytes := if accepted then encodeElfImage machIr else []
  let optNotes := projectOptNotes rcfg canonLedger
  { accepted       := accepted
    optIr          := optIr
    machIr         := machIr
    machineBytes   := machineBytes
    finalDiags     := finalDiags
    fallbackLedger := canonLedger
    optNotes       := optNotes }

theorem compileFull_optIr_remark_invariant {i1 i2 : CompileInput}
    (h : i1.sameCodeAndPolicy i2) :
    (compileFull i1).optIr = (compileFull i2).optIr := by
  obtain ⟨hMod, _, _⟩ := h
  unfold compileFull
  dsimp only
  rw [hMod]
  exact zedOptPipeline_ir_invariant i1.policy.remarkCfg i2.policy.remarkCfg i2.mod
    (ledgerEmpty i1.policy.remarkCfg.ledgerCap) (ledgerEmpty i2.policy.remarkCfg.ledgerCap)

theorem compileFull_machIr_remark_invariant {i1 i2 : CompileInput}
    (h : i1.sameCodeAndPolicy i2) :
    (compileFull i1).machIr = (compileFull i2).machIr := by
  unfold compileFull
  dsimp only
  exact lowerZirToMach_congr (compileFull_optIr_remark_invariant h)

theorem compileFull_acceptance_remark_invariant {i1 i2 : CompileInput}
    (h : i1.sameCodeAndPolicy i2) :
    (compileFull i1).accepted = (compileFull i2).accepted := by
  obtain ⟨_, hFront, hPol⟩ := h
  unfold compileFull
  dsimp only
  rw [emitLedgerRemarks_preserves_acceptance, emitLedgerRemarks_preserves_acceptance, hFront]
  exact isCompileAccepted_remarkCfg_irrelevant hPol i2.frontDiags

theorem compileFull_machineBytes_remark_invariant {i1 i2 : CompileInput}
    (h : i1.sameCodeAndPolicy i2) :
    (compileFull i1).machineBytes = (compileFull i2).machineBytes := by
  have hAcc : (compileFull i1).accepted = (compileFull i2).accepted :=
    compileFull_acceptance_remark_invariant h
  have hMach : (compileFull i1).machIr = (compileFull i2).machIr :=
    compileFull_machIr_remark_invariant h
  unfold compileFull at hAcc hMach ⊢
  dsimp only at hAcc hMach ⊢
  rw [hAcc, hMach]

theorem compileFull_machineBytes_idx_invariant {i1 i2 : CompileInput}
    (h : i1.sameCodeAndPolicy i2) (idx : Nat) :
    (compileFull i1).machineBytes[idx]? = (compileFull i2).machineBytes[idx]? := by
  rw [compileFull_machineBytes_remark_invariant h]

theorem compileFull_nonRemarks_invariant {i1 i2 : CompileInput}
    (h : i1.sameCodeAndPolicy i2) :
    nonRemarks (compileFull i1).finalDiags = nonRemarks (compileFull i2).finalDiags := by
  obtain ⟨_, hFront, _⟩ := h
  unfold compileFull
  dsimp only
  rw [emitLedgerRemarks_preserves_nonRemarks, emitLedgerRemarks_preserves_nonRemarks, hFront]

theorem compileFull_semantics_remark_invariant {i1 i2 : CompileInput}
    (h : i1.sameCodeAndPolicy i2) (fuel : Nat) (st : ExecState) :
    evalModule fuel (compileFull i1).optIr st = evalModule fuel (compileFull i2).optIr st :=
  evalModule_congr (compileFull_optIr_remark_invariant h)

theorem compileFull_silent_zero_alloc (inp : CompileInput)
    (hSil : inp.policy.remarkCfg.isActive = false) :
    (compileFull inp).fallbackLedger.entries = [] ∧
    (compileFull inp).fallbackLedger.totalRecorded = 0 ∧
    (compileFull inp).finalDiags = inp.frontDiags := by
  unfold compileFull
  dsimp only
  simp only [hSil, Bool.false_eq_true, ↓reduceIte]
  have hLed := zedOptPipeline_silent_zero_alloc inp.policy.remarkCfg hSil inp.mod
    inp.policy.remarkCfg.ledgerCap
  rw [hLed]
  refine ⟨rfl, rfl, ?_⟩
  exact emitLedgerRemarks_empty_id inp.frontDiags inp.policy.remarkCfg.ledgerCap

theorem compileFull_ledger_cap_bound (inp : CompileInput) :
    (compileFull inp).fallbackLedger.entries.length ≤ inp.policy.remarkCfg.ledgerCap := by
  unfold compileFull
  dsimp only
  cases hAct : inp.policy.remarkCfg.isActive
  · simp only [Bool.false_eq_true, ↓reduceIte]
    exact zedOptPipeline_cap_bound inp.policy.remarkCfg inp.mod inp.policy.remarkCfg.ledgerCap
  · simp only [↓reduceIte]
    have hBound := ledgerMerge_cap_bound
      (zedOptPipeline inp.policy.remarkCfg inp.mod (ledgerEmpty inp.policy.remarkCfg.ledgerCap)).2
      (ledgerEmpty inp.policy.remarkCfg.ledgerCap)
    have hCapEq : (zedOptPipeline inp.policy.remarkCfg inp.mod
        (ledgerEmpty inp.policy.remarkCfg.ledgerCap)).2.cap = inp.policy.remarkCfg.ledgerCap :=
      zedOptPipeline_irPure.capPreserved inp.policy.remarkCfg inp.mod
        (ledgerEmpty inp.policy.remarkCfg.ledgerCap)
    have hMergeCap : (ledgerMerge
        (zedOptPipeline inp.policy.remarkCfg inp.mod (ledgerEmpty inp.policy.remarkCfg.ledgerCap)).2
        (ledgerEmpty inp.policy.remarkCfg.ledgerCap)).cap = inp.policy.remarkCfg.ledgerCap := by
      unfold ledgerMerge
      dsimp only
      rw [hCapEq]
      exact Nat.max_self _
    rw [hMergeCap] at hBound
    exact hBound

theorem compileFull_accepted_has_elf_magic (inp : CompileInput)
    (hAcc : (compileFull inp).accepted = true) :
    (compileFull inp).machineBytes.take 8 = elfHeaderMagic := by
  unfold compileFull at hAcc ⊢
  dsimp only at hAcc ⊢
  simp only [hAcc, ↓reduceIte]
  exact encodeElfImage_starts_with_elf_magic _

/-- Master End-to-End Soundness Theorem (`optFallback_purity_no_codegen_sound`):
    For ANY two compiler invocations agreeing on source ZIR, frontend diagnostics, and
    acceptance policy (`--deny-warnings` / `--strict`), toggling ANY `OptFallback` remark
    emission setting (`emitRemarks`, `optNotesEnabled`, `optNotesFormat`, `ledgerCap`,
    `filterPass`, `filterLoss`, `strictOptNotesReport`) NEVER alters:
      (1) emitted optimized ZIR (`optIr`),
      (2) lowered machine IR (`machIr`),
      (3) emitted machine-code / ELF64 byte stream (`machineBytes`),
      (4) compilation acceptance (`accepted`),
      (5) observable runtime execution semantics (`evalModule`), or
      (6) non-remark diagnostics (`nonRemarks`). -/
theorem optFallback_purity_no_codegen_sound {i1 i2 : CompileInput}
    (h : i1.sameCodeAndPolicy i2) (fuel : Nat) (st : ExecState) :
    (compileFull i1).optIr = (compileFull i2).optIr ∧
    (compileFull i1).machIr = (compileFull i2).machIr ∧
    (compileFull i1).machineBytes = (compileFull i2).machineBytes ∧
    (compileFull i1).accepted = (compileFull i2).accepted ∧
    evalModule fuel (compileFull i1).optIr st = evalModule fuel (compileFull i2).optIr st ∧
    nonRemarks (compileFull i1).finalDiags = nonRemarks (compileFull i2).finalDiags :=
  ⟨compileFull_optIr_remark_invariant h,
   compileFull_machIr_remark_invariant h,
   compileFull_machineBytes_remark_invariant h,
   compileFull_acceptance_remark_invariant h,
   compileFull_semantics_remark_invariant h fuel st,
   compileFull_nonRemarks_invariant h⟩

/-! ============================================================================
    Part 7: Constructive Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Broken lowering #1: emits `OptFallback` as `Severity.warning` instead of `Severity.remark`. -/
def brokenFallbackToWarning (e : OptFallback) : DiagEntry :=
  { severity  := .warning
    code      := 9000 + lossRank e.loss
    spanStart := e.spanStart
    spanEnd   := e.spanEnd
    funcId    := e.funcId }

/-- Negative Control 1: Promoting `OptFallback` to `Severity.warning` breaks compilation
    acceptance under `--deny-warnings`. -/
theorem neg_ctrl_1_remark_as_warning_breaks_deny_warnings :
    ¬ (∀ (pol : DiagPolicy) (bag : DiagBag) (l : FallbackLedger),
        isCompileAccepted pol (bag ++ l.entries.map brokenFallbackToWarning) =
        isCompileAccepted pol bag) := by
  intro h
  let pol : DiagPolicy := { denyWarnings := true, strictMode := false, remarkCfg := .silent }
  let e : OptFallback :=
    { funcId := 0, spanStart := 0, spanEnd := 4, loss := .simdDeclined
      cause := { passId := PASS_VECTORIZE, reason := .simdLoopDeclined, detailHash := 1 } }
  let l : FallbackLedger := { entries := [e], cap := 4, totalRecorded := 1, truncated := false }
  have hBad := h pol [] l
  revert hBad
  decide

/-- Broken lowering #2: emits `OptFallback` as `Severity.error`. -/
def brokenFallbackToError (e : OptFallback) : DiagEntry :=
  { severity  := .error
    code      := 9000 + lossRank e.loss
    spanStart := e.spanStart
    spanEnd   := e.spanEnd
    funcId    := e.funcId }

/-- Negative Control 2: Promoting `OptFallback` to `Severity.error` breaks compilation
    acceptance even with default flags (`denyWarnings = false`, `strictMode = false`). -/
theorem neg_ctrl_2_remark_as_error_breaks_default_acceptance :
    ¬ (∀ (pol : DiagPolicy) (bag : DiagBag) (l : FallbackLedger),
        isCompileAccepted pol (bag ++ l.entries.map brokenFallbackToError) =
        isCompileAccepted pol bag) := by
  intro h
  let pol : DiagPolicy := { denyWarnings := false, strictMode := false, remarkCfg := .silent }
  let e : OptFallback :=
    { funcId := 0, spanStart := 0, spanEnd := 4, loss := .plainFrame
      cause := { passId := PASS_SROA, reason := .sroaSkipped, detailHash := 2 } }
  let l : FallbackLedger := { entries := [e], cap := 4, totalRecorded := 1, truncated := false }
  have hBad := h pol [] l
  revert hBad
  decide

/-- Broken pass #3: injects a dummy `mov` instruction into ZIR whenever `cfg.isActive = true`. -/
def brokenPassInjectsInst : OptPassFn :=
  fun cfg m l =>
    if cfg.isActive then
      let dummy : ZirInst := { dst := 99, op := .constInt 0, spanStart := 0, spanEnd := 0 }
      let funcs' := m.funcs.map (fun f =>
        { f with blocks := f.blocks.map (fun b => { b with insts := b.insts ++ [dummy] }) })
      ({ m with funcs := funcs' }, l)
    else (m, l)

/-- Negative Control 3: Injecting an instruction when remarks are active alters BOTH
    emitted ZIR AND emitted ELF machine bytes. -/
theorem neg_ctrl_3_remark_injects_ir_inst_alters_ir_and_bytes :
    ¬ (∀ (cfg1 cfg2 : RemarkEmissionCfg) (m : ZirModule) (l1 l2 : FallbackLedger),
        encodeElfImage (lowerZirToMach (brokenPassInjectsInst cfg1 m l1).1) =
        encodeElfImage (lowerZirToMach (brokenPassInjectsInst cfg2 m l2).1)) := by
  intro h
  let cfgOn : RemarkEmissionCfg := { RemarkEmissionCfg.silent with emitRemarks := true, ledgerCap := 8 }
  let blk : ZirBlock := { id := 0, insts := [{ dst := 1, op := .constInt 7, spanStart := 0, spanEnd := 1 }], term := .ret 1 }
  let fn : ZirFunc := { id := 0, spanStart := 0, spanEnd := 10, entry := 0, blocks := [blk], cloneBudget := 0, simdEligible := false }
  let m : ZirModule := { funcs := [fn], mainFunc := 0 }
  have hBad := h RemarkEmissionCfg.silent cfgOn m (ledgerEmpty 0) (ledgerEmpty 8)
  revert hBad
  decide

/-- Broken pass #4: feeds `l.truncated` back into a codegen decision (changing an op). -/
def brokenPassLedgerFeedback : OptPassFn :=
  fun _cfg m l =>
    if l.truncated then
      let funcs' := m.funcs.map (fun f =>
        { f with blocks := f.blocks.map (fun b =>
          { b with insts := b.insts.map (fun i => { i with op := .constInt 42 }) }) })
      ({ m with funcs := funcs' }, l)
    else (m, l)

/-- Negative Control 4: Allowing `FallbackLedger.truncated` to influence IR decisions
    violates `PassIRPure` and alters emitted machine bytes. -/
theorem neg_ctrl_4_ledger_feedback_alters_ir_and_bytes :
    ¬ PassIRPure brokenPassLedgerFeedback := by
  intro hPure
  let blk : ZirBlock := { id := 0, insts := [{ dst := 1, op := .constInt 7, spanStart := 0, spanEnd := 1 }], term := .ret 1 }
  let fn : ZirFunc := { id := 0, spanStart := 0, spanEnd := 10, entry := 0, blocks := [blk], cloneBudget := 0, simdEligible := false }
  let m : ZirModule := { funcs := [fn], mainFunc := 0 }
  let lOk : FallbackLedger := { entries := [], cap := 4, totalRecorded := 0, truncated := false }
  let lTr : FallbackLedger := { entries := [], cap := 0, totalRecorded := 1, truncated := true }
  have hBad := hPure.irInvariant RemarkEmissionCfg.silent RemarkEmissionCfg.silent m lOk lTr
  revert hBad
  decide

/-- Broken binary emitter #5: appends remark count byte into the ELF binary image. -/
def brokenEncodeElfWithRemarks (mm : MachModule) (l : FallbackLedger) : List Byte :=
  encodeElfImage mm ++ (if l.entries.isEmpty then [] else [byteOfNat l.entries.length])

/-- Negative Control 5: Embedding `OptFallback` metadata into the ELF image breaks
    byte-identical machine code across remark toggles. -/
theorem neg_ctrl_5_embed_remarks_in_elf_alters_machine_bytes :
    ¬ (∀ (mm : MachModule) (l1 l2 : FallbackLedger),
        brokenEncodeElfWithRemarks mm l1 = brokenEncodeElfWithRemarks mm l2) := by
  intro h
  let mm : MachModule := { funcs := [], mainFunc := 0 }
  let e : OptFallback :=
    { funcId := 0, spanStart := 0, spanEnd := 2, loss := .outgrown
      cause := { passId := PASS_PE_CLONE_BUDGET, reason := .peCloneBudgetCap, detailHash := 10 } }
  let l1 : FallbackLedger := ledgerEmpty 4
  let l2 : FallbackLedger := { entries := [e], cap := 4, totalRecorded := 1, truncated := false }
  have hBad := h mm l1 l2
  revert hBad
  decide

/-- Broken recorder #6: appends entries without checking `cap`. -/
def brokenUnboundedRecord (l : FallbackLedger) (e : OptFallback) : FallbackLedger :=
  { l with entries := l.entries ++ [e], totalRecorded := l.totalRecorded + 1 }

/-- Negative Control 6: Recording `OptFallback` entries without enforcing `cap` violates
    the bounded memory invariant `entries.length ≤ cap`. -/
theorem neg_ctrl_6_unbounded_ledger_violates_cap :
    ¬ (∀ (l : FallbackLedger) (e : OptFallback),
        l.entries.length ≤ l.cap →
        (brokenUnboundedRecord l e).entries.length ≤ (brokenUnboundedRecord l e).cap) := by
  intro h
  let e : OptFallback :=
    { funcId := 0, spanStart := 0, spanEnd := 4, loss := .sharedRc
      cause := { passId := PASS_RC_SPECIALIZE, reason := .umpCowRcGtOne, detailHash := 0 } }
  have hBad := h (ledgerEmpty 0) e (by decide)
  revert hBad
  decide

/-- Broken merge #7: concatenates entries without canonical `fallbackCmp` sorting. -/
def brokenUnsortedMerge (a b : FallbackLedger) : FallbackLedger :=
  { entries := (a.entries ++ b.entries).take (max a.cap b.cap)
    cap := max a.cap b.cap
    totalRecorded := a.totalRecorded + b.totalRecorded
    truncated := a.truncated || b.truncated }

/-- Negative Control 7: Merging worker ledgers without canonical `fallbackCmp` sorting
    breaks commutativity across parallel worker schedules. -/
theorem neg_ctrl_7_unsorted_merge_breaks_commutativity :
    ¬ (∀ a b : FallbackLedger, brokenUnsortedMerge a b = brokenUnsortedMerge b a) := by
  intro h
  let e1 : OptFallback :=
    { funcId := 0, spanStart := 0, spanEnd := 4, loss := .fusionDeclined
      cause := { passId := PASS_CARRIER_FUSE, reason := .fusionStreamDeclined, detailHash := 3 } }
  let e2 : OptFallback :=
    { funcId := 1, spanStart := 0, spanEnd := 4, loss := .simdDeclined
      cause := { passId := PASS_VECTORIZE, reason := .simdLoopDeclined, detailHash := 1 } }
  let l1 : FallbackLedger := { entries := [e1], cap := 4, totalRecorded := 1, truncated := false }
  let l2 : FallbackLedger := { entries := [e2], cap := 4, totalRecorded := 1, truncated := false }
  have hBad := h l1 l2
  revert hBad
  decide

/-- Broken driver #8: uses `OptNotesProjection.strictGatePassed` to reject compilation. -/
def brokenCompileAcceptWithStrictOptNotes (pol : DiagPolicy) (bag : DiagBag) (l : FallbackLedger) :
    Bool :=
  isCompileAccepted pol (emitLedgerRemarks bag l) &&
  (projectOptNotes pol.remarkCfg l).strictGatePassed

/-- Negative Control 8: Coupling the read-only `--opt-notes --strict` report gate into
    compiler acceptance violates compilation acceptance invariance. -/
theorem neg_ctrl_8_strict_opt_notes_gate_as_compile_reject_breaks_acceptance :
    ¬ (∀ (p1 p2 : DiagPolicy) (bag : DiagBag) (l : FallbackLedger),
        p1.sameAcceptancePolicy p2 →
        brokenCompileAcceptWithStrictOptNotes p1 bag l =
        brokenCompileAcceptWithStrictOptNotes p2 bag l) := by
  intro h
  let p1 : DiagPolicy := { denyWarnings := false, strictMode := false, remarkCfg := .silent }
  let p2 : DiagPolicy :=
    { denyWarnings := false, strictMode := false
      remarkCfg := { RemarkEmissionCfg.silent with optNotesEnabled := true, strictOptNotesReport := true } }
  let e : OptFallback :=
    { funcId := 0, spanStart := 0, spanEnd := 4, loss := .boundsDynamic
      cause := { passId := PASS_PE_CLONE_BUDGET, reason := .boundsCheckDynamic, detailHash := 5 } }
  let l : FallbackLedger := { entries := [e], cap := 4, totalRecorded := 1, truncated := false }
  have hBad := h p1 p2 [] l ⟨rfl, rfl⟩
  revert hBad
  decide

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`decide`) & Audit
    ============================================================================ -/

/-- Compact 1-function ZIR module exercising all 5 optimizer passes and triggering
    multiple `OptFallback` cliffs alongside successful optimizations:
      - `fuseStep` with `fanout = 3` (declined → `#fusionDeclined`)
      - `rcInc` with `elseCaptured = true` (declined → `#sharedRc` / `#umpElseHandleCapture`)
      - `add` with `simdEligible = false` (declined → `#simdDeclined`)
      - `allocStruct` with `escapes = true` (declined → `#plainFrame`)
      - `callDirect` with `cost = 2` (accepted, `rem := 1`)
      - `callDirect` with `cost = 5` (declined → `#outgrown` / `#peCloneBudgetCap`)
      - `callExternal` (declined → `#calledExternal`) -/
def sampleOptModule : ZirModule :=
  let blk0 : ZirBlock :=
    { id := 0
      insts :=
        [ { dst := 1, op := .constInt 10, spanStart := 0, spanEnd := 2 }
        , { dst := 2, op := .fuseStep 1 1 false 3, spanStart := 3, spanEnd := 8 }
        , { dst := 3, op := .rcInc 2 false true, spanStart := 9, spanEnd := 14 }
        , { dst := 4, op := .add 2 3, spanStart := 15, spanEnd := 20 }
        , { dst := 5, op := .allocStruct 0 4 false true, spanStart := 21, spanEnd := 26 }
        , { dst := 6, op := .callDirect 1 5 false 2, spanStart := 27, spanEnd := 32 }
        , { dst := 7, op := .callDirect 1 6 false 5, spanStart := 33, spanEnd := 38 }
        , { dst := 8, op := .callExternal 2 7, spanStart := 39, spanEnd := 44 }
        ]
      term := .ret 8 }
  let fn0 : ZirFunc :=
    { id := 0, spanStart := 0, spanEnd := 50, entry := 0, blocks := [blk0]
      cloneBudget := 3, simdEligible := false }
  { funcs := [fn0], mainFunc := 0 }

/-- Small 2-instruction module for fast full-pipeline ELF byte-comparison witnesses. -/
def miniOptModule : ZirModule :=
  let blk0 : ZirBlock :=
    { id := 0
      insts :=
        [ { dst := 1, op := .constInt 7, spanStart := 0, spanEnd := 2 }
        , { dst := 2, op := .add 1 1, spanStart := 3, spanEnd := 8 }
        , { dst := 3, op := .callDirect 1 2 false 5, spanStart := 9, spanEnd := 14 }
        ]
      term := .ret 3 }
  let fn0 : ZirFunc :=
    { id := 0, spanStart := 0, spanEnd := 20, entry := 0, blocks := [blk0]
      cloneBudget := 2, simdEligible := false }
  { funcs := [fn0], mainFunc := 0 }

def cfgSilent : RemarkEmissionCfg := RemarkEmissionCfg.silent

def cfgRemarksText : RemarkEmissionCfg :=
  { emitRemarks := true, optNotesEnabled := false, optNotesFormat := .optNotesText
    ledgerCap := 16, filterPass := none, filterLoss := none, strictOptNotesReport := false }

def cfgOptNotesJsonStrict : RemarkEmissionCfg :=
  { emitRemarks := true, optNotesEnabled := true, optNotesFormat := .optNotesJsonV1
    ledgerCap := 16, filterPass := none, filterLoss := none, strictOptNotesReport := true }

def cfgOptNotesMcpCapped : RemarkEmissionCfg :=
  { emitRemarks := false, optNotesEnabled := true, optNotesFormat := .optNotesMcp
    ledgerCap := 1, filterPass := some PASS_PE_CLONE_BUDGET, filterLoss := none, strictOptNotesReport := true }

/-- Witness 1: Silent mode vs `--remarks` text mode produce bit-identical `optIr`, `machIr`,
    `machineBytes`, and `accepted = true` on `miniOptModule`. -/
def checkWitness1 : Bool :=
  match compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := false, strictMode := false, remarkCfg := cfgSilent } },
        compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := false, strictMode := false, remarkCfg := cfgRemarksText } } with
  | ⟨acc1, ir1, mach1, bytes1, _, _, _⟩, ⟨acc2, ir2, mach2, bytes2, _, _, _⟩ =>
    acc1 && acc2 && (ir1 == ir2) && (mach1 == mach2) && (bytes1 == bytes2)

theorem witness_1_silent_vs_remarks_text_identical_ir_bytes_acceptance :
    checkWitness1 = true := by
  decide +kernel

/-- Witness 2: Silent mode vs `--opt-notes --json --strict` under `--deny-warnings` and
    `--strict` produce identical `optIr`, `machineBytes`, and `accepted = true`. -/
def checkWitness2 : Bool :=
  match compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := true, strictMode := true, remarkCfg := cfgSilent } },
        compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := true, strictMode := true, remarkCfg := cfgOptNotesJsonStrict } } with
  | ⟨acc1, ir1, _, bytes1, _, _, _⟩, ⟨acc2, ir2, _, bytes2, _, _, _⟩ =>
    acc1 && acc2 && (ir1 == ir2) && (bytes1 == bytes2)

theorem witness_2_silent_vs_opt_notes_json_strict_identical_ir_bytes_acceptance :
    checkWitness2 = true := by
  decide +kernel

/-- Witness 3: Silent mode vs MCP `zed_opt_notes` with cap=1 truncation produce identical
    `machineBytes` and `accepted = true`, while `a2` records `truncated = true`. -/
def checkWitness3 : Bool :=
  match compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := true, strictMode := false, remarkCfg := cfgSilent } },
        compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := true, strictMode := false, remarkCfg := cfgOptNotesMcpCapped } } with
  | ⟨acc1, _, _, bytes1, _, _, _⟩, ⟨acc2, _, _, bytes2, _, led2, _⟩ =>
    acc1 && acc2 && (bytes1 == bytes2) && (led2.entries.length == 1) && led2.truncated

theorem witness_3_silent_vs_mcp_capped_identical_ir_bytes_acceptance :
    checkWitness3 = true := by
  decide +kernel

/-- Witness 4: Silent mode allocates ZERO `OptFallback` entries and ZERO `Severity.remark` items. -/
def checkWitness4 : Bool :=
  match compileFull { mod := sampleOptModule, frontDiags := [], policy := { denyWarnings := false, strictMode := false, remarkCfg := cfgSilent } } with
  | ⟨_, _, _, _, diags, led, _⟩ =>
    led.entries.isEmpty && (led.totalRecorded == 0) && (remarkCount diags == 0)

theorem witness_4_silent_mode_allocates_zero_fallbacks_and_zero_remarks :
    checkWitness4 = true := by
  decide +kernel

/-- Witness 5: Active remark mode captures all 6 expected `OptFallback` cliffs from `sampleOptModule`
    strictly as `Severity.remark` items with zero errors and zero warnings. -/
def checkWitness5 : Bool :=
  match compileFull { mod := sampleOptModule, frontDiags := [], policy := { denyWarnings := true, strictMode := true, remarkCfg := cfgRemarksText } } with
  | ⟨acc, _, _, _, diags, led, _⟩ =>
    acc && (led.entries.length == 6) && (led.totalRecorded == 6) &&
    (remarkCount diags == 6) && (errorCount diags == 0) && (warningCount diags == 0)

theorem witness_5_active_mode_captures_all_six_fallbacks :
    checkWitness5 = true := by
  decide +kernel

/-- Witness 6: `--opt-notes --strict` fails its read-only audit report (`strictGatePassed = false`)
    while compilation acceptance remains `accepted = true`. -/
def checkWitness6 : Bool :=
  match compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := true, strictMode := true, remarkCfg := cfgOptNotesJsonStrict } } with
  | ⟨acc, _, _, _, _, _, notes⟩ =>
    (notes.schemaVersion == 1) && (!notes.strictGatePassed) && acc

theorem witness_6_strict_opt_notes_fails_while_compile_still_accepted :
    checkWitness6 = true := by
  decide +kernel

/-- Witness 7: Emitted machine bytes start with the exact 8-byte ELF64 little-endian magic. -/
def checkWitness7 : Bool :=
  match compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := false, strictMode := false, remarkCfg := cfgRemarksText } } with
  | ⟨_, _, _, bytes, _, _, _⟩ =>
    (bytes.take 8 == elfHeaderMagic) && (bytes.length > 20)

theorem witness_7_emitted_machine_bytes_have_valid_elf64_magic :
    checkWitness7 = true := by
  decide +kernel

/-- Witness 8: Runtime ZIR evaluation produces the exact same return value and execution state
    whether compiled silently or with full `--opt-notes --json --strict`. -/
def checkWitness8 : Bool :=
  match compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := false, strictMode := false, remarkCfg := cfgSilent } },
        compileFull { mod := miniOptModule, frontDiags := [], policy := { denyWarnings := false, strictMode := false, remarkCfg := cfgOptNotesJsonStrict } } with
  | ⟨_, ir1, _, _, _, _, _⟩, ⟨_, ir2, _, _, _, _, _⟩ =>
    let r1 := evalModule 10 ir1 ExecState.empty
    let r2 := evalModule 10 ir2 ExecState.empty
    (r1 == r2) && r1.isSome

theorem witness_8_runtime_eval_identical_across_remark_modes :
    checkWitness8 = true := by
  decide +kernel

/-- Witness 9: Parallel two-shard worker optimization produces identical canonical `FallbackLedger`
    regardless of worker merge order, and deduplicates identical entries. -/
def checkWitness9 : Bool :=
  let e1 : OptFallback :=
    { funcId := 0, spanStart := 6, spanEnd := 12, loss := .fusionDeclined
      cause := { passId := PASS_CARRIER_FUSE, reason := .fusionStreamDeclined, detailHash := 3 } }
  let e2 : OptFallback :=
    { funcId := 1, spanStart := 19, spanEnd := 24, loss := .simdDeclined
      cause := { passId := PASS_VECTORIZE, reason := .simdLoopDeclined, detailHash := 5 } }
  let lA : FallbackLedger := { entries := [e2, e1], cap := 8, totalRecorded := 2, truncated := false }
  let lB : FallbackLedger := { entries := [e1], cap := 8, totalRecorded := 1, truncated := false }
  match ledgerMerge lA lB, ledgerMerge lB lA with
  | m1, m2 =>
    (m1 == m2) && (m1.entries == [e1, e2]) && (m1.totalRecorded == 3)

theorem witness_9_parallel_shard_merge_commutative_and_deduped :
    checkWitness9 = true := by
  decide +kernel

/-- Witness 10: When frontend diagnostics contain a `Severity.error`, compilation is rejected
    identically (`accepted = false`, `machineBytes = []`) regardless of remark emission settings. -/
def checkWitness10 : Bool :=
  let errDiag : DiagEntry := { severity := .error, code := 1001, spanStart := 0, spanEnd := 1, funcId := 0 }
  match compileFull { mod := miniOptModule, frontDiags := [errDiag], policy := { denyWarnings := false, strictMode := false, remarkCfg := cfgSilent } },
        compileFull { mod := miniOptModule, frontDiags := [errDiag], policy := { denyWarnings := false, strictMode := false, remarkCfg := cfgRemarksText } } with
  | ⟨acc1, ir1, _, bytes1, _, _, _⟩, ⟨acc2, ir2, _, bytes2, _, _, _⟩ =>
    (!acc1) && (!acc2) && bytes1.isEmpty && bytes2.isEmpty && (ir1 == ir2)

theorem witness_10_frontend_error_rejected_identically_with_or_without_remarks :
    checkWitness10 = true := by
  decide +kernel

end ZedVerify.OptFallbackPurityNoCodegenSound

/-! ============================================================================
    Zero-Trust Axiom Verification Audit (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.ledgerMerge_comm' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.ledgerMerge_comm

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.emitLedgerRemarks_preserves_acceptance' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.emitLedgerRemarks_preserves_acceptance

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.zedOptPipeline_irPure' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.zedOptPipeline_irPure

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.encodeElfImage_remark_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.encodeElfImage_remark_invariant

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.compileFull_silent_zero_alloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.compileFull_silent_zero_alloc

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.optFallback_purity_no_codegen_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.optFallback_purity_no_codegen_sound

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.neg_ctrl_1_remark_as_warning_breaks_deny_warnings' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.neg_ctrl_1_remark_as_warning_breaks_deny_warnings

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.neg_ctrl_3_remark_injects_ir_inst_alters_ir_and_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.neg_ctrl_3_remark_injects_ir_inst_alters_ir_and_bytes

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.neg_ctrl_5_embed_remarks_in_elf_alters_machine_bytes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.neg_ctrl_5_embed_remarks_in_elf_alters_machine_bytes

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.witness_1_silent_vs_remarks_text_identical_ir_bytes_acceptance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.witness_1_silent_vs_remarks_text_identical_ir_bytes_acceptance

/-- info: 'ZedVerify.OptFallbackPurityNoCodegenSound.witness_5_active_mode_captures_all_six_fallbacks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.OptFallbackPurityNoCodegenSound.witness_5_active_mode_captures_all_six_fallbacks
