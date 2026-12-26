/-
  Wave 66 — Zero-Trust Soundness of ZED-012 ADT Wildcard Non-Failure Partitioning
  (`verify/lean/GenieZed012AdtWildcardNonFailureSound.lean`).
  Proves soundness of partitioning declared data ADT variants from failure atoms so wildcard
  discards (`_ = v`, `a, _ = v`, `_, b = v`, bare `v;`) never emit spurious `E_UNHANDLED_FAILURE`
  on pure data ADTs while real failure atoms (concrete `#err`, payload `#err(T)`, wildcard `#_`,
  hybrid `ADT | #err`, and pair wildcard slots) remain strictly unignorable.
  Aligned with `wild.zed`, `lower_discard.zed`, and `types/atoms.zed`.
  Pure Lean 4 `Init`; zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`.
-/
namespace Zed012
/-! ## 1. Disjoint Tag Partition (Data ADT Variants vs. Failure Atoms) & Failure Summaries -/
abbrev TagId := Nat
abbrev AdtId := Nat
inductive TagRole where | dataAdt (adt : AdtId) | failureAtom deriving DecidableEq, Repr
structure TagRegistry where roleOf : TagId → TagRole
def TagRegistry.isDataTag (reg : TagRegistry) (t : TagId) : Bool :=
  match reg.roleOf t with | .dataAdt _ => true | .failureAtom => false
def TagRegistry.isFailTag (reg : TagRegistry) (t : TagId) : Bool :=
  match reg.roleOf t with | .dataAdt _ => false | .failureAtom => true
theorem tag_partition_disjoint (reg : TagRegistry) (t : TagId) :
    ¬ (reg.isDataTag t = true ∧ reg.isFailTag t = true) := by
  unfold TagRegistry.isDataTag TagRegistry.isFailTag; cases reg.roleOf t <;> simp
theorem tag_partition_complete (reg : TagRegistry) (t : TagId) :
    reg.isDataTag t = true ∨ reg.isFailTag t = true := by
  unfold TagRegistry.isDataTag TagRegistry.isFailTag
  cases reg.roleOf t; · exact Or.inl rfl
  · exact Or.inr rfl
theorem isFailTag_eq_not_isDataTag (reg : TagRegistry) (t : TagId) :
    reg.isFailTag t = !reg.isDataTag t := by
  unfold TagRegistry.isDataTag TagRegistry.isFailTag; cases reg.roleOf t <;> rfl

structure FailSummary where
  tags : List TagId
  hasAnyFail : Bool
  deriving DecidableEq, Repr
def FailSummary.empty : FailSummary := ⟨[], false⟩
def FailSummary.single (t : TagId) : FailSummary := ⟨[t], false⟩
def FailSummary.any : FailSummary := ⟨[], true⟩
def FailSummary.isEmpty (fs : FailSummary) : Bool := !fs.hasAnyFail && fs.tags.isEmpty
def FailSummary.admits (fs : FailSummary) (t : TagId) : Bool := fs.hasAnyFail || fs.tags.contains t
def FailSummary.union (a b : FailSummary) : FailSummary :=
  ⟨a.tags ++ b.tags, a.hasAnyFail || b.hasAnyFail⟩
def FailSummary.removeTag (fs : FailSummary) (h : TagId) : FailSummary :=
  ⟨fs.tags.filter (fun t => t != h), fs.hasAnyFail⟩
def FailSummary.diff (found allowed : FailSummary) : FailSummary :=
  if allowed.hasAnyFail then .empty
  else ⟨found.tags.filter (fun t => !allowed.tags.contains t), found.hasAnyFail⟩
theorem FailSummary.admits_empty (t : TagId) : FailSummary.empty.admits t = false := rfl
theorem FailSummary.admits_union (a b : FailSummary) (t : TagId) :
    (a.union b).admits t = (a.admits t || b.admits t) := by
  simp [FailSummary.union, FailSummary.admits, Bool.or_assoc, Bool.or_left_comm]
theorem FailSummary.admits_removeTag (fs : FailSummary) (h t : TagId) (hne : t ≠ h) :
    (fs.removeTag h).admits t = fs.admits t := by
  unfold FailSummary.removeTag FailSummary.admits
  cases fs.hasAnyFail
  · simp only [Bool.false_or]; exact Bool.eq_iff_iff.mpr (by simp [List.mem_filter, hne])
  · rfl
theorem FailSummary.isEmpty_implies_not_admits {fs : FailSummary} (he : fs.isEmpty = true)
    (t : TagId) : fs.admits t = false := by
  unfold FailSummary.isEmpty at he; unfold FailSummary.admits
  cases h1 : fs.hasAnyFail <;> cases h2 : fs.tags <;> simp [h1, h2] at he ⊢
theorem FailSummary.diff_empty_implies_admits {found allowed : FailSummary}
    (he : (found.diff allowed).isEmpty = true) {t : TagId} (hf : found.admits t = true) :
    allowed.admits t = true := by
  unfold FailSummary.diff at he
  by_cases ha : allowed.hasAnyFail = true
  · simp [FailSummary.admits, ha]
  · have ha' : allowed.hasAnyFail = false := by cases h : allowed.hasAnyFail <;> simp_all
    simp only [ha', Bool.false_eq_true, ↓reduceIte, FailSummary.isEmpty, Bool.and_eq_true,
      Bool.not_eq_true'] at he
    obtain ⟨hfa, hfilt⟩ := he
    unfold FailSummary.admits at hf ⊢; simp only [hfa, ha', Bool.false_or] at hf ⊢
    by_cases hc : allowed.tags.contains t = true
    · exact hc
    · have hmem : t ∈ found.tags := by simpa using hf
      have hnot : t ∉ allowed.tags := by intro hm; exact hc (by simpa using hm)
      have hkeep : t ∈ found.tags.filter (fun u => !allowed.tags.contains u) :=
        List.mem_filter.mpr ⟨hmem, by simp [hnot]⟩
      cases hfl : found.tags.filter (fun u => !allowed.tags.contains u) with
      | nil => rw [hfl] at hkeep; cases hkeep
      | cons _ _ => rw [hfl] at hfilt; simp at hfilt
theorem FailSummary.admits_diff_of_not_admitted {found allowed : FailSummary} {t : TagId}
    (hf : found.admits t = true) (hna : allowed.admits t = false) :
    (found.diff allowed).admits t = true := by
  unfold FailSummary.admits at hf hna
  have ha1 : allowed.hasAnyFail = false := by cases h : allowed.hasAnyFail <;> simp_all
  have ha2 : t ∉ allowed.tags := by simp [ha1] at hna; exact hna
  unfold FailSummary.diff FailSummary.admits; simp only [ha1, Bool.false_eq_true, ↓reduceIte]
  cases hfa : found.hasAnyFail
  · simp only [hfa, Bool.false_or] at hf ⊢
    have hmem : t ∈ found.tags := by simpa using hf
    have hkeep : t ∈ found.tags.filter (fun u => !allowed.tags.contains u) :=
      List.mem_filter.mpr ⟨hmem, by simp [ha2]⟩
    simpa using hkeep
  · rfl
theorem FailSummary.diff_empty_monotone {found a1 a2 : FailSummary}
    (hsub : ∀ t, a1.admits t = true → a2.admits t = true)
    (h1 : (found.diff a1).isEmpty = true)
    (hwild : found.hasAnyFail = true → a2.hasAnyFail = true) :
    (found.diff a2).isEmpty = true := by
  unfold FailSummary.diff
  by_cases ha2 : a2.hasAnyFail = true
  · simp [ha2, FailSummary.empty, FailSummary.isEmpty]
  · have ha2' : a2.hasAnyFail = false := by cases h : a2.hasAnyFail <;> simp_all
    have hfa : found.hasAnyFail = false := by
      cases h : found.hasAnyFail; · rfl
      · exact absurd (hwild h) (by simp [ha2'])
    simp only [ha2', Bool.false_eq_true, ↓reduceIte, FailSummary.isEmpty, hfa, Bool.not_false,
      Bool.true_and]
    cases hfl : found.tags.filter (fun t => !a2.tags.contains t) with
    | nil => rfl
    | cons x _ =>
      have hmem : x ∈ found.tags.filter (fun t => !a2.tags.contains t) := by rw [hfl]; simp
      obtain ⟨hfx, hna2⟩ := List.mem_filter.mp hmem
      have hfa_adm : found.admits x = true := by unfold FailSummary.admits; simp [hfx]
      have ha2_adm := hsub x (FailSummary.diff_empty_implies_admits h1 hfa_adm)
      unfold FailSummary.admits at ha2_adm; simp [ha2'] at ha2_adm; simp [ha2_adm] at hna2
/-! ## 2. Inductive Type & Value Model, Partitioned Failure Extraction, & Soundness -/
inductive Ty where
  | prim | never | tag (t : TagId) | tagPayload (t : TagId) (pay : Ty) | anyFail
  | pair (fst snd : Ty) | union (lhs rhs : Ty)
  | diffFail (inner : Ty) (handled : TagId) | stripAllFail (inner : Ty)
  deriving DecidableEq, Repr
inductive Slot where | fst | snd deriving DecidableEq, Repr
def extractFailAtoms (reg : TagRegistry) : Ty → FailSummary
  | .prim | .never | .pair _ _ | .stripAllFail _ => .empty
  | .tag t | .tagPayload t _ => if reg.isFailTag t then .single t else .empty
  | .anyFail => .any
  | .union a b => (extractFailAtoms reg a).union (extractFailAtoms reg b)
  | .diffFail inner h => (extractFailAtoms reg inner).removeTag h
def pairSlotFailAtoms (reg : TagRegistry) : Ty → Slot → FailSummary
  | .pair a _, .fst => extractFailAtoms reg a
  | .pair _ b, .snd => extractFailAtoms reg b
  | .union l r, s => (pairSlotFailAtoms reg l s).union (pairSlotFailAtoms reg r s)
  | .diffFail inner _, s => pairSlotFailAtoms reg inner s
  | .stripAllFail inner, s => pairSlotFailAtoms reg inner s
  | _, _ => .empty
def isPureDataTy (reg : TagRegistry) : Ty → Bool
  | .prim | .never | .pair _ _ | .stripAllFail _ => true
  | .tag t | .tagPayload t _ => reg.isDataTag t
  | .anyFail => false
  | .union a b => isPureDataTy reg a && isPureDataTy reg b
  | .diffFail inner _ => isPureDataTy reg inner
theorem extractFailAtoms_only_fail_tags (reg : TagRegistry) (τ : Ty) :
    ∀ t, t ∈ (extractFailAtoms reg τ).tags → reg.isFailTag t = true := by
  induction τ with
  | prim | never | pair _ _ _ _ | stripAllFail _ _ | anyFail =>
    intro t ht; simp [extractFailAtoms, FailSummary.empty, FailSummary.any] at ht
  | tag _ | tagPayload _ _ _ =>
    intro t ht; unfold extractFailAtoms at ht; split at ht
    · next hf => simp [FailSummary.single] at ht; subst ht; exact hf
    · simp [FailSummary.empty] at ht
  | union _ _ iha ihb =>
    intro t ht; simp [extractFailAtoms, FailSummary.union] at ht
    cases ht with | inl h => exact iha t h | inr h => exact ihb t h
  | diffFail _ _ ih =>
    intro t ht; simp [extractFailAtoms, FailSummary.removeTag] at ht; exact ih t ht.1
theorem pure_data_extractFailAtoms_empty (reg : TagRegistry) (τ : Ty)
    (hp : isPureDataTy reg τ = true) : extractFailAtoms reg τ = .empty := by
  induction τ with
  | prim | never | pair _ _ _ _ | stripAllFail _ _ => rfl
  | tag t | tagPayload t _ _ =>
    simp only [isPureDataTy] at hp
    have hnf : reg.isFailTag t = false := by rw [isFailTag_eq_not_isDataTag, hp]; rfl
    simp [extractFailAtoms, hnf]
  | anyFail => simp [isPureDataTy] at hp
  | union _ _ iha ihb =>
    simp only [isPureDataTy, Bool.and_eq_true] at hp
    simp [extractFailAtoms, iha hp.1, ihb hp.2, FailSummary.union, FailSummary.empty]
  | diffFail _ _ ih =>
    simp only [isPureDataTy] at hp
    simp [extractFailAtoms, ih hp, FailSummary.removeTag, FailSummary.empty]
inductive Val where
  | prim (n : Int) | tagged (t : TagId) | taggedPay (t : TagId) (v : Val) | pair (a b : Val)
  deriving DecidableEq, Repr
def Val.tagOf? : Val → Option TagId
  | .tagged t | .taggedPay t _ => some t | .prim _ | .pair _ _ => none
def Val.isFailure (reg : TagRegistry) (v : Val) : Bool :=
  match v.tagOf? with | some t => reg.isFailTag t | none => false
inductive ValHasTy (reg : TagRegistry) : Val → Ty → Prop where
  | prim (n : Int) : ValHasTy reg (.prim n) .prim
  | tag (t : TagId) : ValHasTy reg (.tagged t) (.tag t)
  | tagPayload (t : TagId) (v : Val) (τ : Ty) :
      ValHasTy reg v τ → ValHasTy reg (.taggedPay t v) (.tagPayload t τ)
  | anyFailBare (t : TagId) : reg.isFailTag t = true → ValHasTy reg (.tagged t) .anyFail
  | anyFailPay (t : TagId) (v : Val) :
      reg.isFailTag t = true → ValHasTy reg (.taggedPay t v) .anyFail
  | pair (a b : Val) (τ₁ τ₂ : Ty) :
      ValHasTy reg a τ₁ → ValHasTy reg b τ₂ → ValHasTy reg (.pair a b) (.pair τ₁ τ₂)
  | unionL (v : Val) (a b : Ty) : ValHasTy reg v a → ValHasTy reg v (.union a b)
  | unionR (v : Val) (a b : Ty) : ValHasTy reg v b → ValHasTy reg v (.union a b)
  | diffFail (v : Val) (inner : Ty) (h : TagId) :
      ValHasTy reg v inner → v.tagOf? ≠ some h → ValHasTy reg v (.diffFail inner h)
  | stripAllFail (v : Val) (inner : Ty) :
      ValHasTy reg v inner → v.isFailure reg = false → ValHasTy reg v (.stripAllFail inner)
theorem extractFailAtoms_sound {reg : TagRegistry} {v : Val} {τ : Ty}
    (hty : ValHasTy reg v τ) {t : TagId} (htag : v.tagOf? = some t)
    (hf : reg.isFailTag t = true) : (extractFailAtoms reg τ).admits t = true := by
  induction hty with
  | prim _ => cases htag
  | tag _ | tagPayload _ _ _ _ _ =>
    simp [Val.tagOf?] at htag; subst htag
    simp [extractFailAtoms, hf, FailSummary.single, FailSummary.admits]
  | anyFailBare _ _ | anyFailPay _ _ _ => simp [extractFailAtoms, FailSummary.any, FailSummary.admits]
  | pair _ _ _ _ _ _ _ _ => cases htag
  | unionL _ _ _ _ ih | unionR _ _ _ _ ih => simp [extractFailAtoms, FailSummary.admits_union, ih htag]
  | diffFail _ _ h _ hne ih =>
    have hth : t ≠ h := fun hEq => hne (by simpa [hEq] using htag)
    simp [extractFailAtoms, FailSummary.admits_removeTag _ _ _ hth, ih htag]
  | stripAllFail _ _ _ hnf _ => simp [Val.isFailure, htag, hf] at hnf
theorem pairSlotFailAtoms_sound {reg : TagRegistry} {a b : Val} {τ : Ty}
    (hty : ValHasTy reg (.pair a b) τ) (s : Slot) {t : TagId}
    (htag : (match s with | .fst => a | .snd => b).tagOf? = some t)
    (hf : reg.isFailTag t = true) : (pairSlotFailAtoms reg τ s).admits t = true := by
  generalize hv : Val.pair a b = v at hty
  induction hty generalizing a b with
  | prim _ | tag _ | tagPayload _ _ _ _ | anyFailBare _ _ | anyFailPay _ _ _ => cases hv
  | pair _ _ _ _ ha hb _ _ =>
    cases hv; cases s with
    | fst => exact extractFailAtoms_sound ha htag hf
    | snd => exact extractFailAtoms_sound hb htag hf
  | unionL _ _ _ _ ih | unionR _ _ _ _ ih =>
    simp [pairSlotFailAtoms, FailSummary.admits_union, ih htag hv]
  | diffFail _ _ _ _ _ ih | stripAllFail _ _ _ _ ih => simp [pairSlotFailAtoms]; exact ih htag hv
/-! ## 3. Wildcard Discard Checker, Lowering Classification, & Block Propagation -/
inductive BindTarget where | var (name : Nat) | wild deriving DecidableEq, Repr
inductive DiscardStmt where
  | wildSingle (rhsTy : Ty) | bareExpr (rhsTy : Ty) | pairBind (t0 t1 : BindTarget) (rhsTy : Ty)
  deriving DecidableEq, Repr
inductive DiscardKind where
  | plain | guardWhole | guardPairSlots (slots : List Slot) deriving DecidableEq, Repr
inductive DiscardDiag where
  | ok | errUnhandledFailure (unhandled : FailSummary) deriving DecidableEq, Repr
def pairWildFails (reg : TagRegistry) (t0 t1 : BindTarget) (rhsTy : Ty) :
    List Slot × FailSummary :=
  let s0 : List Slot × FailSummary := match t0 with
    | .wild => let f := pairSlotFailAtoms reg rhsTy .fst
               if f.isEmpty then ([], FailSummary.empty) else ([Slot.fst], f)
    | .var _ => ([], FailSummary.empty)
  let s1 : List Slot × FailSummary := match t1 with
    | .wild => let f := pairSlotFailAtoms reg rhsTy .snd
               if f.isEmpty then ([], FailSummary.empty) else ([Slot.snd], f)
    | .var _ => ([], FailSummary.empty)
  (s0.1 ++ s1.1, s0.2.union s1.2)
def discardedFailsZed012 (reg : TagRegistry) : DiscardStmt → FailSummary
  | .wildSingle ty | .bareExpr ty => extractFailAtoms reg ty
  | .pairBind t0 t1 ty => (extractFailAtoms reg ty).union (pairWildFails reg t0 t1 ty).2
def classifyDiscardZed012 (reg : TagRegistry) : DiscardStmt → DiscardKind
  | .wildSingle ty | .bareExpr ty =>
    if (extractFailAtoms reg ty).isEmpty then .plain else .guardWhole
  | .pairBind t0 t1 ty =>
    if !(extractFailAtoms reg ty).isEmpty then .guardWhole
    else let slots := (pairWildFails reg t0 t1 ty).1
         if slots.isEmpty then .plain else .guardPairSlots slots
def checkDiscardZed012 (reg : TagRegistry) (allowed : FailSummary)
    (stmt : DiscardStmt) : DiscardDiag :=
  if ((discardedFailsZed012 reg stmt).diff allowed).isEmpty then .ok
  else .errUnhandledFailure ((discardedFailsZed012 reg stmt).diff allowed)
def blockFailsZed012 (reg : TagRegistry) (stmts : List DiscardStmt) (tailTy : Ty) : FailSummary :=
  stmts.foldr (fun s acc => (discardedFailsZed012 reg s).union acc) (extractFailAtoms reg tailTy)
def checkBlockZed012 (reg : TagRegistry) (allowed : FailSummary)
    (stmts : List DiscardStmt) (tailTy : Ty) : DiscardDiag :=
  if ((blockFailsZed012 reg stmts tailTy).diff allowed).isEmpty then .ok
  else .errUnhandledFailure ((blockFailsZed012 reg stmts tailTy).diff allowed)
/-! ## 4. Main ZED-012 Soundness & Non-Spuriousness Theorems -/
theorem pure_adt_wild_never_spurious (reg : TagRegistry) (allowed : FailSummary) (τ : Ty)
    (hp : isPureDataTy reg τ = true) :
    checkDiscardZed012 reg allowed (.wildSingle τ) = .ok ∧
    checkDiscardZed012 reg allowed (.bareExpr τ) = .ok ∧
    classifyDiscardZed012 reg (.wildSingle τ) = .plain := by
  have he := pure_data_extractFailAtoms_empty reg τ hp
  have hd : (FailSummary.empty.diff allowed).isEmpty = true := by
    unfold FailSummary.diff; split <;> rfl
  simp [checkDiscardZed012, classifyDiscardZed012, discardedFailsZed012, he, hd]; rfl
theorem handled_hybrid_adt_wild_ok (reg : TagRegistry) (allowed : FailSummary)
    (τ_adt : Ty) (f : TagId) (hp : isPureDataTy reg τ_adt = true) :
    checkDiscardZed012 reg allowed (.wildSingle (.diffFail (.union τ_adt (.tag f)) f)) = .ok := by
  have he := pure_data_extractFailAtoms_empty reg τ_adt hp
  have hx : extractFailAtoms reg (.diffFail (.union τ_adt (.tag f)) f) = .empty := by
    simp only [extractFailAtoms, he]
    cases reg.isFailTag f <;>
      simp [FailSummary.union, FailSummary.removeTag, FailSummary.single, FailSummary.empty]
  have hd : (FailSummary.empty.diff allowed).isEmpty = true := by
    unfold FailSummary.diff; split <;> rfl
  simp [checkDiscardZed012, discardedFailsZed012, hx, hd]
theorem wild_failure_unignorable {reg : TagRegistry} {allowed : FailSummary} {τ : Ty}
    {v : Val} (hok : checkDiscardZed012 reg allowed (.wildSingle τ) = .ok)
    (hty : ValHasTy reg v τ) {t : TagId} (htag : v.tagOf? = some t)
    (hf : reg.isFailTag t = true) : allowed.admits t = true := by
  unfold checkDiscardZed012 at hok; simp only [discardedFailsZed012] at hok
  by_cases he : ((extractFailAtoms reg τ).diff allowed).isEmpty = true
  · exact FailSummary.diff_empty_implies_admits he (extractFailAtoms_sound hty htag hf)
  · simp [he] at hok
theorem pure_no_runtime_failure {reg : TagRegistry} {τ : Ty} {v : Val}
    (hok : checkDiscardZed012 reg .empty (.wildSingle τ) = .ok) (hty : ValHasTy reg v τ) :
    v.isFailure reg = false := by
  unfold Val.isFailure
  cases ht : v.tagOf? with
  | none => rfl
  | some t =>
    cases hf : reg.isFailTag t
    · simp [hf]
    · have hadm := wild_failure_unignorable hok hty ht hf
      simp [FailSummary.admits_empty] at hadm
theorem hybrid_adt_cannot_hide_failure {reg : TagRegistry} {allowed : FailSummary}
    {τ_adt : Ty} {f : TagId} (hf : reg.isFailTag f = true) (hna : allowed.admits f = false) :
    ∃ esc, checkDiscardZed012 reg allowed (.wildSingle (.union τ_adt (.tag f))) =
      .errUnhandledFailure esc ∧ esc.admits f = true := by
  have hfound : (extractFailAtoms reg (.union τ_adt (.tag f))).admits f = true := by
    rw [extractFailAtoms, FailSummary.admits_union]
    simp [extractFailAtoms, hf, FailSummary.single, FailSummary.admits]
  have hesc := FailSummary.admits_diff_of_not_admitted hfound hna
  have hne : ((extractFailAtoms reg (.union τ_adt (.tag f))).diff allowed).isEmpty = false := by
    cases h : ((extractFailAtoms reg (.union τ_adt (.tag f))).diff allowed).isEmpty
    · rfl
    · have := FailSummary.isEmpty_implies_not_admits h f; simp [hesc] at this
  exact ⟨_, by simp [checkDiscardZed012, discardedFailsZed012, hne], hesc⟩
theorem pair_wild_slot_unignorable {reg : TagRegistry} {allowed : FailSummary}
    {t0 t1 : BindTarget} {τ : Ty} {a b : Val}
    (hok : checkDiscardZed012 reg allowed (.pairBind t0 t1 τ) = .ok)
    (hty : ValHasTy reg (.pair a b) τ) (s : Slot) {t : TagId}
    (hw : (match s with | .fst => t0 | .snd => t1) = .wild)
    (htag : (match s with | .fst => a | .snd => b).tagOf? = some t)
    (hf : reg.isFailTag t = true) : allowed.admits t = true := by
  unfold checkDiscardZed012 at hok; simp only [discardedFailsZed012] at hok
  by_cases he : (((extractFailAtoms reg τ).union (pairWildFails reg t0 t1 τ).2).diff allowed).isEmpty = true
  · have hslot := pairSlotFailAtoms_sound hty s htag hf
    have hguard : ∀ (sl : Slot) (f : FailSummary), f.admits t = true →
        (if f.isEmpty then ([], FailSummary.empty) else ([sl], f)).2.admits t = true := by
      intro sl f hfa; split
      · next hemp => have := FailSummary.isEmpty_implies_not_admits hemp t; simp [hfa] at this
      · exact hfa
    have hpw : (pairWildFails reg t0 t1 τ).2.admits t = true := by
      cases s <;> (subst hw; unfold pairWildFails; simp [FailSummary.admits_union, hguard _ _ hslot])
    have htot : ((extractFailAtoms reg τ).union (pairWildFails reg t0 t1 τ).2).admits t = true := by
      simp [FailSummary.admits_union, hpw]
    exact FailSummary.diff_empty_implies_admits he htot
  · simp [he] at hok
theorem block_pure_adt_discard_noop (reg : TagRegistry) (τ : Ty)
    (stmts : List DiscardStmt) (tailTy : Ty) (hp : isPureDataTy reg τ = true) :
    blockFailsZed012 reg (.wildSingle τ :: stmts) tailTy = blockFailsZed012 reg stmts tailTy := by
  have he := pure_data_extractFailAtoms_empty reg τ hp
  simp [blockFailsZed012, discardedFailsZed012, he, FailSummary.union, FailSummary.empty]
theorem block_discard_fail_unignorable {reg : TagRegistry} {allowed : FailSummary}
    {stmts : List DiscardStmt} {tailTy : Ty}
    (hok : checkBlockZed012 reg allowed stmts tailTy = .ok)
    {s : DiscardStmt} (hmem : s ∈ stmts) {t : TagId}
    (hf : (discardedFailsZed012 reg s).admits t = true) : allowed.admits t = true := by
  unfold checkBlockZed012 at hok
  by_cases he : ((blockFailsZed012 reg stmts tailTy).diff allowed).isEmpty = true
  · have hblk : ∀ ls, s ∈ ls → (blockFailsZed012 reg ls tailTy).admits t = true := by
      intro ls hm
      induction ls with
      | nil => cases hm
      | cons hd tl ih =>
        simp only [blockFailsZed012, List.foldr_cons, FailSummary.admits_union]
        cases hm with
        | head => simp [hf]
        | tail _ htl => have hrec := ih htl; unfold blockFailsZed012 at hrec; simp [hrec]
    exact FailSummary.diff_empty_implies_admits he (hblk stmts hmem)
  · simp [he] at hok
/-! ## 5. Negative Controls (Broken Baselines) & Executable Counterexamples (`decide`/`rfl`) -/
def extractAllTagsNaive : Ty → FailSummary
  | .prim | .never | .pair _ _ | .stripAllFail _ => .empty
  | .tag t | .tagPayload t _ => .single t | .anyFail => .any
  | .union a b => (extractAllTagsNaive a).union (extractAllTagsNaive b)
  | .diffFail inner h => (extractAllTagsNaive inner).removeTag h
def checkDiscardNaiveAllTags (allowed : FailSummary) : DiscardStmt → DiscardDiag
  | .wildSingle ty | .bareExpr ty | .pairBind _ _ ty =>
    if ((extractAllTagsNaive ty).diff allowed).isEmpty then .ok
    else .errUnhandledFailure ((extractAllTagsNaive ty).diff allowed)
def checkDiscardNaiveIgnoreWild (_allowed : FailSummary) : DiscardStmt → DiscardDiag
  | .wildSingle _ | .bareExpr _ | .pairBind _ _ _ => .ok
def TAG_CIRCLE : TagId := 10
def TAG_RECT : TagId := 11
def TAG_DIV_ZERO : TagId := 100
def TAG_TIMEOUT : TagId := 101
def demoReg : TagRegistry where
  roleOf t := if t == TAG_CIRCLE || t == TAG_RECT then .dataAdt 1 else .failureAtom
def brokenReg : TagRegistry where roleOf _ := .dataAdt 1
def shapeTy : Ty := .union (.tagPayload TAG_CIRCLE .prim) (.tagPayload TAG_RECT .prim)
theorem ce1_naive_all_tags_spurious_on_adt :
    checkDiscardNaiveAllTags .empty (.wildSingle shapeTy) =
      .errUnhandledFailure ⟨[TAG_CIRCLE, TAG_RECT], false⟩ ∧
    checkDiscardZed012 demoReg .empty (.wildSingle shapeTy) = .ok ∧
    classifyDiscardZed012 demoReg (.wildSingle shapeTy) = .plain := by decide
theorem ce2_naive_ignore_wild_drops_failure :
    checkDiscardNaiveIgnoreWild .empty (.wildSingle (.tag TAG_DIV_ZERO)) = .ok ∧
    checkDiscardZed012 demoReg .empty (.wildSingle (.tag TAG_DIV_ZERO)) =
      .errUnhandledFailure ⟨[TAG_DIV_ZERO], false⟩ ∧
    classifyDiscardZed012 demoReg (.wildSingle (.tag TAG_DIV_ZERO)) = .guardWhole := by decide
theorem ce3_hybrid_adt_plus_failure_reports_only_failure :
    checkDiscardZed012 demoReg .empty (.wildSingle (.union shapeTy (.tag TAG_TIMEOUT))) =
      .errUnhandledFailure ⟨[TAG_TIMEOUT], false⟩ := by decide
theorem ce4_anyFail_wildcard_unignorable :
    checkDiscardZed012 demoReg .empty (.wildSingle (.union shapeTy .anyFail)) =
      .errUnhandledFailure ⟨[], true⟩ := by decide
theorem ce5_pair_wild_slot_adt_vs_failure :
    let pairTy := Ty.pair (.tag TAG_DIV_ZERO) shapeTy
    checkDiscardZed012 demoReg .empty (.pairBind (.var 0) .wild pairTy) = .ok ∧
    classifyDiscardZed012 demoReg (.pairBind (.var 0) .wild pairTy) = .plain ∧
    checkDiscardZed012 demoReg .empty (.pairBind .wild (.var 1) pairTy) =
      .errUnhandledFailure ⟨[TAG_DIV_ZERO], false⟩ ∧
    classifyDiscardZed012 demoReg (.pairBind .wild (.var 1) pairTy) =
      .guardPairSlots [.fst] := by decide
theorem ce6_broken_partition_lets_failure_escape :
    checkDiscardZed012 brokenReg .empty (.wildSingle (.tag TAG_DIV_ZERO)) = .ok ∧
    (Val.tagged TAG_DIV_ZERO).isFailure demoReg = true := by decide
theorem witness_handled_else_then_wild_ok :
    let handled := Ty.diffFail (.union shapeTy (.tag TAG_DIV_ZERO)) TAG_DIV_ZERO
    checkDiscardZed012 demoReg .empty (.wildSingle handled) = .ok ∧
    classifyDiscardZed012 demoReg (.wildSingle handled) = .plain := by decide
/-! ## 6. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/--
info: 'Zed012.tag_partition_disjoint' depends on axioms: [propext]
-/
#guard_msgs in #print axioms tag_partition_disjoint
/--
info: 'Zed012.extractFailAtoms_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms extractFailAtoms_sound
/--
info: 'Zed012.pure_adt_wild_never_spurious' depends on axioms: [propext]
-/
#guard_msgs in #print axioms pure_adt_wild_never_spurious
/--
info: 'Zed012.wild_failure_unignorable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms wild_failure_unignorable
/--
info: 'Zed012.pure_no_runtime_failure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms pure_no_runtime_failure
/--
info: 'Zed012.pair_wild_slot_unignorable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms pair_wild_slot_unignorable
/--
info: 'Zed012.block_discard_fail_unignorable' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in #print axioms block_discard_fail_unignorable
end Zed012
