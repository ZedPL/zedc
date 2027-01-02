/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Unboxed Match-Scrutinee Tag Dispatch, Short-Lived Tuple Destructuring
  Scalarization, Zero Tag-Confusion, and Exact Perceus RC Balance (`agy7b`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MatchTagUnboxTupleSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/lower_match.zed
        (`step_match_arm`, tag-dispatch decision chains, arm narrowing)
    - zed/selfhost/stage1_driver/lower_box_aux.zed
        (`lbt_rt_call_aux`, tuple / tagged-atom runtime helper emission)
    - zed/selfhost/stage1_driver/lower_box_tuple.zed
        (tuple / tagged-atom payload coercion & unboxing)
    - zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed
        (`optimize_escape_sroa_fn`, non-escaping box & tuple scalarization)
    - zed/selfhost/stage1_driver/ir_opt_sroa_rc.zed
        (`SroaScan`, `SroaRcPlan`, RC-aware slot stealing & deferred drops)
    - zed/selfhost/stage1_driver/rc_meta.zed / rc_lower.zed
        (`s1_tagged_rc_info`, `emit_box_pair_for_ty`, `emit_load_tagged_pair`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Tagged-Union Schemas, Unboxed Scrutinees & Zero Tag-Confusion Algebra
      - `TagId`, `Reg`, `Ptr`, `SlotKind` (`.scalar` / `.rcPtr`), `Val` (`.imm` / `.ptr`)
      - `VariantSig`, `UnionSchema`, `NoDupTags`, `UnionSchema.wf`, `lookupVariant`, `tagIsRc`
      - `TagTypedVal` and kind-disjointness (`tagTypedVal_disjoint_kinds`)
      - `dispatchTag` over decision chains with exact match (`dispatchTag_exact_match`),
        zero tag-confusion (`dispatchTag_zero_tag_confusion`), and exhaustiveness

    Part 2 — Perceus RC Heap Model, Pointer Shifting & Exact RC Conservation (`RcBalanced`)
      - `HeapObj` (`.leaf`, `.tagged`, `.tuple`), `HeapCell`, `Heap := List HeapCell`
      - Exact reference accounting (`valRefs`, `tupleChildRefs`, `objRefs`, `regRefs`, `heapChildRefs`)
      - `RcBalanced` and memory safety (`rcBalanced_implies_noDanglingRefs`)
      - Order-preserving pointer shift `shiftUp` / `shiftDown` with injectivity & `bp`-avoidance
      - Perceus operations (`allocLeaf`, `allocTagged`, `allocTuple`, `rcDupVal`, `rcDropVal`,
        `rcDropTagged`, `rcDropTupleFields`) and RC conservation theorems

    Part 3 — Structured SSA IR, Inductive Operational Semantics & Executable Evaluator
      - `Stmt` covering arithmetic, leaf/tagged/tuple allocation, `loadTag`/`loadPay`, `projTuple`,
        `rcDup`/`rcDrop`/`rcDropTagged`, boxed `matchTag`, and unboxed `matchUnboxedTag`
      - Executable evaluator `evalStmt` / `evalStmts` and inductive big-step relation
        `ExecStmt` / `ExecStmts` proved equivalent (`execStmts_iff_evalStmts`)

    Part 4 — Pass A: Unboxed Match-Scrutinee Tag Dispatch Soundness
      - Non-escape / linear-ownership analyzer (`analyzeUnboxStmt` / `analyzeUnboxStmts`)
      - Rewrite pass (`unboxStmt` / `unboxStmts` / `unboxScrutineePass`)
      - Heap bisimulation `HeapRelTag`, state relation `StateRelTag`, and commutation lemmas
      - End-to-end simulation `unbox_match_scrutinee_sound` (zero tag confusion, zero scrutinee
        box allocation, exact Perceus RC conservation)

    Part 5 — Pass B: Short-Lived Tuple Destructuring Scalarization Soundness
      - Non-escape / linear-ownership analyzer (`analyzeTupleStmt` / `analyzeTupleStmts`)
      - Rewrite pass (`scalarizeTupleStmt` / `scalarizeTupleStmts` / `scalarizeTuplePass`)
      - Heap bisimulation `HeapRelTuple`, state relation `StateRelTuple`, and commutation lemmas
      - End-to-end simulation `scalarize_short_lived_tuple_sound` (zero tuple allocation,
        exact field-level RC drop transfer, exact Perceus RC balance)

    Part 6 — Joint Composed Soundness (Unboxed Match Scrutinee + Tuple Scalarization)
      - Relational composition `StateRelJoint` and master theorem
        `match_tag_unbox_and_tuple_scalarize_sound`

    Part 7 — Decidable Negative-Control Counterexamples (`¬ ...`), Positive Witnesses &
             Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MatchTagUnboxTupleSound.lean
-/

namespace ZedVerify.MatchTagUnboxTupleSound

/-! ============================================================================
    Part 1: Tagged-Union Schemas, Unboxed Scrutinees & Zero Tag-Confusion Algebra
    ============================================================================ -/

/-- Discriminant tag identifier for a tagged-union variant. -/
abbrev TagId := Nat

/-- Virtual SSA register identifier. -/
abbrev Reg := Nat

/-- Heap pointer (index into the append-only Perceus heap arena). -/
abbrev Ptr := Nat

/-- Representation kind of a single 1-word slot (union payload or tuple field). -/
inductive SlotKind where
  | scalar : SlotKind
  | rcPtr  : SlotKind
  deriving DecidableEq, Repr

/-- Runtime 1-word SSA value: either an unboxed integer scalar or a heap pointer. -/
inductive Val where
  | imm : Int → Val
  | ptr : Ptr → Val
  deriving DecidableEq, Repr

/-- Extract the integer tag from a runtime value (used for tag registers). -/
def Val.asTag : Val → Option TagId
  | .imm n => if n ≥ 0 then some n.toNat else none
  | .ptr _ => none

/-- Signature of a single tagged-union variant: its discriminant tag and payload kind. -/
structure VariantSig where
  tag         : TagId
  payloadKind : SlotKind
  deriving DecidableEq, Repr

/-- Schema of a tagged-union type: an ordered list of variant signatures. -/
structure UnionSchema where
  variants : List VariantSig
  deriving DecidableEq, Repr

/-- Predicate asserting that no discriminant tag appears more than once in a list of variants. -/
inductive NoDupTags : List VariantSig → Prop where
  | nil  : NoDupTags []
  | cons : ∀ v vs, (∀ w ∈ vs, w.tag ≠ v.tag) → NoDupTags vs → NoDupTags (v :: vs)

/-- A tagged-union schema is well-formed iff all its variant tags are pairwise distinct. -/
def UnionSchema.wf (s : UnionSchema) : Prop :=
  NoDupTags s.variants

/-- Look up the variant signature matching a discriminant tag `t`. -/
def lookupVariantList : List VariantSig → TagId → Option VariantSig
  | [], _      => none
  | v :: vs, t => if v.tag == t then some v else lookupVariantList vs t

def UnionSchema.lookupVariant (s : UnionSchema) (t : TagId) : Option VariantSig :=
  lookupVariantList s.variants t

/-- Whether a variant's payload is Perceus RC-managed under `schema`. -/
def UnionSchema.tagIsRc (s : UnionSchema) (t : TagId) : Bool :=
  match s.lookupVariant t with
  | some v => v.payloadKind == .rcPtr
  | none   => false

/-- Slot-level typing: scalars are `.imm`, RC pointers are `.ptr`. -/
def SlotTyped (k : SlotKind) (v : Val) : Prop :=
  match k, v with
  | .scalar, .imm _ => True
  | .rcPtr,  .ptr _ => True
  | _,       _      => False

/-- Tag-conditioned payload typing under a tagged-union schema. -/
def TagTypedVal (s : UnionSchema) (t : TagId) (v : Val) : Prop :=
  ∃ sig, s.lookupVariant t = some sig ∧ SlotTyped sig.payloadKind v

/-- Unboxed 2-word match scrutinee held in SSA registers `(tag, payload)`. -/
structure UnboxedScrutinee where
  tag     : TagId
  payload : Val
  deriving DecidableEq, Repr

theorem lookupVariantList_tag_eq {vs : List VariantSig} {t : TagId} {sig : VariantSig}
    (h : lookupVariantList vs t = some sig) : sig.tag = t := by
  induction vs with
  | nil => simp [lookupVariantList] at h
  | cons v rest ih =>
    simp only [lookupVariantList] at h
    split at h
    · rename_i heq
      have h1 : v = sig := Option.some.inj h
      subst h1
      exact beq_iff_eq.mp heq
    · exact ih h

theorem lookupVariantList_mem {vs : List VariantSig} {t : TagId} {sig : VariantSig}
    (h : lookupVariantList vs t = some sig) : sig ∈ vs := by
  induction vs with
  | nil => simp [lookupVariantList] at h
  | cons v rest ih =>
    simp only [lookupVariantList] at h
    split at h
    · have h1 : v = sig := Option.some.inj h
      subst h1
      exact List.Mem.head _
    · exact List.Mem.tail _ (ih h)

/-- Uniqueness of variant lookup for well-formed schemas (`NoDupTags`):
    any variant in `vs` with tag `t` is returned uniquely by `lookupVariantList`. -/
theorem lookupVariantList_unique_of_nodup {vs : List VariantSig} {sig : VariantSig}
    (hnd : NoDupTags vs) (hmem : sig ∈ vs) :
    lookupVariantList vs sig.tag = some sig := by
  induction hnd with
  | nil => cases hmem
  | cons v rest hfresh hndRest ih =>
    cases hmem with
    | head =>
      simp [lookupVariantList]
    | tail _ hmemRest =>
      have hne : sig.tag ≠ v.tag := hfresh sig hmemRest
      have hbeq : (v.tag == sig.tag) = false := by
        cases hb : (v.tag == sig.tag)
        · rfl
        · exfalso; exact hne (beq_iff_eq.mp hb).symm
      simp [lookupVariantList, hbeq, ih hmemRest]

theorem UnionSchema.lookupVariant_unique_of_wf {s : UnionSchema} {sig : VariantSig}
    (hwf : s.wf) (hmem : sig ∈ s.variants) :
    s.lookupVariant sig.tag = some sig :=
  lookupVariantList_unique_of_nodup hwf hmem

/-- Core zero tag-confusion lemma at the value level:
    no single runtime value `v` can simultaneously satisfy `.scalar` and `.rcPtr` typing. -/
theorem slotTyped_disjoint_kinds {v : Val}
    (hSc : SlotTyped .scalar v) (hRc : SlotTyped .rcPtr v) : False := by
  cases v with
  | imm _ => exact hRc
  | ptr _ => exact hSc

/-- Tag-level zero confusion: if two tags in a schema have opposite payload kinds,
    no single payload value can be typed under both tags. -/
theorem tagTypedVal_disjoint_kinds {s : UnionSchema} {t1 t2 : TagId} {v : Val}
    {sig1 sig2 : VariantSig}
    (hl1 : s.lookupVariant t1 = some sig1)
    (hl2 : s.lookupVariant t2 = some sig2)
    (hk1 : sig1.payloadKind = .scalar)
    (hk2 : sig2.payloadKind = .rcPtr)
    (ht1 : TagTypedVal s t1 v)
    (ht2 : TagTypedVal s t2 v) : False := by
  rcases ht1 with ⟨s1, hs1, hty1⟩
  rcases ht2 with ⟨s2, hs2, hty2⟩
  rw [hl1] at hs1; cases hs1
  rw [hl2] at hs2; cases hs2
  rw [hk1] at hty1
  rw [hk2] at hty2
  exact slotTyped_disjoint_kinds hty1 hty2

/-- Tag-conditioned RC flag matches the payload kind of any well-typed unboxed scrutinee. -/
theorem tagIsRc_iff_rcPtr {s : UnionSchema} {t : TagId} {v : Val}
    (ht : TagTypedVal s t v) :
    s.tagIsRc t = true ↔ ∃ p : Ptr, v = .ptr p := by
  rcases ht with ⟨sig, hlook, hslot⟩
  simp only [UnionSchema.tagIsRc, hlook]
  cases hk : sig.payloadKind with
  | scalar =>
    rw [hk] at hslot
    cases v with
    | imm n =>
      constructor
      · intro h; simp at h
      · intro ⟨p, hp⟩; cases hp
    | ptr p => exact False.elim hslot
  | rcPtr =>
    rw [hk] at hslot
    cases v with
    | imm n => exact False.elim hslot
    | ptr p =>
      constructor
      · intro _; exact ⟨p, rfl⟩
      · intro _; rfl

/-- Generic match-dispatch table lookup: returns the first arm whose tag equals `t`,
    or `defaultBody` if no explicit arm matches. -/
def dispatchTag {α : Type} (t : TagId) (arms : List (TagId × α)) (defaultBody : α) : α :=
  match arms with
  | [] => defaultBody
  | (atag, body) :: rest => if atag == t then body else dispatchTag t rest defaultBody

/-- No duplicate arm tags in a match expression. -/
inductive NoDupArmTags {α : Type} : List (TagId × α) → Prop where
  | nil  : NoDupArmTags []
  | cons : ∀ t b rest, (∀ t' b', (t', b') ∈ rest → t' ≠ t) →
           NoDupArmTags rest → NoDupArmTags ((t, b) :: rest)

/-- Exact match theorem: when arm tags are pairwise distinct and `(t, body) ∈ arms`,
    `dispatchTag t arms defaultBody` always selects `body` — never another arm or default. -/
theorem dispatchTag_exact_match {α : Type} {t : TagId} {body defaultBody : α}
    {arms : List (TagId × α)}
    (hnd : NoDupArmTags arms) (hmem : (t, body) ∈ arms) :
    dispatchTag t arms defaultBody = body := by
  induction hnd with
  | nil => cases hmem
  | cons t0 b0 rest hfresh hndRest ih =>
    cases hmem with
    | head =>
      simp [dispatchTag]
    | tail _ hmemRest =>
      have hne : t ≠ t0 := hfresh t body hmemRest
      have hbeq : (t0 == t) = false := by
        cases hb : (t0 == t)
        · rfl
        · exfalso; exact hne (beq_iff_eq.mp hb).symm
      simp [dispatchTag, hbeq, ih hmemRest]

/-- Unmatched tags always fall through to `defaultBody`. -/
theorem dispatchTag_default_of_not_mem {α : Type} {t : TagId} {defaultBody : α}
    {arms : List (TagId × α)}
    (hnot : ∀ b, (t, b) ∉ arms) :
    dispatchTag t arms defaultBody = defaultBody := by
  induction arms with
  | nil => rfl
  | cons hd rest ih =>
    rcases hd with ⟨t0, b0⟩
    have hne : t0 ≠ t := by
      intro heq; subst heq
      exact hnot b0 (List.Mem.head _)
    have hbeq : (t0 == t) = false := by
      cases hb : (t0 == t)
      · rfl
      · exfalso; exact hne (beq_iff_eq.mp hb)
    simp only [dispatchTag, hbeq, Bool.false_eq_true, ↓reduceIte]
    exact ih (fun b hm => hnot b (List.Mem.tail _ hm))

/-- Zero tag-confusion theorem for unboxed scrutinee dispatch:
    if a scrutinee `scr` is well-typed at `scr.tag` under a well-formed schema `s`,
    and `arms` has no duplicate tags and contains an arm `(scr.tag, body)`, then
    dispatching `scr.tag` selects `body`, the payload strictly obeys the variant signature
    of `scr.tag`, and cannot be confused with any variant of opposite RC kind. -/
theorem dispatchTag_zero_tag_confusion {α : Type} {s : UnionSchema}
    {scr : UnboxedScrutinee} {body defaultBody : α} {arms : List (TagId × α)}
    {sig : VariantSig}
    (hwf : s.wf)
    (hmemSig : sig ∈ s.variants)
    (htag : scr.tag = sig.tag)
    (hslot : SlotTyped sig.payloadKind scr.payload)
    (hndArms : NoDupArmTags arms)
    (hmemArm : (scr.tag, body) ∈ arms) :
    dispatchTag scr.tag arms defaultBody = body ∧
    TagTypedVal s scr.tag scr.payload ∧
    (s.tagIsRc scr.tag = true ↔ sig.payloadKind = .rcPtr) := by
  have hlook : s.lookupVariant scr.tag = some sig := by
    rw [htag]
    exact UnionSchema.lookupVariant_unique_of_wf hwf hmemSig
  refine ⟨dispatchTag_exact_match hndArms hmemArm, ⟨sig, hlook, hslot⟩, ?_⟩
  simp [UnionSchema.tagIsRc, hlook]

/-! ============================================================================
    Part 2: Perceus RC Heap Model, Pointer Shifting & Exact RC Conservation
    ============================================================================ -/

/-- Heap-allocated objects in the Perceus runtime model. -/
inductive HeapObj where
  | leaf   : Int → HeapObj
  | tagged : TagId → Val → Bool → HeapObj
  | tuple  : List Val → List Bool → HeapObj
  deriving DecidableEq, Repr

/-- A single Perceus heap cell: reference count (`0` = freed/tombstoned) + payload object. -/
structure HeapCell where
  rc  : Nat
  obj : HeapObj
  deriving DecidableEq, Repr

/-- Append-only Perceus heap arena (`Ptr = Nat` indexes into the list). -/
abbrev Heap := List HeapCell

/-- Whether a single runtime value `v` holds a reference to pointer `p`. -/
def valRefs (v : Val) (p : Ptr) : Nat :=
  match v with
  | .ptr q => if q == p then 1 else 0
  | .imm _ => 0

/-- Sum of references to `p` held by RC-managed fields of a tuple. -/
def tupleChildRefs : List Val → List Bool → Ptr → Nat
  | [], _, _ => 0
  | _, [], _ => 0
  | v :: vs, isRc :: ms, p =>
    (if isRc then valRefs v p else 0) + tupleChildRefs vs ms p

/-- Number of direct child references to `p` held inside a single `HeapObj`. -/
def objRefs (o : HeapObj) (p : Ptr) : Nat :=
  match o with
  | .leaf _ => 0
  | .tagged _ pay payIsRc => if payIsRc then valRefs pay p else 0
  | .tuple fields rcMask => tupleChildRefs fields rcMask p

/-- Number of references to `p` held by a heap cell (0 if the cell is freed, i.e., `rc = 0`). -/
def cellRefs (c : HeapCell) (p : Ptr) : Nat :=
  if c.rc == 0 then 0 else objRefs c.obj p

/-- Total child references to `p` across all live cells in heap `h`. -/
def heapChildRefs : Heap → Ptr → Nat
  | [], _ => 0
  | c :: cs, p => cellRefs c p + heapChildRefs cs p

/-- Total references to `p` held by live RC-tracked registers in `live`. -/
def regRefs (live : List (Reg × Bool)) (env : Reg → Val) (p : Ptr) : Nat :=
  match live with
  | [] => 0
  | (r, isRc) :: rest => (if isRc then valRefs (env r) p else 0) + regRefs rest env p

/-- Reference count of pointer `p` in heap `h` (`0` if out of bounds or freed). -/
def heapRc (h : Heap) (p : Ptr) : Nat :=
  match h[p]? with
  | some c => c.rc
  | none   => 0

/-- Exact Perceus RC Balance Invariant:
    for every pointer `p`, the stored reference count equals the exact sum of
    live register references and live heap-object child references. -/
def RcBalanced (live : List (Reg × Bool)) (env : Reg → Val) (h : Heap) : Prop :=
  ∀ p : Ptr, heapRc h p = regRefs live env p + heapChildRefs h p

/-- Memory safety (zero dangling pointers / zero use-after-free):
    any pointer with `heapRc h p = 0` has zero live register references and zero live heap refs. -/
def NoDanglingRefs (live : List (Reg × Bool)) (env : Reg → Val) (h : Heap) : Prop :=
  ∀ p : Ptr, heapRc h p = 0 → regRefs live env p = 0 ∧ heapChildRefs h p = 0

/-- Exact Perceus RC balance immediately implies zero dangling references (memory safety). -/
theorem rcBalanced_implies_noDanglingRefs {live : List (Reg × Bool)} {env : Reg → Val} {h : Heap}
    (hbal : RcBalanced live env h) : NoDanglingRefs live env h := by
  intro p hzero
  have hEq := hbal p
  rw [hzero] at hEq
  omega

/-- Helper: `heapChildRefs` distributes over list append. -/
theorem heapChildRefs_append (h1 h2 : Heap) (p : Ptr) :
    heapChildRefs (h1 ++ h2) p = heapChildRefs h1 p + heapChildRefs h2 p := by
  induction h1 with
  | nil => simp [heapChildRefs]
  | cons c cs ih =>
    simp [heapChildRefs, ih, Nat.add_assoc]

/-- Helper: `heapRc` on `h ++ [c]` at an existing pointer `p < h.length` vs new pointer `h.length`. -/
theorem heapRc_append_singleton (h : Heap) (c : HeapCell) (p : Ptr) :
    heapRc (h ++ [c]) p =
      if p < h.length then heapRc h p
      else if p = h.length then c.rc
      else 0 := by
  unfold heapRc
  by_cases hlt : p < h.length
  · simp [hlt, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]
    by_cases heq : p = h.length
    · subst heq
      simp
    · have hge : h.length ≤ p := Nat.le_of_not_lt hlt
      have hgt : 1 ≤ p - h.length := by
        have hlt2 : h.length < p := Nat.lt_of_le_of_ne hge (fun h1 => heq h1.symm)
        exact Nat.le_sub_of_add_le' hlt2
      have hnone : [c][p - h.length]? = none := by
        apply List.getElem?_eq_none
        simpa using hgt
      simp [heq, List.getElem?_append_right hge, hnone]

/-- Helper: updating cell `q` in heap `h` changes `heapRc` only at `q`. -/
theorem heapRc_set (h : Heap) (q : Ptr) (c : HeapCell) (hq : q < h.length) (p : Ptr) :
    heapRc (h.set q c) p = if p = q then c.rc else heapRc h p := by
  unfold heapRc
  by_cases hpq : p = q
  · subst hpq
    simp [List.getElem?_set_self hq]
  · have hne : q ≠ p := fun heq => hpq heq.symm
    simp [hpq, List.getElem?_set_ne hne]

/-- Helper: `heapChildRefs` after `h.set q c` when `h[q]? = some old`. -/
theorem heapChildRefs_set (h : Heap) (q : Ptr) (old c : HeapCell)
    (hget : h[q]? = some old) (p : Ptr) :
    heapChildRefs (h.set q c) p + cellRefs old p = heapChildRefs h p + cellRefs c p := by
  induction h generalizing q with
  | nil => simp at hget
  | cons hd tl ih =>
    cases q with
    | zero =>
      simp only [List.getElem?_cons_zero] at hget
      cases hget
      simp [List.set, heapChildRefs]
      omega
    | succ q' =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [List.set, heapChildRefs]
      have hih := ih q' hget
      omega

/-- Helper: `regRefs` distributes over list append. -/
theorem regRefs_append (l1 l2 : List (Reg × Bool)) (env : Reg → Val) (p : Ptr) :
    regRefs (l1 ++ l2) env p = regRefs l1 env p + regRefs l2 env p := by
  induction l1 with
  | nil => simp [regRefs]
  | cons hd tl ih =>
    rcases hd with ⟨r, b⟩
    simp [regRefs, ih, Nat.add_assoc]

/-! ### Order-Preserving Pointer Shifting (`shiftUp` / `shiftDown`) -/

/-- Shift pointers `≥ bp` up by 1 so that `bp` is reserved exclusively for an eliminated box. -/
def shiftUp (bp p : Nat) : Nat :=
  if p < bp then p else p + 1

/-- Inverse pointer shift for `p ≠ bp`. -/
def shiftDown (bp p : Nat) : Nat :=
  if p < bp then p else p - 1

theorem shiftUp_ne_bp (bp p : Nat) : shiftUp bp p ≠ bp := by
  unfold shiftUp
  split <;> omega

theorem shiftUp_injective (bp : Nat) {p q : Nat} (h : shiftUp bp p = shiftUp bp q) : p = q := by
  unfold shiftUp at h
  split at h <;> split at h <;> omega

theorem shiftDown_shiftUp (bp p : Nat) : shiftDown bp (shiftUp bp p) = p := by
  unfold shiftUp shiftDown
  by_cases h : p < bp
  · simp [h]
  · have h2 : ¬ (p + 1 < bp) := by omega
    simp [h, h2]

theorem shiftUp_shiftDown (bp p : Nat) (hne : p ≠ bp) : shiftUp bp (shiftDown bp p) = p := by
  unfold shiftUp shiftDown
  by_cases h : p < bp
  · simp [h]
  · have h2 : ¬ (p - 1 < bp) := by omega
    simp [h, h2]
    omega

theorem shiftUp_lt_succ {bp p n : Nat} (hlt : p < n) : shiftUp bp p < n + 1 := by
  unfold shiftUp
  split <;> omega

/-- Lift a value across `shiftUp bp`. -/
def Val.lift (bp : Ptr) : Val → Val
  | .imm n => .imm n
  | .ptr p => .ptr (shiftUp bp p)

/-- Lift a heap object across `shiftUp bp`. -/
def HeapObj.lift (bp : Ptr) : HeapObj → HeapObj
  | .leaf n => .leaf n
  | .tagged t v rc => .tagged t (v.lift bp) rc
  | .tuple vs ms => .tuple (vs.map (Val.lift bp)) ms

/-- Lift a heap cell across `shiftUp bp`. -/
def HeapCell.lift (bp : Ptr) (c : HeapCell) : HeapCell :=
  { rc := c.rc, obj := c.obj.lift bp }

theorem Val.lift_injective (bp : Ptr) {v1 v2 : Val} (h : v1.lift bp = v2.lift bp) : v1 = v2 := by
  cases v1 <;> cases v2 <;> simp [Val.lift] at h
  · exact congrArg Val.imm h
  · exact congrArg Val.ptr (shiftUp_injective bp h)

theorem Val.lift_ne_bp (bp : Ptr) (v : Val) : v.lift bp ≠ .ptr bp := by
  cases v with
  | imm _ => intro h; cases h
  | ptr p =>
    intro h
    simp [Val.lift] at h
    exact shiftUp_ne_bp bp p h

theorem Val.asTag_lift (bp : Ptr) (v : Val) : (v.lift bp).asTag = v.asTag := by
  cases v <;> rfl

theorem valRefs_lift (bp : Ptr) (v : Val) (p : Ptr) :
    valRefs (v.lift bp) (shiftUp bp p) = valRefs v p := by
  cases v with
  | imm _ => rfl
  | ptr q =>
    simp only [Val.lift, valRefs]
    by_cases hqp : q = p
    · subst hqp; simp
    · have hne : shiftUp bp q ≠ shiftUp bp p := fun h => hqp (shiftUp_injective bp h)
      have hb1 : (shiftUp bp q == shiftUp bp p) = false := beq_false_of_ne hne
      have hb2 : (q == p) = false := beq_false_of_ne hqp
      simp [hb1, hb2]

theorem valRefs_lift_bp (bp : Ptr) (v : Val) : valRefs (v.lift bp) bp = 0 := by
  cases v with
  | imm _ => rfl
  | ptr q =>
    simp only [Val.lift, valRefs]
    have hb : (shiftUp bp q == bp) = false := beq_false_of_ne (shiftUp_ne_bp bp q)
    simp [hb]

theorem tupleChildRefs_lift (bp : Ptr) (vs : List Val) (ms : List Bool) (p : Ptr) :
    tupleChildRefs (vs.map (Val.lift bp)) ms (shiftUp bp p) = tupleChildRefs vs ms p := by
  induction vs generalizing ms with
  | nil => cases ms <;> rfl
  | cons v vs ih =>
    cases ms with
    | nil => rfl
    | cons m ms =>
      simp [tupleChildRefs, valRefs_lift, ih]

theorem objRefs_lift (bp : Ptr) (o : HeapObj) (p : Ptr) :
    objRefs (o.lift bp) (shiftUp bp p) = objRefs o p := by
  cases o with
  | leaf _ => rfl
  | tagged _ v rc => simp [HeapObj.lift, objRefs, valRefs_lift]
  | tuple vs ms => simp [HeapObj.lift, objRefs, tupleChildRefs_lift]

/-! ### Perceus Heap Primitives -/

/-- Allocate a 1-word leaf cell with `rc = 1`. -/
def allocLeaf (h : Heap) (n : Int) : Ptr × Heap :=
  (h.length, h ++ [{ rc := 1, obj := .leaf n }])

/-- Allocate a 2-word boxed tagged-union scrutinee cell with `rc = 1`. -/
def allocTagged (h : Heap) (tag : TagId) (pay : Val) (payIsRc : Bool) : Ptr × Heap :=
  (h.length, h ++ [{ rc := 1, obj := .tagged tag pay payIsRc }])

/-- Allocate a `k`-ary boxed tuple cell with `rc = 1`. -/
def allocTuple (h : Heap) (fields : List Val) (rcMask : List Bool) : Ptr × Heap :=
  (h.length, h ++ [{ rc := 1, obj := .tuple fields rcMask }])

/-- Increment the reference count of a live heap cell at `p`. -/
def rcDupPtr (h : Heap) (p : Ptr) : Heap :=
  match h[p]? with
  | some c => if c.rc > 0 then h.set p { c with rc := c.rc + 1 } else h
  | none   => h

/-- Perceus `rcDup` on an arbitrary runtime value (no-op on scalars). -/
def rcDupVal (h : Heap) (v : Val) : Heap :=
  match v with
  | .imm _ => h
  | .ptr p => rcDupPtr h p

/-- Drop a single shallow pointer (decrementing `rc` by 1 without recursing; used as a
    building block inside bounded recursive Perceus drop). -/
def rcDecShallow (h : Heap) (p : Ptr) : Heap :=
  match h[p]? with
  | some c => if c.rc > 0 then h.set p { c with rc := c.rc - 1 } else h
  | none   => h

/-- Drop a list of tuple fields according to `rcMask` (1-level shallow drop on leaf/child pointers,
    modeled with explicit fuel for total structural termination in zero-trust Lean). -/
def rcDropValFuel : Nat → Heap → Val → Heap
  | 0, h, _ => h
  | fuel + 1, h, v =>
    match v with
    | .imm _ => h
    | .ptr p =>
      match h[p]? with
      | none => h
      | some c =>
        if c.rc == 0 then h
        else
          let h1 := h.set p { c with rc := c.rc - 1 }
          if c.rc == 1 then
            match c.obj with
            | .leaf _ => h1
            | .tagged _ pay payIsRc =>
              if payIsRc then rcDropValFuel fuel h1 pay else h1
            | .tuple fields rcMask =>
              rcDropTupleFieldsFuel fuel h1 fields rcMask
          else h1
where
  rcDropTupleFieldsFuel : Nat → Heap → List Val → List Bool → Heap
    | _, h, [], _ => h
    | _, h, _, [] => h
    | fuel, h, v :: vs, isRc :: ms =>
      let h' := if isRc then rcDropValFuel fuel h v else h
      rcDropTupleFieldsFuel fuel h' vs ms

/-- Standard Perceus drop with fuel `h.length + 1` (sufficient for any acyclic heap). -/
def rcDropVal (h : Heap) (v : Val) : Heap :=
  rcDropValFuel (h.length + 1) h v

/-- Tag-conditioned Perceus drop for an unboxed `(tagVal, payVal)` scrutinee under `schema`. -/
def rcDropTagged (h : Heap) (schema : UnionSchema) (tagVal payVal : Val) : Heap :=
  match tagVal.asTag with
  | some t => if schema.tagIsRc t then rcDropVal h payVal else h
  | none   => h

/-- Field-level Perceus drop for a scalarized tuple `(fields, rcMask)`. -/
def rcDropTupleFields (h : Heap) (fields : List Val) (rcMask : List Bool) : Heap :=
  match fields, rcMask with
  | [], _ => h
  | _, [] => h
  | v :: vs, isRc :: ms =>
    let h' := if isRc then rcDropVal h v else h
    rcDropTupleFields h' vs ms

/-- Perceus `rcDropValFuel` never changes the length of the heap arena. -/
theorem rcDropValFuel_length (fuel : Nat) (h : Heap) (v : Val) :
    (rcDropValFuel fuel h v).length = h.length := by
  induction fuel generalizing h v with
  | zero => simp [rcDropValFuel]
  | succ f ih =>
    cases v with
    | imm _ => simp [rcDropValFuel]
    | ptr p =>
      simp only [rcDropValFuel]
      cases hget : h[p]? with
      | none => rfl
      | some c =>
        by_cases hz : (c.rc == 0) = true
        · simp [hz]
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          by_cases h1 : (c.rc == 1) = true
          · simp only [h1, ↓reduceIte]
            cases c.obj with
            | leaf _ => simp
            | tagged _ pay payIsRc =>
              cases payIsRc
              · simp
              · simp [ih]
            | tuple fields rcMask =>
              have hlen : ∀ (h0 : Heap) (fs : List Val) (ms : List Bool),
                  (rcDropValFuel.rcDropTupleFieldsFuel f h0 fs ms).length = h0.length := by
                intro h0 fs ms
                induction fs generalizing h0 ms with
                | nil => cases ms <;> simp [rcDropValFuel.rcDropTupleFieldsFuel]
                | cons x xs ihxs =>
                  cases ms with
                  | nil => simp [rcDropValFuel.rcDropTupleFieldsFuel]
                  | cons m ms =>
                    simp only [rcDropValFuel.rcDropTupleFieldsFuel]
                    rw [ihxs]
                    cases m
                    · rfl
                    · exact ih _ _
              simp [hlen]
          · simp [h1]

theorem rcDropVal_length (h : Heap) (v : Val) : (rcDropVal h v).length = h.length :=
  rcDropValFuel_length (h.length + 1) h v

theorem rcDupPtr_length (h : Heap) (p : Ptr) : (rcDupPtr h p).length = h.length := by
  unfold rcDupPtr
  cases h[p]? with
  | none => rfl
  | some c =>
    dsimp only
    split <;> simp

theorem rcDupVal_length (h : Heap) (v : Val) : (rcDupVal h v).length = h.length := by
  cases v with
  | imm _ => rfl
  | ptr p => exact rcDupPtr_length h p

/-! ### Exact Perceus RC Conservation Theorems for Primitive Heap Operations -/


/-- Updating a register `r` not present in `live` does not change `regRefs live`. -/
theorem regRefs_update_fresh (live : List (Reg × Bool)) (env : Reg → Val) (r : Reg) (v : Val) (p : Ptr)
    (hfresh : ∀ b : Bool, (r, b) ∉ live) :
    regRefs live (fun x => if x == r then v else env x) p = regRefs live env p := by
  induction live with
  | nil => rfl
  | cons hd tl ih =>
    rcases hd with ⟨r0, b0⟩
    have hne : r0 ≠ r := fun heq => hfresh b0 (heq ▸ List.Mem.head _)
    have hbeq : (r0 == r) = false := beq_false_of_ne hne
    simp only [regRefs, hbeq, Bool.false_eq_true, ↓reduceIte]
    rw [ih (fun b hm => hfresh b (List.Mem.tail _ hm))]

/-- Allocating a fresh leaf at `r` (adding `(r, true)` to `live`)
    preserves `RcBalanced` exactly. -/
theorem allocLeaf_preserves_rcBalanced
    {live : List (Reg × Bool)} {env : Reg → Val} {h : Heap} {n : Int} {r : Reg}
    (hbal : RcBalanced live env h)
    (hfreshR : ∀ b : Bool, (r, b) ∉ live) :
    RcBalanced ((r, true) :: live)
      (fun x => if x == r then Val.ptr (allocLeaf h n).1 else env x)
      (allocLeaf h n).2 := by
  intro p
  simp only [allocLeaf]
  have hregOld := regRefs_update_fresh live env r (Val.ptr h.length) p hfreshR
  have hrcNew := heapRc_append_singleton h { rc := 1, obj := .leaf n } p
  have hchildNew := heapChildRefs_append h [{ rc := 1, obj := .leaf n }] p
  have hbalP := hbal p
  simp only [regRefs, beq_self_eq_true, ↓reduceIte, hregOld]
  rw [hrcNew, hchildNew]
  have hcell1 : cellRefs { rc := 1, obj := .leaf n } p = 0 := by simp [cellRefs, objRefs]
  simp only [heapChildRefs, hcell1, Nat.add_zero]
  by_cases hlt : p < h.length
  · have hne : (h.length == p) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
    simp [hlt, valRefs, hne, hbalP]
  · have hzeroOld : heapRc h p = 0 := by
      unfold heapRc
      have hnone : h[p]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
      simp [hnone]
    rw [hzeroOld] at hbalP
    by_cases heq : p = h.length
    · subst heq
      simp [valRefs]
      omega
    · have hne : (h.length == p) = false := beq_false_of_ne (fun h1 => heq h1.symm)
      simp [hlt, heq, valRefs, hne]
      omega

/-- Perceus `rcDupVal` on a live RC register `r` (adding a second live handle `(r2, true)`
    pointing to `env r`) preserves `RcBalanced` exactly. -/
theorem rcDupVal_preserves_rcBalanced
    {live : List (Reg × Bool)} {env : Reg → Val} {h : Heap} {r r2 : Reg}
    (hbal : RcBalanced live env h)
    (hliveR : (r, true) ∈ live)
    (hfreshR2 : ∀ b : Bool, (r2, b) ∉ live) :
    RcBalanced ((r2, true) :: live)
      (fun x => if x == r2 then env r else env x)
      (rcDupVal h (env r)) := by
  intro p
  have hregOld := regRefs_update_fresh live env r2 (env r) p hfreshR2
  have hmemGe : ∀ q : Ptr, env r = .ptr q → regRefs live env q ≥ 1 := by
    intro q hq
    have aux : ∀ (ls : List (Reg × Bool)), (r, true) ∈ ls → regRefs ls env q ≥ 1 := by
      intro ls hm
      induction ls with
      | nil => cases hm
      | cons hd tl ih =>
        cases hm with
        | head => simp [regRefs, hq, valRefs]
        | tail _ htl =>
          rcases hd with ⟨r0, b0⟩
          have := ih htl
          simp only [regRefs]
          omega
    exact aux live hliveR
  simp only [regRefs, beq_self_eq_true, ↓reduceIte, hregOld]
  cases hr : env r with
  | imm n =>
    simp [rcDupVal, valRefs, hbal p]
  | ptr q =>
    have hge1 : regRefs live env q ≥ 1 := hmemGe q hr
    have hbalQ := hbal q
    have hrcPos : heapRc h q ≥ 1 := by omega
    cases hget : h[q]? with
    | none =>
      unfold heapRc at hrcPos
      simp [hget] at hrcPos
    | some c =>
      unfold heapRc at hrcPos
      simp [hget] at hrcPos
      have hqLt : q < h.length := by
        cases Nat.lt_or_ge q h.length with
        | inl hlt => exact hlt
        | inr hge =>
          have hnone : h[q]? = none := List.getElem?_eq_none hge
          rw [hnone] at hget; cases hget
      have hpos : c.rc > 0 := Nat.lt_of_lt_of_le (Nat.zero_lt_one) hrcPos
      have hdup : rcDupVal h (.ptr q) = h.set q { c with rc := c.rc + 1 } := by
        simp [rcDupVal, rcDupPtr, hget, hpos]
      rw [hdup]
      have hrcSet := heapRc_set h q { c with rc := c.rc + 1 } hqLt p
      have hchildSet := heapChildRefs_set h q c { c with rc := c.rc + 1 } hget p
      have hcellEq : cellRefs { c with rc := c.rc + 1 } p = cellRefs c p := by
        have h1 : (c.rc == 0) = false := beq_false_of_ne (Nat.ne_of_gt hpos)
        have h2 : (c.rc + 1 == 0) = false := beq_false_of_ne (Nat.succ_ne_zero c.rc)
        simp [cellRefs, h1, h2]
      rw [hcellEq] at hchildSet
      have hchildEq : heapChildRefs (h.set q { c with rc := c.rc + 1 }) p = heapChildRefs h p := by
        omega
      rw [hrcSet, hchildEq]
      have hbalP := hbal p
      by_cases hpq : p = q
      · subst hpq
        unfold heapRc at hbalP
        simp [hget] at hbalP
        simp [valRefs]
        omega
      · have hne : (q == p) = false := beq_false_of_ne (fun h1 => hpq h1.symm)
        simp [hpq, valRefs, hne, hbalP]

/-- Transferring ownership of a payload from a live register `(payR, payIsRc)` into a newly
    allocated `.tagged` box `(dstR, true)` (consuming `payR` from `live` and adding `dstR`)
    preserves `RcBalanced` with zero extra `rcDup`! -/
theorem allocTagged_ownership_transfer_preserves_rcBalanced
    {live : List (Reg × Bool)} {env : Reg → Val} {h : Heap}
    {tag : TagId} {payR dstR : Reg} {payIsRc : Bool}
    (hbal : RcBalanced ((payR, payIsRc) :: live) env h)
    (hfreshDst : ∀ b : Bool, (dstR, b) ∉ live) :
    RcBalanced ((dstR, true) :: live)
      (fun x => if x == dstR then Val.ptr (allocTagged h tag (env payR) payIsRc).1 else env x)
      (allocTagged h tag (env payR) payIsRc).2 := by
  intro p
  simp only [allocTagged]
  have hregOld := regRefs_update_fresh live env dstR (Val.ptr h.length) p hfreshDst
  have hrcNew := heapRc_append_singleton h { rc := 1, obj := .tagged tag (env payR) payIsRc } p
  have hchildNew := heapChildRefs_append h [{ rc := 1, obj := .tagged tag (env payR) payIsRc }] p
  have hbalP := hbal p
  simp only [regRefs] at hbalP
  simp only [regRefs, beq_self_eq_true, ↓reduceIte, hregOld]
  rw [hrcNew, hchildNew]
  have hcell1 : cellRefs { rc := 1, obj := .tagged tag (env payR) payIsRc } p =
      if payIsRc then valRefs (env payR) p else 0 := by
    simp [cellRefs, objRefs]
  simp only [heapChildRefs, hcell1, Nat.add_zero]
  by_cases hlt : p < h.length
  · have hne : (h.length == p) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
    have hv0 : valRefs (Val.ptr h.length) p = 0 := by simp [valRefs, hne]
    rw [hv0]; simp only [hlt, ↓reduceIte]
    omega
  · have hzeroOld : heapRc h p = 0 := by
      unfold heapRc
      have hnone : h[p]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
      simp [hnone]
    rw [hzeroOld] at hbalP
    by_cases heq : p = h.length
    · subst heq
      have hv1 : valRefs (Val.ptr h.length) h.length = 1 := by simp [valRefs]
      rw [hv1]
      simp only [Nat.lt_irrefl, ↓reduceIte]
      omega
    · have hne : (h.length == p) = false := beq_false_of_ne (fun h1 => heq h1.symm)
      have hv0 : valRefs (Val.ptr h.length) p = 0 := by simp [valRefs, hne]
      rw [hv0]
      simp only [hlt, heq, ↓reduceIte]
      omega

/-- Helper: `regRefs` for a list of field registers paired with `rcMask` equals `tupleChildRefs`. -/
theorem regRefs_zip_eq_tupleChildRefs (fields : List Reg) (rcMask : List Bool)
    (env : Reg → Val) (p : Ptr) :
    regRefs (fields.zip rcMask) env p = tupleChildRefs (fields.map env) rcMask p := by
  induction fields generalizing rcMask with
  | nil => cases rcMask <;> rfl
  | cons f fs ih =>
    cases rcMask with
    | nil => rfl
    | cons m ms =>
      simp [List.zip_cons_cons, regRefs, tupleChildRefs, ih]

/-- Transferring ownership of `k` field registers `(fields.zip rcMask)` into a newly allocated
    `.tuple` box `(dstR, true)` (consuming `fields` from `live` and adding `dstR`)
    preserves `RcBalanced` exactly — and conversely, unboxing a `.tuple` back into its
    field registers preserves `RcBalanced` with zero RC delta! -/
theorem allocTuple_ownership_transfer_preserves_rcBalanced
    {live : List (Reg × Bool)} {env : Reg → Val} {h : Heap}
    {fields : List Reg} {rcMask : List Bool} {dstR : Reg}
    (hbal : RcBalanced (fields.zip rcMask ++ live) env h)
    (hfreshDst : ∀ b : Bool, (dstR, b) ∉ live) :
    RcBalanced ((dstR, true) :: live)
      (fun x => if x == dstR then Val.ptr (allocTuple h (fields.map env) rcMask).1 else env x)
      (allocTuple h (fields.map env) rcMask).2 := by
  intro p
  simp only [allocTuple]
  have hregOld := regRefs_update_fresh live env dstR (Val.ptr h.length) p hfreshDst
  have hrcNew := heapRc_append_singleton h { rc := 1, obj := .tuple (fields.map env) rcMask } p
  have hchildNew := heapChildRefs_append h [{ rc := 1, obj := .tuple (fields.map env) rcMask }] p
  have hbalP := hbal p
  rw [regRefs_append, regRefs_zip_eq_tupleChildRefs] at hbalP
  simp only [regRefs, beq_self_eq_true, ↓reduceIte, hregOld]
  rw [hrcNew, hchildNew]
  have hcell1 : cellRefs { rc := 1, obj := .tuple (fields.map env) rcMask } p =
      tupleChildRefs (fields.map env) rcMask p := by
    simp [cellRefs, objRefs]
  simp only [heapChildRefs, hcell1, Nat.add_zero]
  by_cases hlt : p < h.length
  · have hne : (h.length == p) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
    simp [hlt, valRefs, hne]
    omega
  · have hzeroOld : heapRc h p = 0 := by
      unfold heapRc
      have hnone : h[p]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
      simp [hnone]
    rw [hzeroOld] at hbalP
    by_cases heq : p = h.length
    · subst heq
      simp [valRefs]
      omega
    · have hne : (h.length == p) = false := beq_false_of_ne (fun h1 => heq h1.symm)
      simp [hlt, heq, valRefs, hne]
      omega


/-! ### Heap Acyclicity & Exact Fuel-Independence of Perceus Drop -/

/-- A runtime value's pointer (if any) is strictly below `bound`. -/
def ValPtsLt (v : Val) (bound : Ptr) : Prop :=
  match v with
  | .imm _ => True
  | .ptr q => q < bound

/-- All child pointers stored inside a `HeapObj` are strictly below `bound`. -/
def ObjPtsLt (o : HeapObj) (bound : Ptr) : Prop :=
  match o with
  | .leaf _ => True
  | .tagged _ pay _ => ValPtsLt pay bound
  | .tuple fields _ => ∀ v ∈ fields, ValPtsLt v bound

/-- Acyclicity invariant of an append-only Perceus heap: every cell at address `p`
    points only to strictly earlier addresses `q < p`. -/
def HeapAcyclic (h : Heap) : Prop :=
  ∀ (p : Ptr) (c : HeapCell), h[p]? = some c → ObjPtsLt c.obj p

theorem ValPtsLt.mono {v : Val} {b1 b2 : Ptr} (h : ValPtsLt v b1) (hle : b1 ≤ b2) :
    ValPtsLt v b2 := by
  cases v with
  | imm _ => trivial
  | ptr q => exact Nat.lt_of_lt_of_le h hle

theorem ObjPtsLt.mono {o : HeapObj} {b1 b2 : Ptr} (h : ObjPtsLt o b1) (hle : b1 ≤ b2) :
    ObjPtsLt o b2 := by
  cases o with
  | leaf _ => trivial
  | tagged _ pay _ => exact ValPtsLt.mono h hle
  | tuple fields _ => intro v hv; exact ValPtsLt.mono (h v hv) hle

theorem heapAcyclic_append {h : Heap} {c : HeapCell}
    (ha : HeapAcyclic h) (hc : ObjPtsLt c.obj h.length) :
    HeapAcyclic (h ++ [c]) := by
  intro p c0 hget
  by_cases hlt : p < h.length
  · rw [List.getElem?_append_left hlt] at hget
    exact ha p c0 hget
  · have hge : h.length ≤ p := Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge] at hget
    by_cases heq : p = h.length
    · subst heq
      simp at hget
      subst hget
      exact hc
    · have hgt : 1 ≤ p - h.length := by
        have hlt2 : h.length < p := Nat.lt_of_le_of_ne hge (fun h1 => heq h1.symm)
        exact Nat.le_sub_of_add_le' hlt2
      have hnone : [c][p - h.length]? = none := by
        apply List.getElem?_eq_none
        simpa using hgt
      rw [hnone] at hget
      cases hget

theorem heapAcyclic_set_rc {h : Heap} {q : Ptr} {c : HeapCell} {newRc : Nat}
    (ha : HeapAcyclic h) (hget : h[q]? = some c) :
    HeapAcyclic (h.set q { c with rc := newRc }) := by
  intro p c0 hget0
  by_cases hpq : p = q
  · subst hpq
    have hqLt : p < h.length := by
      cases Nat.lt_or_ge p h.length with
      | inl hlt => exact hlt
      | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
    rw [List.getElem?_set_self hqLt] at hget0
    cases hget0
    exact ha p c hget
  · have hne : q ≠ p := fun h1 => hpq h1.symm
    rw [List.getElem?_set_ne hne] at hget0
    exact ha p c0 hget0

theorem rcDupVal_preserves_acyclic {h : Heap} {v : Val} (ha : HeapAcyclic h) :
    HeapAcyclic (rcDupVal h v) := by
  cases v with
  | imm _ => exact ha
  | ptr q =>
    simp only [rcDupVal, rcDupPtr]
    cases hget : h[q]? with
    | none => exact ha
    | some c =>
      dsimp only
      split
      · exact heapAcyclic_set_rc ha hget
      · exact ha

theorem rcDropValFuel_preserves_acyclic (fuel : Nat) {h : Heap} {v : Val} (ha : HeapAcyclic h) :
    HeapAcyclic (rcDropValFuel fuel h v) := by
  induction fuel generalizing h v with
  | zero => simp [rcDropValFuel]; exact ha
  | succ f ih =>
    cases v with
    | imm _ => simp [rcDropValFuel]; exact ha
    | ptr p =>
      simp only [rcDropValFuel]
      cases hget : h[p]? with
      | none => exact ha
      | some c =>
        by_cases hz : (c.rc == 0) = true
        · simp [hz]; exact ha
        · simp only [hz, Bool.false_eq_true, ↓reduceIte]
          have ha1 : HeapAcyclic (h.set p { c with rc := c.rc - 1 }) := heapAcyclic_set_rc ha hget
          by_cases h1 : (c.rc == 1) = true
          · simp only [h1, ↓reduceIte]
            cases hobj : c.obj with
            | leaf _ =>
              simp only [hobj] at ha1 ⊢
              exact ha1
            | tagged _ pay payIsRc =>
              simp only [hobj] at ha1 ⊢
              cases payIsRc
              · simp only [Bool.false_eq_true, ↓reduceIte]; exact ha1
              · simp only [↓reduceIte]; exact ih ha1
            | tuple fields rcMask =>
              simp only [hobj] at ha1 ⊢
              have haux : ∀ (h0 : Heap) (fs : List Val) (ms : List Bool),
                  HeapAcyclic h0 → HeapAcyclic (rcDropValFuel.rcDropTupleFieldsFuel f h0 fs ms) := by
                intro h0 fs ms ha0
                induction fs generalizing h0 ms with
                | nil => cases ms <;> simp [rcDropValFuel.rcDropTupleFieldsFuel] <;> exact ha0
                | cons x xs ihxs =>
                  cases ms with
                  | nil => simp [rcDropValFuel.rcDropTupleFieldsFuel]; exact ha0
                  | cons m ms =>
                    simp only [rcDropValFuel.rcDropTupleFieldsFuel]
                    apply ihxs
                    cases m
                    · exact ha0
                    · exact ih ha0
              exact haux _ fields rcMask ha1
          · simp [h1]; exact ha1

/-- Strong fuel-independence theorem for Perceus `rcDropValFuel` on acyclic heaps:
    whenever `ValPtsLt v bound` and both fuels `f1, f2 ≥ bound`, dropping `v` yields
    the exact same heap regardless of extra fuel. -/
theorem rcDropValFuel_indep_of_acyclic :
    ∀ (bound : Nat) (h : Heap) (v : Val) (f1 f2 : Nat),
      HeapAcyclic h → ValPtsLt v bound → f1 ≥ bound → f2 ≥ bound →
      rcDropValFuel f1 h v = rcDropValFuel f2 h v := by
  intro bound
  induction bound with
  | zero =>
    intro h v f1 f2 _ hv _ _
    cases v with
    | imm _ =>
      cases f1 <;> cases f2 <;> simp [rcDropValFuel]
    | ptr q =>
      exact False.elim (Nat.not_lt_zero q hv)
  | succ b ih =>
    intro h v f1 f2 ha hv hf1 hf2
    cases v with
    | imm _ =>
      cases f1 <;> cases f2 <;> simp [rcDropValFuel]
    | ptr p =>
      cases f1 with
      | zero => omega
      | succ f1' =>
        cases f2 with
        | zero => omega
        | succ f2' =>
          simp only [rcDropValFuel]
          cases hget : h[p]? with
          | none => rfl
          | some c =>
            by_cases hz : (c.rc == 0) = true
            · simp [hz]
            · simp only [hz, Bool.false_eq_true, ↓reduceIte]
              by_cases h1 : (c.rc == 1) = true
              · simp only [h1, ↓reduceIte]
                have hobj := ha p c hget
                have hpLe : p ≤ b := Nat.le_of_lt_succ hv
                have ha1 : HeapAcyclic (h.set p { c with rc := c.rc - 1 }) := heapAcyclic_set_rc ha hget
                cases hobjEq : c.obj with
                | leaf _ => rfl
                | tagged _ pay payIsRc =>
                  rw [hobjEq] at hobj ha1
                  cases payIsRc
                  · rfl
                  · simp only [↓reduceIte]
                    exact ih _ pay f1' f2' ha1 (ValPtsLt.mono hobj hpLe) (by omega) (by omega)
                | tuple fields rcMask =>
                  rw [hobjEq] at hobj ha1
                  have haux : ∀ (h0 : Heap) (fs : List Val) (ms : List Bool),
                      HeapAcyclic h0 → (∀ x ∈ fs, ValPtsLt x b) →
                      rcDropValFuel.rcDropTupleFieldsFuel f1' h0 fs ms =
                      rcDropValFuel.rcDropTupleFieldsFuel f2' h0 fs ms := by
                    intro h0 fs ms ha0 hfs
                    induction fs generalizing h0 ms with
                    | nil => cases ms <;> simp [rcDropValFuel.rcDropTupleFieldsFuel]
                    | cons x xs ihxs =>
                      cases ms with
                      | nil => simp [rcDropValFuel.rcDropTupleFieldsFuel]
                      | cons m ms =>
                        simp only [rcDropValFuel.rcDropTupleFieldsFuel]
                        have hx : ValPtsLt x b := hfs x (List.Mem.head _)
                        have hxs : ∀ y ∈ xs, ValPtsLt y b := fun y hy => hfs y (List.Mem.tail _ hy)
                        cases m
                        · simp only [Bool.false_eq_true, ↓reduceIte]
                          exact ihxs h0 ms ha0 hxs
                        · simp only [↓reduceIte]
                          have hstep := ih h0 x f1' f2' ha0 hx (by omega) (by omega)
                          rw [hstep]
                          exact ihxs _ ms (rcDropValFuel_preserves_acyclic f2' ha0) hxs
                  exact haux _ fields rcMask ha1 (fun x hx => ValPtsLt.mono (hobj x hx) hpLe)
              · simp [h1]

/-- Corollary: `rcDropVal h v` equals `rcDropValFuel f h v` for any `f ≥ h.length`
    whenever `h` is acyclic and `ValPtsLt v h.length`. -/
theorem rcDropVal_eq_fuel {h : Heap} {v : Val} {f : Nat}
    (ha : HeapAcyclic h) (hv : ValPtsLt v h.length) (hf : f ≥ h.length) :
    rcDropVal h v = rcDropValFuel f h v :=
  rcDropValFuel_indep_of_acyclic h.length h v (h.length + 1) f ha hv (by omega) hf

/-! ============================================================================
    Part 3: Structured SSA IR, Inductive Operational Semantics & Evaluator
    ============================================================================ -/

/-- Register file mapping virtual SSA registers to runtime 1-word values. -/
abbrev RegFile := Reg → Val

/-- Update a single register in a register file. -/
def RegFile.set (rf : RegFile) (r : Reg) (v : Val) : RegFile :=
  fun x => if x == r then v else rf x

theorem RegFile.set_eq (rf : RegFile) (r : Reg) (v : Val) :
    (rf.set r v) r = v := by
  simp [RegFile.set]

theorem RegFile.set_ne (rf : RegFile) {r x : Reg} (v : Val) (hne : x ≠ r) :
    (rf.set r v) x = rf x := by
  have hbeq : (x == r) = false := beq_false_of_ne hne
  simp [RegFile.set, hbeq]

/-- Machine state combining SSA register file and Perceus heap arena. -/
structure State where
  rf   : RegFile
  heap : Heap

/-- Structured SSA IR supporting boxed tagged-union match dispatch, unboxed tag dispatch,
    short-lived tuple allocation & projection, and explicit Perceus RC operations. -/
inductive Stmt where
  | constImm        : Reg → Int → Stmt
  | addImm          : Reg → Reg → Reg → Stmt
  | copyReg         : Reg → Reg → Stmt
  | allocLeaf       : Reg → Int → Stmt
  | boxTagged       : Reg → TagId → Reg → Bool → Stmt
  | loadTag         : Reg → Reg → Stmt
  | loadPay         : Reg → Reg → Stmt
  | allocTuple      : Reg → List Reg → List Bool → Stmt
  | projTuple       : Reg → Reg → Nat → Stmt
  | rcDup           : Reg → Stmt
  | rcDrop          : Reg → Stmt
  | rcDropTagged    : Reg → Reg → UnionSchema → Stmt
  | matchTag        : Reg → List (TagId × List Stmt) → List Stmt → Stmt
  | matchUnboxedTag : Reg → List (TagId × List Stmt) → List Stmt → Stmt

/-- Extract integer from `Val` (0 on non-integer). -/
def Val.asInt : Val → Int
  | .imm n => n
  | .ptr _ => 0

/-- Read the discriminant tag of a boxed `.tagged` heap cell. -/
def heapLoadTag (h : Heap) (v : Val) : Option TagId :=
  match v with
  | .ptr p =>
    match h[p]? with
    | some c =>
      match c.obj with
      | .tagged t _ _ => some t
      | _ => none
    | none => none
  | .imm _ => none

/-- Read the payload of a boxed `.tagged` heap cell. -/
def heapLoadPay (h : Heap) (v : Val) : Val :=
  match v with
  | .ptr p =>
    match h[p]? with
    | some c =>
      match c.obj with
      | .tagged _ pay _ => pay
      | _ => .imm 0
    | none => .imm 0
  | .imm _ => .imm 0

/-- Project field `idx` of a boxed `.tuple` heap cell. -/
def heapProjTuple (h : Heap) (v : Val) (idx : Nat) : Val :=
  match v with
  | .ptr p =>
    match h[p]? with
    | some c =>
      match c.obj with
      | .tuple fields _ =>
        match fields[idx]? with
        | some fv => fv
        | none    => .imm 0
      | _ => .imm 0
    | none => .imm 0
  | .imm _ => .imm 0

mutual
/-- Total, terminating executable evaluator for a single `Stmt`. -/
def evalStmt (s : Stmt) (st : State) : State :=
  match s with
  | .constImm dst n =>
    { st with rf := st.rf.set dst (.imm n) }
  | .addImm dst r1 r2 =>
    { st with rf := st.rf.set dst (.imm ((st.rf r1).asInt + (st.rf r2).asInt)) }
  | .copyReg dst src =>
    { st with rf := st.rf.set dst (st.rf src) }
  | .allocLeaf dst v =>
    let (p, h') := allocLeaf st.heap v
    { rf := st.rf.set dst (.ptr p), heap := h' }
  | .boxTagged dst tag payR payIsRc =>
    let (p, h') := allocTagged st.heap tag (st.rf payR) payIsRc
    { rf := st.rf.set dst (.ptr p), heap := h' }
  | .loadTag dst scrR =>
    let tVal := match heapLoadTag st.heap (st.rf scrR) with
                | some t => Val.imm (Int.ofNat t)
                | none   => Val.imm (-1)
    { st with rf := st.rf.set dst tVal }
  | .loadPay dst scrR =>
    { st with rf := st.rf.set dst (heapLoadPay st.heap (st.rf scrR)) }
  | .allocTuple dst fields rcMask =>
    let fvals := fields.map st.rf
    let (p, h') := allocTuple st.heap fvals rcMask
    { rf := st.rf.set dst (.ptr p), heap := h' }
  | .projTuple dst tupR idx =>
    { st with rf := st.rf.set dst (heapProjTuple st.heap (st.rf tupR) idx) }
  | .rcDup r =>
    { st with heap := rcDupVal st.heap (st.rf r) }
  | .rcDrop r =>
    { st with heap := rcDropVal st.heap (st.rf r) }
  | .rcDropTagged tagR payR schema =>
    { st with heap := rcDropTagged st.heap schema (st.rf tagR) (st.rf payR) }
  | .matchTag scrR arms defArm =>
    match heapLoadTag st.heap (st.rf scrR) with
    | some t => evalArms t arms defArm st
    | none   => evalStmts defArm st
  | .matchUnboxedTag tagR arms defArm =>
    match (st.rf tagR).asTag with
    | some t => evalArms t arms defArm st
    | none   => evalStmts defArm st
termination_by sizeOf s

/-- Total evaluator for a sequential list of statements. -/
def evalStmts (ss : List Stmt) (st : State) : State :=
  match ss with
  | [] => st
  | s :: rest => evalStmts rest (evalStmt s st)
termination_by sizeOf ss

/-- Total evaluator for a match-dispatch arm list. -/
def evalArms (t : TagId) (arms : List (TagId × List Stmt)) (defArm : List Stmt) (st : State) : State :=
  match arms with
  | [] => evalStmts defArm st
  | (atag, body) :: rest =>
    if atag == t then evalStmts body st else evalArms t rest defArm st
termination_by sizeOf arms + sizeOf defArm
end

/-! ### Inductive Big-Step Operational Semantics & Equivalence with `evalStmts` -/

mutual
inductive ExecStmt : Stmt → State → State → Prop where
  | constImm (dst : Reg) (n : Int) (st : State) :
      ExecStmt (.constImm dst n) st { st with rf := st.rf.set dst (.imm n) }
  | addImm (dst r1 r2 : Reg) (st : State) :
      ExecStmt (.addImm dst r1 r2) st
        { st with rf := st.rf.set dst (.imm ((st.rf r1).asInt + (st.rf r2).asInt)) }
  | copyReg (dst src : Reg) (st : State) :
      ExecStmt (.copyReg dst src) st { st with rf := st.rf.set dst (st.rf src) }
  | allocLeaf (dst : Reg) (v : Int) (st : State) :
      ExecStmt (.allocLeaf dst v) st
        { rf := st.rf.set dst (.ptr (allocLeaf st.heap v).1), heap := (allocLeaf st.heap v).2 }
  | boxTagged (dst : Reg) (tag : TagId) (payR : Reg) (payIsRc : Bool) (st : State) :
      ExecStmt (.boxTagged dst tag payR payIsRc) st
        { rf := st.rf.set dst (.ptr (allocTagged st.heap tag (st.rf payR) payIsRc).1),
          heap := (allocTagged st.heap tag (st.rf payR) payIsRc).2 }
  | loadTag (dst scrR : Reg) (st : State) :
      ExecStmt (.loadTag dst scrR) st
        { st with rf := st.rf.set dst (match heapLoadTag st.heap (st.rf scrR) with
                                       | some t => Val.imm (Int.ofNat t)
                                       | none   => Val.imm (-1)) }
  | loadPay (dst scrR : Reg) (st : State) :
      ExecStmt (.loadPay dst scrR) st
        { st with rf := st.rf.set dst (heapLoadPay st.heap (st.rf scrR)) }
  | allocTuple (dst : Reg) (fields : List Reg) (rcMask : List Bool) (st : State) :
      ExecStmt (.allocTuple dst fields rcMask) st
        { rf := st.rf.set dst (.ptr (allocTuple st.heap (fields.map st.rf) rcMask).1),
          heap := (allocTuple st.heap (fields.map st.rf) rcMask).2 }
  | projTuple (dst tupR : Reg) (idx : Nat) (st : State) :
      ExecStmt (.projTuple dst tupR idx) st
        { st with rf := st.rf.set dst (heapProjTuple st.heap (st.rf tupR) idx) }
  | rcDup (r : Reg) (st : State) :
      ExecStmt (.rcDup r) st { st with heap := rcDupVal st.heap (st.rf r) }
  | rcDrop (r : Reg) (st : State) :
      ExecStmt (.rcDrop r) st { st with heap := rcDropVal st.heap (st.rf r) }
  | rcDropTagged (tagR payR : Reg) (schema : UnionSchema) (st : State) :
      ExecStmt (.rcDropTagged tagR payR schema) st
        { st with heap := rcDropTagged st.heap schema (st.rf tagR) (st.rf payR) }
  | matchTagSome (scrR : Reg) (arms : List (TagId × List Stmt)) (defArm : List Stmt)
      (st st' : State) (t : TagId)
      (htag : heapLoadTag st.heap (st.rf scrR) = some t)
      (hbody : ExecStmts (dispatchTag t arms defArm) st st') :
      ExecStmt (.matchTag scrR arms defArm) st st'
  | matchTagNone (scrR : Reg) (arms : List (TagId × List Stmt)) (defArm : List Stmt)
      (st st' : State)
      (htag : heapLoadTag st.heap (st.rf scrR) = none)
      (hbody : ExecStmts defArm st st') :
      ExecStmt (.matchTag scrR arms defArm) st st'
  | matchUnboxedTagSome (tagR : Reg) (arms : List (TagId × List Stmt)) (defArm : List Stmt)
      (st st' : State) (t : TagId)
      (htag : (st.rf tagR).asTag = some t)
      (hbody : ExecStmts (dispatchTag t arms defArm) st st') :
      ExecStmt (.matchUnboxedTag tagR arms defArm) st st'
  | matchUnboxedTagNone (tagR : Reg) (arms : List (TagId × List Stmt)) (defArm : List Stmt)
      (st st' : State)
      (htag : (st.rf tagR).asTag = none)
      (hbody : ExecStmts defArm st st') :
      ExecStmt (.matchUnboxedTag tagR arms defArm) st st'

inductive ExecStmts : List Stmt → State → State → Prop where
  | nil (st : State) : ExecStmts [] st st
  | cons (s : Stmt) (rest : List Stmt) (st st1 st2 : State)
      (h1 : ExecStmt s st st1) (h2 : ExecStmts rest st1 st2) :
      ExecStmts (s :: rest) st st2
end

theorem evalArms_eq_evalStmts_dispatchTag (t : TagId) (arms : List (TagId × List Stmt))
    (defArm : List Stmt) (st : State) :
    evalArms t arms defArm st = evalStmts (dispatchTag t arms defArm) st := by
  induction arms with
  | nil => simp [evalArms, dispatchTag]
  | cons hd rest ih =>
    rcases hd with ⟨atag, body⟩
    simp only [evalArms, dispatchTag]
    split
    · rfl
    · exact ih

theorem evalStmts_append (ss1 ss2 : List Stmt) (st : State) :
    evalStmts (ss1 ++ ss2) st = evalStmts ss2 (evalStmts ss1 st) := by
  induction ss1 generalizing st with
  | nil => simp [evalStmts]
  | cons s rest ih =>
    simp only [List.cons_append, evalStmts]
    exact ih (evalStmt s st)

theorem sizeOf_dispatchTag_le (t : TagId) (arms : List (TagId × List Stmt)) (defArm : List Stmt) :
    sizeOf (dispatchTag t arms defArm) ≤ sizeOf arms + sizeOf defArm := by
  induction arms with
  | nil => simp [dispatchTag]
  | cons hd rest ih =>
    rcases hd with ⟨atag, body⟩
    simp only [dispatchTag]
    split
    · simp; omega
    · simp at ih ⊢; omega

mutual
theorem execStmt_implies_evalStmt {s : Stmt} {st st' : State}
    (h : ExecStmt s st st') : evalStmt s st = st' := by
  cases h with
  | constImm _ _ _ => simp [evalStmt]
  | addImm _ _ _ _ => simp [evalStmt]
  | copyReg _ _ _ => simp [evalStmt]
  | allocLeaf _ _ _ => simp [evalStmt]
  | boxTagged _ _ _ _ _ => simp [evalStmt]
  | loadTag _ _ _ => simp [evalStmt]
  | loadPay _ _ _ => simp [evalStmt]
  | allocTuple _ _ _ _ => simp [evalStmt]
  | projTuple _ _ _ _ => simp [evalStmt]
  | rcDup _ _ => simp [evalStmt]
  | rcDrop _ _ => simp [evalStmt]
  | rcDropTagged _ _ _ _ => simp [evalStmt]
  | matchTagSome scrR arms defArm st st' t htag hbody =>
    have _ := sizeOf_dispatchTag_le t arms defArm
    simp only [evalStmt, htag, evalArms_eq_evalStmts_dispatchTag]
    exact execStmts_implies_evalStmts hbody
  | matchTagNone scrR arms defArm st st' htag hbody =>
    simp only [evalStmt, htag]
    exact execStmts_implies_evalStmts hbody
  | matchUnboxedTagSome tagR arms defArm st st' t htag hbody =>
    have _ := sizeOf_dispatchTag_le t arms defArm
    simp only [evalStmt, htag, evalArms_eq_evalStmts_dispatchTag]
    exact execStmts_implies_evalStmts hbody
  | matchUnboxedTagNone tagR arms defArm st st' htag hbody =>
    simp only [evalStmt, htag]
    exact execStmts_implies_evalStmts hbody
termination_by sizeOf s

theorem execStmts_implies_evalStmts {ss : List Stmt} {st st' : State}
    (h : ExecStmts ss st st') : evalStmts ss st = st' := by
  cases h with
  | nil _ => simp [evalStmts]
  | cons s rest st st1 st2 hs hrest =>
    simp only [evalStmts, execStmt_implies_evalStmt hs]
    exact execStmts_implies_evalStmts hrest
termination_by sizeOf ss
end

mutual
theorem evalStmt_implies_execStmt (s : Stmt) (st : State) :
    ExecStmt s st (evalStmt s st) := by
  cases s with
  | constImm dst n => simp only [evalStmt]; exact ExecStmt.constImm dst n st
  | addImm dst r1 r2 => simp only [evalStmt]; exact ExecStmt.addImm dst r1 r2 st
  | copyReg dst src => simp only [evalStmt]; exact ExecStmt.copyReg dst src st
  | allocLeaf dst v => simp only [evalStmt]; exact ExecStmt.allocLeaf dst v st
  | boxTagged dst tag payR payIsRc => simp only [evalStmt]; exact ExecStmt.boxTagged dst tag payR payIsRc st
  | loadTag dst scrR => simp only [evalStmt]; exact ExecStmt.loadTag dst scrR st
  | loadPay dst scrR => simp only [evalStmt]; exact ExecStmt.loadPay dst scrR st
  | allocTuple dst fields rcMask => simp only [evalStmt]; exact ExecStmt.allocTuple dst fields rcMask st
  | projTuple dst tupR idx => simp only [evalStmt]; exact ExecStmt.projTuple dst tupR idx st
  | rcDup r => simp only [evalStmt]; exact ExecStmt.rcDup r st
  | rcDrop r => simp only [evalStmt]; exact ExecStmt.rcDrop r st
  | rcDropTagged tagR payR schema => simp only [evalStmt]; exact ExecStmt.rcDropTagged tagR payR schema st
  | matchTag scrR arms defArm =>
    simp only [evalStmt]
    cases htag : heapLoadTag st.heap (st.rf scrR) with
    | none =>
      exact ExecStmt.matchTagNone scrR arms defArm st _ htag (evalStmts_implies_execStmts defArm st)
    | some t =>
      dsimp only
      rw [evalArms_eq_evalStmts_dispatchTag]
      exact ExecStmt.matchTagSome scrR arms defArm st _ t htag (evalArms_implies_execStmts t arms defArm st)
  | matchUnboxedTag tagR arms defArm =>
    simp only [evalStmt]
    cases htag : (st.rf tagR).asTag with
    | none =>
      exact ExecStmt.matchUnboxedTagNone tagR arms defArm st _ htag (evalStmts_implies_execStmts defArm st)
    | some t =>
      dsimp only
      rw [evalArms_eq_evalStmts_dispatchTag]
      exact ExecStmt.matchUnboxedTagSome tagR arms defArm st _ t htag (evalArms_implies_execStmts t arms defArm st)
termination_by sizeOf s

theorem evalStmts_implies_execStmts (ss : List Stmt) (st : State) :
    ExecStmts ss st (evalStmts ss st) := by
  cases ss with
  | nil => simp only [evalStmts]; exact ExecStmts.nil st
  | cons s rest =>
    simp only [evalStmts]
    exact ExecStmts.cons s rest st (evalStmt s st) (evalStmts rest (evalStmt s st))
      (evalStmt_implies_execStmt s st)
      (evalStmts_implies_execStmts rest (evalStmt s st))
termination_by sizeOf ss

theorem evalArms_implies_execStmts (t : TagId) (arms : List (TagId × List Stmt))
    (defArm : List Stmt) (st : State) :
    ExecStmts (dispatchTag t arms defArm) st (evalStmts (dispatchTag t arms defArm) st) := by
  cases arms with
  | nil => exact evalStmts_implies_execStmts defArm st
  | cons hd rest =>
    rcases hd with ⟨atag, body⟩
    simp only [dispatchTag]
    split
    · exact evalStmts_implies_execStmts body st
    · exact evalArms_implies_execStmts t rest defArm st
termination_by sizeOf arms + sizeOf defArm
end

/-- Exact equivalence between the inductive big-step operational semantics and `evalStmts`. -/
theorem execStmts_iff_evalStmts (ss : List Stmt) (st st' : State) :
    ExecStmts ss st st' ↔ evalStmts ss st = st' := by
  constructor
  · exact execStmts_implies_evalStmts
  · intro heq; subst heq; exact evalStmts_implies_execStmts ss st

/-- Determinism of the inductive big-step operational semantics. -/
theorem execStmts_deterministic {ss : List Stmt} {st st1 st2 : State}
    (h1 : ExecStmts ss st st1) (h2 : ExecStmts ss st st2) : st1 = st2 := by
  have e1 := (execStmts_iff_evalStmts ss st st1).mp h1
  have e2 := (execStmts_iff_evalStmts ss st st2).mp h2
  rw [← e1, e2]


/-! ============================================================================
    Part 4: Unified Single-Box Heap Bisimulation & Pass A (Unboxed Match Scrutinee)
    ============================================================================ -/

/-- Values strictly below `bp` are fixed by `Val.lift bp`. -/
theorem Val.lift_eq_self_of_lt {bp : Ptr} {v : Val} (h : ValPtsLt v bp) :
    v.lift bp = v := by
  cases v with
  | imm _ => rfl
  | ptr q =>
    simp only [Val.lift, shiftUp]
    have hlt : q < bp := h
    simp [hlt]

/-- Heap objects whose child pointers are strictly below `bp` are fixed by `HeapObj.lift bp`. -/
theorem HeapObj.lift_eq_self_of_lt {bp : Ptr} {o : HeapObj} (h : ObjPtsLt o bp) :
    o.lift bp = o := by
  cases o with
  | leaf _ => rfl
  | tagged t v rc =>
    simp only [HeapObj.lift, Val.lift_eq_self_of_lt h]
  | tuple fs ms =>
    simp only [HeapObj.lift]
    congr 1
    induction fs with
    | nil => rfl
    | cons x xs ih =>
      simp only [List.map_cons]
      have hx : ValPtsLt x bp := h x (List.Mem.head _)
      have hxs : ∀ y ∈ xs, ValPtsLt y bp := fun y hy => h y (List.Mem.tail _ hy)
      rw [Val.lift_eq_self_of_lt hx, ih hxs]

/-- Lifting preserves `ValPtsLt` across `shiftUp bp`. -/
theorem ValPtsLt.lift {bp n : Ptr} {v : Val} (h : ValPtsLt v n) :
    ValPtsLt (v.lift bp) (n + 1) := by
  cases v with
  | imm _ => trivial
  | ptr q => exact shiftUp_lt_succ h

/-- Lifting preserves `ObjPtsLt` across `shiftUp bp`. -/
theorem ObjPtsLt.lift {bp n : Ptr} {o : HeapObj} (h : ObjPtsLt o n) :
    ObjPtsLt (o.lift bp) (n + 1) := by
  cases o with
  | leaf _ => trivial
  | tagged _ pay _ => exact ValPtsLt.lift h
  | tuple fs _ =>
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨x, hx, rfl⟩
    exact ValPtsLt.lift (h x hx)

/-- Unified single-box heap bisimulation:
    `hB` is identical to `hS` lifted by `shiftUp bp`, except that `hB` additionally contains
    one eliminated box cell at `bp` holding `obj.lift bp` with reference count `1` (if `live`)
    or `0` (if dead/dropped). Reused for BOTH unboxed match scrutinees (`HeapObj.tagged`)
    and scalarized short-lived tuples (`HeapObj.tuple`). -/
structure HeapRelCell (bp : Ptr) (live : Bool) (obj : HeapObj) (hB hS : Heap) : Prop where
  bp_le   : bp ≤ hS.length
  len_eq  : hB.length = hS.length + 1
  acyc_S  : HeapAcyclic hS
  acyc_B  : HeapAcyclic hB
  obj_lt  : ObjPtsLt obj bp
  at_bp   : hB[bp]? = some { rc := if live then 1 else 0, obj := obj.lift bp }
  at_rest : ∀ p : Ptr, p < hS.length → hB[shiftUp bp p]? = (hS[p]?).map (HeapCell.lift bp)

/-- Initial establishment of `HeapRelCell` when a fresh box (`tagged` or `tuple`) is allocated
    at the top of an acyclic heap `h` (`bp = h.length`) in the boxed execution while omitted
    in the unboxed/scalarized execution. -/
theorem alloc_establishes_HeapRelCell {h : Heap} {obj : HeapObj}
    (ha : HeapAcyclic h) (hobj : ObjPtsLt obj h.length) :
    HeapRelCell h.length true obj (h ++ [{ rc := 1, obj := obj }]) h where
  bp_le := Nat.le_refl _
  len_eq := by simp
  acyc_S := ha
  acyc_B := heapAcyclic_append ha hobj
  obj_lt := hobj
  at_bp := by
    rw [HeapObj.lift_eq_self_of_lt hobj]
    simp
  at_rest := by
    intro p hlt
    have hsu : shiftUp h.length p = p := by simp [shiftUp, hlt]
    rw [hsu, List.getElem?_append_left hlt]
    cases hget : h[p]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some]
      have hcLt : ObjPtsLt c.obj h.length := ObjPtsLt.mono (ha p c hget) (Nat.le_of_lt hlt)
      have hcl : c.lift h.length = c := by
        unfold HeapCell.lift
        rw [HeapObj.lift_eq_self_of_lt hcLt]
      rw [hcl]

/-- Appending any lifted heap object `o` preserves `HeapRelCell`, allocating at `hS.length` in `hS`
    and at `hB.length = shiftUp bp hS.length` in `hB`. -/
theorem append_preserves_HeapRelCell {bp : Ptr} {live : Bool} {obj o : HeapObj} {hB hS : Heap}
    (hr : HeapRelCell bp live obj hB hS) (ho : ObjPtsLt o hS.length) :
    HeapRelCell bp live obj
      (hB ++ [{ rc := 1, obj := o.lift bp }])
      (hS ++ [{ rc := 1, obj := o }]) where
  bp_le := by
    have hbp : bp ≤ hS.length := hr.bp_le
    simp only [List.length_append, List.length_singleton]
    exact Nat.le_succ_of_le hbp
  len_eq := by simp [hr.len_eq]
  acyc_S := heapAcyclic_append hr.acyc_S ho
  acyc_B := heapAcyclic_append hr.acyc_B (by rw [hr.len_eq]; exact ObjPtsLt.lift ho)
  obj_lt := hr.obj_lt
  at_bp := by
    have hbp : bp ≤ hS.length := hr.bp_le
    have hlen : hB.length = hS.length + 1 := hr.len_eq
    have hlt : bp < hB.length := by rw [hlen]; exact Nat.lt_succ_of_le hbp
    rw [List.getElem?_append_left hlt]
    exact hr.at_bp
  at_rest := by
    intro p hlt
    simp only [List.length_append, List.length_singleton] at hlt
    by_cases hp : p < hS.length
    · have hsu : shiftUp bp p < hB.length := by rw [hr.len_eq]; exact shiftUp_lt_succ hp
      rw [List.getElem?_append_left hsu, List.getElem?_append_left hp]
      exact hr.at_rest p hp
    · have heq : p = hS.length := Nat.le_antisymm (Nat.le_of_lt_succ hlt) (Nat.le_of_not_lt hp)
      subst heq
      have hsu : shiftUp bp hS.length = hB.length := by
        unfold shiftUp
        have hbp : bp ≤ hS.length := hr.bp_le
        have hnot : ¬ (hS.length < bp) := Nat.not_lt.mpr hbp
        simp [hnot, hr.len_eq]
      rw [hsu]
      simp [HeapCell.lift]

/-- Modifying the `rc` of a non-eliminated cell `q < hS.length` in `hS` and at `shiftUp bp q`
    in `hB` preserves `HeapRelCell`. -/
theorem set_rc_preserves_HeapRelCell {bp : Ptr} {live : Bool} {obj : HeapObj} {hB hS : Heap}
    {q : Ptr} {cS : HeapCell} {newRc : Nat}
    (hr : HeapRelCell bp live obj hB hS)
    (hq : q < hS.length)
    (hgetS : hS[q]? = some cS) :
    HeapRelCell bp live obj
      (hB.set (shiftUp bp q) { (cS.lift bp) with rc := newRc })
      (hS.set q { cS with rc := newRc }) := by
  have hgetB : hB[shiftUp bp q]? = some (cS.lift bp) := by
    rw [hr.at_rest q hq, hgetS]; rfl
  refine {
    bp_le := by simp [hr.bp_le]
    len_eq := by simp [hr.len_eq]
    acyc_S := heapAcyclic_set_rc hr.acyc_S hgetS
    acyc_B := heapAcyclic_set_rc hr.acyc_B hgetB
    obj_lt := hr.obj_lt
    at_bp := by
      have hne : shiftUp bp q ≠ bp := shiftUp_ne_bp bp q
      rw [List.getElem?_set_ne hne]
      exact hr.at_bp
    at_rest := by
      intro p hp
      simp only [List.length_set] at hp
      by_cases hpq : p = q
      · subst hpq
        have hltB : shiftUp bp p < hB.length := by rw [hr.len_eq]; exact shiftUp_lt_succ hp
        rw [List.getElem?_set_self hltB, List.getElem?_set_self hp]
        rfl
      · have hneB : shiftUp bp q ≠ shiftUp bp p := fun h => hpq (shiftUp_injective bp h).symm
        have hneS : q ≠ p := fun h => hpq h.symm
        rw [List.getElem?_set_ne hneB, List.getElem?_set_ne hneS]
        exact hr.at_rest p hp
  }

/-- `rcDupVal` on any lifted value `v.lift bp` commutes with `HeapRelCell`. -/
theorem rcDupVal_preserves_HeapRelCell {bp : Ptr} {live : Bool} {obj : HeapObj} {hB hS : Heap}
    {v : Val} (hr : HeapRelCell bp live obj hB hS) (hv : ValPtsLt v hS.length) :
    HeapRelCell bp live obj (rcDupVal hB (v.lift bp)) (rcDupVal hS v) := by
  cases v with
  | imm _ => exact hr
  | ptr q =>
    have hq : q < hS.length := hv
    simp only [Val.lift, rcDupVal, rcDupPtr]
    cases hgetS : hS[q]? with
    | none =>
      have hgetB : hB[shiftUp bp q]? = none := by rw [hr.at_rest q hq, hgetS]; rfl
      simp [hgetB]; exact hr
    | some cS =>
      have hgetB : hB[shiftUp bp q]? = some (cS.lift bp) := by rw [hr.at_rest q hq, hgetS]; rfl
      simp only [hgetB]
      by_cases hpos : cS.rc > 0
      · have hposB : (cS.lift bp).rc > 0 := hpos
        simp only [hpos, hposB, ↓reduceIte]
        exact set_rc_preserves_HeapRelCell hr hq hgetS
      · have hposB : ¬ ((cS.lift bp).rc > 0) := hpos
        simp only [hpos, hposB, ↓reduceIte]
        exact hr

/-- `rcDropValFuel` on any lifted value `v.lift bp` commutes with `HeapRelCell` for any fuel `f`. -/
theorem rcDropValFuel_preserves_HeapRelCell (fuel : Nat) :
    ∀ {bp : Ptr} {live : Bool} {obj : HeapObj} {hB hS : Heap} {v : Val},
      HeapRelCell bp live obj hB hS → ValPtsLt v hS.length →
      HeapRelCell bp live obj (rcDropValFuel fuel hB (v.lift bp)) (rcDropValFuel fuel hS v) := by
  induction fuel with
  | zero =>
    intro bp live obj hB hS v hr _
    simp only [rcDropValFuel]
    exact hr
  | succ f ih =>
    intro bp live obj hB hS v hr hv
    cases v with
    | imm _ =>
      simp only [Val.lift, rcDropValFuel]
      exact hr
    | ptr q =>
      have hq : q < hS.length := hv
      simp only [Val.lift, rcDropValFuel]
      cases hgetS : hS[q]? with
      | none =>
        have hgetB : hB[shiftUp bp q]? = none := by rw [hr.at_rest q hq, hgetS]; rfl
        simp [hgetB]; exact hr
      | some cS =>
        have hgetB : hB[shiftUp bp q]? = some (cS.lift bp) := by rw [hr.at_rest q hq, hgetS]; rfl
        simp only [hgetB]
        by_cases hz : (cS.rc == 0) = true
        · have hzB : ((cS.lift bp).rc == 0) = true := hz
          simp only [hz, hzB, ↓reduceIte]
          exact hr
        · have hzS : (cS.rc == 0) = false := Bool.eq_false_iff.mpr hz
          have hzB : ((cS.lift bp).rc == 0) = false := hzS
          simp only [hzB, hzS, Bool.false_eq_true, ↓reduceIte]
          have hr1 := set_rc_preserves_HeapRelCell hr hq hgetS (newRc := cS.rc - 1)
          by_cases h1 : (cS.rc == 1) = true
          · have h1B : ((cS.lift bp).rc == 1) = true := h1
            simp only [h1, h1B, ↓reduceIte]
            have hcLt : ObjPtsLt cS.obj hS.length := ObjPtsLt.mono (hr.acyc_S q cS hgetS) (Nat.le_of_lt hq)
            cases hobj : cS.obj with
            | leaf n =>
              simp only [HeapCell.lift, hobj, HeapObj.lift] at hr1 ⊢
              exact hr1
            | tagged t pay payIsRc =>
              rw [hobj] at hcLt
              simp only [HeapCell.lift, hobj, HeapObj.lift] at hr1 ⊢
              cases payIsRc
              · simp only [Bool.false_eq_true, ↓reduceIte]
                exact hr1
              · simp only [↓reduceIte]
                have hpayLt : ValPtsLt pay (hS.set q { rc := cS.rc - 1, obj := .tagged t pay true }).length := by
                  simp only [List.length_set]
                  exact hcLt
                exact ih hr1 hpayLt
            | tuple fields rcMask =>
              rw [hobj] at hcLt
              simp only [HeapCell.lift, hobj, HeapObj.lift] at hr1 ⊢
              have haux : ∀ (hB0 hS0 : Heap) (fs : List Val) (ms : List Bool),
                  HeapRelCell bp live obj hB0 hS0 → (∀ x ∈ fs, ValPtsLt x hS0.length) →
                  HeapRelCell bp live obj
                    (rcDropValFuel.rcDropTupleFieldsFuel f hB0 (fs.map (Val.lift bp)) ms)
                    (rcDropValFuel.rcDropTupleFieldsFuel f hS0 fs ms) := by
                intro hB0 hS0 fs ms hr0 hfs
                induction fs generalizing hB0 hS0 ms with
                | nil => cases ms <;> simp [rcDropValFuel.rcDropTupleFieldsFuel] <;> exact hr0
                | cons x xs ihxs =>
                  cases ms with
                  | nil => simp [rcDropValFuel.rcDropTupleFieldsFuel]; exact hr0
                  | cons m ms =>
                    simp only [List.map_cons, rcDropValFuel.rcDropTupleFieldsFuel]
                    have hx : ValPtsLt x hS0.length := hfs x (List.Mem.head _)
                    have hxs : ∀ y ∈ xs, ValPtsLt y hS0.length := fun y hy => hfs y (List.Mem.tail _ hy)
                    cases m
                    · simp only [Bool.false_eq_true, ↓reduceIte]
                      exact ihxs hB0 hS0 ms hr0 hxs
                    · simp only [↓reduceIte]
                      have hrStep := ih hr0 hx
                      have hxs' : ∀ y ∈ xs, ValPtsLt y (rcDropValFuel f hS0 x).length := by
                        intro y hy; rw [rcDropValFuel_length]; exact hxs y hy
                      exact ihxs _ _ ms hrStep hxs'
              exact haux _ _ fields rcMask hr1 (fun x hx => by simp [hcLt x hx])
          · have h1S : (cS.rc == 1) = false := Bool.eq_false_iff.mpr h1
            have h1B : ((cS.lift bp).rc == 1) = false := h1S
            simp only [h1B, h1S, Bool.false_eq_true, ↓reduceIte]
            exact hr1

/-- `rcDropVal` on any lifted value `v.lift bp` commutes with `HeapRelCell` (using exact
    fuel-independence on acyclic heaps!). -/
theorem rcDropVal_preserves_HeapRelCell {bp : Ptr} {live : Bool} {obj : HeapObj} {hB hS : Heap}
    {v : Val} (hr : HeapRelCell bp live obj hB hS) (hv : ValPtsLt v hS.length) :
    HeapRelCell bp live obj (rcDropVal hB (v.lift bp)) (rcDropVal hS v) := by
  unfold rcDropVal
  have hvB : ValPtsLt (v.lift bp) hB.length := by rw [hr.len_eq]; exact ValPtsLt.lift hv
  have hEqB : rcDropValFuel (hB.length + 1) hB (v.lift bp) = rcDropValFuel (hS.length + 1) hB (v.lift bp) :=
    rcDropValFuel_indep_of_acyclic hB.length hB (v.lift bp) (hB.length + 1) (hS.length + 1)
      hr.acyc_B hvB (by omega) (by rw [hr.len_eq]; exact Nat.le_refl _)
  rw [hEqB]
  exact rcDropValFuel_preserves_HeapRelCell (hS.length + 1) hr hv

/-- Reading tag, payload, or tuple field of a non-eliminated lifted value agrees across `HeapRelCell`. -/
theorem heapLoadTag_lift_eq {bp : Ptr} {live : Bool} {obj : HeapObj} {hB hS : Heap} {v : Val}
    (hr : HeapRelCell bp live obj hB hS) (hv : ValPtsLt v hS.length) :
    heapLoadTag hB (v.lift bp) = heapLoadTag hS v := by
  cases v with
  | imm _ => rfl
  | ptr q =>
    simp only [Val.lift, heapLoadTag]
    rw [hr.at_rest q hv]
    cases hS[q]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some, HeapCell.lift]
      cases c.obj <;> rfl

theorem heapLoadPay_lift_eq {bp : Ptr} {live : Bool} {obj : HeapObj} {hB hS : Heap} {v : Val}
    (hr : HeapRelCell bp live obj hB hS) (hv : ValPtsLt v hS.length) :
    heapLoadPay hB (v.lift bp) = (heapLoadPay hS v).lift bp := by
  cases v with
  | imm _ => rfl
  | ptr q =>
    simp only [Val.lift, heapLoadPay]
    rw [hr.at_rest q hv]
    cases hS[q]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some, HeapCell.lift]
      cases c.obj <;> rfl

theorem heapProjTuple_lift_eq {bp : Ptr} {live : Bool} {obj : HeapObj} {hB hS : Heap}
    {v : Val} (idx : Nat) (hr : HeapRelCell bp live obj hB hS) (hv : ValPtsLt v hS.length) :
    heapProjTuple hB (v.lift bp) idx = (heapProjTuple hS v idx).lift bp := by
  cases v with
  | imm _ => rfl
  | ptr q =>
    simp only [Val.lift, heapProjTuple]
    rw [hr.at_rest q hv]
    cases hS[q]? with
    | none => rfl
    | some c =>
      simp only [Option.map_some, HeapCell.lift]
      cases c.obj with
      | leaf _ => rfl
      | tagged _ _ _ => rfl
      | tuple fs ms =>
        simp only [HeapObj.lift, List.getElem?_map]
        cases fs[idx]? <;> rfl

/-- Transitioning the eliminated cell at `bp` from `live = true` to `live = false` via `hB.set`. -/
theorem drop_bp_shallow_HeapRelCell {bp : Ptr} {obj : HeapObj} {hB hS : Heap}
    (hr : HeapRelCell bp true obj hB hS) :
    HeapRelCell bp false obj
      (hB.set bp { rc := 0, obj := obj.lift bp }) hS where
  bp_le := hr.bp_le
  len_eq := by simp [hr.len_eq]
  acyc_S := hr.acyc_S
  acyc_B := heapAcyclic_set_rc hr.acyc_B hr.at_bp
  obj_lt := hr.obj_lt
  at_bp := by
    have hbp : bp ≤ hS.length := hr.bp_le
    have hlen : hB.length = hS.length + 1 := hr.len_eq
    have hlt : bp < hB.length := by rw [hlen]; exact Nat.lt_succ_of_le hbp
    rw [List.getElem?_set_self hlt]
    rfl
  at_rest := by
    intro p hp
    have hne : bp ≠ shiftUp bp p := fun h => shiftUp_ne_bp bp p h.symm
    rw [List.getElem?_set_ne hne]
    exact hr.at_rest p hp

/-- Key Pass A commutation theorem:
    Dropping the boxed `.tagged tag pay payIsRc` scrutinee at `bp` in `hB` commutes EXACTLY
    with `rcDropTagged hS schema (.imm (Int.ofNat tag)) pay` in `hS` whenever
    `schema.tagIsRc tag = payIsRc`! -/
theorem dropBox_vs_dropTagged_commutes
    {bp : Ptr} {tag : TagId} {pay : Val} {payIsRc : Bool} {schema : UnionSchema} {hB hS : Heap}
    (hr : HeapRelCell bp true (.tagged tag pay payIsRc) hB hS)
    (hpol : schema.tagIsRc tag = payIsRc) :
    HeapRelCell bp false (.tagged tag pay payIsRc)
      (rcDropVal hB (.ptr bp))
      (rcDropTagged hS schema (.imm (Int.ofNat tag)) pay) := by
  have hpayLt : ValPtsLt pay hS.length := ValPtsLt.mono hr.obj_lt hr.bp_le
  have hdropB : rcDropVal hB (.ptr bp) =
      if payIsRc then rcDropValFuel hB.length (hB.set bp { rc := 0, obj := (HeapObj.tagged tag pay payIsRc).lift bp }) (pay.lift bp)
      else hB.set bp { rc := 0, obj := (HeapObj.tagged tag pay payIsRc).lift bp } := by
    unfold rcDropVal
    simp only [rcDropValFuel, hr.at_bp, HeapObj.lift]
    rfl
  have hdropS : rcDropTagged hS schema (.imm (Int.ofNat tag)) pay =
      if payIsRc then rcDropVal hS pay else hS := by
    unfold rcDropTagged Val.asTag
    simp [hpol]
  rw [hdropB, hdropS]
  have hrDead := drop_bp_shallow_HeapRelCell hr
  cases payIsRc with
  | false => exact hrDead
  | true =>
    simp only [↓reduceIte]
    have hEqB : rcDropValFuel hB.length
        (hB.set bp { rc := 0, obj := (HeapObj.tagged tag pay true).lift bp }) (pay.lift bp) =
        rcDropVal (hB.set bp { rc := 0, obj := (HeapObj.tagged tag pay true).lift bp }) (pay.lift bp) := by
      unfold rcDropVal
      simp only [List.length_set]
      have hvB : ValPtsLt (pay.lift bp) hB.length := by rw [hr.len_eq]; exact ValPtsLt.lift hpayLt
      exact rcDropValFuel_indep_of_acyclic hB.length _ (pay.lift bp) hB.length (hB.length + 1)
        hrDead.acyc_B hvB (Nat.le_refl _) (by omega)
    rw [hEqB]
    exact rcDropVal_preserves_HeapRelCell hrDead hpayLt

/-- Key Pass B commutation theorem:
    Dropping a boxed `.tuple fields rcMask` cell at `bp` in `hB` commutes EXACTLY
    with `rcDropTupleFields hS fields rcMask` in `hS`! -/
theorem dropTuple_vs_dropFields_commutes
    {bp : Ptr} {fields : List Val} {rcMask : List Bool} {hB hS : Heap}
    (hr : HeapRelCell bp true (.tuple fields rcMask) hB hS) :
    HeapRelCell bp false (.tuple fields rcMask)
      (rcDropVal hB (.ptr bp))
      (rcDropTupleFields hS fields rcMask) := by
  have hfieldsLt : ∀ v ∈ fields, ValPtsLt v hS.length :=
    fun v hv => ValPtsLt.mono (hr.obj_lt v hv) hr.bp_le
  have hdropB : rcDropVal hB (.ptr bp) =
      rcDropValFuel.rcDropTupleFieldsFuel hB.length
        (hB.set bp { rc := 0, obj := (HeapObj.tuple fields rcMask).lift bp })
        (fields.map (Val.lift bp)) rcMask := by
    unfold rcDropVal
    simp only [rcDropValFuel, hr.at_bp, HeapObj.lift]
    rfl
  rw [hdropB]
  have hrDead := drop_bp_shallow_HeapRelCell hr
  have haux : ∀ (hB0 hS0 : Heap) (fs : List Val) (ms : List Bool),
      HeapRelCell bp false (.tuple fields rcMask) hB0 hS0 →
      (∀ x ∈ fs, ValPtsLt x hS0.length) →
      HeapRelCell bp false (.tuple fields rcMask)
        (rcDropValFuel.rcDropTupleFieldsFuel hB0.length hB0 (fs.map (Val.lift bp)) ms)
        (rcDropTupleFields hS0 fs ms) := by
    intro hB0 hS0 fs ms hr0 hfs
    induction fs generalizing hB0 hS0 ms with
    | nil =>
      cases ms <;> simp [rcDropValFuel.rcDropTupleFieldsFuel, rcDropTupleFields] <;> exact hr0
    | cons x xs ihxs =>
      cases ms with
      | nil => simp [rcDropValFuel.rcDropTupleFieldsFuel, rcDropTupleFields]; exact hr0
      | cons m ms =>
        simp only [List.map_cons, rcDropValFuel.rcDropTupleFieldsFuel, rcDropTupleFields]
        have hx : ValPtsLt x hS0.length := hfs x (List.Mem.head _)
        have hxs : ∀ y ∈ xs, ValPtsLt y hS0.length := fun y hy => hfs y (List.Mem.tail _ hy)
        cases m
        · simp only [Bool.false_eq_true, ↓reduceIte]
          exact ihxs hB0 hS0 ms hr0 hxs
        · simp only [↓reduceIte]
          have hEqB : rcDropValFuel hB0.length hB0 (x.lift bp) = rcDropVal hB0 (x.lift bp) := by
            unfold rcDropVal
            have hvB : ValPtsLt (x.lift bp) hB0.length := by rw [hr0.len_eq]; exact ValPtsLt.lift hx
            exact rcDropValFuel_indep_of_acyclic hB0.length hB0 (x.lift bp) hB0.length (hB0.length + 1)
              hr0.acyc_B hvB (Nat.le_refl _) (by omega)
          rw [hEqB]
          have hrStep := rcDropVal_preserves_HeapRelCell hr0 hx
          have hlenB : (rcDropVal hB0 (x.lift bp)).length = hB0.length := rcDropVal_length _ _
          have hlenS : (rcDropVal hS0 x).length = hS0.length := rcDropVal_length _ _
          rw [← hlenB]
          exact ihxs _ _ ms hrStep (fun y hy => by rw [hlenS]; exact hxs y hy)
  have hlenEq : (hB.set bp { rc := 0, obj := (HeapObj.tuple fields rcMask).lift bp }).length = hB.length := by simp
  rw [← hlenEq]
  exact haux _ _ fields rcMask hrDead hfieldsLt


/-! ### Pass A: Unboxed Match-Scrutinee Tag Dispatch Analyzer, Rewrite & Simulation -/

/-- State bisimulation for Pass A (unboxing a non-escaping `.tagged` scrutinee `scrR`
    allocated at `bp` into SSA register pair `(tagR, payR)`). -/
structure StateRelTag (scrR tagR payR : Reg) (bp : Ptr) (live : Bool)
    (tag : TagId) (pay : Val) (payIsRc : Bool) (stB stS : State) : Prop where
  hr        : HeapRelCell bp live (.tagged tag pay payIsRc) stB.heap stS.heap
  scr_eq    : stB.rf scrR = .ptr bp
  tag_eq    : stS.rf tagR = .imm (Int.ofNat tag)
  pay_eq    : stS.rf payR = pay
  rf_bounds : ∀ r : Reg, ValPtsLt (stS.rf r) stS.heap.length
  rf_rel    : ∀ r : Reg, r ≠ scrR → r ≠ tagR → r ≠ payR → stB.rf r = (stS.rf r).lift bp

/-- Helper: check that register `r` is none of the three reserved registers `scrR, tagR, payR`. -/
def isOtherRegTag (scrR tagR payR r : Reg) : Bool :=
  (r != scrR) && (r != tagR) && (r != payR)

theorem isOtherRegTag_iff {scrR tagR payR r : Reg} :
    isOtherRegTag scrR tagR payR r = true ↔ (r ≠ scrR ∧ r ≠ tagR ∧ r ≠ payR) := by
  unfold isOtherRegTag
  simp [bne_iff_ne, Bool.and_eq_true, and_assoc]

/-! Static non-escape and linear-ownership analyzer for Pass A. -/
mutual
def analyzeUnboxStmt (scrR tagR payR : Reg) (s : Stmt) (live : Bool) : Option Bool :=
  match s with
  | .constImm dst _ =>
    if isOtherRegTag scrR tagR payR dst then some live else none
  | .addImm dst r1 r2 =>
    if isOtherRegTag scrR tagR payR dst && isOtherRegTag scrR tagR payR r1 &&
       isOtherRegTag scrR tagR payR r2 then some live else none
  | .copyReg dst src =>
    if isOtherRegTag scrR tagR payR dst && isOtherRegTag scrR tagR payR src then some live else none
  | .allocLeaf dst _ =>
    if isOtherRegTag scrR tagR payR dst then some live else none
  | .boxTagged dst _ pay _ =>
    if isOtherRegTag scrR tagR payR dst && isOtherRegTag scrR tagR payR pay then some live else none
  | .loadTag dst r =>
    if isOtherRegTag scrR tagR payR dst then
      if r == scrR then (if live then some live else none)
      else if isOtherRegTag scrR tagR payR r then some live else none
    else none
  | .loadPay dst r =>
    if isOtherRegTag scrR tagR payR dst then
      if r == scrR then (if live then some live else none)
      else if isOtherRegTag scrR tagR payR r then some live else none
    else none
  | .allocTuple dst fields _ =>
    if isOtherRegTag scrR tagR payR dst && fields.all (isOtherRegTag scrR tagR payR) then
      some live else none
  | .projTuple dst tup _ =>
    if isOtherRegTag scrR tagR payR dst && isOtherRegTag scrR tagR payR tup then some live else none
  | .rcDup r =>
    if isOtherRegTag scrR tagR payR r then some live else none
  | .rcDrop r =>
    if r == scrR then (if live then some false else none)
    else if isOtherRegTag scrR tagR payR r then some live else none
  | .rcDropTagged tR pR _ =>
    if isOtherRegTag scrR tagR payR tR && isOtherRegTag scrR tagR payR pR then some live else none
  | .matchTag r arms defArm =>
    let okScr := if r == scrR then live else isOtherRegTag scrR tagR payR r
    if okScr then
      match analyzeUnboxStmts scrR tagR payR defArm live with
      | none => none
      | some liveOut =>
        if analyzeUnboxArms scrR tagR payR arms live liveOut then some liveOut else none
    else none
  | .matchUnboxedTag tR arms defArm =>
    if isOtherRegTag scrR tagR payR tR then
      match analyzeUnboxStmts scrR tagR payR defArm live with
      | none => none
      | some liveOut =>
        if analyzeUnboxArms scrR tagR payR arms live liveOut then some liveOut else none
    else none
termination_by sizeOf s

def analyzeUnboxStmts (scrR tagR payR : Reg) (ss : List Stmt) (live : Bool) : Option Bool :=
  match ss with
  | [] => some live
  | s :: rest =>
    match analyzeUnboxStmt scrR tagR payR s live with
    | none => none
    | some live1 => analyzeUnboxStmts scrR tagR payR rest live1
termination_by sizeOf ss

def analyzeUnboxArms (scrR tagR payR : Reg) (arms : List (TagId × List Stmt))
    (liveIn liveOut : Bool) : Bool :=
  match arms with
  | [] => true
  | (_, body) :: rest =>
    (analyzeUnboxStmts scrR tagR payR body liveIn == some liveOut) &&
    analyzeUnboxArms scrR tagR payR rest liveIn liveOut
termination_by sizeOf arms
end

/-! Pass A rewrite: replaces uses of boxed scrutinee `scrR` with unboxed `(tagR, payR)`. -/
mutual
def unboxStmt (scrR tagR payR : Reg) (schema : UnionSchema) (s : Stmt) : Stmt :=
  match s with
  | .loadTag dst r => if r == scrR then .copyReg dst tagR else .loadTag dst r
  | .loadPay dst r => if r == scrR then .copyReg dst payR else .loadPay dst r
  | .rcDrop r => if r == scrR then .rcDropTagged tagR payR schema else .rcDrop r
  | .matchTag r arms defArm =>
    let arms' := unboxArms scrR tagR payR schema arms
    let def'  := unboxStmts scrR tagR payR schema defArm
    if r == scrR then .matchUnboxedTag tagR arms' def' else .matchTag r arms' def'
  | .matchUnboxedTag tR arms defArm =>
    .matchUnboxedTag tR (unboxArms scrR tagR payR schema arms) (unboxStmts scrR tagR payR schema defArm)
  | other => other
termination_by sizeOf s

def unboxStmts (scrR tagR payR : Reg) (schema : UnionSchema) (ss : List Stmt) : List Stmt :=
  match ss with
  | [] => []
  | s :: rest => unboxStmt scrR tagR payR schema s :: unboxStmts scrR tagR payR schema rest
termination_by sizeOf ss

def unboxArms (scrR tagR payR : Reg) (schema : UnionSchema)
    (arms : List (TagId × List Stmt)) : List (TagId × List Stmt) :=
  match arms with
  | [] => []
  | (t, body) :: rest => (t, unboxStmts scrR tagR payR schema body) :: unboxArms scrR tagR payR schema rest
termination_by sizeOf arms
end

/-- Helper: updating a non-reserved register `dst` with lifted value `v.lift bp` preserves `StateRelTag`. -/
theorem stateRelTag_set_other {scrR tagR payR dst : Reg} {bp : Ptr} {live : Bool}
    {tag : TagId} {pay v : Val} {payIsRc : Bool} {stB stS : State}
    (hs : StateRelTag scrR tagR payR bp live tag pay payIsRc stB stS)
    (hdst : isOtherRegTag scrR tagR payR dst = true)
    (hv : ValPtsLt v stS.heap.length) :
    StateRelTag scrR tagR payR bp live tag pay payIsRc
      { stB with rf := stB.rf.set dst (v.lift bp) }
      { stS with rf := stS.rf.set dst v } := by
  have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hdst
  refine {
    hr := hs.hr
    scr_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h1 h.symm)]; exact hs.scr_eq
    tag_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h2 h.symm)]; exact hs.tag_eq
    pay_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h3 h.symm)]; exact hs.pay_eq
    rf_bounds := fun r => by
      by_cases hrd : r = dst
      · subst hrd; dsimp only; rw [RegFile.set_eq]; exact hv
      · dsimp only; rw [RegFile.set_ne _ _ hrd]; exact hs.rf_bounds r
    rf_rel := fun r hr1 hr2 hr3 => by
      by_cases hrd : r = dst
      · subst hrd; simp [RegFile.set_eq]
      · dsimp only; rw [RegFile.set_ne _ _ hrd, RegFile.set_ne _ _ hrd]; exact hs.rf_rel r hr1 hr2 hr3
  }

/-- Helper: `Val.asInt` is invariant under `Val.lift bp`. -/
theorem Val.asInt_lift (bp : Ptr) (v : Val) : (v.lift bp).asInt = v.asInt := by
  cases v <;> rfl

/-- Helper: `heapLoadPay` returns a value bounded by `h.length` when `h` is acyclic. -/
theorem heapLoadPay_ptsLt {h : Heap} {v : Val} (ha : HeapAcyclic h) :
    ValPtsLt (heapLoadPay h v) h.length := by
  cases v with
  | imm _ => trivial
  | ptr q =>
    simp only [heapLoadPay]
    cases hget : h[q]? with
    | none => trivial
    | some c =>
      have hqLt : q < h.length := by
        cases Nat.lt_or_ge q h.length with
        | inl hlt => exact hlt
        | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
      have hc := ha q c hget
      cases hobj : c.obj with
      | leaf _ => simp [hobj, ValPtsLt]
      | tagged _ pay _ =>
        rw [hobj] at hc
        simp only [hobj]
        exact ValPtsLt.mono hc (Nat.le_of_lt hqLt)
      | tuple _ _ => simp [hobj, ValPtsLt]

/-- Helper: `heapProjTuple` returns a value bounded by `h.length` when `h` is acyclic. -/
theorem heapProjTuple_ptsLt {h : Heap} {v : Val} (idx : Nat) (ha : HeapAcyclic h) :
    ValPtsLt (heapProjTuple h v idx) h.length := by
  cases v with
  | imm _ => trivial
  | ptr q =>
    simp only [heapProjTuple]
    cases hget : h[q]? with
    | none => trivial
    | some c =>
      have hqLt : q < h.length := by
        cases Nat.lt_or_ge q h.length with
        | inl hlt => exact hlt
        | inr hge => rw [List.getElem?_eq_none hge] at hget; cases hget
      have hc := ha q c hget
      cases hobj : c.obj with
      | leaf _ => simp [hobj, ValPtsLt]
      | tagged _ _ _ => simp [hobj, ValPtsLt]
      | tuple fs ms =>
        rw [hobj] at hc
        simp only [hobj]
        cases hfi : fs[idx]? with
        | none => simp [ValPtsLt]
        | some fv =>
          have hmem : fv ∈ fs := List.mem_of_getElem? hfi
          exact ValPtsLt.mono (hc fv hmem) (Nat.le_of_lt hqLt)

/-! Core Pass A simulation theorem: mutual induction over statements, lists, and match arms. -/
mutual
theorem unboxStmt_sound (scrR tagR payR : Reg) (schema : UnionSchema)
    (bp : Ptr) (tag : TagId) (pay : Val) (payIsRc : Bool)
    (hpol : schema.tagIsRc tag = payIsRc)
    (s : Stmt) (live live' : Bool) (stB stS : State)
    (hs : StateRelTag scrR tagR payR bp live tag pay payIsRc stB stS)
    (han : analyzeUnboxStmt scrR tagR payR s live = some live') :
    StateRelTag scrR tagR payR bp live' tag pay payIsRc
      (evalStmt s stB) (evalStmt (unboxStmt scrR tagR payR schema s) stS) := by
  cases s with
  | constImm dst n =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hdst
      cases han
      simp only [unboxStmt, evalStmt]
      exact stateRelTag_set_other hs hdst (v := .imm n) trivial
    · cases han
  | addImm dst r1 r2 =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hok
      cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hdst, hr1⟩, hr2⟩
      have ⟨h1a, h1b, h1c⟩ := isOtherRegTag_iff.mp hr1
      have ⟨h2a, h2b, h2c⟩ := isOtherRegTag_iff.mp hr2
      simp only [unboxStmt, evalStmt]
      rw [hs.rf_rel r1 h1a h1b h1c, hs.rf_rel r2 h2a h2b h2c, Val.asInt_lift, Val.asInt_lift]
      exact stateRelTag_set_other hs hdst (v := .imm ((stS.rf r1).asInt + (stS.rf r2).asInt)) trivial
    · cases han
  | copyReg dst src =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hok
      cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hdst, hsrc⟩
      have ⟨h1a, h1b, h1c⟩ := isOtherRegTag_iff.mp hsrc
      simp only [unboxStmt, evalStmt]
      rw [hs.rf_rel src h1a h1b h1c]
      exact stateRelTag_set_other hs hdst (hs.rf_bounds src)
    · cases han
  | allocLeaf dst v =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hdst
      cases han
      simp only [unboxStmt, evalStmt, allocLeaf]
      have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hdst
      have hr' := append_preserves_HeapRelCell hs.hr (o := .leaf v) trivial
      have hsu : shiftUp bp stS.heap.length = stB.heap.length := by
        unfold shiftUp
        have hnot : ¬ (stS.heap.length < bp) := Nat.not_lt.mpr hs.hr.bp_le
        simp [hnot, hs.hr.len_eq]
      refine {
        hr := hr'
        scr_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h1 h.symm)]; exact hs.scr_eq
        tag_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h2 h.symm)]; exact hs.tag_eq
        pay_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h3 h.symm)]; exact hs.pay_eq
        rf_bounds := fun r => by
          by_cases hrd : r = dst
          · subst hrd; dsimp only; rw [RegFile.set_eq]; simp [ValPtsLt]
          · dsimp only; rw [RegFile.set_ne _ _ hrd]; exact ValPtsLt.mono (hs.rf_bounds r) (by simp)
        rf_rel := fun r hr1 hr2 hr3 => by
          by_cases hrd : r = dst
          · subst hrd; simp [RegFile.set_eq, Val.lift, hsu]
          · dsimp only; rw [RegFile.set_ne _ _ hrd, RegFile.set_ne _ _ hrd]; exact hs.rf_rel r hr1 hr2 hr3
      }
    · cases han
  | boxTagged dst t pR isRc =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hok
      cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hdst, hpR⟩
      have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hdst
      have ⟨hp1, hp2, hp3⟩ := isOtherRegTag_iff.mp hpR
      simp only [unboxStmt, evalStmt, allocTagged]
      rw [hs.rf_rel pR hp1 hp2 hp3]
      have hr' := append_preserves_HeapRelCell hs.hr (o := .tagged t (stS.rf pR) isRc) (hs.rf_bounds pR)
      have hsu : shiftUp bp stS.heap.length = stB.heap.length := by
        unfold shiftUp
        have hnot : ¬ (stS.heap.length < bp) := Nat.not_lt.mpr hs.hr.bp_le
        simp [hnot, hs.hr.len_eq]
      refine {
        hr := hr'
        scr_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h1 h.symm)]; exact hs.scr_eq
        tag_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h2 h.symm)]; exact hs.tag_eq
        pay_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h3 h.symm)]; exact hs.pay_eq
        rf_bounds := fun r => by
          by_cases hrd : r = dst
          · subst hrd; dsimp only; rw [RegFile.set_eq]; simp [ValPtsLt]
          · dsimp only; rw [RegFile.set_ne _ _ hrd]; exact ValPtsLt.mono (hs.rf_bounds r) (by simp)
        rf_rel := fun r hr1 hr2 hr3 => by
          by_cases hrd : r = dst
          · subst hrd; simp [RegFile.set_eq, Val.lift, hsu]
          · dsimp only; rw [RegFile.set_ne _ _ hrd, RegFile.set_ne _ _ hrd]; exact hs.rf_rel r hr1 hr2 hr3
      }
    · cases han
  | loadTag dst r =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hdst
      by_cases hrs : (r == scrR) = true
      · simp only [hrs, ↓reduceIte] at han
        cases hlv : live with
        | false => simp [hlv] at han
        | true =>
          simp only [hlv, ↓reduceIte] at han
          cases han
          have hrEq : r = scrR := beq_iff_eq.mp hrs
          subst hrEq
          simp only [unboxStmt, beq_self_eq_true, ↓reduceIte, evalStmt]
          have hlt : heapLoadTag stB.heap (stB.rf r) = some tag := by
            rw [hs.scr_eq]
            simp [heapLoadTag, hs.hr.at_bp, HeapObj.lift]
          rw [hlt, hs.tag_eq]
          rw [hlv] at hs
          exact stateRelTag_set_other hs hdst (v := .imm (Int.ofNat tag)) trivial
      · have hrsF : (r == scrR) = false := Bool.eq_false_iff.mpr hrs
        simp only [hrsF, Bool.false_eq_true, ↓reduceIte] at han
        split at han
        · rename_i hro
          cases han
          have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hro
          simp only [unboxStmt, hrsF, Bool.false_eq_true, ↓reduceIte, evalStmt]
          rw [hs.rf_rel r h1 h2 h3, heapLoadTag_lift_eq hs.hr (hs.rf_bounds r)]
          cases heapLoadTag stS.heap (stS.rf r) with
          | none => exact stateRelTag_set_other hs hdst (v := .imm (-1)) trivial
          | some t => exact stateRelTag_set_other hs hdst (v := .imm (Int.ofNat t)) trivial
        · cases han
    · cases han
  | loadPay dst r =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hdst
      by_cases hrs : (r == scrR) = true
      · simp only [hrs, ↓reduceIte] at han
        cases hlv : live with
        | false => simp [hlv] at han
        | true =>
          simp only [hlv, ↓reduceIte] at han
          cases han
          have hrEq : r = scrR := beq_iff_eq.mp hrs
          subst hrEq
          simp only [unboxStmt, beq_self_eq_true, ↓reduceIte, evalStmt]
          have hlp : heapLoadPay stB.heap (stB.rf r) = pay.lift bp := by
            rw [hs.scr_eq]
            simp [heapLoadPay, hs.hr.at_bp, HeapObj.lift]
          rw [hlp, hs.pay_eq]
          rw [hlv] at hs
          exact stateRelTag_set_other hs hdst (ValPtsLt.mono hs.hr.obj_lt hs.hr.bp_le)
      · have hrsF : (r == scrR) = false := Bool.eq_false_iff.mpr hrs
        simp only [hrsF, Bool.false_eq_true, ↓reduceIte] at han
        split at han
        · rename_i hro
          cases han
          have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hro
          simp only [unboxStmt, hrsF, Bool.false_eq_true, ↓reduceIte, evalStmt]
          rw [hs.rf_rel r h1 h2 h3, heapLoadPay_lift_eq hs.hr (hs.rf_bounds r)]
          exact stateRelTag_set_other hs hdst (heapLoadPay_ptsLt hs.hr.acyc_S)
        · cases han
    · cases han
  | allocTuple dst fields rcMask =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hok
      cases han
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      rcases hok with ⟨hdst, hfs⟩
      have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hdst
      simp only [unboxStmt, evalStmt, allocTuple]
      have hmap : fields.map stB.rf = (fields.map stS.rf).map (Val.lift bp) := by
        induction fields with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons]
          have hx := isOtherRegTag_iff.mp (hfs x (List.Mem.head _))
          rw [hs.rf_rel x hx.1 hx.2.1 hx.2.2, ih (fun y hy => hfs y (List.Mem.tail _ hy))]
      have hobjLt : ObjPtsLt (.tuple (fields.map stS.rf) rcMask) stS.heap.length := by
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨x, _, rfl⟩
        exact hs.rf_bounds x
      rw [hmap]
      have hr' := append_preserves_HeapRelCell hs.hr (o := .tuple (fields.map stS.rf) rcMask) hobjLt
      have hsu : shiftUp bp stS.heap.length = stB.heap.length := by
        unfold shiftUp
        have hnot : ¬ (stS.heap.length < bp) := Nat.not_lt.mpr hs.hr.bp_le
        simp [hnot, hs.hr.len_eq]
      refine {
        hr := hr'
        scr_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h1 h.symm)]; exact hs.scr_eq
        tag_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h2 h.symm)]; exact hs.tag_eq
        pay_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h3 h.symm)]; exact hs.pay_eq
        rf_bounds := fun r => by
          by_cases hrd : r = dst
          · subst hrd; dsimp only; rw [RegFile.set_eq]; simp [ValPtsLt]
          · dsimp only; rw [RegFile.set_ne _ _ hrd]; exact ValPtsLt.mono (hs.rf_bounds r) (by simp)
        rf_rel := fun r hr1 hr2 hr3 => by
          by_cases hrd : r = dst
          · subst hrd; simp [RegFile.set_eq, Val.lift, hsu]
          · dsimp only; rw [RegFile.set_ne _ _ hrd, RegFile.set_ne _ _ hrd]; exact hs.rf_rel r hr1 hr2 hr3
      }
    · cases han
  | projTuple dst tup idx =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hok
      cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hdst, htup⟩
      have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp htup
      simp only [unboxStmt, evalStmt]
      rw [hs.rf_rel tup h1 h2 h3, heapProjTuple_lift_eq idx hs.hr (hs.rf_bounds tup)]
      exact stateRelTag_set_other hs hdst (heapProjTuple_ptsLt idx hs.hr.acyc_S)
    · cases han
  | rcDup r =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hro
      cases han
      have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hro
      simp only [unboxStmt, evalStmt]
      rw [hs.rf_rel r h1 h2 h3]
      refine {
        hr := rcDupVal_preserves_HeapRelCell hs.hr (hs.rf_bounds r)
        scr_eq := hs.scr_eq
        tag_eq := hs.tag_eq
        pay_eq := hs.pay_eq
        rf_bounds := fun x => by rw [rcDupVal_length]; exact hs.rf_bounds x
        rf_rel := hs.rf_rel
      }
    · cases han
  | rcDrop r =>
    simp only [analyzeUnboxStmt] at han
    by_cases hrs : (r == scrR) = true
    · simp only [hrs, ↓reduceIte] at han
      cases hlv : live with
      | false => simp [hlv] at han
      | true =>
        simp only [hlv, ↓reduceIte] at han
        cases han
        have hrEq : r = scrR := beq_iff_eq.mp hrs
        subst hrEq
        simp only [unboxStmt, beq_self_eq_true, ↓reduceIte, evalStmt]
        rw [hs.scr_eq, hs.tag_eq, hs.pay_eq]
        have hrB := hs.hr
        rw [hlv] at hrB
        have hr' := dropBox_vs_dropTagged_commutes hrB hpol
        have hlenS : (rcDropTagged stS.heap schema (.imm (Int.ofNat tag)) pay).length = stS.heap.length := by
          unfold rcDropTagged
          cases (Val.imm (Int.ofNat tag)).asTag with
          | none => rfl
          | some t =>
            dsimp only
            split
            · exact rcDropVal_length _ _
            · rfl
        refine {
          hr := hr'
          scr_eq := hs.scr_eq
          tag_eq := hs.tag_eq
          pay_eq := hs.pay_eq
          rf_bounds := fun x => by rw [hlenS]; exact hs.rf_bounds x
          rf_rel := hs.rf_rel
        }
    · have hrsF : (r == scrR) = false := Bool.eq_false_iff.mpr hrs
      simp only [hrsF, Bool.false_eq_true, ↓reduceIte] at han
      split at han
      · rename_i hro
        cases han
        have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hro
        simp only [unboxStmt, hrsF, Bool.false_eq_true, ↓reduceIte, evalStmt]
        rw [hs.rf_rel r h1 h2 h3]
        refine {
          hr := rcDropVal_preserves_HeapRelCell hs.hr (hs.rf_bounds r)
          scr_eq := hs.scr_eq
          tag_eq := hs.tag_eq
          pay_eq := hs.pay_eq
          rf_bounds := fun x => by rw [rcDropVal_length]; exact hs.rf_bounds x
          rf_rel := hs.rf_rel
        }
      · cases han
  | rcDropTagged tR pR sch =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hok
      cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨htR, hpR⟩
      have ⟨ht1, ht2, ht3⟩ := isOtherRegTag_iff.mp htR
      have ⟨hp1, hp2, hp3⟩ := isOtherRegTag_iff.mp hpR
      simp only [unboxStmt, evalStmt]
      rw [hs.rf_rel tR ht1 ht2 ht3, hs.rf_rel pR hp1 hp2 hp3]
      unfold rcDropTagged
      rw [Val.asTag_lift]
      cases (stS.rf tR).asTag with
      | none => exact hs
      | some t =>
        dsimp only
        split
        · refine {
            hr := rcDropVal_preserves_HeapRelCell hs.hr (hs.rf_bounds pR)
            scr_eq := hs.scr_eq
            tag_eq := hs.tag_eq
            pay_eq := hs.pay_eq
            rf_bounds := fun x => by rw [rcDropVal_length]; exact hs.rf_bounds x
            rf_rel := hs.rf_rel
          }
        · exact hs
    · cases han
  | matchTag r arms defArm =>
    simp only [analyzeUnboxStmt] at han
    by_cases hrs : (r == scrR) = true
    · have hrEq : r = scrR := beq_iff_eq.mp hrs
      subst hrEq
      simp only [beq_self_eq_true, ↓reduceIte] at han
      cases hlv : live with
      | false => simp [hlv] at han
      | true =>
        simp only [hlv, ↓reduceIte] at han
        cases hdef : analyzeUnboxStmts r tagR payR defArm true with
        | none => simp [hdef] at han
        | some lOut =>
          simp only [hdef] at han
          split at han
          · rename_i harms
            cases han
            simp only [unboxStmt, beq_self_eq_true, ↓reduceIte, evalStmt]
            have hltB : heapLoadTag stB.heap (stB.rf r) = some tag := by
              rw [hs.scr_eq]
              simp [heapLoadTag, hs.hr.at_bp, HeapObj.lift]
            have hltS : (stS.rf tagR).asTag = some tag := by
              rw [hs.tag_eq]
              simp [Val.asTag]
            rw [hltB, hltS]
            rw [hlv] at hs
            exact unboxArms_sound r tagR payR schema bp tag pay payIsRc hpol tag arms defArm true live' stB stS hs hdef harms
          · cases han
    · have hrsF : (r == scrR) = false := Bool.eq_false_iff.mpr hrs
      simp only [hrsF, Bool.false_eq_true, ↓reduceIte] at han
      split at han
      · rename_i hro
        cases hdef : analyzeUnboxStmts scrR tagR payR defArm live with
        | none => simp [hdef] at han
        | some liveOut =>
          simp only [hdef] at han
          split at han
          · rename_i harms
            cases han
            have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hro
            simp only [unboxStmt, hrsF, Bool.false_eq_true, ↓reduceIte, evalStmt]
            rw [hs.rf_rel r h1 h2 h3, heapLoadTag_lift_eq hs.hr (hs.rf_bounds r)]
            cases heapLoadTag stS.heap (stS.rf r) with
            | none => exact unboxStmts_sound scrR tagR payR schema bp tag pay payIsRc hpol defArm live live' stB stS hs hdef
            | some t => exact unboxArms_sound scrR tagR payR schema bp tag pay payIsRc hpol t arms defArm live live' stB stS hs hdef harms
          · cases han
      · cases han
  | matchUnboxedTag tR arms defArm =>
    simp only [analyzeUnboxStmt] at han
    split at han
    · rename_i hro
      cases hdef : analyzeUnboxStmts scrR tagR payR defArm live with
      | none => simp [hdef] at han
      | some liveOut =>
        simp only [hdef] at han
        split at han
        · rename_i harms
          cases han
          have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hro
          simp only [unboxStmt, evalStmt]
          rw [hs.rf_rel tR h1 h2 h3, Val.asTag_lift]
          cases (stS.rf tR).asTag with
          | none => exact unboxStmts_sound scrR tagR payR schema bp tag pay payIsRc hpol defArm live live' stB stS hs hdef
          | some t => exact unboxArms_sound scrR tagR payR schema bp tag pay payIsRc hpol t arms defArm live live' stB stS hs hdef harms
        · cases han
    · cases han
termination_by sizeOf s

theorem unboxStmts_sound (scrR tagR payR : Reg) (schema : UnionSchema)
    (bp : Ptr) (tag : TagId) (pay : Val) (payIsRc : Bool)
    (hpol : schema.tagIsRc tag = payIsRc)
    (ss : List Stmt) (live live' : Bool) (stB stS : State)
    (hs : StateRelTag scrR tagR payR bp live tag pay payIsRc stB stS)
    (han : analyzeUnboxStmts scrR tagR payR ss live = some live') :
    StateRelTag scrR tagR payR bp live' tag pay payIsRc
      (evalStmts ss stB) (evalStmts (unboxStmts scrR tagR payR schema ss) stS) := by
  cases ss with
  | nil =>
    simp only [analyzeUnboxStmts] at han
    cases han
    simp only [unboxStmts, evalStmts]
    exact hs
  | cons s rest =>
    simp only [analyzeUnboxStmts] at han
    cases h1 : analyzeUnboxStmt scrR tagR payR s live with
    | none => simp [h1] at han
    | some live1 =>
      simp only [h1] at han
      simp only [unboxStmts, evalStmts]
      have hs1 := unboxStmt_sound scrR tagR payR schema bp tag pay payIsRc hpol s live live1 stB stS hs h1
      exact unboxStmts_sound scrR tagR payR schema bp tag pay payIsRc hpol rest live1 live' _ _ hs1 han
termination_by sizeOf ss

theorem unboxArms_sound (scrR tagR payR : Reg) (schema : UnionSchema)
    (bp : Ptr) (tag : TagId) (pay : Val) (payIsRc : Bool)
    (hpol : schema.tagIsRc tag = payIsRc)
    (t : TagId) (arms : List (TagId × List Stmt)) (defArm : List Stmt)
    (live liveOut : Bool) (stB stS : State)
    (hs : StateRelTag scrR tagR payR bp live tag pay payIsRc stB stS)
    (hdef : analyzeUnboxStmts scrR tagR payR defArm live = some liveOut)
    (harms : analyzeUnboxArms scrR tagR payR arms live liveOut = true) :
    StateRelTag scrR tagR payR bp liveOut tag pay payIsRc
      (evalArms t arms defArm stB)
      (evalArms t (unboxArms scrR tagR payR schema arms) (unboxStmts scrR tagR payR schema defArm) stS) := by
  match arms with
  | [] =>
    simp only [unboxArms, evalArms]
    exact unboxStmts_sound scrR tagR payR schema bp tag pay payIsRc hpol defArm live liveOut stB stS hs hdef
  | (atag, body) :: rest =>
    simp only [analyzeUnboxArms, Bool.and_eq_true, beq_iff_eq] at harms
    rcases harms with ⟨hbody, hrest⟩
    simp only [unboxArms, evalArms]
    split
    · exact unboxStmts_sound scrR tagR payR schema bp tag pay payIsRc hpol body live liveOut stB stS hs hbody
    · exact unboxArms_sound scrR tagR payR schema bp tag pay payIsRc hpol t rest defArm live liveOut stB stS hs hdef hrest
termination_by sizeOf arms + sizeOf defArm
end

/-- End-to-End Pass A Master Soundness Theorem (`unbox_match_scrutinee_sound`):
    Replacing `boxTagged scrR tag srcPayR payIsRc :: body` with
    `constImm tagR (Int.ofNat tag) :: copyReg payR srcPayR :: unboxStmts scrR tagR payR schema body`
    preserves exact semantics (`StateRelTag`), eliminates the boxed scrutinee allocation
    (`stS'.heap.length + 1 = stB'.heap.length`), guarantees zero tag-confusion, and preserves
    exact Perceus RC counts on every surviving heap cell. -/
theorem unbox_match_scrutinee_sound
    (scrR tagR payR srcPayR : Reg) (schema : UnionSchema)
    (tag : TagId) (payIsRc : Bool) (body : List Stmt) (liveOut : Bool) (st0 : State)
    (hacyc : HeapAcyclic st0.heap)
    (hbounds : ∀ r : Reg, ValPtsLt (st0.rf r) st0.heap.length)
    (hpol : schema.tagIsRc tag = payIsRc)
    (hneqTP : tagR ≠ payR)
    (hsrcOther : isOtherRegTag scrR tagR payR srcPayR = true)
    (han : analyzeUnboxStmts scrR tagR payR body true = some liveOut) :
    StateRelTag scrR tagR payR st0.heap.length liveOut tag (st0.rf srcPayR) payIsRc
      (evalStmts (Stmt.boxTagged scrR tag srcPayR payIsRc :: body) st0)
      (evalStmts
        (Stmt.constImm tagR (Int.ofNat tag) :: Stmt.copyReg payR srcPayR ::
          unboxStmts scrR tagR payR schema body) st0) ∧
    (evalStmts (Stmt.boxTagged scrR tag srcPayR payIsRc :: body) st0).heap.length =
      (evalStmts
        (Stmt.constImm tagR (Int.ofNat tag) :: Stmt.copyReg payR srcPayR ::
          unboxStmts scrR tagR payR schema body) st0).heap.length + 1 ∧
    (∀ p : Ptr,
      p < (evalStmts
        (Stmt.constImm tagR (Int.ofNat tag) :: Stmt.copyReg payR srcPayR ::
          unboxStmts scrR tagR payR schema body) st0).heap.length →
      heapRc (evalStmts (Stmt.boxTagged scrR tag srcPayR payIsRc :: body) st0).heap
        (shiftUp st0.heap.length p) =
      heapRc (evalStmts
        (Stmt.constImm tagR (Int.ofNat tag) :: Stmt.copyReg payR srcPayR ::
          unboxStmts scrR tagR payR schema body) st0).heap p) := by
  have ⟨_, hs2, _⟩ := isOtherRegTag_iff.mp hsrcOther
  have hInitB : evalStmt (.boxTagged scrR tag srcPayR payIsRc) st0 =
      { rf := st0.rf.set scrR (.ptr st0.heap.length),
        heap := st0.heap ++ [{ rc := 1, obj := .tagged tag (st0.rf srcPayR) payIsRc }] } := by
    simp [evalStmt, allocTagged]
  have hInitS : evalStmt (.copyReg payR srcPayR) (evalStmt (.constImm tagR (Int.ofNat tag)) st0) =
      { rf := (st0.rf.set tagR (.imm (Int.ofNat tag))).set payR (st0.rf srcPayR),
        heap := st0.heap } := by
    simp only [evalStmt]
    have hsrcEq : (st0.rf.set tagR (.imm (Int.ofNat tag))) srcPayR = st0.rf srcPayR :=
      RegFile.set_ne st0.rf (.imm (Int.ofNat tag)) hs2
    rw [hsrcEq]
  have hs0 : StateRelTag scrR tagR payR st0.heap.length true tag (st0.rf srcPayR) payIsRc
      (evalStmt (.boxTagged scrR tag srcPayR payIsRc) st0)
      (evalStmt (.copyReg payR srcPayR) (evalStmt (.constImm tagR (Int.ofNat tag)) st0)) := by
    rw [hInitB, hInitS]
    refine {
      hr := alloc_establishes_HeapRelCell hacyc (hbounds srcPayR)
      scr_eq := by dsimp only; exact RegFile.set_eq _ _ _
      tag_eq := by dsimp only; rw [RegFile.set_ne _ _ hneqTP, RegFile.set_eq]
      pay_eq := by dsimp only; exact RegFile.set_eq _ _ _
      rf_bounds := fun r => by
        dsimp only
        by_cases hrp : r = payR
        · subst hrp; rw [RegFile.set_eq]; exact hbounds srcPayR
        · rw [RegFile.set_ne _ _ hrp]
          by_cases hrt : r = tagR
          · subst hrt; rw [RegFile.set_eq]; trivial
          · rw [RegFile.set_ne _ _ hrt]; exact hbounds r
      rf_rel := fun r hr1 hr2 hr3 => by
        dsimp only
        rw [RegFile.set_ne _ _ hr1, RegFile.set_ne _ _ hr3, RegFile.set_ne _ _ hr2]
        exact (Val.lift_eq_self_of_lt (hbounds r)).symm
    }
  have hFinal := unboxStmts_sound scrR tagR payR schema st0.heap.length tag (st0.rf srcPayR) payIsRc hpol
    body true liveOut _ _ hs0 han
  have hStepB : evalStmts (Stmt.boxTagged scrR tag srcPayR payIsRc :: body) st0 =
      evalStmts body (evalStmt (.boxTagged scrR tag srcPayR payIsRc) st0) := by
    simp [evalStmts]
  have hStepS : evalStmts
      (Stmt.constImm tagR (Int.ofNat tag) :: Stmt.copyReg payR srcPayR ::
        unboxStmts scrR tagR payR schema body) st0 =
      evalStmts (unboxStmts scrR tagR payR schema body)
        (evalStmt (.copyReg payR srcPayR) (evalStmt (.constImm tagR (Int.ofNat tag)) st0)) := by
    simp [evalStmts]
  rw [hStepB, hStepS]
  refine ⟨hFinal, hFinal.hr.len_eq, ?_⟩
  intro p hp
  unfold heapRc
  rw [hFinal.hr.at_rest p hp]
  cases (evalStmts (unboxStmts scrR tagR payR schema body)
      (evalStmt (.copyReg payR srcPayR) (evalStmt (.constImm tagR (Int.ofNat tag)) st0))).heap[p]? <;> rfl


/-! ============================================================================
    Part 5: Pass B — Short-Lived Tuple Destructuring Scalarization Soundness
    ============================================================================ -/

/-- State bisimulation for Pass B (scalarizing a non-escaping `k`-ary short-lived `.tuple`
    allocated at `tp` in `tupR` into `k` scalar SSA registers `fRegs`). -/
structure StateRelTuple (tupR : Reg) (fRegs : List Reg) (tp : Ptr) (live : Bool)
    (fields : List Val) (rcMask : List Bool) (stB stS : State) : Prop where
  hr         : HeapRelCell tp live (.tuple fields rcMask) stB.heap stS.heap
  tup_eq     : stB.rf tupR = .ptr tp
  fRegs_len  : fRegs.length = fields.length
  fRegs_vals : ∀ (i : Nat) (fr : Reg) (fv : Val),
                 fRegs[i]? = some fr → fields[i]? = some fv → stS.rf fr = fv
  rf_bounds  : ∀ r : Reg, ValPtsLt (stS.rf r) stS.heap.length
  rf_rel     : ∀ r : Reg, r ≠ tupR → r ∉ fRegs → stB.rf r = (stS.rf r).lift tp

/-- Check that `r` is neither the eliminated tuple register `tupR` nor any scalarized field reg. -/
def isOtherRegTuple (tupR : Reg) (fRegs : List Reg) (r : Reg) : Bool :=
  (r != tupR) && !(fRegs.contains r)

theorem isOtherRegTuple_iff {tupR : Reg} {fRegs : List Reg} {r : Reg} :
    isOtherRegTuple tupR fRegs r = true ↔ (r ≠ tupR ∧ r ∉ fRegs) := by
  unfold isOtherRegTuple
  simp [bne_iff_ne, Bool.and_eq_true]

/-- Emit field-level `rcDrop` statements for every RC-managed field in `(fRegs, rcMask)`. -/
def emitFieldDrops : List Reg → List Bool → List Stmt
  | [], _ => []
  | _, [] => []
  | fr :: frs, isRc :: ms =>
    if isRc then Stmt.rcDrop fr :: emitFieldDrops frs ms
    else emitFieldDrops frs ms

/-- Emit register-copy initialization `copyReg fRegs[i] srcFields[i]`. -/
def emitFieldCopies : List Reg → List Reg → List Stmt
  | [], _ => []
  | _, [] => []
  | fr :: frs, sr :: srs => Stmt.copyReg fr sr :: emitFieldCopies frs srs

/-- Evaluating `emitFieldDrops fRegs rcMask` does not modify `st.rf` and drops the exact
    RC-managed tuple fields in `st.heap` via `rcDropTupleFields`. -/
theorem evalStmts_emitFieldDrops_eq (fRegs : List Reg) (fields : List Val) (rcMask : List Bool)
    (st : State)
    (hlen : fRegs.length = fields.length)
    (hvals : ∀ (i : Nat) (fr : Reg) (fv : Val),
      fRegs[i]? = some fr → fields[i]? = some fv → st.rf fr = fv) :
    evalStmts (emitFieldDrops fRegs rcMask) st =
      { rf := st.rf, heap := rcDropTupleFields st.heap fields rcMask } := by
  induction fRegs generalizing fields rcMask st with
  | nil =>
    cases fields with
    | nil => cases rcMask <;> simp [emitFieldDrops, evalStmts, rcDropTupleFields]
    | cons _ _ => simp at hlen
  | cons fr frs ih =>
    cases fields with
    | nil => simp at hlen
    | cons fv fvs =>
      cases rcMask with
      | nil =>
        simp [emitFieldDrops, evalStmts, rcDropTupleFields]
      | cons m ms =>
        have hlenTail : frs.length = fvs.length := by simp at hlen; exact hlen
        have h0 : st.rf fr = fv := hvals 0 fr fv (by simp) (by simp)
        have htail : ∀ (i : Nat) (fr' : Reg) (fv' : Val),
            frs[i]? = some fr' → fvs[i]? = some fv' → st.rf fr' = fv' := by
          intro i fr' fv' h1 h2
          exact hvals (i + 1) fr' fv' h1 h2
        cases m with
        | false =>
          simp only [emitFieldDrops, Bool.false_eq_true, ↓reduceIte, rcDropTupleFields]
          exact ih fvs ms st hlenTail htail
        | true =>
          simp only [emitFieldDrops, ↓reduceIte, evalStmts, evalStmt, rcDropTupleFields, h0]
          exact ih fvs ms { st with heap := rcDropVal st.heap fv } hlenTail htail

/-- Helper: when `fRegs.length = fields.length` and `st.rf` agrees with `fields` on `fRegs`,
    `fRegs.zipWith (fun fr _ => st.rf fr) fields = fields`. -/
theorem zipWith_rf_eq_fields (fRegs : List Reg) (fields : List Val) (rf : RegFile)
    (hlen : fRegs.length = fields.length)
    (hvals : ∀ (i : Nat) (fr : Reg) (fv : Val),
      fRegs[i]? = some fr → fields[i]? = some fv → rf fr = fv) :
    fRegs.zipWith (fun fr _ => rf fr) fields = fields := by
  induction fRegs generalizing fields with
  | nil =>
    cases fields with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons fr frs ih =>
    cases fields with
    | nil => simp at hlen
    | cons fv fvs =>
      simp only [List.zipWith_cons_cons]
      have h0 : rf fr = fv := hvals 0 fr fv (by simp) (by simp)
      rw [h0]
      congr 1
      apply ih fvs (by simp at hlen; exact hlen)
      intro i fr' fv' h1 h2
      exact hvals (i + 1) fr' fv' h1 h2

/-- Length invariance of `rcDropTupleFields`. -/
theorem rcDropTupleFields_length (h : Heap) (fields : List Val) (rcMask : List Bool) :
    (rcDropTupleFields h fields rcMask).length = h.length := by
  induction fields generalizing h rcMask with
  | nil => cases rcMask <;> rfl
  | cons v vs ih =>
    cases rcMask with
    | nil => rfl
    | cons m ms =>
      simp only [rcDropTupleFields]
      rw [ih]
      cases m
      · rfl
      · exact rcDropVal_length h v

/-! Static non-escape and linear-ownership analyzer for Pass B (short-lived tuple scalarization). -/
mutual
def analyzeTupleStmt (tupR : Reg) (fRegs : List Reg) (s : Stmt) (live : Bool) : Option Bool :=
  match s with
  | .constImm dst _ =>
    if isOtherRegTuple tupR fRegs dst then some live else none
  | .addImm dst r1 r2 =>
    if isOtherRegTuple tupR fRegs dst && isOtherRegTuple tupR fRegs r1 &&
       isOtherRegTuple tupR fRegs r2 then some live else none
  | .copyReg dst src =>
    if isOtherRegTuple tupR fRegs dst && isOtherRegTuple tupR fRegs src then some live else none
  | .allocLeaf dst _ =>
    if isOtherRegTuple tupR fRegs dst then some live else none
  | .boxTagged dst _ pay _ =>
    if isOtherRegTuple tupR fRegs dst && isOtherRegTuple tupR fRegs pay then some live else none
  | .loadTag dst r =>
    if isOtherRegTuple tupR fRegs dst && isOtherRegTuple tupR fRegs r then some live else none
  | .loadPay dst r =>
    if isOtherRegTuple tupR fRegs dst && isOtherRegTuple tupR fRegs r then some live else none
  | .allocTuple dst fields _ =>
    if isOtherRegTuple tupR fRegs dst && fields.all (isOtherRegTuple tupR fRegs) then
      some live else none
  | .projTuple dst tup idx =>
    if isOtherRegTuple tupR fRegs dst then
      if tup == tupR then (if live && (idx < fRegs.length) then some live else none)
      else if isOtherRegTuple tupR fRegs tup then some live else none
    else none
  | .rcDup r =>
    if isOtherRegTuple tupR fRegs r then some live else none
  | .rcDrop r =>
    if r == tupR then (if live then some false else none)
    else if isOtherRegTuple tupR fRegs r then some live else none
  | .rcDropTagged tR pR _ =>
    if isOtherRegTuple tupR fRegs tR && isOtherRegTuple tupR fRegs pR then some live else none
  | .matchTag r arms defArm =>
    if isOtherRegTuple tupR fRegs r then
      match analyzeTupleStmts tupR fRegs defArm live with
      | none => none
      | some liveOut =>
        if analyzeTupleArms tupR fRegs arms live liveOut then some liveOut else none
    else none
  | .matchUnboxedTag tR arms defArm =>
    if isOtherRegTuple tupR fRegs tR then
      match analyzeTupleStmts tupR fRegs defArm live with
      | none => none
      | some liveOut =>
        if analyzeTupleArms tupR fRegs arms live liveOut then some liveOut else none
    else none
termination_by sizeOf s

def analyzeTupleStmts (tupR : Reg) (fRegs : List Reg) (ss : List Stmt) (live : Bool) : Option Bool :=
  match ss with
  | [] => some live
  | s :: rest =>
    match analyzeTupleStmt tupR fRegs s live with
    | none => none
    | some live1 => analyzeTupleStmts tupR fRegs rest live1
termination_by sizeOf ss

def analyzeTupleArms (tupR : Reg) (fRegs : List Reg) (arms : List (TagId × List Stmt))
    (liveIn liveOut : Bool) : Bool :=
  match arms with
  | [] => true
  | (_, body) :: rest =>
    (analyzeTupleStmts tupR fRegs body liveIn == some liveOut) &&
    analyzeTupleArms tupR fRegs rest liveIn liveOut
termination_by sizeOf arms
end

/-! Pass B rewrite: replaces `projTuple dst tupR idx` with `copyReg dst fRegs[idx]` and
    `rcDrop tupR` with `emitFieldDrops fRegs rcMask`. -/
mutual
def scalarizeTupleStmt (tupR : Reg) (fRegs : List Reg) (rcMask : List Bool) (s : Stmt) : List Stmt :=
  match s with
  | .projTuple dst tup idx =>
    if tup == tupR then
      match fRegs[idx]? with
      | some fr => [.copyReg dst fr]
      | none    => [.constImm dst 0]
    else [.projTuple dst tup idx]
  | .rcDrop r =>
    if r == tupR then emitFieldDrops fRegs rcMask else [.rcDrop r]
  | .matchTag r arms defArm =>
    [.matchTag r (scalarizeTupleArms tupR fRegs rcMask arms) (scalarizeTupleStmts tupR fRegs rcMask defArm)]
  | .matchUnboxedTag tR arms defArm =>
    [.matchUnboxedTag tR (scalarizeTupleArms tupR fRegs rcMask arms) (scalarizeTupleStmts tupR fRegs rcMask defArm)]
  | other => [other]
termination_by sizeOf s

def scalarizeTupleStmts (tupR : Reg) (fRegs : List Reg) (rcMask : List Bool) (ss : List Stmt) : List Stmt :=
  match ss with
  | [] => []
  | s :: rest => scalarizeTupleStmt tupR fRegs rcMask s ++ scalarizeTupleStmts tupR fRegs rcMask rest
termination_by sizeOf ss

def scalarizeTupleArms (tupR : Reg) (fRegs : List Reg) (rcMask : List Bool)
    (arms : List (TagId × List Stmt)) : List (TagId × List Stmt) :=
  match arms with
  | [] => []
  | (t, body) :: rest => (t, scalarizeTupleStmts tupR fRegs rcMask body) :: scalarizeTupleArms tupR fRegs rcMask rest
termination_by sizeOf arms
end

/-- Helper: updating a non-reserved register `dst` with lifted value `v.lift tp` preserves `StateRelTuple`. -/
theorem stateRelTuple_set_other {tupR dst : Reg} {fRegs : List Reg} {tp : Ptr} {live : Bool}
    {fields : List Val} {rcMask : List Bool} {v : Val} {stB stS : State}
    (hs : StateRelTuple tupR fRegs tp live fields rcMask stB stS)
    (hdst : isOtherRegTuple tupR fRegs dst = true)
    (hv : ValPtsLt v stS.heap.length) :
    StateRelTuple tupR fRegs tp live fields rcMask
      { stB with rf := stB.rf.set dst (v.lift tp) }
      { stS with rf := stS.rf.set dst v } := by
  have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hdst
  refine {
    hr := hs.hr
    tup_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h1 h.symm)]; exact hs.tup_eq
    fRegs_len := hs.fRegs_len
    fRegs_vals := fun i fr fv hfr hfv => by
      dsimp only
      have hne : fr ≠ dst := fun heq => h2 (heq ▸ List.mem_of_getElem? hfr)
      rw [RegFile.set_ne _ _ hne]
      exact hs.fRegs_vals i fr fv hfr hfv
    rf_bounds := fun r => by
      dsimp only
      by_cases hrd : r = dst
      · subst hrd; rw [RegFile.set_eq]; exact hv
      · rw [RegFile.set_ne _ _ hrd]; exact hs.rf_bounds r
    rf_rel := fun r hr1 hr2 => by
      dsimp only
      by_cases hrd : r = dst
      · subst hrd; simp [RegFile.set_eq]
      · rw [RegFile.set_ne _ _ hrd, RegFile.set_ne _ _ hrd]; exact hs.rf_rel r hr1 hr2
  }

/-! Core Pass B simulation theorem: mutual induction showing `scalarizeTupleStmts` strictly
    preserves `StateRelTuple`. -/
mutual
theorem scalarizeTupleStmt_sound (tupR : Reg) (fRegs : List Reg) (tp : Ptr)
    (fields : List Val) (rcMask : List Bool)
    (s : Stmt) (live live' : Bool) (stB stS : State)
    (hs : StateRelTuple tupR fRegs tp live fields rcMask stB stS)
    (han : analyzeTupleStmt tupR fRegs s live = some live') :
    StateRelTuple tupR fRegs tp live' fields rcMask
      (evalStmt s stB) (evalStmts (scalarizeTupleStmt tupR fRegs rcMask s) stS) := by
  cases s with
  | constImm dst n =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hdst; cases han
      simp only [scalarizeTupleStmt, evalStmts, evalStmt]
      exact stateRelTuple_set_other hs hdst (v := .imm n) trivial
    · cases han
  | addImm dst r1 r2 =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hok; cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨⟨hdst, hr1⟩, hr2⟩
      have ⟨h1a, h1b⟩ := isOtherRegTuple_iff.mp hr1
      have ⟨h2a, h2b⟩ := isOtherRegTuple_iff.mp hr2
      simp only [scalarizeTupleStmt, evalStmts, evalStmt]
      rw [hs.rf_rel r1 h1a h1b, hs.rf_rel r2 h2a h2b, Val.asInt_lift, Val.asInt_lift]
      exact stateRelTuple_set_other hs hdst (v := .imm ((stS.rf r1).asInt + (stS.rf r2).asInt)) trivial
    · cases han
  | copyReg dst src =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hok; cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hdst, hsrc⟩
      have ⟨h1a, h1b⟩ := isOtherRegTuple_iff.mp hsrc
      simp only [scalarizeTupleStmt, evalStmts, evalStmt]
      rw [hs.rf_rel src h1a h1b]
      exact stateRelTuple_set_other hs hdst (hs.rf_bounds src)
    · cases han
  | allocLeaf dst v =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hdst; cases han
      simp only [scalarizeTupleStmt, evalStmts, evalStmt, allocLeaf]
      have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hdst
      have hr' := append_preserves_HeapRelCell hs.hr (o := .leaf v) trivial
      have hsu : shiftUp tp stS.heap.length = stB.heap.length := by
        unfold shiftUp
        have hnot : ¬ (stS.heap.length < tp) := Nat.not_lt.mpr hs.hr.bp_le
        simp [hnot, hs.hr.len_eq]
      refine {
        hr := hr'
        tup_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h1 h.symm)]; exact hs.tup_eq
        fRegs_len := hs.fRegs_len
        fRegs_vals := fun i fr fv hfr hfv => by
          dsimp only
          have hne : fr ≠ dst := fun heq => h2 (heq ▸ List.mem_of_getElem? hfr)
          rw [RegFile.set_ne _ _ hne]; exact hs.fRegs_vals i fr fv hfr hfv
        rf_bounds := fun r => by
          dsimp only
          by_cases hrd : r = dst
          · subst hrd; rw [RegFile.set_eq]; simp [ValPtsLt]
          · rw [RegFile.set_ne _ _ hrd]; exact ValPtsLt.mono (hs.rf_bounds r) (by simp)
        rf_rel := fun r hr1 hr2 => by
          dsimp only
          by_cases hrd : r = dst
          · subst hrd; simp [RegFile.set_eq, Val.lift, hsu]
          · rw [RegFile.set_ne _ _ hrd, RegFile.set_ne _ _ hrd]; exact hs.rf_rel r hr1 hr2
      }
    · cases han
  | boxTagged dst t pR isRc =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hok; cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hdst, hpR⟩
      have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hdst
      have ⟨hp1, hp2⟩ := isOtherRegTuple_iff.mp hpR
      simp only [scalarizeTupleStmt, evalStmts, evalStmt, allocTagged]
      rw [hs.rf_rel pR hp1 hp2]
      have hr' := append_preserves_HeapRelCell hs.hr (o := .tagged t (stS.rf pR) isRc) (hs.rf_bounds pR)
      have hsu : shiftUp tp stS.heap.length = stB.heap.length := by
        unfold shiftUp
        have hnot : ¬ (stS.heap.length < tp) := Nat.not_lt.mpr hs.hr.bp_le
        simp [hnot, hs.hr.len_eq]
      refine {
        hr := hr'
        tup_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h1 h.symm)]; exact hs.tup_eq
        fRegs_len := hs.fRegs_len
        fRegs_vals := fun i fr fv hfr hfv => by
          dsimp only
          have hne : fr ≠ dst := fun heq => h2 (heq ▸ List.mem_of_getElem? hfr)
          rw [RegFile.set_ne _ _ hne]; exact hs.fRegs_vals i fr fv hfr hfv
        rf_bounds := fun r => by
          dsimp only
          by_cases hrd : r = dst
          · subst hrd; rw [RegFile.set_eq]; simp [ValPtsLt]
          · rw [RegFile.set_ne _ _ hrd]; exact ValPtsLt.mono (hs.rf_bounds r) (by simp)
        rf_rel := fun r hr1 hr2 => by
          dsimp only
          by_cases hrd : r = dst
          · subst hrd; simp [RegFile.set_eq, Val.lift, hsu]
          · rw [RegFile.set_ne _ _ hrd, RegFile.set_ne _ _ hrd]; exact hs.rf_rel r hr1 hr2
      }
    · cases han
  | loadTag dst r =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hok; cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hdst, hro⟩
      have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hro
      simp only [scalarizeTupleStmt, evalStmts, evalStmt]
      rw [hs.rf_rel r h1 h2, heapLoadTag_lift_eq hs.hr (hs.rf_bounds r)]
      cases heapLoadTag stS.heap (stS.rf r) with
      | none => exact stateRelTuple_set_other hs hdst (v := .imm (-1)) trivial
      | some t => exact stateRelTuple_set_other hs hdst (v := .imm (Int.ofNat t)) trivial
    · cases han
  | loadPay dst r =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hok; cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨hdst, hro⟩
      have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hro
      simp only [scalarizeTupleStmt, evalStmts, evalStmt]
      rw [hs.rf_rel r h1 h2, heapLoadPay_lift_eq hs.hr (hs.rf_bounds r)]
      exact stateRelTuple_set_other hs hdst (heapLoadPay_ptsLt hs.hr.acyc_S)
    · cases han
  | allocTuple dst fs ms =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hok; cases han
      simp only [Bool.and_eq_true, List.all_eq_true] at hok
      rcases hok with ⟨hdst, hfs⟩
      have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hdst
      simp only [scalarizeTupleStmt, evalStmts, evalStmt, allocTuple]
      have hmap : fs.map stB.rf = (fs.map stS.rf).map (Val.lift tp) := by
        induction fs with
        | nil => rfl
        | cons x xs ih =>
          simp only [List.map_cons]
          have hx := isOtherRegTuple_iff.mp (hfs x (List.Mem.head _))
          rw [hs.rf_rel x hx.1 hx.2, ih (fun y hy => hfs y (List.Mem.tail _ hy))]
      have hobjLt : ObjPtsLt (.tuple (fs.map stS.rf) ms) stS.heap.length := by
        intro v hv
        rw [List.mem_map] at hv
        rcases hv with ⟨x, _, rfl⟩
        exact hs.rf_bounds x
      rw [hmap]
      have hr' := append_preserves_HeapRelCell hs.hr (o := .tuple (fs.map stS.rf) ms) hobjLt
      have hsu : shiftUp tp stS.heap.length = stB.heap.length := by
        unfold shiftUp
        have hnot : ¬ (stS.heap.length < tp) := Nat.not_lt.mpr hs.hr.bp_le
        simp [hnot, hs.hr.len_eq]
      refine {
        hr := hr'
        tup_eq := by dsimp only; rw [RegFile.set_ne _ _ (fun h => h1 h.symm)]; exact hs.tup_eq
        fRegs_len := hs.fRegs_len
        fRegs_vals := fun i fr fv hfr hfv => by
          dsimp only
          have hne : fr ≠ dst := fun heq => h2 (heq ▸ List.mem_of_getElem? hfr)
          rw [RegFile.set_ne _ _ hne]; exact hs.fRegs_vals i fr fv hfr hfv
        rf_bounds := fun r => by
          dsimp only
          by_cases hrd : r = dst
          · subst hrd; rw [RegFile.set_eq]; simp [ValPtsLt]
          · rw [RegFile.set_ne _ _ hrd]; exact ValPtsLt.mono (hs.rf_bounds r) (by simp)
        rf_rel := fun r hr1 hr2 => by
          dsimp only
          by_cases hrd : r = dst
          · subst hrd; simp [RegFile.set_eq, Val.lift, hsu]
          · rw [RegFile.set_ne _ _ hrd, RegFile.set_ne _ _ hrd]; exact hs.rf_rel r hr1 hr2
      }
    · cases han
  | projTuple dst tup idx =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hdst
      by_cases ht : (tup == tupR) = true
      · simp only [ht, ↓reduceIte] at han
        split at han
        · rename_i hcond
          cases han
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
          rcases hcond with ⟨hlv, hidx⟩
          have htEq : tup = tupR := beq_iff_eq.mp ht
          subst htEq
          have hidxF : idx < fields.length := by rw [← hs.fRegs_len]; exact hidx
          have hfrSome : ∃ fr, fRegs[idx]? = some fr := ⟨fRegs[idx], List.getElem?_eq_getElem hidx⟩
          have hfvSome : ∃ fv, fields[idx]? = some fv := ⟨fields[idx], List.getElem?_eq_getElem hidxF⟩
          rcases hfrSome with ⟨fr, hfr⟩
          rcases hfvSome with ⟨fv, hfv⟩
          simp only [scalarizeTupleStmt, beq_self_eq_true, ↓reduceIte, hfr, evalStmts, evalStmt]
          have hprojB : heapProjTuple stB.heap (stB.rf tup) idx = fv.lift tp := by
            rw [hs.tup_eq]
            simp [heapProjTuple, hs.hr.at_bp, HeapObj.lift, List.getElem?_map, hfv]
          have hrfS : stS.rf fr = fv := hs.fRegs_vals idx fr fv hfr hfv
          rw [hprojB, hrfS]
          have hfvLt : ValPtsLt fv stS.heap.length :=
            ValPtsLt.mono (hs.hr.obj_lt fv (List.mem_of_getElem? hfv)) hs.hr.bp_le
          exact stateRelTuple_set_other hs hdst hfvLt
        · cases han
      · have htF : (tup == tupR) = false := Bool.eq_false_iff.mpr ht
        simp only [htF, Bool.false_eq_true, ↓reduceIte] at han
        split at han
        · rename_i hto; cases han
          have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hto
          simp only [scalarizeTupleStmt, htF, Bool.false_eq_true, ↓reduceIte, evalStmts, evalStmt]
          rw [hs.rf_rel tup h1 h2, heapProjTuple_lift_eq idx hs.hr (hs.rf_bounds tup)]
          exact stateRelTuple_set_other hs hdst (heapProjTuple_ptsLt idx hs.hr.acyc_S)
        · cases han
    · cases han
  | rcDup r =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hro; cases han
      have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hro
      simp only [scalarizeTupleStmt, evalStmts, evalStmt]
      rw [hs.rf_rel r h1 h2]
      refine {
        hr := rcDupVal_preserves_HeapRelCell hs.hr (hs.rf_bounds r)
        tup_eq := hs.tup_eq
        fRegs_len := hs.fRegs_len
        fRegs_vals := hs.fRegs_vals
        rf_bounds := fun x => by rw [rcDupVal_length]; exact hs.rf_bounds x
        rf_rel := hs.rf_rel
      }
    · cases han
  | rcDrop r =>
    simp only [analyzeTupleStmt] at han
    by_cases ht : (r == tupR) = true
    · simp only [ht, ↓reduceIte] at han
      cases hlv : live with
      | false => simp [hlv] at han
      | true =>
        simp only [hlv, ↓reduceIte] at han
        cases han
        have hrEq : r = tupR := beq_iff_eq.mp ht
        subst hrEq
        simp only [scalarizeTupleStmt, beq_self_eq_true, ↓reduceIte, evalStmt]
        rw [evalStmts_emitFieldDrops_eq fRegs fields rcMask stS hs.fRegs_len hs.fRegs_vals]
        rw [hs.tup_eq]
        have hrB := hs.hr
        rw [hlv] at hrB
        refine {
          hr := dropTuple_vs_dropFields_commutes hrB
          tup_eq := hs.tup_eq
          fRegs_len := hs.fRegs_len
          fRegs_vals := hs.fRegs_vals
          rf_bounds := fun x => by dsimp only; rw [rcDropTupleFields_length]; exact hs.rf_bounds x
          rf_rel := hs.rf_rel
        }
    · have htF : (r == tupR) = false := Bool.eq_false_iff.mpr ht
      simp only [htF, Bool.false_eq_true, ↓reduceIte] at han
      split at han
      · rename_i hro; cases han
        have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hro
        simp only [scalarizeTupleStmt, htF, Bool.false_eq_true, ↓reduceIte, evalStmts, evalStmt]
        rw [hs.rf_rel r h1 h2]
        refine {
          hr := rcDropVal_preserves_HeapRelCell hs.hr (hs.rf_bounds r)
          tup_eq := hs.tup_eq
          fRegs_len := hs.fRegs_len
          fRegs_vals := hs.fRegs_vals
          rf_bounds := fun x => by rw [rcDropVal_length]; exact hs.rf_bounds x
          rf_rel := hs.rf_rel
        }
      · cases han
  | rcDropTagged tR pR sch =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hok; cases han
      simp only [Bool.and_eq_true] at hok
      rcases hok with ⟨htR, hpR⟩
      have ⟨ht1, ht2⟩ := isOtherRegTuple_iff.mp htR
      have ⟨hp1, hp2⟩ := isOtherRegTuple_iff.mp hpR
      simp only [scalarizeTupleStmt, evalStmts, evalStmt]
      rw [hs.rf_rel tR ht1 ht2, hs.rf_rel pR hp1 hp2]
      unfold rcDropTagged
      rw [Val.asTag_lift]
      cases (stS.rf tR).asTag with
      | none => exact hs
      | some t =>
        dsimp only
        split
        · refine {
            hr := rcDropVal_preserves_HeapRelCell hs.hr (hs.rf_bounds pR)
            tup_eq := hs.tup_eq
            fRegs_len := hs.fRegs_len
            fRegs_vals := hs.fRegs_vals
            rf_bounds := fun x => by rw [rcDropVal_length]; exact hs.rf_bounds x
            rf_rel := hs.rf_rel
          }
        · exact hs
    · cases han
  | matchTag r arms defArm =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hro
      cases hdef : analyzeTupleStmts tupR fRegs defArm live with
      | none => simp [hdef] at han
      | some lOut =>
        simp only [hdef] at han
        split at han
        · rename_i harms; cases han
          have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hro
          simp only [scalarizeTupleStmt, evalStmts, evalStmt]
          rw [hs.rf_rel r h1 h2, heapLoadTag_lift_eq hs.hr (hs.rf_bounds r)]
          cases heapLoadTag stS.heap (stS.rf r) with
          | none => exact scalarizeTupleStmts_sound tupR fRegs tp fields rcMask defArm live live' stB stS hs hdef
          | some t => exact scalarizeTupleArms_sound tupR fRegs tp fields rcMask t arms defArm live live' stB stS hs hdef harms
        · cases han
    · cases han
  | matchUnboxedTag tR arms defArm =>
    simp only [analyzeTupleStmt] at han
    split at han
    · rename_i hro
      cases hdef : analyzeTupleStmts tupR fRegs defArm live with
      | none => simp [hdef] at han
      | some lOut =>
        simp only [hdef] at han
        split at han
        · rename_i harms; cases han
          have ⟨h1, h2⟩ := isOtherRegTuple_iff.mp hro
          simp only [scalarizeTupleStmt, evalStmts, evalStmt]
          rw [hs.rf_rel tR h1 h2, Val.asTag_lift]
          cases (stS.rf tR).asTag with
          | none => exact scalarizeTupleStmts_sound tupR fRegs tp fields rcMask defArm live live' stB stS hs hdef
          | some t => exact scalarizeTupleArms_sound tupR fRegs tp fields rcMask t arms defArm live live' stB stS hs hdef harms
        · cases han
    · cases han
termination_by sizeOf s

theorem scalarizeTupleStmts_sound (tupR : Reg) (fRegs : List Reg) (tp : Ptr)
    (fields : List Val) (rcMask : List Bool)
    (ss : List Stmt) (live live' : Bool) (stB stS : State)
    (hs : StateRelTuple tupR fRegs tp live fields rcMask stB stS)
    (han : analyzeTupleStmts tupR fRegs ss live = some live') :
    StateRelTuple tupR fRegs tp live' fields rcMask
      (evalStmts ss stB) (evalStmts (scalarizeTupleStmts tupR fRegs rcMask ss) stS) := by
  cases ss with
  | nil =>
    simp only [analyzeTupleStmts] at han
    cases han
    simp only [scalarizeTupleStmts, evalStmts]
    exact hs
  | cons s rest =>
    simp only [analyzeTupleStmts] at han
    cases h1 : analyzeTupleStmt tupR fRegs s live with
    | none => simp [h1] at han
    | some live1 =>
      simp only [h1] at han
      simp only [scalarizeTupleStmts, evalStmts, evalStmts_append]
      have hs1 := scalarizeTupleStmt_sound tupR fRegs tp fields rcMask s live live1 stB stS hs h1
      exact scalarizeTupleStmts_sound tupR fRegs tp fields rcMask rest live1 live' _ _ hs1 han
termination_by sizeOf ss

theorem scalarizeTupleArms_sound (tupR : Reg) (fRegs : List Reg) (tp : Ptr)
    (fields : List Val) (rcMask : List Bool)
    (t : TagId) (arms : List (TagId × List Stmt)) (defArm : List Stmt)
    (live liveOut : Bool) (stB stS : State)
    (hs : StateRelTuple tupR fRegs tp live fields rcMask stB stS)
    (hdef : analyzeTupleStmts tupR fRegs defArm live = some liveOut)
    (harms : analyzeTupleArms tupR fRegs arms live liveOut = true) :
    StateRelTuple tupR fRegs tp liveOut fields rcMask
      (evalArms t arms defArm stB)
      (evalArms t (scalarizeTupleArms tupR fRegs rcMask arms) (scalarizeTupleStmts tupR fRegs rcMask defArm) stS) := by
  match arms with
  | [] =>
    simp only [scalarizeTupleArms, evalArms]
    exact scalarizeTupleStmts_sound tupR fRegs tp fields rcMask defArm live liveOut stB stS hs hdef
  | (atag, body) :: rest =>
    simp only [analyzeTupleArms, Bool.and_eq_true, beq_iff_eq] at harms
    rcases harms with ⟨hbody, hrest⟩
    simp only [scalarizeTupleArms, evalArms]
    split
    · exact scalarizeTupleStmts_sound tupR fRegs tp fields rcMask body live liveOut stB stS hs hbody
    · exact scalarizeTupleArms_sound tupR fRegs tp fields rcMask t rest defArm live liveOut stB stS hs hdef hrest
termination_by sizeOf arms + sizeOf defArm
end

/-- Pairwise distinctness of a list of registers (for fresh scalarized tuple field slots). -/
inductive NoDupRegs : List Reg → Prop where
  | nil  : NoDupRegs []
  | cons : ∀ r rs, r ∉ rs → NoDupRegs rs → NoDupRegs (r :: rs)

/-- Evaluating `emitFieldCopies fRegs srcFields` leaves the heap unchanged, copies each
    `st.rf srcFields[i]` into `fRegs[i]`, and preserves every register not in `fRegs`. -/
theorem evalStmts_emitFieldCopies_spec (fRegs srcFields : List Reg) (st : State)
    (hlen : fRegs.length = srcFields.length)
    (hnd : NoDupRegs fRegs)
    (hdisj : ∀ s ∈ srcFields, s ∉ fRegs) :
    let st' := evalStmts (emitFieldCopies fRegs srcFields) st
    st'.heap = st.heap ∧
    (∀ r : Reg, r ∉ fRegs → st'.rf r = st.rf r) ∧
    (∀ (i : Nat) (fr sr : Reg), fRegs[i]? = some fr → srcFields[i]? = some sr → st'.rf fr = st.rf sr) := by
  induction fRegs generalizing srcFields st with
  | nil =>
    cases srcFields with
    | nil =>
      simp [emitFieldCopies, evalStmts]
    | cons _ _ => simp at hlen
  | cons fr frs ih =>
    cases srcFields with
    | nil => simp at hlen
    | cons sr srs =>
      cases hnd with
      | cons _ _ hfrNotIn hndTail =>
        simp only [emitFieldCopies, evalStmts, evalStmt]
        have hlenTail : frs.length = srs.length := by simp at hlen; exact hlen
        have hdisjTail : ∀ s ∈ srs, s ∉ frs := fun s hs hmem =>
          hdisj s (List.Mem.tail _ hs) (List.Mem.tail _ hmem)
        have hih := ih srs { st with rf := st.rf.set fr (st.rf sr) } hlenTail hndTail hdisjTail
        rcases hih with ⟨hheap, hother, hcopy⟩
        refine ⟨hheap, ?_, ?_⟩
        · intro r hrNotIn
          have hne : r ≠ fr := fun heq => hrNotIn (heq ▸ List.Mem.head _)
          have hnotTail : r ∉ frs := fun hm => hrNotIn (List.Mem.tail _ hm)
          rw [hother r hnotTail]
          exact RegFile.set_ne st.rf (st.rf sr) hne
        · intro i fr' sr' hfr' hsr'
          cases i with
          | zero =>
            simp only [List.getElem?_cons_zero] at hfr' hsr'
            cases hfr'; cases hsr'
            rw [hother fr hfrNotIn]; dsimp only; exact RegFile.set_eq _ _ _
          | succ i' =>
            simp only [List.getElem?_cons_succ] at hfr' hsr'
            rw [hcopy i' fr' sr' hfr' hsr']
            have hsrNotFr : sr' ≠ fr := fun heq =>
              hdisj sr' (List.Mem.tail _ (List.mem_of_getElem? hsr')) (heq ▸ List.Mem.head _)
            exact RegFile.set_ne st.rf (st.rf sr) hsrNotFr

/-- End-to-End Pass B Master Soundness Theorem (`scalarize_short_lived_tuple_sound`):
    Replacing `allocTuple tupR srcFields rcMask :: body` with
    `emitFieldCopies fRegs srcFields ++ scalarizeTupleStmts tupR fRegs rcMask body`
    preserves exact semantics (`StateRelTuple`), eliminates the boxed tuple allocation
    (`stS'.heap.length + 1 = stB'.heap.length`), and preserves exact Perceus RC counts on
    every surviving heap cell (including exact field-level RC drops for unused RC fields!). -/
theorem scalarize_short_lived_tuple_sound
    (tupR : Reg) (fRegs srcFields : List Reg) (rcMask : List Bool)
    (body : List Stmt) (liveOut : Bool) (st0 : State)
    (hacyc : HeapAcyclic st0.heap)
    (hbounds : ∀ r : Reg, ValPtsLt (st0.rf r) st0.heap.length)
    (hlen : fRegs.length = srcFields.length)
    (hnd : NoDupRegs fRegs)
    (hdisj : ∀ s ∈ srcFields, s ∉ fRegs)
    (han : analyzeTupleStmts tupR fRegs body true = some liveOut) :
    StateRelTuple tupR fRegs st0.heap.length liveOut (srcFields.map st0.rf) rcMask
      (evalStmts (Stmt.allocTuple tupR srcFields rcMask :: body) st0)
      (evalStmts (emitFieldCopies fRegs srcFields ++ scalarizeTupleStmts tupR fRegs rcMask body) st0) ∧
    (evalStmts (Stmt.allocTuple tupR srcFields rcMask :: body) st0).heap.length =
      (evalStmts (emitFieldCopies fRegs srcFields ++ scalarizeTupleStmts tupR fRegs rcMask body) st0).heap.length + 1 ∧
    (∀ p : Ptr,
      p < (evalStmts (emitFieldCopies fRegs srcFields ++ scalarizeTupleStmts tupR fRegs rcMask body) st0).heap.length →
      heapRc (evalStmts (Stmt.allocTuple tupR srcFields rcMask :: body) st0).heap
        (shiftUp st0.heap.length p) =
      heapRc (evalStmts (emitFieldCopies fRegs srcFields ++ scalarizeTupleStmts tupR fRegs rcMask body) st0).heap p) := by
  have hInitB : evalStmt (.allocTuple tupR srcFields rcMask) st0 =
      { rf := st0.rf.set tupR (.ptr st0.heap.length),
        heap := st0.heap ++ [{ rc := 1, obj := .tuple (srcFields.map st0.rf) rcMask }] } := by
    simp [evalStmt, allocTuple]
  have hCopies := evalStmts_emitFieldCopies_spec fRegs srcFields st0 hlen hnd hdisj
  rcases hCopies with ⟨hC_heap, hC_other, hC_vals⟩
  have hObjLt : ObjPtsLt (.tuple (srcFields.map st0.rf) rcMask) st0.heap.length := by
    intro v hv
    rw [List.mem_map] at hv
    rcases hv with ⟨r, _, rfl⟩
    exact hbounds r
  have hs0 : StateRelTuple tupR fRegs st0.heap.length true (srcFields.map st0.rf) rcMask
      (evalStmt (.allocTuple tupR srcFields rcMask) st0)
      (evalStmts (emitFieldCopies fRegs srcFields) st0) := by
    rw [hInitB]
    refine {
      hr := by rw [hC_heap]; exact alloc_establishes_HeapRelCell hacyc hObjLt
      tup_eq := by dsimp only; exact RegFile.set_eq _ _ _
      fRegs_len := by simp [hlen]
      fRegs_vals := fun i fr fv hfr hfv => by
        rw [List.getElem?_map] at hfv
        cases hsr : srcFields[i]? with
        | none => rw [hsr] at hfv; cases hfv
        | some sr =>
          rw [hsr] at hfv
          simp only [Option.map_some] at hfv
          have heq : st0.rf sr = fv := Option.some.inj hfv
          rw [← heq]
          exact hC_vals i fr sr hfr hsr
      rf_bounds := fun r => by
        rw [hC_heap]
        by_cases hmem : r ∈ fRegs
        · rcases List.getElem_of_mem hmem with ⟨i, hi, rfl⟩
          have hsrLt : i < srcFields.length := by rw [← hlen]; exact hi
          have hfr : fRegs[i]? = some fRegs[i] := List.getElem?_eq_getElem hi
          have hsr : srcFields[i]? = some srcFields[i] := List.getElem?_eq_getElem hsrLt
          rw [hC_vals i fRegs[i] srcFields[i] hfr hsr]
          exact hbounds srcFields[i]
        · rw [hC_other r hmem]
          exact hbounds r
      rf_rel := fun r hr1 hr2 => by
        dsimp only
        rw [RegFile.set_ne _ _ hr1, hC_other r hr2]
        exact (Val.lift_eq_self_of_lt (hbounds r)).symm
    }
  have hFinal := scalarizeTupleStmts_sound tupR fRegs st0.heap.length (srcFields.map st0.rf) rcMask
    body true liveOut _ _ hs0 han
  have hStepB : evalStmts (Stmt.allocTuple tupR srcFields rcMask :: body) st0 =
      evalStmts body (evalStmt (.allocTuple tupR srcFields rcMask) st0) := by
    simp [evalStmts]
  have hStepS : evalStmts (emitFieldCopies fRegs srcFields ++ scalarizeTupleStmts tupR fRegs rcMask body) st0 =
      evalStmts (scalarizeTupleStmts tupR fRegs rcMask body)
        (evalStmts (emitFieldCopies fRegs srcFields) st0) :=
    evalStmts_append _ _ _
  rw [hStepB, hStepS]
  refine ⟨hFinal, hFinal.hr.len_eq, ?_⟩
  intro p hp
  unfold heapRc
  rw [hFinal.hr.at_rest p hp]
  cases (evalStmts (scalarizeTupleStmts tupR fRegs rcMask body)
      (evalStmts (emitFieldCopies fRegs srcFields) st0)).heap[p]? <;> rfl


/-! ============================================================================
    Part 6: Joint Composed Soundness (Unboxed Match Scrutinee + Tuple Scalarization)
    ============================================================================ -/

/-- Joint composed state relation connecting an original program (`stOrig`),
    an intermediate Pass-A-unboxed state (`stMid`), and a final Pass-B-scalarized state (`stFinal`). -/
structure StateRelJoint
    (scrR tagR payR tupR : Reg) (fRegs : List Reg)
    (bp tp : Ptr) (liveTag liveTup : Bool)
    (tag : TagId) (pay : Val) (payIsRc : Bool)
    (fields : List Val) (rcMask : List Bool)
    (stOrig stMid stFinal : State) : Prop where
  relTag   : StateRelTag scrR tagR payR bp liveTag tag pay payIsRc stOrig stMid
  relTuple : StateRelTuple tupR fRegs tp liveTup fields rcMask stMid stFinal

/-- Composed Master Theorem (`match_tag_unbox_and_tuple_scalarize_sound`):
    When Pass A (unboxed match-scrutinee tag dispatch) and Pass B (short-lived tuple
    destructuring scalarization) are composed in sequence, the resulting optimized state
    `stFinal` strictly refines `stOrig`:
      1. Eliminates BOTH heap boxes (`stOrig.heap.length = stFinal.heap.length + 2`).
      2. Preserves exact lifted values for every non-scratch register `r`, and identical
         integer scalar results (`stOrig.rf r = .imm n ↔ stFinal.rf r = .imm n`).
      3. Preserves exact Perceus RC counts on every surviving heap cell `p < stFinal.heap.length`:
         `heapRc stOrig.heap (shiftUp bp (shiftUp tp p)) = heapRc stFinal.heap p`.
      4. Preserves heap acyclicity (`HeapAcyclic stOrig.heap ∧ HeapAcyclic stFinal.heap`). -/
theorem match_tag_unbox_and_tuple_scalarize_sound
    {scrR tagR payR tupR : Reg} {fRegs : List Reg}
    {bp tp : Ptr} {liveTag liveTup : Bool}
    {tag : TagId} {pay : Val} {payIsRc : Bool}
    {fields : List Val} {rcMask : List Bool}
    {stOrig stMid stFinal : State}
    (hj : StateRelJoint scrR tagR payR tupR fRegs bp tp liveTag liveTup
            tag pay payIsRc fields rcMask stOrig stMid stFinal) :
    stOrig.heap.length = stFinal.heap.length + 2 ∧
    (∀ r : Reg, isOtherRegTag scrR tagR payR r = true → isOtherRegTuple tupR fRegs r = true →
      stOrig.rf r = ((stFinal.rf r).lift tp).lift bp ∧
      (∀ n : Int, stOrig.rf r = .imm n ↔ stFinal.rf r = .imm n)) ∧
    (∀ p : Ptr, p < stFinal.heap.length →
      heapRc stOrig.heap (shiftUp bp (shiftUp tp p)) = heapRc stFinal.heap p) ∧
    (HeapAcyclic stOrig.heap ∧ HeapAcyclic stFinal.heap) := by
  have hlen1 := hj.relTag.hr.len_eq
  have hlen2 := hj.relTuple.hr.len_eq
  refine ⟨by omega, ?_, ?_, ⟨hj.relTag.hr.acyc_B, hj.relTuple.hr.acyc_S⟩⟩
  · intro r hTag hTup
    have ⟨h1, h2, h3⟩ := isOtherRegTag_iff.mp hTag
    have ⟨h4, h5⟩ := isOtherRegTuple_iff.mp hTup
    have hEq1 := hj.relTag.rf_rel r h1 h2 h3
    have hEq2 := hj.relTuple.rf_rel r h4 h5
    have hComp : stOrig.rf r = ((stFinal.rf r).lift tp).lift bp := by rw [hEq1, hEq2]
    refine ⟨hComp, ?_⟩
    intro n
    rw [hComp]
    cases stFinal.rf r with
    | imm m => simp [Val.lift]
    | ptr q => simp [Val.lift]
  · intro p hp
    have hpMid : shiftUp tp p < stMid.heap.length := by
      rw [hlen2]; exact shiftUp_lt_succ hp
    unfold heapRc
    rw [hj.relTag.hr.at_rest (shiftUp tp p) hpMid]
    rw [hj.relTuple.hr.at_rest p hp]
    cases stFinal.heap[p]? <;> rfl

/-- End-to-End Two-Pass Pipeline Theorem (`two_pass_unbox_then_scalarize_sound`):
    Directly composes `unbox_match_scrutinee_sound` (Pass A) and
    `scalarize_short_lived_tuple_sound` (Pass B) on an executable program where a
    non-escaping boxed scrutinee is unboxed and a short-lived tuple is scalarized. -/
theorem two_pass_unbox_then_scalarize_sound
    (scrR tagR payR srcPayR tupR : Reg) (fRegs srcFields : List Reg)
    (schema : UnionSchema) (tag : TagId) (payIsRc : Bool) (rcMask : List Bool)
    (body : List Stmt) (liveTagOut liveTupOut : Bool) (st0 : State)
    (hacyc : HeapAcyclic st0.heap)
    (hbounds : ∀ r : Reg, ValPtsLt (st0.rf r) st0.heap.length)
    (hpol : schema.tagIsRc tag = payIsRc)
    (hneqTP : tagR ≠ payR)
    (hsrcOther : isOtherRegTag scrR tagR payR srcPayR = true)
    (hanTag : analyzeUnboxStmts scrR tagR payR (Stmt.allocTuple tupR srcFields rcMask :: body) true = some liveTagOut)
    (hlenF : fRegs.length = srcFields.length)
    (hndF : NoDupRegs fRegs)
    (hdisjF : ∀ s ∈ srcFields, s ∉ fRegs)
    (hanTup : analyzeTupleStmts tupR fRegs (unboxStmts scrR tagR payR schema body) true = some liveTupOut) :
    let stOrig  := evalStmts (Stmt.boxTagged scrR tag srcPayR payIsRc :: Stmt.allocTuple tupR srcFields rcMask :: body) st0
    let stInit  := evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0
    let stFinal := evalStmts (emitFieldCopies fRegs srcFields ++ scalarizeTupleStmts tupR fRegs rcMask (unboxStmts scrR tagR payR schema body)) stInit
    stOrig.heap.length = stFinal.heap.length + 2 ∧
    (∀ p : Ptr, p < stFinal.heap.length →
      heapRc stOrig.heap (shiftUp st0.heap.length (shiftUp stInit.heap.length p)) = heapRc stFinal.heap p) := by
  dsimp only
  have hPassA := unbox_match_scrutinee_sound scrR tagR payR srcPayR schema tag payIsRc
    (Stmt.allocTuple tupR srcFields rcMask :: body) liveTagOut st0
    hacyc hbounds hpol hneqTP hsrcOther hanTag
  rcases hPassA with ⟨hRelA, _, _⟩
  have hInitEq :
      evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0 =
      evalStmt (.copyReg payR srcPayR) (evalStmt (.constImm tagR (Int.ofNat tag)) st0) := by
    simp [evalStmts]
  have hMidEq :
      evalStmts (Stmt.constImm tagR (Int.ofNat tag) :: Stmt.copyReg payR srcPayR ::
        unboxStmts scrR tagR payR schema (Stmt.allocTuple tupR srcFields rcMask :: body)) st0 =
      evalStmts (Stmt.allocTuple tupR srcFields rcMask :: unboxStmts scrR tagR payR schema body)
        (evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0) := by
    simp [evalStmts, unboxStmts, unboxStmt]
  rw [hMidEq] at hRelA
  have hInitHeap : (evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0).heap = st0.heap := by
    simp [evalStmts, evalStmt]
  have hInitAcyc : HeapAcyclic (evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0).heap := by
    rw [hInitHeap]; exact hacyc
  have hInitBounds : ∀ r : Reg,
      ValPtsLt ((evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0).rf r)
        (evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0).heap.length := by
    intro r
    rw [hInitHeap]
    simp only [evalStmts, evalStmt]
    by_cases hrp : r = payR
    · subst hrp; rw [RegFile.set_eq]
      have ⟨_, hs2, _⟩ := isOtherRegTag_iff.mp hsrcOther
      rw [RegFile.set_ne _ _ hs2]; exact hbounds srcPayR
    · rw [RegFile.set_ne _ _ hrp]
      by_cases hrt : r = tagR
      · subst hrt; rw [RegFile.set_eq]; trivial
      · rw [RegFile.set_ne _ _ hrt]; exact hbounds r
  have hPassB := scalarize_short_lived_tuple_sound tupR fRegs srcFields rcMask
    (unboxStmts scrR tagR payR schema body) liveTupOut
    (evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0)
    hInitAcyc hInitBounds hlenF hndF hdisjF hanTup
  rcases hPassB with ⟨hRelB, _, _⟩
  have hJoint : StateRelJoint scrR tagR payR tupR fRegs
      st0.heap.length (evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0).heap.length
      liveTagOut liveTupOut tag (st0.rf srcPayR) payIsRc
      (srcFields.map (evalStmts [Stmt.constImm tagR (Int.ofNat tag), Stmt.copyReg payR srcPayR] st0).rf)
      rcMask _ _ _ :=
    { relTag := hRelA, relTuple := hRelB }
  have hRes := match_tag_unbox_and_tuple_scalarize_sound hJoint
  exact ⟨hRes.1, hRes.2.2.1⟩

/-! ============================================================================
    Part 7: Executable Decidable Negative-Control Counterexamples (`¬ ...`),
            Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)
    ============================================================================ -/

/-- Default empty register file for concrete counterexample & witness execution. -/
def emptyRf : RegFile := fun _ => .imm 0

/-- Default empty machine state. -/
def emptyState : State := { rf := emptyRf, heap := [] }

/-- Standard 3-variant union schema:
    - Tag 0: unboxed scalar (`Int`)
    - Tag 1: Perceus RC-managed pointer (`Ptr`)
    - Tag 2: unboxed scalar (`Int`) -/
def stdSchema : UnionSchema :=
  { variants := [
      { tag := 0, payloadKind := .scalar },
      { tag := 1, payloadKind := .rcPtr  },
      { tag := 2, payloadKind := .scalar }
    ] }

/-- Negative Control 1: Tag-confusion with wrong RC policy (`tagIsRc = false` for an RC variant).
    Dropping an unboxed `tag = 1` (`.rcPtr`) payload under a corrupted schema that marks `tag 1`
    as `.scalar` leaks the leaf cell (`heapRc = 1` while live references = `0`), violating `RcBalanced`! -/
theorem neg_ctrl_tag_confusion_wrong_rc_policy :
    ¬ RcBalanced [] emptyRf
        (rcDropTagged [{ rc := 1, obj := .leaf 42 }]
          { variants := [{ tag := 1, payloadKind := .scalar }] }
          (.imm 1) (.ptr 0)) := by
  intro hbal
  have h0 := hbal 0
  simp [rcDropTagged, Val.asTag, UnionSchema.tagIsRc, UnionSchema.lookupVariant,
        lookupVariantList, heapRc, regRefs, heapChildRefs, cellRefs, objRefs] at h0

/-- Negative Control 2: Tag-confusion treating a `.scalar` variant payload as `.rcPtr`.
    No runtime value can simultaneously satisfy `.scalar` and `.rcPtr` typing under `stdSchema`. -/
theorem neg_ctrl_tag_confusion_scalar_as_rc :
    ¬ (∃ v : Val, TagTypedVal stdSchema 0 v ∧ TagTypedVal stdSchema 1 v) := by
  intro ⟨v, h0, h1⟩
  exact tagTypedVal_disjoint_kinds
    (s := stdSchema) (t1 := 0) (t2 := 1)
    (sig1 := { tag := 0, payloadKind := .scalar })
    (sig2 := { tag := 1, payloadKind := .rcPtr })
    rfl rfl rfl rfl h0 h1

/-- Negative Control 3: Duplicate tag in a `UnionSchema` breaks `UnionSchema.wf` (`NoDupTags`),
    shadowing the second variant and causing silent tag confusion. -/
theorem neg_ctrl_duplicate_tag_schema_not_wf :
    ¬ UnionSchema.wf
        { variants := [{ tag := 0, payloadKind := .scalar }, { tag := 0, payloadKind := .rcPtr }] } := by
  intro hwf
  cases hwf with
  | cons _ _ hfresh _ =>
    exact hfresh { tag := 0, payloadKind := .rcPtr } (List.Mem.head _) rfl

/-- Negative Control 4: Missing field `rcDrop` during short-lived tuple scalarization leaks memory.
    Scalarizing a 2-tuple `(imm 7, ptr 0)` with `rcMask = [false, true]` and dropping ONLY the
    scalar field (forgetting `rcDrop` on the unused RC field `ptr 0`) violates `RcBalanced`! -/
theorem neg_ctrl_tuple_missing_field_drop_leaks :
    ¬ RcBalanced [] emptyRf
        (rcDropTupleFields [{ rc := 1, obj := .leaf 99 }] [.imm 7, .ptr 0] [false, false]) := by
  intro hbal
  have h0 := hbal 0
  simp [rcDropTupleFields, heapRc, regRefs, heapChildRefs, cellRefs, objRefs] at h0

/-- Negative Control 5: Double-drop / over-drop of a tuple RC field breaks `NoDanglingRefs`
    (use-after-free when a surviving live register still references cell 0). -/
theorem neg_ctrl_tuple_double_drop_use_after_free :
    ¬ NoDanglingRefs [(10, true)] (emptyRf.set 10 (.ptr 0))
        (rcDropVal [{ rc := 1, obj := .leaf 55 }] (.ptr 0)) := by
  intro hnodang
  have hZero : heapRc (rcDropVal [{ rc := 1, obj := .leaf 55 }] (.ptr 0)) 0 = 0 := by
    simp [rcDropVal, rcDropValFuel, heapRc]
  have ⟨hreg, _⟩ := hnodang 0 hZero
  have hOne : regRefs [(10, true)] (emptyRf.set 10 (.ptr 0)) 0 = 1 := by
    simp [regRefs, RegFile.set, valRefs]
  omega

/-- Negative Control 6: Escaping tuple (`rcDup tupR`) is strictly rejected by `analyzeTupleStmts`
    (returns `none`), and bypassing the check breaks heap RC equality! -/
theorem neg_ctrl_tuple_escape_dup_rejected :
    analyzeTupleStmts 5 [20, 21] [.rcDup 5, .rcDrop 5] true = none ∧
    heapRc (evalStmts (Stmt.allocTuple 5 [1, 2] [false, true] :: [.rcDup 5, .rcDrop 5])
              { rf := (emptyRf.set 1 (.imm 7)).set 2 (.ptr 0),
                heap := [{ rc := 1, obj := .leaf 11 }] }).heap 0 ≠
    heapRc (evalStmts (emitFieldCopies [20, 21] [1, 2] ++
                scalarizeTupleStmts 5 [20, 21] [false, true] [.rcDup 5, .rcDrop 5])
              { rf := (emptyRf.set 1 (.imm 7)).set 2 (.ptr 0),
                heap := [{ rc := 1, obj := .leaf 11 }] }).heap 0 := by
  simp [analyzeTupleStmts, analyzeTupleStmt, isOtherRegTuple,
        evalStmts, evalStmt, emitFieldCopies, scalarizeTupleStmts, scalarizeTupleStmt,
        emitFieldDrops, allocTuple, rcDupVal, rcDupPtr, rcDropVal, rcDropValFuel,
        heapRc, RegFile.set, emptyRf]

/-- Negative Control 7: Escaping match scrutinee (`rcDup scrR`) is strictly rejected by
    `analyzeUnboxStmts` (returns `none`), and bypassing the check breaks heap RC equality! -/
theorem neg_ctrl_scrutinee_escape_dup_rejected :
    analyzeUnboxStmts 5 20 21 [.rcDup 5, .rcDrop 5] true = none ∧
    heapRc (evalStmts (Stmt.boxTagged 5 1 1 true :: [.rcDup 5, .rcDrop 5])
              { rf := emptyRf.set 1 (.ptr 0),
                heap := [{ rc := 1, obj := .leaf 11 }] }).heap 0 ≠
    heapRc (evalStmts (Stmt.constImm 20 1 :: Stmt.copyReg 21 1 ::
                unboxStmts 5 20 21 stdSchema [.rcDup 5, .rcDrop 5])
              { rf := emptyRf.set 1 (.ptr 0),
                heap := [{ rc := 1, obj := .leaf 11 }] }).heap 0 := by
  simp [analyzeUnboxStmts, analyzeUnboxStmt, isOtherRegTag,
        evalStmts, evalStmt, unboxStmts, unboxStmt, allocTagged,
        rcDupVal, rcDupPtr, rcDropVal, rcDropValFuel, rcDropTagged,
        Val.asTag, UnionSchema.tagIsRc, UnionSchema.lookupVariant, lookupVariantList,
        stdSchema, heapRc, RegFile.set, emptyRf]

/-- Negative Control 8: Out-of-bounds tuple projection (`idx = 2` on a 2-tuple `[20, 21]`)
    is strictly rejected by `analyzeTupleStmts`. -/
theorem neg_ctrl_oob_tuple_proj_rejected :
    analyzeTupleStmts 5 [20, 21] [.projTuple 3 5 2, .rcDrop 5] true = none := by
  simp [analyzeTupleStmts, analyzeTupleStmt, isOtherRegTuple]

/-! ### Positive Kernel-Checked End-to-End Execution Witnesses -/

/-- Positive Witness 1: Unboxed match-scrutinee tag dispatch over `stdSchema` on `tag = 1`
    (`.rcPtr` payload): analyzer accepts, boxed vs unboxed produce identical output in `r 10`,
    1 fewer heap cell is allocated, and the leaf RC drops cleanly from `1` to `0`. -/
theorem pos_witness_unboxed_match_rc_balanced :
    let body : List Stmt := [
      .matchTag 5
        [(0, [.constImm 10 100]),
         (1, [.loadPay 6 5, .constImm 10 200]),
         (2, [.constImm 10 300])]
        [.constImm 10 999],
      .rcDrop 5
    ]
    let st0 : State := { rf := emptyRf.set 1 (.ptr 0), heap := [{ rc := 1, obj := .leaf 77 }] }
    let stB := evalStmts (Stmt.boxTagged 5 1 1 true :: body) st0
    let stS := evalStmts (Stmt.constImm 20 1 :: Stmt.copyReg 21 1 :: unboxStmts 5 20 21 stdSchema body) st0
    analyzeUnboxStmts 5 20 21 body true = some false ∧
    stB.rf 10 = .imm 200 ∧
    stS.rf 10 = .imm 200 ∧
    stB.heap.length = 2 ∧
    stS.heap.length = 1 ∧
    heapRc stB.heap 0 = 0 ∧
    heapRc stS.heap 0 = 0 := by
  simp [analyzeUnboxStmts, analyzeUnboxStmt, analyzeUnboxArms, isOtherRegTag,
        evalStmts, evalStmt, evalArms, unboxStmts, unboxStmt, unboxArms,
        allocTagged, heapLoadTag, heapLoadPay, rcDropVal, rcDropValFuel, rcDropTagged,
        Val.asTag, UnionSchema.tagIsRc, UnionSchema.lookupVariant, lookupVariantList,
        stdSchema, heapRc, RegFile.set]

/-- Positive Witness 2: Short-lived 3-tuple `(imm 10, ptr 0, ptr 1)` with `rcMask = [false, true, true]`,
    projecting field 0 and ignoring RC field 2, then dropping the tuple: analyzer accepts,
    1 fewer heap cell is allocated, and BOTH RC fields drop cleanly to `rc = 0`. -/
theorem pos_witness_short_lived_tuple_scalarized_rc_balanced :
    let body : List Stmt := [
      .projTuple 10 5 0,
      .constImm 11 32,
      .addImm 12 10 11,
      .rcDrop 5
    ]
    let st0 : State := {
      rf := ((emptyRf.set 1 (.imm 10)).set 2 (.ptr 0)).set 3 (.ptr 1),
      heap := [{ rc := 1, obj := .leaf 100 }, { rc := 1, obj := .leaf 200 }]
    }
    let stB := evalStmts (Stmt.allocTuple 5 [1, 2, 3] [false, true, true] :: body) st0
    let stS := evalStmts (emitFieldCopies [20, 21, 22] [1, 2, 3] ++ scalarizeTupleStmts 5 [20, 21, 22] [false, true, true] body) st0
    analyzeTupleStmts 5 [20, 21, 22] body true = some false ∧
    stB.rf 12 = .imm 42 ∧
    stS.rf 12 = .imm 42 ∧
    stB.heap.length = 3 ∧
    stS.heap.length = 2 ∧
    heapRc stB.heap 0 = 0 ∧ heapRc stS.heap 0 = 0 ∧
    heapRc stB.heap 1 = 0 ∧ heapRc stS.heap 1 = 0 := by
  simp [analyzeTupleStmts, analyzeTupleStmt, isOtherRegTuple,
        evalStmts, evalStmt, emitFieldCopies, scalarizeTupleStmts, scalarizeTupleStmt,
        emitFieldDrops, allocTuple, heapProjTuple, rcDropVal, rcDropValFuel,
        rcDropValFuel.rcDropTupleFieldsFuel, Val.asInt, heapRc, RegFile.set]

/-- Positive Witness 3: Joint two-pass optimization (unboxed match scrutinee + short-lived
    tuple scalarization) in a single program: eliminates 2 heap boxes (`heap.length: 4 → 2`),
    matches exact result `r 15 = 55`, and leaves every leaf cell at `rc = 0`. -/
theorem pos_witness_combined_unbox_match_and_tuple_sroa :
    let body : List Stmt := [
      .matchTag 5
        [(0, [.constImm 15 0]),
         (1, [.projTuple 13 6 0, .constImm 14 45, .addImm 15 13 14])]
        [.constImm 15 (-1)],
      .rcDrop 6,
      .rcDrop 5
    ]
    let st0 : State := {
      rf := ((emptyRf.set 1 (.ptr 0)).set 2 (.imm 10)).set 3 (.ptr 1),
      heap := [{ rc := 1, obj := .leaf 1 }, { rc := 1, obj := .leaf 2 }]
    }
    let stOrig := evalStmts (Stmt.boxTagged 5 1 1 true :: Stmt.allocTuple 6 [2, 3] [false, true] :: body) st0
    let stInit := evalStmts [Stmt.constImm 20 1, Stmt.copyReg 21 1] st0
    let stFinal := evalStmts
      (emitFieldCopies [30, 31] [2, 3] ++
        scalarizeTupleStmts 6 [30, 31] [false, true] (unboxStmts 5 20 21 stdSchema body)) stInit
    stOrig.rf 15 = .imm 55 ∧
    stFinal.rf 15 = .imm 55 ∧
    stOrig.heap.length = 4 ∧
    stFinal.heap.length = 2 ∧
    heapRc stOrig.heap 0 = 0 ∧ heapRc stFinal.heap 0 = 0 ∧
    heapRc stOrig.heap 1 = 0 ∧ heapRc stFinal.heap 1 = 0 := by
  simp [evalStmts, evalStmt, evalArms, emitFieldCopies, unboxStmts, unboxStmt, unboxArms,
        scalarizeTupleStmts, scalarizeTupleStmt, scalarizeTupleArms, emitFieldDrops,
        allocTagged, allocTuple, heapLoadTag, heapProjTuple,
        rcDropVal, rcDropValFuel, rcDropValFuel.rcDropTupleFieldsFuel, rcDropTagged,
        Val.asTag, Val.asInt, UnionSchema.tagIsRc, UnionSchema.lookupVariant, lookupVariantList,
        stdSchema, heapRc, RegFile.set]

end ZedVerify.MatchTagUnboxTupleSound

-- Zero-Trust Axiom Audit (`#guard_msgs` verifies only standard Lean core axioms, zero `sorryAx`)

/--
info: 'ZedVerify.MatchTagUnboxTupleSound.dispatchTag_zero_tag_confusion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatchTagUnboxTupleSound.dispatchTag_zero_tag_confusion

/--
info: 'ZedVerify.MatchTagUnboxTupleSound.rcBalanced_implies_noDanglingRefs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatchTagUnboxTupleSound.rcBalanced_implies_noDanglingRefs

/--
info: 'ZedVerify.MatchTagUnboxTupleSound.allocTagged_ownership_transfer_preserves_rcBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatchTagUnboxTupleSound.allocTagged_ownership_transfer_preserves_rcBalanced

/--
info: 'ZedVerify.MatchTagUnboxTupleSound.allocTuple_ownership_transfer_preserves_rcBalanced' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatchTagUnboxTupleSound.allocTuple_ownership_transfer_preserves_rcBalanced

/--
info: 'ZedVerify.MatchTagUnboxTupleSound.execStmts_iff_evalStmts' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatchTagUnboxTupleSound.execStmts_iff_evalStmts

/--
info: 'ZedVerify.MatchTagUnboxTupleSound.unbox_match_scrutinee_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatchTagUnboxTupleSound.unbox_match_scrutinee_sound

/--
info: 'ZedVerify.MatchTagUnboxTupleSound.scalarize_short_lived_tuple_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatchTagUnboxTupleSound.scalarize_short_lived_tuple_sound

/--
info: 'ZedVerify.MatchTagUnboxTupleSound.match_tag_unbox_and_tuple_scalarize_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatchTagUnboxTupleSound.match_tag_unbox_and_tuple_scalarize_sound

/--
info: 'ZedVerify.MatchTagUnboxTupleSound.two_pass_unbox_then_scalarize_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MatchTagUnboxTupleSound.two_pass_unbox_then_scalarize_sound
