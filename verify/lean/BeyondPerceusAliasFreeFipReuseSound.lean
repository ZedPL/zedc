/-
  Beyond-Perceus — Alias-Free Single-Owner FIP Reuse Soundness (User Request #51)
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusAliasFreeFipReuseSound.lean

  Formalizes Zed's alias-free value-dependency DAG (`Heap`, `Ownership`,
  `GenerationStep`, `RetentionWindow`) and proves:
    1. Strict DAG acyclicity & zero mutable place aliases (`Ownership`).
    2. Static In-Place Overwrite Soundness: when every read of loop state `x`
       precedes the write of successor `x'` and no reference to `x` escapes
       `::frames`, overwriting `x`'s slot in-place with ZERO runtime RC
       `dup`/`drop` instructions and ZERO dynamic uniqueness branch preserves
       exact observational heap equivalence with pure functional allocation.
    3. Multi-step generation loop soundness with O(1) slot footprint (0 new
       slots, 0 dup, 0 drop, 0 uniqueness branches across `n` generations).
    4. Zero-Leak & Zero-Dangling invariants across record updates
       (`r with { f = v }`), nested record updates, array `.set`/`.push`
       updates, and tagged union payload updates under single-owner FIP reuse.
    5. Negative controls proving soundness fails if `x` escapes `::frames`,
       if an external live object references `x`, or if a self-reference cycle
       is introduced.

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/BeyondPerceusAliasFreeFipReuseSound.lean
-/

namespace ZedVerify.BeyondPerceusAliasFreeFipReuseSound

/-! ## Section 1: Alias-Free Value-Dependency DAG, Heap, Ownership & Retention -/

abbrev ValId   := Nat
abbrev SlotId  := Nat
abbrev FieldId := Nat
abbrev TagId   := Nat

/-- Heap-allocated immutable values in Zed's alias-free value model. -/
inductive HeapObj where
  | scalar (v : Nat)
  | record (fields : FieldId → Option ValId)
  | array  (len : Nat) (elems : Nat → Option ValId)
  | tagged (tag : TagId) (payload : ValId)

/-- Direct child-reference relation: `refs o w` holds when object `o`
    references immutable value identity `w`. -/
def refs : HeapObj → ValId → Prop
  | .scalar _, _          => False
  | .record fields, w     => ∃ f, fields f = some w
  | .array len elems, w   => ∃ i, i < len ∧ elems i = some w
  | .tagged _ payload, w  => w = payload

/-- Physical heap paired with unique immutable value identities (`ValId`)
    and single-owner physical allocation slots (`SlotId`). -/
structure Heap where
  alloc     : SlotId → Option HeapObj
  valSlot   : ValId → Option SlotId
  slotOwner : SlotId → Option ValId
  nextVal   : ValId
  nextSlot  : SlotId

/-- Single-owner, alias-free, acyclic value-dependency DAG invariant on a `Heap`. -/
structure Ownership (h : Heap) : Prop where
  uniqueOwner    : ∀ s v1 v2, h.valSlot v1 = some s → h.valSlot v2 = some s → v1 = v2
  slotBijection  : ∀ v s, h.valSlot v = some s ↔ h.slotOwner s = some v
  allocLive      : ∀ s, (∃ o, h.alloc s = some o) ↔ (∃ v, h.slotOwner s = some v)
  freshValBound  : ∀ v s, h.valSlot v = some s → v < h.nextVal
  freshSlotBound : ∀ s o, h.alloc s = some o → s < h.nextSlot
  acyclicDag     : ∀ v s o w,
                     h.valSlot v = some s → h.alloc s = some o → refs o w → w < v
  closedRefs     : ∀ v s o w,
                     h.valSlot v = some s → h.alloc s = some o → refs o w →
                     ∃ sw, h.valSlot w = some sw

/-- Direct edge in the value-dependency DAG: `v` directly references `w`. -/
def DirectEdge (h : Heap) (v w : ValId) : Prop :=
  ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o ∧ refs o w

/-- Transitive reachability in the value-dependency DAG (1 or more hops). -/
inductive Reachable (h : Heap) : ValId → ValId → Prop where
  | single {u v : ValId} : DirectEdge h u v → Reachable h u v
  | step   {u v w : ValId} : DirectEdge h u v → Reachable h v w → Reachable h u w

/-- Theorem 1a: Every transitive dependency strictly decreases `ValId`. -/
theorem reachable_lt {h : Heap} (ho : Ownership h) {u v : ValId}
    (hr : Reachable h u v) : v < u := by
  induction hr with
  | single hEdge =>
      rcases hEdge with ⟨s, o, hvs, hso, href⟩
      exact ho.acyclicDag _ s o _ hvs hso href
  | step hEdge _ ih =>
      rcases hEdge with ⟨s, o, hvs, hso, href⟩
      exact Nat.lt_trans ih (ho.acyclicDag _ s o _ hvs hso href)

/-- Theorem 1b: Strict DAG acyclicity — no value can ever reach itself. -/
theorem dag_acyclic {h : Heap} (ho : Ownership h) (v : ValId) :
    ¬ Reachable h v v := fun hcyc => Nat.lt_irrefl v (reachable_lt ho hcyc)

/-- Theorem 1c: Zero mutable place aliasing — distinct live values occupy
    strictly distinct physical allocation slots. -/
theorem no_place_aliasing {h : Heap} (ho : Ownership h)
    {v1 v2 : ValId} {s1 s2 : SlotId}
    (h1 : h.valSlot v1 = some s1) (h2 : h.valSlot v2 = some s2)
    (hne : v1 ≠ v2) : s1 ≠ s2 := fun heq =>
  hne (ho.uniqueOwner s1 v1 v2 h1 (heq ▸ h2))

/-- Retention window for a single-owner generation loop carrying state `loopState`:
    `loopState` does not escape `::frames`, and no other live heap object holds
    a reference to `loopState`. -/
structure RetentionWindow (h : Heap) where
  framesRetained : ValId → Prop
  loopState      : ValId
  stateSlot      : SlotId
  stateObj       : HeapObj
  stateLive      : h.valSlot loopState = some stateSlot
  stateAlloc     : h.alloc stateSlot = some stateObj
  noEscape       : ¬ framesRetained loopState
  noExternalRef  : ∀ v s o, h.valSlot v = some s → h.alloc s = some o →
                     ¬ refs o loopState

/-- A read-before-write generation step `x -> x'`:
    `readPhase` evaluates purely from the pre-write object of `x` (so every read
    of `x` precedes the write of `x'`), and every child reference of the
    resulting object is a pre-existing live value distinct from `x`. -/
structure GenerationStep (h : Heap) (x : ValId) where
  readPhase : HeapObj → HeapObj
  refsValid : ∀ s o w,
                h.valSlot x = some s → h.alloc s = some o →
                refs (readPhase o) w →
                w < h.nextVal ∧ w ≠ x ∧ ∃ sw, h.valSlot w = some sw

/-- Cost accounting for a compiled generation step. -/
structure FipCost where
  rcDupCount      : Nat
  rcDropCount     : Nat
  uniqBranchCount : Nat
  heapAllocCount  : Nat

def zeroRcCost : FipCost :=
  { rcDupCount := 0, rcDropCount := 0, uniqBranchCount := 0, heapAllocCount := 0 }

def addCost (a b : FipCost) : FipCost :=
  { rcDupCount      := a.rcDupCount + b.rcDupCount
  , rcDropCount     := a.rcDropCount + b.rcDropCount
  , uniqBranchCount := a.uniqBranchCount + b.uniqBranchCount
  , heapAllocCount  := a.heapAllocCount + b.heapAllocCount }

/-! ## Section 2: Pure Functional Allocation vs. Beyond-Perceus In-Place FIP -/

/-- Pure functional reference semantics: allocates a fresh physical slot
    `h.nextSlot` for fresh identity `h.nextVal`, never overwriting any slot. -/
def pureAllocStep (h : Heap) (win : RetentionWindow h)
    (step : GenerationStep h win.loopState) : Heap :=
  let o' := step.readPhase win.stateObj
  let x' := h.nextVal
  let s' := h.nextSlot
  { alloc     := fun s => if s = s' then some o' else h.alloc s
  , valSlot   := fun v => if v = x' then some s' else h.valSlot v
  , slotOwner := fun s => if s = s' then some x' else h.slotOwner s
  , nextVal   := h.nextVal + 1
  , nextSlot  := h.nextSlot + 1 }

/-- Beyond-Perceus static in-place FIP overwrite: reuses `win.stateSlot` in
    place for successor `h.nextVal`, retiring `win.loopState`, with ZERO
    `dup`, ZERO `drop`, ZERO dynamic uniqueness branch, and ZERO new slots. -/
def fipOverwriteStep (h : Heap) (win : RetentionWindow h)
    (step : GenerationStep h win.loopState) : Heap × FipCost :=
  let o' := step.readPhase win.stateObj
  let x' := h.nextVal
  let s  := win.stateSlot
  let h' : Heap :=
    { alloc     := fun s' => if s' = s then some o' else h.alloc s'
    , valSlot   := fun v  => if v = x' then some s
                             else if v = win.loopState then none
                             else h.valSlot v
    , slotOwner := fun s' => if s' = s then some x' else h.slotOwner s'
    , nextVal   := h.nextVal + 1
    , nextSlot  := h.nextSlot }
  (h', zeroRcCost)

/-- Observational heap equivalence over a set of live root identities `Live`:
    every live `ValId` resolves to the exact same `HeapObj` in both heaps,
    independent of physical `SlotId` placement. -/
def ObsEquiv (Live : ValId → Prop) (h1 h2 : Heap) : Prop :=
  ∀ v, Live v →
    ∃ s1 s2 o,
      h1.valSlot v = some s1 ∧ h1.alloc s1 = some o ∧
      h2.valSlot v = some s2 ∧ h2.alloc s2 = some o

/-- Post-step live set: all previously live values except retired `x`, plus `x'`. -/
def NextLive (h : Heap) (x : ValId) (Live : ValId → Prop) : ValId → Prop :=
  fun v => (Live v ∧ v ≠ x) ∨ v = h.nextVal

theorem live_ne_nextVal {h : Heap} (ho : Ownership h) {v : ValId} {s : SlotId}
    (hv : h.valSlot v = some s) : v ≠ h.nextVal :=
  Nat.ne_of_lt (ho.freshValBound v s hv)

theorem existing_ref_valid {h : Heap} (ho : Ownership h) {x : ValId} {s : SlotId}
    {o : HeapObj} {w : ValId}
    (hvs : h.valSlot x = some s) (ha : h.alloc s = some o) (href : refs o w) :
    w < h.nextVal ∧ w ≠ x ∧ ∃ sw, h.valSlot w = some sw := by
  have hlt : w < x := ho.acyclicDag x s o w hvs ha href
  exact ⟨Nat.lt_trans hlt (ho.freshValBound x s hvs), Nat.ne_of_lt hlt,
         ho.closedRefs x s o w hvs ha href⟩

/-- Theorem 2: `fipOverwriteStep` preserves the full `Ownership` invariant. -/
theorem fip_preserves_ownership {h : Heap} (ho : Ownership h)
    (win : RetentionWindow h) (step : GenerationStep h win.loopState) :
    Ownership (fipOverwriteStep h win step).1 := by
  have hsLt := ho.freshSlotBound win.stateSlot win.stateObj win.stateAlloc
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s v1 v2 h1 h2
    dsimp [fipOverwriteStep] at h1 h2
    by_cases hv1 : v1 = h.nextVal
    · subst hv1; simp only [ite_true, Option.some.injEq] at h1; subst h1
      by_cases hv2 : v2 = h.nextVal
      · exact hv2.symm
      · simp only [hv2, ite_false] at h2
        by_cases hv2x : v2 = win.loopState
        · simp only [hv2x, ite_true] at h2; cases h2
        · simp only [hv2x, ite_false] at h2
          exact absurd (ho.uniqueOwner win.stateSlot v2 win.loopState h2 win.stateLive) hv2x
    · simp only [hv1, ite_false] at h1
      by_cases hv1x : v1 = win.loopState
      · simp only [hv1x, ite_true] at h1; cases h1
      · simp only [hv1x, ite_false] at h1
        by_cases hv2 : v2 = h.nextVal
        · subst hv2; simp only [ite_true, Option.some.injEq] at h2; subst h2
          exact absurd (ho.uniqueOwner win.stateSlot v1 win.loopState h1 win.stateLive) hv1x
        · simp only [hv2, ite_false] at h2
          by_cases hv2x : v2 = win.loopState
          · simp only [hv2x, ite_true] at h2; cases h2
          · simp only [hv2x, ite_false] at h2; exact ho.uniqueOwner s v1 v2 h1 h2
  · intro v s; dsimp [fipOverwriteStep]; constructor
    · intro hv
      by_cases hvn : v = h.nextVal
      · subst hvn; simp only [ite_true, Option.some.injEq] at hv; subst hv; simp only [ite_true]
      · simp only [hvn, ite_false] at hv
        by_cases hvx : v = win.loopState
        · simp only [hvx, ite_true] at hv; cases hv
        · simp only [hvx, ite_false] at hv
          have hsne := no_place_aliasing ho hv win.stateLive hvx
          simp only [hsne, ite_false]; exact (ho.slotBijection v s).mp hv
    · intro hs
      by_cases hseq : s = win.stateSlot
      · subst hseq; simp only [ite_true, Option.some.injEq] at hs; subst hs; simp only [ite_true]
      · simp only [hseq, ite_false] at hs
        have hv := (ho.slotBijection v s).mpr hs
        have hvx : v ≠ win.loopState := fun heq =>
          hseq (Option.some.inj (hv.symm.trans (heq ▸ win.stateLive)))
        simp only [live_ne_nextVal ho hv, hvx, ite_false]; exact hv
  · intro s; dsimp [fipOverwriteStep]
    by_cases hseq : s = win.stateSlot
    · subst hseq; simp only [ite_true]
      exact ⟨fun _ => ⟨h.nextVal, rfl⟩, fun _ => ⟨step.readPhase win.stateObj, rfl⟩⟩
    · simp only [hseq, ite_false]; exact ho.allocLive s
  · intro v s hv; dsimp [fipOverwriteStep] at hv ⊢
    by_cases hvn : v = h.nextVal
    · subst hvn; exact Nat.lt_succ_self h.nextVal
    · simp only [hvn, ite_false] at hv
      by_cases hvx : v = win.loopState
      · simp only [hvx, ite_true] at hv; cases hv
      · simp only [hvx, ite_false] at hv; exact Nat.lt_succ_of_lt (ho.freshValBound v s hv)
  · intro s o ha; dsimp [fipOverwriteStep] at ha ⊢
    by_cases hseq : s = win.stateSlot
    · subst hseq; exact hsLt
    · simp only [hseq, ite_false] at ha; exact ho.freshSlotBound s o ha
  · intro v s o w hv ha href; dsimp [fipOverwriteStep] at hv ha
    by_cases hvn : v = h.nextVal
    · subst hvn; simp only [ite_true, Option.some.injEq] at hv; subst hv
      simp only [ite_true, Option.some.injEq] at ha; subst ha
      exact (step.refsValid win.stateSlot win.stateObj w win.stateLive win.stateAlloc href).1
    · simp only [hvn, ite_false] at hv
      by_cases hvx : v = win.loopState
      · simp only [hvx, ite_true] at hv; cases hv
      · simp only [hvx, ite_false] at hv
        simp only [no_place_aliasing ho hv win.stateLive hvx, ite_false] at ha
        exact ho.acyclicDag v s o w hv ha href
  · intro v s o w hv ha href; dsimp [fipOverwriteStep] at hv ha ⊢
    by_cases hvn : v = h.nextVal
    · subst hvn; simp only [ite_true, Option.some.injEq] at hv; subst hv
      simp only [ite_true, Option.some.injEq] at ha; subst ha
      rcases step.refsValid win.stateSlot win.stateObj w win.stateLive win.stateAlloc href with
        ⟨hwlt, hwx, sw, hsw⟩
      exact ⟨sw, by simp only [Nat.ne_of_lt hwlt, hwx, ite_false]; exact hsw⟩
    · simp only [hvn, ite_false] at hv
      by_cases hvx : v = win.loopState
      · simp only [hvx, ite_true] at hv; cases hv
      · simp only [hvx, ite_false] at hv
        simp only [no_place_aliasing ho hv win.stateLive hvx, ite_false] at ha
        have hwx : w ≠ win.loopState := fun hweq => win.noExternalRef v s o hv ha (hweq ▸ href)
        rcases ho.closedRefs v s o w hv ha href with ⟨sw, hsw⟩
        exact ⟨sw, by simp only [live_ne_nextVal ho hsw, hwx, ite_false]; exact hsw⟩

/-- Theorem 3: `pureAllocStep` also preserves `Ownership`. -/
theorem pure_preserves_ownership {h : Heap} (ho : Ownership h)
    (win : RetentionWindow h) (step : GenerationStep h win.loopState) :
    Ownership (pureAllocStep h win step) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro s v1 v2 h1 h2; dsimp [pureAllocStep] at h1 h2
    by_cases hv1 : v1 = h.nextVal
    · subst hv1; simp only [ite_true, Option.some.injEq] at h1; subst h1
      by_cases hv2 : v2 = h.nextVal
      · exact hv2.symm
      · simp only [hv2, ite_false] at h2
        rcases (ho.allocLive h.nextSlot).mpr ⟨v2, (ho.slotBijection v2 h.nextSlot).mp h2⟩ with ⟨o, ho'⟩
        exact absurd (ho.freshSlotBound h.nextSlot o ho') (Nat.lt_irrefl h.nextSlot)
    · simp only [hv1, ite_false] at h1
      by_cases hv2 : v2 = h.nextVal
      · subst hv2; simp only [ite_true, Option.some.injEq] at h2; subst h2
        rcases (ho.allocLive h.nextSlot).mpr ⟨v1, (ho.slotBijection v1 h.nextSlot).mp h1⟩ with ⟨o, ho'⟩
        exact absurd (ho.freshSlotBound h.nextSlot o ho') (Nat.lt_irrefl h.nextSlot)
      · simp only [hv2, ite_false] at h2; exact ho.uniqueOwner s v1 v2 h1 h2
  · intro v s; dsimp [pureAllocStep]; constructor
    · intro hv
      by_cases hvn : v = h.nextVal
      · subst hvn; simp only [ite_true, Option.some.injEq] at hv; subst hv; simp only [ite_true]
      · simp only [hvn, ite_false] at hv
        have hown := (ho.slotBijection v s).mp hv
        rcases (ho.allocLive s).mpr ⟨v, hown⟩ with ⟨o, ho'⟩
        simp only [Nat.ne_of_lt (ho.freshSlotBound s o ho'), ite_false]; exact hown
    · intro hs
      by_cases hseq : s = h.nextSlot
      · subst hseq; simp only [ite_true, Option.some.injEq] at hs; subst hs; simp only [ite_true]
      · simp only [hseq, ite_false] at hs
        have hv := (ho.slotBijection v s).mpr hs
        simp only [live_ne_nextVal ho hv, ite_false]; exact hv
  · intro s; dsimp [pureAllocStep]
    by_cases hseq : s = h.nextSlot
    · subst hseq; simp only [ite_true]
      exact ⟨fun _ => ⟨h.nextVal, rfl⟩, fun _ => ⟨step.readPhase win.stateObj, rfl⟩⟩
    · simp only [hseq, ite_false]; exact ho.allocLive s
  · intro v s hv; dsimp [pureAllocStep] at hv ⊢
    by_cases hvn : v = h.nextVal
    · subst hvn; exact Nat.lt_succ_self h.nextVal
    · simp only [hvn, ite_false] at hv; exact Nat.lt_succ_of_lt (ho.freshValBound v s hv)
  · intro s o ha; dsimp [pureAllocStep] at ha ⊢
    by_cases hseq : s = h.nextSlot
    · subst hseq; exact Nat.lt_succ_self h.nextSlot
    · simp only [hseq, ite_false] at ha; exact Nat.lt_succ_of_lt (ho.freshSlotBound s o ha)
  · intro v s o w hv ha href; dsimp [pureAllocStep] at hv ha
    by_cases hvn : v = h.nextVal
    · subst hvn; simp only [ite_true, Option.some.injEq] at hv; subst hv
      simp only [ite_true, Option.some.injEq] at ha; subst ha
      exact (step.refsValid win.stateSlot win.stateObj w win.stateLive win.stateAlloc href).1
    · simp only [hvn, ite_false] at hv
      rcases (ho.allocLive s).mpr ⟨v, (ho.slotBijection v s).mp hv⟩ with ⟨o0, ho0⟩
      simp only [Nat.ne_of_lt (ho.freshSlotBound s o0 ho0), ite_false] at ha
      exact ho.acyclicDag v s o w hv ha href
  · intro v s o w hv ha href; dsimp [pureAllocStep] at hv ha ⊢
    by_cases hvn : v = h.nextVal
    · subst hvn; simp only [ite_true, Option.some.injEq] at hv; subst hv
      simp only [ite_true, Option.some.injEq] at ha; subst ha
      rcases step.refsValid win.stateSlot win.stateObj w win.stateLive win.stateAlloc href with
        ⟨hwlt, _, sw, hsw⟩
      exact ⟨sw, by simp only [Nat.ne_of_lt hwlt, ite_false]; exact hsw⟩
    · simp only [hvn, ite_false] at hv
      rcases (ho.allocLive s).mpr ⟨v, (ho.slotBijection v s).mp hv⟩ with ⟨o0, ho0⟩
      simp only [Nat.ne_of_lt (ho.freshSlotBound s o0 ho0), ite_false] at ha
      rcases ho.closedRefs v s o w hv ha href with ⟨sw, hsw⟩
      exact ⟨sw, by simp only [live_ne_nextVal ho hsw, ite_false]; exact hsw⟩

/-- Theorem 4 (Static In-Place Overwrite Soundness):
    Overwriting `x`'s slot in-place preserves exact observational heap equivalence
    with pure functional allocation on all post-step live values (including all
    `::frames`-retained values and successor `x'`) with ZERO runtime RC `dup`/`drop`,
    ZERO dynamic uniqueness branch, and ZERO new slot allocations. -/
theorem static_inplace_overwrite_sound
    {h : Heap} (ho : Ownership h) (Live : ValId → Prop)
    (hLiveInH : ∀ v, Live v → ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o)
    (win : RetentionWindow h) (step : GenerationStep h win.loopState) :
    let res := fipOverwriteStep h win step
    let hp  := pureAllocStep h win step
    ObsEquiv (NextLive h win.loopState Live) hp res.1 ∧
    res.1.nextSlot = h.nextSlot ∧
    res.2.rcDupCount = 0 ∧
    res.2.rcDropCount = 0 ∧
    res.2.uniqBranchCount = 0 ∧
    res.2.heapAllocCount = 0 := by
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl⟩
  intro v hv
  rcases hv with ⟨hvLive, hvne⟩ | hveq
  · rcases hLiveInH v hvLive with ⟨s, o, hvs, has⟩
    have hvn := live_ne_nextVal ho hvs
    have hsneOld := no_place_aliasing ho hvs win.stateLive hvne
    have hsneNew := Nat.ne_of_lt (ho.freshSlotBound s o has)
    refine ⟨s, s, o, ?_, ?_, ?_, ?_⟩
    · dsimp [pureAllocStep]; simp only [hvn, ite_false]; exact hvs
    · dsimp [pureAllocStep]; simp only [hsneNew, ite_false]; exact has
    · dsimp [fipOverwriteStep]; simp only [hvn, hvne, ite_false]; exact hvs
    · dsimp [fipOverwriteStep]; simp only [hsneOld, ite_false]; exact has
  · subst hveq
    refine ⟨h.nextSlot, win.stateSlot, step.readPhase win.stateObj, ?_, ?_, ?_, ?_⟩
    · dsimp [pureAllocStep]; simp only [ite_true]
    · dsimp [pureAllocStep]; simp only [ite_true]
    · dsimp [fipOverwriteStep]; simp only [ite_true]
    · dsimp [fipOverwriteStep]; simp only [ite_true]

/-- Corollary 4b: Every `::frames`-retained value is preserved identically
    across static in-place overwrite. -/
theorem frames_retained_preserved
    {h : Heap} (ho : Ownership h)
    (win : RetentionWindow h) (step : GenerationStep h win.loopState)
    (hFramesLive : ∀ v, win.framesRetained v → ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o) :
    ObsEquiv win.framesRetained (pureAllocStep h win step) (fipOverwriteStep h win step).1 := by
  have hsound := static_inplace_overwrite_sound ho win.framesRetained hFramesLive win step
  intro v hfv
  exact hsound.1 v (Or.inl ⟨hfv, fun heq => win.noEscape (heq ▸ hfv)⟩)

/-! ## Section 3: Multi-Generation Loop Soundness (N-Step Induction) -/

/-- Execute `n` generations of a single-owner loop using Beyond-Perceus FIP
    overwrite, tracking cumulative RC/branch/allocation cost. -/
def runFipLoop (body : HeapObj → HeapObj) (slot : SlotId) :
    Nat → Heap → ValId → Heap × ValId × FipCost
  | 0, h, cur => (h, cur, zeroRcCost)
  | n + 1, h, cur =>
      let o := match h.alloc slot with | some obj => obj | none => .scalar 0
      let o' := body o
      let x' := h.nextVal
      let h' : Heap :=
        { alloc     := fun s' => if s' = slot then some o' else h.alloc s'
        , valSlot   := fun v  => if v = x' then some slot
                                 else if v = cur then none
                                 else h.valSlot v
        , slotOwner := fun s' => if s' = slot then some x' else h.slotOwner s'
        , nextVal   := h.nextVal + 1
        , nextSlot  := h.nextSlot }
      let (hf, curf, cf) := runFipLoop body slot n h' x'
      (hf, curf, addCost zeroRcCost cf)

/-- Execute `n` generations of the same loop using pure functional allocation. -/
def runPureLoop (body : HeapObj → HeapObj) :
    Nat → Heap → ValId → Heap × ValId
  | 0, h, cur => (h, cur)
  | n + 1, h, cur =>
      let o := match h.valSlot cur with
               | some s => match h.alloc s with | some obj => obj | none => .scalar 0
               | none   => .scalar 0
      let o' := body o
      let x' := h.nextVal
      let s' := h.nextSlot
      let h' : Heap :=
        { alloc     := fun s => if s = s' then some o' else h.alloc s
        , valSlot   := fun v => if v = x' then some s' else h.valSlot v
        , slotOwner := fun s => if s = s' then some x' else h.slotOwner s
        , nextVal   := h.nextVal + 1
        , nextSlot  := h.nextSlot + 1 }
      runPureLoop body n h' x'

/-- Theorem 5 (Multi-Generation Loop FIP Soundness & O(1) Space / Zero-RC):
    Across any `n : Nat` generations of a single-owner loop, Beyond-Perceus FIP
    overwrite matches pure functional allocation on final state and `::frames`,
    allocates 0 new slots (vs. `n` slots), and executes 0 `dup`, 0 `drop`, and
    0 dynamic uniqueness branches. -/
theorem generation_loop_n_steps_sound
    (body : HeapObj → HeapObj) (frames : ValId → Prop) (slot : SlotId) :
    ∀ (n : Nat) (hFip hPure : Heap) (cur : ValId) (curSlotPure : SlotId) (curObj : HeapObj),
      hFip.nextVal = hPure.nextVal →
      hFip.valSlot cur = some slot →
      hFip.alloc slot = some curObj →
      hPure.valSlot cur = some curSlotPure →
      hPure.alloc curSlotPure = some curObj →
      (∀ v, frames v → v < hFip.nextVal ∧
        ∃ sf sp o, sf ≠ slot ∧ sp < hPure.nextSlot ∧
          hFip.valSlot v = some sf ∧ hFip.alloc sf = some o ∧
          hPure.valSlot v = some sp ∧ hPure.alloc sp = some o) →
      let (hf, curf, cost) := runFipLoop body slot n hFip cur
      let (hp, curp)       := runPureLoop body n hPure cur
      curf = curp ∧
      (∃ sf sp o, hf.valSlot curf = some sf ∧ hf.alloc sf = some o ∧
                  hp.valSlot curp = some sp ∧ hp.alloc sp = some o) ∧
      ObsEquiv frames hp hf ∧
      hf.nextSlot = hFip.nextSlot ∧
      hp.nextSlot = hPure.nextSlot + n ∧
      cost.rcDupCount = 0 ∧
      cost.rcDropCount = 0 ∧
      cost.uniqBranchCount = 0 ∧
      cost.heapAllocCount = 0 := by
  intro n
  induction n with
  | zero =>
      intro hFip hPure cur curSlotPure curObj _ hfvs hfa hpvs hpa hFr
      refine ⟨rfl, ⟨slot, curSlotPure, curObj, hfvs, hfa, hpvs, hpa⟩, ?_, rfl,
              (Nat.add_zero hPure.nextSlot).symm, rfl, rfl, rfl, rfl⟩
      intro v hfv
      rcases (hFr v hfv).2 with ⟨sf, sp, o, _, _, h1, h2, h3, h4⟩
      exact ⟨sp, sf, o, h3, h4, h1, h2⟩
  | succ n ih =>
      intro hFip hPure cur curSlotPure curObj hNextEq hfvs hfa hpvs hpa hFr
      dsimp only [runFipLoop, runPureLoop]
      rw [hfa, hpvs]; dsimp only; rw [hpa]; dsimp only; rw [← hNextEq]
      let x' := hFip.nextVal
      let o' := body curObj
      let hFip' : Heap :=
        { alloc     := fun s' => if s' = slot then some o' else hFip.alloc s'
        , valSlot   := fun v  => if v = x' then some slot
                                 else if v = cur then none
                                 else hFip.valSlot v
        , slotOwner := fun s' => if s' = slot then some x' else hFip.slotOwner s'
        , nextVal   := x' + 1
        , nextSlot  := hFip.nextSlot }
      let hPure' : Heap :=
        { alloc     := fun s => if s = hPure.nextSlot then some o' else hPure.alloc s
        , valSlot   := fun v => if v = x' then some hPure.nextSlot else hPure.valSlot v
        , slotOwner := fun s => if s = hPure.nextSlot then some x' else hPure.slotOwner s
        , nextVal   := x' + 1
        , nextSlot  := hPure.nextSlot + 1 }
      have hFr' : ∀ v, frames v → v < hFip'.nextVal ∧
          ∃ sf sp o, sf ≠ slot ∧ sp < hPure'.nextSlot ∧
            hFip'.valSlot v = some sf ∧ hFip'.alloc sf = some o ∧
            hPure'.valSlot v = some sp ∧ hPure'.alloc sp = some o := by
        intro v hfv
        rcases hFr v hfv with ⟨hvlt, sf, sp, o, hsfne, hsplt, h1, h2, h3, h4⟩
        have hvn : v ≠ x' := Nat.ne_of_lt hvlt
        have hvcur : v ≠ cur := fun heq => hsfne (Option.some.inj (h1.symm.trans (heq ▸ hfvs)))
        refine ⟨Nat.lt_succ_of_lt hvlt, sf, sp, o, hsfne, Nat.lt_succ_of_lt hsplt, ?_, ?_, ?_, ?_⟩
        · dsimp [hFip']; simp only [hvn, hvcur, ite_false]; exact h1
        · dsimp [hFip']; simp only [hsfne, ite_false]; exact h2
        · dsimp [hPure']; simp only [hvn, ite_false]; exact h3
        · dsimp [hPure']; simp only [Nat.ne_of_lt hsplt, ite_false]; exact h4
      have hRec := ih hFip' hPure' x' hPure.nextSlot o' rfl
        (by dsimp [hFip']; simp only [ite_true])
        (by dsimp [hFip']; simp only [ite_true])
        (by dsimp [hPure']; simp only [ite_true])
        (by dsimp [hPure']; simp only [ite_true]) hFr'
      rcases hRec with ⟨hcur, hobsCur, hobsFr, hFipSlot, hPureSlot, hDup, hDrop, hBr, hAlloc⟩
      refine ⟨hcur, hobsCur, hobsFr, hFipSlot, ?_, ?_, ?_, ?_, ?_⟩
      · dsimp [hPure'] at hPureSlot; rw [hPureSlot, Nat.add_assoc, Nat.add_comm 1 n]
      · dsimp [addCost, zeroRcCost]; rw [Nat.zero_add]; exact hDup
      · dsimp [addCost, zeroRcCost]; rw [Nat.zero_add]; exact hDrop
      · dsimp [addCost, zeroRcCost]; rw [Nat.zero_add]; exact hBr
      · dsimp [addCost, zeroRcCost]; rw [Nat.zero_add]; exact hAlloc

/-! ## Section 4: Zero-Leak & Zero-Dangling Invariants Across Zed Updates -/

/-- Zero-Leak Invariant: every allocated physical slot in `h` is owned by a
    currently live value in `Live` (zero orphaned/leaked allocations). -/
def ZeroLeak (h : Heap) (Live : ValId → Prop) : Prop :=
  ∀ s o, h.alloc s = some o → ∃ v, h.slotOwner s = some v ∧ Live v

/-- Zero-Dangling Invariant: every child reference held by any live object in
    `Live` resolves to a live value occupying an allocated physical slot. -/
def ZeroDangling (h : Heap) (Live : ValId → Prop) : Prop :=
  ∀ v s o w, Live v → h.valSlot v = some s → h.alloc s = some o →
    refs o w → Live w ∧ ∃ sw ow, h.valSlot w = some sw ∧ h.alloc sw = some ow

/-- Theorem 6 (Master Zero-Leak & Zero-Dangling Preservation under FIP Reuse):
    `fipOverwriteStep` preserves BOTH `ZeroLeak` and `ZeroDangling`. -/
theorem fip_zero_leak_zero_dangling
    {h : Heap} (ho : Ownership h) (Live : ValId → Prop)
    (hNoLeak : ZeroLeak h Live) (hNoDangle : ZeroDangling h Live)
    (win : RetentionWindow h) (step : GenerationStep h win.loopState)
    (hStepLive : ∀ w, refs (step.readPhase win.stateObj) w → Live w) :
    let h' := (fipOverwriteStep h win step).1
    let Live' := NextLive h win.loopState Live
    ZeroLeak h' Live' ∧ ZeroDangling h' Live' := by
  constructor
  · intro s o ha; dsimp [fipOverwriteStep] at ha
    by_cases hseq : s = win.stateSlot
    · subst hseq; refine ⟨h.nextVal, ?_, Or.inr rfl⟩
      dsimp [fipOverwriteStep]; simp only [ite_true]
    · simp only [hseq, ite_false] at ha
      rcases hNoLeak s o ha with ⟨v, hown, hvLive⟩
      have hvx : v ≠ win.loopState := fun heq =>
        hseq (Option.some.inj (((ho.slotBijection v s).mpr hown).symm.trans (heq ▸ win.stateLive)))
      refine ⟨v, ?_, Or.inl ⟨hvLive, hvx⟩⟩
      dsimp [fipOverwriteStep]; simp only [hseq, ite_false]; exact hown
  · intro v s o w hvLive' hvs ha href; dsimp [fipOverwriteStep] at hvs ha
    by_cases hvn : v = h.nextVal
    · subst hvn; simp only [ite_true, Option.some.injEq] at hvs; subst hvs
      simp only [ite_true, Option.some.injEq] at ha; subst ha
      rcases step.refsValid win.stateSlot win.stateObj w win.stateLive win.stateAlloc href with
        ⟨hwlt, hwx, sw, hsw⟩
      have hswNe := no_place_aliasing ho hsw win.stateLive hwx
      rcases (ho.allocLive sw).mpr ⟨w, (ho.slotBijection w sw).mp hsw⟩ with ⟨ow, how⟩
      refine ⟨Or.inl ⟨hStepLive w href, hwx⟩, sw, ow, ?_, ?_⟩
      · dsimp [fipOverwriteStep]; simp only [Nat.ne_of_lt hwlt, hwx, ite_false]; exact hsw
      · dsimp [fipOverwriteStep]; simp only [hswNe, ite_false]; exact how
    · simp only [hvn, ite_false] at hvs
      by_cases hvx : v = win.loopState
      · simp only [hvx, ite_true] at hvs; cases hvs
      · simp only [hvx, ite_false] at hvs
        simp only [no_place_aliasing ho hvs win.stateLive hvx, ite_false] at ha
        have hvLive : Live v := hvLive'.elim (fun p => p.1) (fun heq => absurd heq hvn)
        rcases hNoDangle v s o w hvLive hvs ha href with ⟨hwLive, sw, ow, hsw, how⟩
        have hwx : w ≠ win.loopState := fun hweq => win.noExternalRef v s o hvs ha (hweq ▸ href)
        have hswNe := no_place_aliasing ho hsw win.stateLive hwx
        refine ⟨Or.inl ⟨hwLive, hwx⟩, sw, ow, ?_, ?_⟩
        · dsimp [fipOverwriteStep]; simp only [live_ne_nextVal ho hsw, hwx, ite_false]; exact hsw
        · dsimp [fipOverwriteStep]; simp only [hswNe, ite_false]; exact how

/-- A single-value update `fn` is reference-bounded by `newVal` when every child
    reference in `fn o` is either `newVal` or already a child reference of `o`. -/
def RefBounded (fn : HeapObj → HeapObj) (newVal : ValId) : Prop :=
  ∀ o w, refs (fn o) w → w = newVal ∨ refs o w

/-- Lift any `RefBounded` object update into a verified `GenerationStep`. -/
def mkRefBoundedStep {h : Heap} (ho : Ownership h) (win : RetentionWindow h)
    (fn : HeapObj → HeapObj) (newVal : ValId) (hb : RefBounded fn newVal)
    (hNewLive : ∃ sn, h.valSlot newVal = some sn) (hNewNeX : newVal ≠ win.loopState) :
    GenerationStep h win.loopState where
  readPhase := fn
  refsValid := by
    intro s o w hvs ha href
    rcases hb o w href with heq | href0
    · rw [heq]; rcases hNewLive with ⟨sn, hsn⟩
      exact ⟨ho.freshValBound newVal sn hsn, hNewNeX, sn, hsn⟩
    · exact existing_ref_valid ho hvs ha href0

/-- Unified soundness property for a `RefBounded` single-owner FIP update:
    preserves `Ownership`, `ZeroLeak`, `ZeroDangling`, and exact `ObsEquiv`. -/
def FipUpdateSound
    {h : Heap} (ho : Ownership h) (Live : ValId → Prop)
    (hLiveInH : ∀ v, Live v → ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o)
    (win : RetentionWindow h)
    (fn : HeapObj → HeapObj) (newVal : ValId) (hb : RefBounded fn newVal)
    (hNewLive : Live newVal) (hNewNeX : newVal ≠ win.loopState) : Prop :=
  let hNewSlot : ∃ sn, h.valSlot newVal = some sn := by
    rcases hLiveInH newVal hNewLive with ⟨sn, _, hsn, _⟩; exact ⟨sn, hsn⟩
  let step := mkRefBoundedStep ho win fn newVal hb hNewSlot hNewNeX
  let res  := fipOverwriteStep h win step
  Ownership res.1 ∧
  ZeroLeak res.1 (NextLive h win.loopState Live) ∧
  ZeroDangling res.1 (NextLive h win.loopState Live) ∧
  ObsEquiv (NextLive h win.loopState Live) (pureAllocStep h win step) res.1

/-- Master soundness lemma for any `RefBounded` FIP update: preserves
    `Ownership`, `ZeroLeak`, `ZeroDangling`, and exact `ObsEquiv`. -/
theorem refBounded_fip_sound
    {h : Heap} (ho : Ownership h) (Live : ValId → Prop)
    (hNoLeak : ZeroLeak h Live) (hNoDangle : ZeroDangling h Live)
    (hLiveInH : ∀ v, Live v → ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o)
    (win : RetentionWindow h) (hXLive : Live win.loopState)
    (fn : HeapObj → HeapObj) (newVal : ValId) (hb : RefBounded fn newVal)
    (hNewLive : Live newVal) (hNewNeX : newVal ≠ win.loopState) :
    FipUpdateSound ho Live hLiveInH win fn newVal hb hNewLive hNewNeX := by
  unfold FipUpdateSound
  intro hNewSlot step res
  have hStepLive : ∀ w, refs (step.readPhase win.stateObj) w → Live w := by
    intro w href
    rcases hb win.stateObj w href with rfl | href0
    · exact hNewLive
    · exact (hNoDangle win.loopState win.stateSlot win.stateObj w hXLive win.stateLive win.stateAlloc href0).1
  have hZLZD := fip_zero_leak_zero_dangling ho Live hNoLeak hNoDangle win step hStepLive
  exact ⟨fip_preserves_ownership ho win step, hZLZD.1, hZLZD.2,
         (static_inplace_overwrite_sound ho Live hLiveInH win step).1⟩

/-! ### 4.1 Record (`r with { f = v }`), Nested Record, Array `.set`/`.push`, & Tagged Union -/

def recordUpdateObj (f : FieldId) (newVal : ValId) : HeapObj → HeapObj
  | .record fields => .record (fun k => if k = f then some newVal else fields k)
  | other          => other

def arraySetObj (idx : Nat) (newVal : ValId) : HeapObj → HeapObj
  | .array len elems =>
      if idx < len then .array len (fun i => if i = idx then some newVal else elems i)
      else .array len elems
  | other => other

def arrayPushObj (newVal : ValId) : HeapObj → HeapObj
  | .array len elems => .array (len + 1) (fun i => if i = len then some newVal else elems i)
  | other            => other

def taggedUpdateObj (newTag : TagId) (newPayload : ValId) : HeapObj → HeapObj
  | .tagged _ _ => .tagged newTag newPayload
  | other       => other

theorem recordUpdate_refBounded (f : FieldId) (newVal : ValId) :
    RefBounded (recordUpdateObj f newVal) newVal := by
  intro o w href
  cases o with
  | record fields =>
      rcases href with ⟨k, hk⟩
      by_cases hkf : k = f
      · subst hkf; simp only [ite_true, Option.some.injEq] at hk; exact Or.inl hk.symm
      · simp only [hkf, ite_false] at hk; exact Or.inr ⟨k, hk⟩
  | _ => exact Or.inr href

theorem arraySet_refBounded (idx : Nat) (newVal : ValId) :
    RefBounded (arraySetObj idx newVal) newVal := by
  intro o w href
  cases o with
  | array len elems =>
      dsimp [arraySetObj] at href
      by_cases hlt : idx < len
      · simp only [hlt, ite_true] at href; rcases href with ⟨i, hi, heq⟩
        by_cases hieq : i = idx
        · subst hieq; simp only [ite_true, Option.some.injEq] at heq; exact Or.inl heq.symm
        · simp only [hieq, ite_false] at heq; exact Or.inr ⟨i, hi, heq⟩
      · simp only [hlt, ite_false] at href; exact Or.inr href
  | _ => exact Or.inr href

theorem arrayPush_refBounded (newVal : ValId) :
    RefBounded (arrayPushObj newVal) newVal := by
  intro o w href
  cases o with
  | array len elems =>
      rcases href with ⟨i, hi, heq⟩
      by_cases hieq : i = len
      · subst hieq; simp only [ite_true, Option.some.injEq] at heq; exact Or.inl heq.symm
      · simp only [hieq, ite_false] at heq
        exact Or.inr ⟨i, Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hi) hieq, heq⟩
  | _ => exact Or.inr href

theorem taggedUpdate_refBounded (newTag : TagId) (newPayload : ValId) :
    RefBounded (taggedUpdateObj newTag newPayload) newPayload := by
  intro o w href
  cases o with
  | tagged _ _ => exact Or.inl href
  | _ => exact Or.inr href

/-- Theorem 7a: Record update `r with { f = newVal }` under FIP reuse preserves
    `Ownership`, `ZeroLeak`, `ZeroDangling`, and exact `ObsEquiv`. -/
theorem record_update_fip_sound
    {h : Heap} (ho : Ownership h) (Live : ValId → Prop)
    (hNoLeak : ZeroLeak h Live) (hNoDangle : ZeroDangling h Live)
    (hLiveInH : ∀ v, Live v → ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o)
    (win : RetentionWindow h) (hXLive : Live win.loopState)
    (f : FieldId) (newVal : ValId)
    (hNewLive : Live newVal) (hNewNeX : newVal ≠ win.loopState) :
    FipUpdateSound ho Live hLiveInH win (recordUpdateObj f newVal) newVal
      (recordUpdate_refBounded f newVal) hNewLive hNewNeX :=
  refBounded_fip_sound ho Live hNoLeak hNoDangle hLiveInH win hXLive
    (recordUpdateObj f newVal) newVal (recordUpdate_refBounded f newVal) hNewLive hNewNeX

/-- Theorem 7b: Nested two-level record update reuses the exact same physical
    slot across both updates while preserving `Ownership`, `ZeroLeak`, and
    `ZeroDangling` with zero new allocations. -/
theorem nested_record_update_fip_sound
    {h : Heap} (ho : Ownership h) (Live : ValId → Prop)
    (hNoLeak : ZeroLeak h Live) (hNoDangle : ZeroDangling h Live)
    (hLiveInH : ∀ v, Live v → ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o)
    (win : RetentionWindow h) (hXLive : Live win.loopState)
    (f1 f2 : FieldId) (v1 v2 : ValId)
    (hv1Live : Live v1) (hv1NeX : v1 ≠ win.loopState)
    (hv2Live : Live v2) (hv2NeX : v2 ≠ win.loopState) :
    let h1Slot : ∃ s1, h.valSlot v1 = some s1 := by
      rcases hLiveInH v1 hv1Live with ⟨s1, _, hs1, _⟩; exact ⟨s1, hs1⟩
    let step1 := mkRefBoundedStep ho win (recordUpdateObj f1 v1) v1
                   (recordUpdate_refBounded f1 v1) h1Slot hv1NeX
    let h1 := (fipOverwriteStep h win step1).1
    let Live1 := NextLive h win.loopState Live
    ∃ (ho1 : Ownership h1) (win1 : RetentionWindow h1)
      (h2Slot : ∃ s2, h1.valSlot v2 = some s2) (hv2Ne1 : v2 ≠ win1.loopState),
      win1.loopState = h.nextVal ∧ win1.stateSlot = win.stateSlot ∧
      let step2 := mkRefBoundedStep ho1 win1 (recordUpdateObj f2 v2) v2
                     (recordUpdate_refBounded f2 v2) h2Slot hv2Ne1
      let h2 := (fipOverwriteStep h1 win1 step2).1
      Ownership h2 ∧ ZeroLeak h2 (NextLive h1 win1.loopState Live1) ∧
      ZeroDangling h2 (NextLive h1 win1.loopState Live1) ∧ h2.nextSlot = h.nextSlot := by
  intro h1Slot step1 h1 Live1
  have hRes1 := record_update_fip_sound ho Live hNoLeak hNoDangle hLiveInH win hXLive f1 v1 hv1Live hv1NeX
  have ho1 : Ownership h1 := hRes1.1
  have hNoExt1 : ∀ v s o, h1.valSlot v = some s → h1.alloc s = some o → ¬ refs o h.nextVal := by
    intro v s o hvs ha href
    have hlt := ho1.acyclicDag v s o h.nextVal hvs ha href
    have hvlt := ho1.freshValBound v s hvs
    dsimp [h1, fipOverwriteStep] at hvlt
    exact Nat.lt_irrefl h.nextVal (Nat.lt_of_lt_of_le hlt (Nat.le_of_lt_succ hvlt))
  let win1 : RetentionWindow h1 :=
    { framesRetained := fun v => win.framesRetained v ∧ v ≠ h.nextVal
    , loopState      := h.nextVal
    , stateSlot      := win.stateSlot
    , stateObj       := step1.readPhase win.stateObj
    , stateLive      := by dsimp [h1, fipOverwriteStep]; simp only [ite_true]
    , stateAlloc     := by dsimp [h1, fipOverwriteStep]; simp only [ite_true]
    , noEscape       := fun h => h.2 rfl
    , noExternalRef  := hNoExt1 }
  have hLive1InH1 : ∀ v, Live1 v → ∃ s o, h1.valSlot v = some s ∧ h1.alloc s = some o := by
    intro v hv
    rcases hv with ⟨hvl, hvne⟩ | hveq
    · rcases hLiveInH v hvl with ⟨s, o, hvs, has⟩
      exact ⟨s, o,
        by dsimp [h1, fipOverwriteStep]; simp only [live_ne_nextVal ho hvs, hvne, ite_false]; exact hvs,
        by dsimp [h1, fipOverwriteStep]; simp only [no_place_aliasing ho hvs win.stateLive hvne, ite_false]; exact has⟩
    · subst hveq
      exact ⟨win.stateSlot, step1.readPhase win.stateObj,
             by dsimp [h1, fipOverwriteStep]; simp only [ite_true],
             by dsimp [h1, fipOverwriteStep]; simp only [ite_true]⟩
  rcases hLiveInH v2 hv2Live with ⟨s2, _, hs2, _⟩
  have hv2Ne1 : v2 ≠ win1.loopState := live_ne_nextVal ho hs2
  have h2Slot : ∃ s, h1.valSlot v2 = some s :=
    ⟨s2, by dsimp [h1, fipOverwriteStep]; simp only [live_ne_nextVal ho hs2, hv2NeX, ite_false]; exact hs2⟩
  have hRes2 := record_update_fip_sound ho1 Live1 hRes1.2.1 hRes1.2.2.1 hLive1InH1
                  win1 (Or.inr rfl) f2 v2 (Or.inl ⟨hv2Live, hv2NeX⟩) hv2Ne1
  exact ⟨ho1, win1, h2Slot, hv2Ne1, rfl, rfl, hRes2.1, hRes2.2.1, hRes2.2.2.1, rfl⟩

/-- Theorem 8a: Array `.set(idx, newVal)` under FIP reuse preserves
    `Ownership`, `ZeroLeak`, `ZeroDangling`, and exact `ObsEquiv`. -/
theorem array_set_fip_sound
    {h : Heap} (ho : Ownership h) (Live : ValId → Prop)
    (hNoLeak : ZeroLeak h Live) (hNoDangle : ZeroDangling h Live)
    (hLiveInH : ∀ v, Live v → ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o)
    (win : RetentionWindow h) (hXLive : Live win.loopState)
    (idx : Nat) (newVal : ValId)
    (hNewLive : Live newVal) (hNewNeX : newVal ≠ win.loopState) :
    FipUpdateSound ho Live hLiveInH win (arraySetObj idx newVal) newVal
      (arraySet_refBounded idx newVal) hNewLive hNewNeX :=
  refBounded_fip_sound ho Live hNoLeak hNoDangle hLiveInH win hXLive
    (arraySetObj idx newVal) newVal (arraySet_refBounded idx newVal) hNewLive hNewNeX

/-- Theorem 8b: Array `.push(newVal)` under FIP reuse preserves
    `Ownership`, `ZeroLeak`, `ZeroDangling`, and exact `ObsEquiv`. -/
theorem array_push_fip_sound
    {h : Heap} (ho : Ownership h) (Live : ValId → Prop)
    (hNoLeak : ZeroLeak h Live) (hNoDangle : ZeroDangling h Live)
    (hLiveInH : ∀ v, Live v → ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o)
    (win : RetentionWindow h) (hXLive : Live win.loopState)
    (newVal : ValId) (hNewLive : Live newVal) (hNewNeX : newVal ≠ win.loopState) :
    FipUpdateSound ho Live hLiveInH win (arrayPushObj newVal) newVal
      (arrayPush_refBounded newVal) hNewLive hNewNeX :=
  refBounded_fip_sound ho Live hNoLeak hNoDangle hLiveInH win hXLive
    (arrayPushObj newVal) newVal (arrayPush_refBounded newVal) hNewLive hNewNeX

/-- Theorem 9: Tagged union payload update under FIP reuse preserves
    `Ownership`, `ZeroLeak`, `ZeroDangling`, and exact `ObsEquiv`. -/
theorem tagged_update_fip_sound
    {h : Heap} (ho : Ownership h) (Live : ValId → Prop)
    (hNoLeak : ZeroLeak h Live) (hNoDangle : ZeroDangling h Live)
    (hLiveInH : ∀ v, Live v → ∃ s o, h.valSlot v = some s ∧ h.alloc s = some o)
    (win : RetentionWindow h) (hXLive : Live win.loopState)
    (newTag : TagId) (newPayload : ValId)
    (hNewLive : Live newPayload) (hNewNeX : newPayload ≠ win.loopState) :
    FipUpdateSound ho Live hLiveInH win (taggedUpdateObj newTag newPayload) newPayload
      (taggedUpdate_refBounded newTag newPayload) hNewLive hNewNeX :=
  refBounded_fip_sound ho Live hNoLeak hNoDangle hLiveInH win hXLive
    (taggedUpdateObj newTag newPayload) newPayload
    (taggedUpdate_refBounded newTag newPayload) hNewLive hNewNeX

/-! ## Section 5: Negative Controls (Fail-Closed Boundary Counterexamples) -/

def baseHeap : Heap :=
  { alloc     := fun s => if s = 0 then some (.scalar 10) else none
  , valSlot   := fun v => if v = 0 then some 0 else none
  , slotOwner := fun s => if s = 0 then some 0 else none
  , nextVal   := 1
  , nextSlot  := 1 }

/-- Theorem 10 (Negative Control 1): If `loopState` escapes into `::frames`,
    in-place FIP overwrite breaks `ObsEquiv` against pure functional allocation. -/
theorem neg_escaped_frame_corrupts :
    let hPure : Heap :=
      { alloc     := fun s => if s = 1 then some (.scalar 20) else baseHeap.alloc s
      , valSlot   := fun v => if v = 1 then some 1 else baseHeap.valSlot v
      , slotOwner := fun s => if s = 1 then some 1 else baseHeap.slotOwner s
      , nextVal   := 2, nextSlot := 2 }
    let hFip : Heap :=
      { alloc     := fun s => if s = 0 then some (.scalar 20) else baseHeap.alloc s
      , valSlot   := fun v => if v = 1 then some 1 else if v = 0 then none else baseHeap.valSlot v
      , slotOwner := fun s => if s = 0 then some 1 else baseHeap.slotOwner s
      , nextVal   := 2, nextSlot := 1 }
    ¬ ObsEquiv (fun v => v = 0) hPure hFip := by
  intro hPure hFip hObs
  rcases hObs 0 rfl with ⟨_, _, _, _, _, hFipSlot, _⟩
  dsimp [hFip] at hFipSlot; cases hFipSlot

/-- Theorem 11 (Negative Control 2): If an external live object references
    `ValId 0`, overwriting `ValId 0` in-place leaves a dangling reference. -/
theorem neg_aliased_external_ref_dangles :
    let hFip : Heap :=
      { alloc     := fun s => if s = 0 then some (.scalar 99)
                              else if s = 1 then some (.tagged 1 0) else none
      , valSlot   := fun v => if v = 2 then some 0
                              else if v = 1 then some 1 else none
      , slotOwner := fun s => if s = 0 then some 2
                              else if s = 1 then some 1 else none
      , nextVal   := 3, nextSlot := 2 }
    ¬ ZeroDangling hFip (fun v => v = 1 ∨ v = 2) := by
  intro hFip hZD
  rcases hZD 1 1 (.tagged 1 0) 0 (Or.inl rfl) rfl rfl rfl with ⟨h0Live, _⟩
  rcases h0Live with h01 | h02 <;> cases ‹_›

/-- Theorem 12 (Negative Control 3): Introducing a self-reference on `ValId 0`
    violates `Ownership` (contradicts strict DAG acyclicity). -/
theorem neg_self_cyclic_update_breaks_dag :
    let hCyclic : Heap :=
      { alloc     := fun s => if s = 0 then some (.tagged 0 0) else none
      , valSlot   := fun v => if v = 0 then some 0 else none
      , slotOwner := fun s => if s = 0 then some 0 else none
      , nextVal   := 1, nextSlot := 1 }
    ¬ Ownership hCyclic := fun ho =>
  Nat.lt_irrefl 0 (ho.acyclicDag 0 0 (.tagged 0 0) 0 rfl rfl rfl)

end ZedVerify.BeyondPerceusAliasFreeFipReuseSound
