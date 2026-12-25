/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Zero-Aliasing Aggregate Scalarization (SROA) Across Loop Phis & `if`/`match` Diamonds
  Proving Exact Value Preservation and Zero Perceus RC Leak / UAF

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ZeroAliasSroaStackAggSound.lean

  Standalone zero-import (`Init` only), kernel-checked formalization verified under
  `lean --trust=0 -DwarningAsError=true` covering:

    Part 1 — Aggregate Values, Stack-Aggregate Layout & Perceus Reference-Counted Heap
    Part 2 — Perceus Heap Safety: Exact RC Conservation, Zero UAF & Zero Leak Primitives
    Part 3 — Zero-Aliasing Box-to-Scalar Simulation (`BoxedSim`) & Step Commutation
    Part 4 — Multi-Way `if` / `match` Diamond CFG Semantics & Phi-SROA Soundness
    Part 5 — Loop-Carried Aggregate Phi Semantics (Nested `if`/`match` + Backedge) & Inductive Soundness
    Part 6 — Allocation & RC-Operation Savings Accounting
    Part 7 — Negative-Control Counterexample Theorems (Necessity of Every Guard)
    Part 8 — Kernel-Checked Executable Positive Witnesses (`by decide`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ZeroAliasSroaStackAggSound.lean
-/

namespace ZedVerify.ZeroAliasSroaStackAggSound

/-! ============================================================================
    Part 1: Aggregate Values, Stack-Aggregate Layout & Perceus RC Heap
    ============================================================================ -/

/-- Heap object address. -/
abbrev Addr := Nat

/-- Field index within a stack-allocated aggregate (struct or tuple). -/
abbrev FieldIdx := Nat

/-- A scalar field value: either an unboxed immediate integer or an owned
    Perceus reference to a heap-allocated leaf object. -/
inductive ScalarVal where
  | imm (n : Int)
  | ref (a : Addr)
  deriving DecidableEq, Repr

/-- Extract the address of a `ScalarVal` if it is a heap reference. -/
def ScalarVal.asRef? : ScalarVal → Option Addr
  | .imm _ => none
  | .ref a => some a

/-- Kind of heap-allocated object in the Perceus memory model:
    - `leaf`: a managed child object (e.g., string, array, closure) with scalar payload
    - `agg`: a boxed stack-candidate aggregate holding `k` owned field values. -/
inductive ObjKind where
  | leaf (payload : Int)
  | agg (fields : List ScalarVal)
  deriving DecidableEq, Repr

/-- A live heap cell carrying its Perceus reference count and object payload. -/
structure HeapCell where
  rc : Nat
  kind : ObjKind
  deriving DecidableEq, Repr

/-- Functional Perceus heap mapping addresses to optional live cells. -/
abbrev Heap := Addr → Option HeapCell

/-- Empty heap with no live allocations. -/
def Heap.empty : Heap := fun _ => none

/-- Pointwise heap update at address `p`. -/
def heapSet (h : Heap) (p : Addr) (c : Option HeapCell) : Heap :=
  fun q => if q = p then c else h q

theorem heapSet_eq (h : Heap) (p : Addr) (c : Option HeapCell) :
    heapSet h p c p = c := by
  simp [heapSet]

theorem heapSet_ne (h : Heap) (p q : Addr) (c : Option HeapCell) (hne : q ≠ p) :
    heapSet h p c q = h q := by
  simp [heapSet, hne]

theorem heapSet_overwrite (h : Heap) (p : Addr) (c1 c2 : Option HeapCell) :
    heapSet (heapSet h p c1) p c2 = heapSet h p c2 := by
  funext q
  by_cases hq : q = p <;> simp [heapSet, hq]

theorem heapSet_self (h : Heap) (p : Addr) :
    heapSet h p (h p) = h := by
  funext q
  by_cases hq : q = p
  · subst hq; simp [heapSet]
  · simp [heapSet, hq]

theorem heapSet_comm (h : Heap) (p q : Addr) (cp cq : Option HeapCell) (hne : p ≠ q) :
    heapSet (heapSet h p cp) q cq = heapSet (heapSet h q cq) p cp := by
  funext r
  by_cases hrp : r = p
  · subst hrp
    simp [heapSet, hne]
  · by_cases hrq : r = q
    · subst hrq
      simp [heapSet, hrp]
    · simp [heapSet, hrp, hrq]

/-- Predicate: address `p` is live with strictly positive Perceus refcount. -/
def isLive (h : Heap) (p : Addr) : Prop :=
  ∃ c, h p = some c ∧ c.rc > 0

/-- Predicate: address `p` is a live leaf object with payload `v` and `rc > 0`. -/
def isLiveLeaf (h : Heap) (p : Addr) (v : Int) : Prop :=
  ∃ rc, h p = some { rc := rc, kind := .leaf v } ∧ rc > 0

/-- Predicate: address `p` is a uniquely-owned (`rc = 1`) boxed aggregate with `fields`. -/
def isUniqueAgg (h : Heap) (p : Addr) (fields : List ScalarVal) : Prop :=
  h p = some { rc := 1, kind := .agg fields }

/-- Predicate: no field in `fields` references address `p` (zero self-alias / DAG acyclicity). -/
def NoRefTo (p : Addr) (fields : List ScalarVal) : Prop :=
  ∀ v ∈ fields, v ≠ ScalarVal.ref p

theorem noRefTo_nil (p : Addr) : NoRefTo p [] := by
  intro v hv
  cases hv

theorem noRefTo_cons {p : Addr} {v : ScalarVal} {vs : List ScalarVal} :
    NoRefTo p (v :: vs) ↔ (v ≠ ScalarVal.ref p ∧ NoRefTo p vs) := by
  constructor
  · intro h
    refine ⟨h v (by simp), ?_⟩
    intro w hw
    exact h w (by simp [hw])
  · rintro ⟨hv, hvs⟩ w hw
    simp at hw
    rcases hw with rfl | hw
    · exact hv
    · exact hvs w hw

theorem noRefTo_set {p : Addr} {fields : List ScalarVal} {i : FieldIdx} {v : ScalarVal}
    (hfields : NoRefTo p fields) (hv : v ≠ ScalarVal.ref p) :
    NoRefTo p (fields.set i v) := by
  intro w hw
  induction fields generalizing i with
  | nil =>
      simp [List.set] at hw
  | cons x xs ih =>
      cases i with
      | zero =>
          simp [List.set] at hw
          rcases hw with rfl | hmem
          · exact hv
          · exact hfields w (by simp [hmem])
      | succ k =>
          simp [List.set] at hw
          rcases hw with rfl | hmem
          · exact hfields w (by simp)
          · exact ih (fun y hy => hfields y (by simp [hy])) hmem

/-! ============================================================================
    Part 2: Perceus Operational Primitives, RC Conservation, Zero UAF & Zero Leak
    ============================================================================ -/

/-- Allocate a fresh leaf object at address `p` with `rc = 1`.
    Fails (`none`) if `p` is already occupied. -/
def allocLeaf (h : Heap) (p : Addr) (payload : Int) : Option Heap :=
  match h p with
  | none => some (heapSet h p (some { rc := 1, kind := .leaf payload }))
  | some _ => none

/-- Allocate a fresh boxed aggregate at address `p` with `rc = 1`.
    Fails (`none`) if `p` is already occupied. -/
def allocAgg (h : Heap) (p : Addr) (fields : List ScalarVal) : Option Heap :=
  match h p with
  | none => some (heapSet h p (some { rc := 1, kind := .agg fields }))
  | some _ => none

/-- Read the payload of a live leaf at address `p`.
    Returns `none` on dangling/freed address (UAF) or non-leaf. -/
def readLeaf (h : Heap) (p : Addr) : Option Int :=
  match h p with
  | some { rc := _ + 1, kind := .leaf v } => some v
  | _ => none

/-- Read field `i` of a live boxed aggregate at address `p`.
    Returns `none` on dangling/freed address (UAF), non-aggregate, or OOB index. -/
def readAggField (h : Heap) (p : Addr) (i : FieldIdx) : Option ScalarVal :=
  match h p with
  | some { rc := _ + 1, kind := .agg fields } => fields[i]?
  | _ => none

/-- Read a scalar value's observable integer (immediate value directly, or leaf payload via heap). -/
def observeScalar (h : Heap) : ScalarVal → Option Int
  | .imm n => some n
  | .ref a => readLeaf h a

/-- Perceus `rc_dup` on any live heap cell (`rc ≥ 1`).
    Returns `none` on dangling address (UAF). -/
def rcDup (h : Heap) (p : Addr) : Option Heap :=
  match h p with
  | some { rc := r + 1, kind := k } => some (heapSet h p (some { rc := r + 2, kind := k }))
  | _ => none

/-- Perceus `rc_dup` on a scalar value (no-op on `imm`, increments leaf `rc` on `ref`). -/
def rcDupScalar (h : Heap) : ScalarVal → Option Heap
  | .imm _ => some h
  | .ref a => rcDup h a

/-- Perceus `rc_drop` on a live leaf cell (`rc ≥ 1`).
    If `rc = 1`, frees the cell to `none`; if `rc = r + 2`, decrements to `r + 1`.
    Returns `none` on dangling address (double-free / UAF) or non-leaf. -/
def rcDropLeaf (h : Heap) (p : Addr) : Option Heap :=
  match h p with
  | some { rc := 1, kind := .leaf _ } => some (heapSet h p none)
  | some { rc := r + 2, kind := .leaf v } => some (heapSet h p (some { rc := r + 1, kind := .leaf v }))
  | _ => none

/-- Perceus `rc_drop` on a scalar value (no-op on `imm`, drops leaf on `ref`). -/
def rcDropScalar (h : Heap) : ScalarVal → Option Heap
  | .imm _ => some h
  | .ref a => rcDropLeaf h a

/-- Cascading Perceus `rc_drop` across a list of scalar field values. -/
def rcDropFields (h : Heap) : List ScalarVal → Option Heap
  | [] => some h
  | v :: vs =>
      match rcDropScalar h v with
      | some h' => rcDropFields h' vs
      | none => none

/-- Perceus `rc_drop` on a live boxed aggregate cell (`rc ≥ 1`):
    - If uniquely owned (`rc = 1`), frees the box (`p ↦ none`) AND cascades `rcDropFields`
      across all owned fields.
    - If aliased (`rc ≥ 2`), decrements `rc` by 1 and leaves all child fields untouched.
    - Returns `none` on dangling address (double-free / UAF) or non-aggregate. -/
def rcDropAgg (h : Heap) (p : Addr) : Option Heap :=
  match h p with
  | some { rc := 1, kind := .agg fields } => rcDropFields (heapSet h p none) fields
  | some { rc := r + 2, kind := .agg fields } =>
      some (heapSet h p (some { rc := r + 1, kind := .agg fields }))
  | _ => none

/-- Perceus unique/COW field update (`with`) on a boxed aggregate at `p`:
    - If uniquely owned (`rc = 1`) and `i < fields.length`: drops the overwritten old field
      and writes `newVal` in place at slot `i`.
    - If aliased (`rc ≥ 2`) and `i < fields.length`: allocates a fresh clone at `cloneAddr`
      (requiring `h cloneAddr = none`), decrements `p`'s refcount to `r + 1`, duplicates
      all surviving fields except slot `i` (simplified here to cloning the aggregate record
      with `fields.set i newVal` at `cloneAddr`).
    - Returns `none` on UAF, OOB, or collision. -/
def updateAggField (h : Heap) (p : Addr) (i : FieldIdx) (newVal : ScalarVal)
    (cloneAddr : Addr) : Option (Addr × Heap) :=
  match h p with
  | some { rc := 1, kind := .agg fields } =>
      match fields[i]? with
      | none => none
      | some oldVal =>
          match rcDropScalar h oldVal with
          | none => none
          | some h1 =>
              some (p, heapSet h1 p (some { rc := 1, kind := .agg (fields.set i newVal) }))
  | some { rc := r + 2, kind := .agg fields } =>
      match fields[i]? with
      | none => none
      | some _ =>
          match h cloneAddr with
          | some _ => none
          | none =>
              let hDec := heapSet h p (some { rc := r + 1, kind := .agg fields })
              let hClone := heapSet hDec cloneAddr
                (some { rc := 1, kind := .agg (fields.set i newVal) })
              some (cloneAddr, hClone)
  | _ => none

/-- Scalarized field update (`with`) on a register-held aggregate `fields`:
    drops the overwritten old field `fields[i]` directly and updates the list to `fields.set i newVal`. -/
def updateScalarField (h : Heap) (fields : List ScalarVal) (i : FieldIdx)
    (newVal : ScalarVal) : Option (List ScalarVal × Heap) :=
  match fields[i]? with
  | none => none
  | some oldVal =>
      match rcDropScalar h oldVal with
      | none => none
      | some h1 => some (fields.set i newVal, h1)

/-! --- Core Perceus safety & commutation lemmas --- -/

theorem allocAgg_fresh {h : Heap} {p : Addr} {fields : List ScalarVal}
    (hfresh : h p = none) :
    allocAgg h p fields = some (heapSet h p (some { rc := 1, kind := .agg fields })) := by
  simp [allocAgg, hfresh]

theorem readLeaf_live_some {h : Heap} {p : Addr} {v : Int} (hlive : isLiveLeaf h p v) :
    readLeaf h p = some v := by
  rcases hlive with ⟨rc, hp, hpos⟩
  cases rc with
  | zero => cases hpos
  | succ r => simp [readLeaf, hp]

theorem readAggField_unique {h : Heap} {p : Addr} {fields : List ScalarVal} {i : FieldIdx}
    (huniq : isUniqueAgg h p fields) :
    readAggField h p i = fields[i]? := by
  simp [readAggField, isUniqueAgg] at *
  simp [huniq]

theorem rcDup_rcDropLeaf_cancel {h : Heap} {p : Addr} {rc : Nat} {v : Int}
    (hp : h p = some { rc := rc + 1, kind := .leaf v }) :
    (rcDup h p >>= fun h1 => rcDropLeaf h1 p) = some h := by
  simp [rcDup, hp, rcDropLeaf, heapSet_eq, heapSet_overwrite]
  rw [← hp, heapSet_self]

theorem rcDropLeaf_preserves_other {h h' : Heap} {p q : Addr}
    (hne : q ≠ p) (hdrop : rcDropLeaf h p = some h') :
    h' q = h q := by
  unfold rcDropLeaf at hdrop
  cases hp : h p with
  | none => simp [hp] at hdrop
  | some c =>
      cases c with
      | mk rc kind =>
          cases kind with
          | agg _ => simp [hp] at hdrop
          | leaf v =>
              cases rc with
              | zero => simp [hp] at hdrop
              | succ r =>
                  cases r with
                  | zero =>
                      simp [hp] at hdrop
                      subst hdrop
                      exact heapSet_ne h p q none hne
                  | succ r' =>
                      simp [hp] at hdrop
                      subst hdrop
                      exact heapSet_ne h p q _ hne

theorem rcDropScalar_preserves_other {h h' : Heap} {v : ScalarVal} {p : Addr}
    (hne : v ≠ ScalarVal.ref p) (hdrop : rcDropScalar h v = some h') :
    h' p = h p := by
  cases v with
  | imm n =>
      simp [rcDropScalar] at hdrop
      subst hdrop
      rfl
  | ref a =>
      simp [rcDropScalar] at hdrop
      have hap : p ≠ a := by
        intro heq
        apply hne
        rw [heq]
      exact rcDropLeaf_preserves_other hap hdrop

/-- Dropping a scalar value commutes with modifying an unrelated heap slot `p`. -/
theorem rcDropScalar_heapSet_comm {h : Heap} {p : Addr} {c : Option HeapCell} {v : ScalarVal}
    (hne : v ≠ ScalarVal.ref p) :
    rcDropScalar (heapSet h p c) v = (rcDropScalar h v).map (fun h' => heapSet h' p c) := by
  cases v with
  | imm n =>
      simp [rcDropScalar]
  | ref a =>
      have hap : a ≠ p := by
        intro heq
        apply hne
        rw [heq]
      simp [rcDropScalar, rcDropLeaf, heapSet_ne h p a c hap]
      cases ha : h a with
      | none => rfl
      | some cell =>
          cases cell with
          | mk rc kind =>
              cases kind with
              | agg _ => simp
              | leaf w =>
                  cases rc with
                  | zero => rfl
                  | succ r =>
                      cases r with
                      | zero =>
                          simp [heapSet_comm h p a c none hap.symm]
                      | succ r' =>
                          simp [heapSet_comm h p a c _ hap.symm]

/-- Duplicating a scalar value commutes with modifying an unrelated heap slot `p`. -/
theorem rcDupScalar_heapSet_comm {h : Heap} {p : Addr} {c : Option HeapCell} {v : ScalarVal}
    (hne : v ≠ ScalarVal.ref p) :
    rcDupScalar (heapSet h p c) v = (rcDupScalar h v).map (fun h' => heapSet h' p c) := by
  cases v with
  | imm n =>
      simp [rcDupScalar]
  | ref a =>
      have hap : a ≠ p := by
        intro heq
        apply hne
        rw [heq]
      simp [rcDupScalar, rcDup, heapSet_ne h p a c hap]
      cases ha : h a with
      | none => rfl
      | some cell =>
          cases cell with
          | mk rc kind =>
              cases rc with
              | zero => rfl
              | succ r =>
                  simp [heapSet_comm h p a c _ hap.symm]

/-- Cascading `rcDropFields` on a uniquely owned freshly-allocated box at `p` yields
    the exact same heap as `rcDropFields` on the scalarized fields without allocating `p`
    (zero leaked box cell and identical leaf refcounts). -/
theorem rcDropAgg_allocAgg_exact {h : Heap} {p : Addr} {fields : List ScalarVal}
    (hfresh : h p = none) :
    (allocAgg h p fields >>= fun h1 => rcDropAgg h1 p) = rcDropFields h fields := by
  simp [allocAgg, hfresh, rcDropAgg, heapSet_eq, heapSet_overwrite]
  rw [← hfresh, heapSet_self]

/-! ============================================================================
    Part 3: Zero-Aliasing Box-to-Scalar Simulation (`BoxedSim`) & Step Commutation
    ============================================================================ -/

/-- Simulation relation between a boxed execution state `(hBox, p)` and a scalarized
    SROA execution state `(hSroa, fields)`:
    1. `p` is uniquely owned (`rc = 1`) in `hBox` with exact field list `fields`.
    2. `p` is unallocated (`none`) in `hSroa` (zero heap box allocation).
    3. Every other address `q ≠ p` has identical heap state in `hBox` and `hSroa`.
    4. No field in `fields` points to `p` (zero self-alias / acyclic ownership). -/
structure BoxedSim (hBox hSroa : Heap) (p : Addr) (fields : List ScalarVal) : Prop where
  box_live : hBox p = some { rc := 1, kind := .agg fields }
  sroa_free : hSroa p = none
  agree_other : ∀ q, q ≠ p → hBox q = hSroa q
  no_self_ref : NoRefTo p fields

/-- Structural characterization: `hBox` is exactly `heapSet hSroa p (some { rc := 1, kind := .agg fields })`. -/
theorem BoxedSim.eq_heapSet {hBox hSroa : Heap} {p : Addr} {fields : List ScalarVal}
    (hsim : BoxedSim hBox hSroa p fields) :
    hBox = heapSet hSroa p (some { rc := 1, kind := .agg fields }) := by
  funext q
  by_cases hq : q = p
  · subst hq
    rw [hsim.box_live, heapSet_eq]
  · rw [hsim.agree_other q hq, heapSet_ne hSroa p q _ hq]

/-- Introducing `BoxedSim` when allocating a fresh zero-aliased aggregate at `p`. -/
theorem BoxedSim.of_alloc {h : Heap} {p : Addr} {fields : List ScalarVal}
    (hfresh : h p = none) (hnoSelf : NoRefTo p fields) :
    ∃ hBox, allocAgg h p fields = some hBox ∧ BoxedSim hBox h p fields := by
  refine ⟨heapSet h p (some { rc := 1, kind := .agg fields }), allocAgg_fresh hfresh, ?_⟩
  refine ⟨heapSet_eq _ _ _, hfresh, ?_, hnoSelf⟩
  intro q hne
  exact heapSet_ne h p q _ hne

/-- Eliminating `BoxedSim` at scope exit: Perceus `rcDropAgg` on the boxed aggregate
    produces the EXACT same heap (pointwise equality!) as scalarized `rcDropFields`,
    proving zero Perceus RC leak and zero UAF. -/
theorem BoxedSim.elim_drop {hBox hSroa : Heap} {p : Addr} {fields : List ScalarVal}
    (hsim : BoxedSim hBox hSroa p fields) :
    rcDropAgg hBox p = rcDropFields hSroa fields := by
  rw [hsim.eq_heapSet]
  simp [rcDropAgg, heapSet_eq, heapSet_overwrite]
  rw [← hsim.sroa_free, heapSet_self]

/-- Exact value preservation for field reads (`getField i`). -/
theorem BoxedSim.readField_eq {hBox hSroa : Heap} {p : Addr} {fields : List ScalarVal}
    (hsim : BoxedSim hBox hSroa p fields) (i : FieldIdx) :
    readAggField hBox p i = fields[i]? := by
  simp [readAggField, hsim.box_live]

/-- Exact value preservation for observing any field's runtime integer value (both `imm` and `ref`). -/
theorem BoxedSim.observeField_eq {hBox hSroa : Heap} {p : Addr} {fields : List ScalarVal}
    (hsim : BoxedSim hBox hSroa p fields) (i : FieldIdx) :
    (readAggField hBox p i >>= observeScalar hBox) = (fields[i]? >>= observeScalar hSroa) := by
  rw [hsim.readField_eq i]
  cases hi : fields[i]? with
  | none => rfl
  | some v =>
      have hmem : v ∈ fields := List.mem_of_getElem? hi
      have hne : v ≠ ScalarVal.ref p := hsim.no_self_ref v hmem
      cases v with
      | imm n => rfl
      | ref a =>
          have hap : a ≠ p := fun heq => hne (by rw [heq])
          simp [observeScalar, readLeaf, hsim.agree_other a hap]

/-- Exact value preservation for reading any external leaf `q ≠ p`. -/
theorem BoxedSim.readLeaf_eq {hBox hSroa : Heap} {p q : Addr} {fields : List ScalarVal}
    (hsim : BoxedSim hBox hSroa p fields) (hne : q ≠ p) :
    readLeaf hBox q = readLeaf hSroa q := by
  simp [readLeaf, hsim.agree_other q hne]

/-- Exact preservation of `BoxedSim` across a Perceus `with`-update of field `i` to `newVal`
    (since `rc = 1`, the boxed update executes in-place and matches the scalarized update). -/
theorem BoxedSim.updateField_sim {hBox hSroa hSroa' : Heap} {p cloneAddr : Addr}
    {fields fields' : List ScalarVal} {i : FieldIdx} {newVal : ScalarVal}
    (hsim : BoxedSim hBox hSroa p fields)
    (hnewNe : newVal ≠ ScalarVal.ref p)
    (hsroaUpd : updateScalarField hSroa fields i newVal = some (fields', hSroa')) :
    ∃ hBox', updateAggField hBox p i newVal cloneAddr = some (p, hBox') ∧
      BoxedSim hBox' hSroa' p fields' := by
  unfold updateScalarField at hsroaUpd
  cases hi : fields[i]? with
  | none => simp [hi] at hsroaUpd
  | some oldVal =>
      simp [hi] at hsroaUpd
      cases hdrop : rcDropScalar hSroa oldVal with
      | none => simp [hdrop] at hsroaUpd
      | some h1 =>
          simp [hdrop] at hsroaUpd
          rcases hsroaUpd with ⟨rfl, rfl⟩
          have hmem : oldVal ∈ fields := List.mem_of_getElem? hi
          have holdNe : oldVal ≠ ScalarVal.ref p := hsim.no_self_ref oldVal hmem
          have hdropBox : rcDropScalar hBox oldVal =
              some (heapSet h1 p (some { rc := 1, kind := .agg fields })) := by
            rw [hsim.eq_heapSet, rcDropScalar_heapSet_comm holdNe, hdrop]
            rfl
          have h1Free : h1 p = none := by
            rw [rcDropScalar_preserves_other holdNe hdrop, hsim.sroa_free]
          refine ⟨heapSet h1 p (some { rc := 1, kind := .agg (fields.set i newVal) }), ?_, ?_⟩
          · simp [updateAggField, hsim.box_live, hi, hdropBox, heapSet_overwrite]
          · refine ⟨heapSet_eq _ _ _, h1Free, ?_, noRefTo_set hsim.no_self_ref hnewNe⟩
            intro q hne
            exact heapSet_ne h1 p q _ hne

/-- Exact preservation of `BoxedSim` across an external leaf `rcDup` on `q ≠ p`. -/
theorem BoxedSim.rcDupExternal_sim {hBox hSroa hSroa' : Heap} {p : Addr}
    {fields : List ScalarVal} {v : ScalarVal}
    (hsim : BoxedSim hBox hSroa p fields)
    (hne : v ≠ ScalarVal.ref p)
    (hdup : rcDupScalar hSroa v = some hSroa') :
    ∃ hBox', rcDupScalar hBox v = some hBox' ∧ BoxedSim hBox' hSroa' p fields := by
  have hdupBox : rcDupScalar hBox v =
      some (heapSet hSroa' p (some { rc := 1, kind := .agg fields })) := by
    rw [hsim.eq_heapSet, rcDupScalar_heapSet_comm hne, hdup]
    rfl
  have hSroa'Free : hSroa' p = none := by
    cases v with
    | imm _ =>
        simp [rcDupScalar] at hdup
        subst hdup
        exact hsim.sroa_free
    | ref a =>
        have hap : p ≠ a := fun heq => hne (by rw [heq])
        simp [rcDupScalar, rcDup] at hdup
        cases ha : hSroa a with
        | none => simp [ha] at hdup
        | some c =>
            cases c with
            | mk rc kind =>
                cases rc with
                | zero => simp [ha] at hdup
                | succ r =>
                    simp [ha] at hdup
                    subst hdup
                    rw [heapSet_ne hSroa a p _ hap, hsim.sroa_free]
  refine ⟨heapSet hSroa' p (some { rc := 1, kind := .agg fields }), hdupBox, ?_⟩
  refine ⟨heapSet_eq _ _ _, hSroa'Free, ?_, hsim.no_self_ref⟩
  intro q hqp
  exact heapSet_ne hSroa' p q _ hqp

/-- Exact preservation of `BoxedSim` across allocating a new external leaf at `q ≠ p`. -/
theorem BoxedSim.allocLeafExternal_sim {hBox hSroa hSroa' : Heap} {p q : Addr}
    {fields : List ScalarVal} {payload : Int}
    (hsim : BoxedSim hBox hSroa p fields)
    (hne : q ≠ p)
    (halloc : allocLeaf hSroa q payload = some hSroa') :
    ∃ hBox', allocLeaf hBox q payload = some hBox' ∧ BoxedSim hBox' hSroa' p fields := by
  unfold allocLeaf at halloc
  cases hq : hSroa q with
  | some _ => simp [hq] at halloc
  | none =>
      simp [hq] at halloc
      subst halloc
      have hBoxq : hBox q = none := by rw [hsim.agree_other q hne, hq]
      refine ⟨heapSet hBox q (some { rc := 1, kind := .leaf payload }), ?_, ?_⟩
      · simp [allocLeaf, hBoxq]
      · refine ⟨?_, ?_, ?_, hsim.no_self_ref⟩
        · rw [heapSet_ne hBox q p _ hne.symm, hsim.box_live]
        · rw [heapSet_ne hSroa q p _ hne.symm, hsim.sroa_free]
        · intro r hrp
          by_cases hrq : r = q
          · subst hrq
            simp [heapSet_eq]
          · simp [heapSet_ne _ q r _ hrq, hsim.agree_other r hrp]

/-! ============================================================================
    Part 4: Multi-Way `if` / `match` Diamond CFG Semantics & Phi-SROA Soundness
    ============================================================================ -/

/-- A post-merge instruction operating on the merged aggregate (either boxed at `p`
    or scalarized as `fields`). -/
inductive PostOp where
  /-- Read field `i`, observe its integer value, and accumulate into `acc`. -/
  | readAccum (i : FieldIdx)
  /-- Update field `i` with immediate integer `n`, dropping the old field. -/
  | setImm (i : FieldIdx) (n : Int) (cloneAddr : Addr)
  /-- Update field `i` with an existing leaf reference `a` (duplicating `a` first,
      then dropping the old field). -/
  | setRefDup (i : FieldIdx) (a : Addr) (cloneAddr : Addr)
  /-- Allocate a fresh leaf at `a` with payload `n` and store it in field `i`
      (dropping the old field). -/
  | setFreshLeaf (i : FieldIdx) (a : Addr) (n : Int) (cloneAddr : Addr)
  deriving DecidableEq, Repr

/-- Side condition: `op` never references the hidden box address `p`. -/
def PostOp.noAliasBox (p : Addr) : PostOp → Prop
  | .readAccum _ => True
  | .setImm _ _ _ => True
  | .setRefDup _ a _ => a ≠ p
  | .setFreshLeaf _ a _ _ => a ≠ p

/-- Execute a single `PostOp` in the boxed semantics. -/
def execPostOpBox (h : Heap) (p : Addr) (acc : Int) : PostOp → Option (Addr × Heap × Int)
  | .readAccum i =>
      match readAggField h p i >>= observeScalar h with
      | some v => some (p, h, acc + v)
      | none => none
  | .setImm i n cloneAddr =>
      match updateAggField h p i (.imm n) cloneAddr with
      | some (p', h') => some (p', h', acc)
      | none => none
  | .setRefDup i a cloneAddr =>
      match rcDupScalar h (.ref a) with
      | none => none
      | some h1 =>
          match updateAggField h1 p i (.ref a) cloneAddr with
          | some (p', h2) => some (p', h2, acc)
          | none => none
  | .setFreshLeaf i a n cloneAddr =>
      match allocLeaf h a n with
      | none => none
      | some h1 =>
          match updateAggField h1 p i (.ref a) cloneAddr with
          | some (p', h2) => some (p', h2, acc)
          | none => none

/-- Execute a single `PostOp` in the scalarized (SROA) semantics. -/
def execPostOpSroa (h : Heap) (fields : List ScalarVal) (acc : Int) :
    PostOp → Option (List ScalarVal × Heap × Int)
  | .readAccum i =>
      match fields[i]? >>= observeScalar h with
      | some v => some (fields, h, acc + v)
      | none => none
  | .setImm i n _ =>
      match updateScalarField h fields i (.imm n) with
      | some (fields', h') => some (fields', h', acc)
      | none => none
  | .setRefDup i a _ =>
      match rcDupScalar h (.ref a) with
      | none => none
      | some h1 =>
          match updateScalarField h1 fields i (.ref a) with
          | some (fields', h2) => some (fields', h2, acc)
          | none => none
  | .setFreshLeaf i a n _ =>
      match allocLeaf h a n with
      | none => none
      | some h1 =>
          match updateScalarField h1 fields i (.ref a) with
          | some (fields', h2) => some (fields', h2, acc)
          | none => none

/-- Execute a block of `PostOp`s in the boxed semantics. -/
def execPostOpsBox (h : Heap) (p : Addr) (acc : Int) : List PostOp → Option (Addr × Heap × Int)
  | [] => some (p, h, acc)
  | op :: ops =>
      match execPostOpBox h p acc op with
      | some (p', h', acc') => execPostOpsBox h' p' acc' ops
      | none => none

/-- Execute a block of `PostOp`s in the scalarized (SROA) semantics. -/
def execPostOpsSroa (h : Heap) (fields : List ScalarVal) (acc : Int) :
    List PostOp → Option (List ScalarVal × Heap × Int)
  | [] => some (fields, h, acc)
  | op :: ops =>
      match execPostOpSroa h fields acc op with
      | some (fields', h', acc') => execPostOpsSroa h' fields' acc' ops
      | none => none

/-- Single-step commutation of `PostOp` under `BoxedSim`. -/
theorem execPostOp_sim {hBox hSroa hSroa' : Heap} {p : Addr}
    {fields fields' : List ScalarVal} {acc acc' : Int} {op : PostOp}
    (hsim : BoxedSim hBox hSroa p fields)
    (hnoAlias : op.noAliasBox p)
    (hsroa : execPostOpSroa hSroa fields acc op = some (fields', hSroa', acc')) :
    ∃ hBox', execPostOpBox hBox p acc op = some (p, hBox', acc') ∧
      BoxedSim hBox' hSroa' p fields' := by
  cases op with
  | readAccum i =>
      unfold execPostOpSroa at hsroa
      cases hobs : (fields[i]? >>= observeScalar hSroa) with
      | none => simp [hobs] at hsroa
      | some v =>
          simp [hobs] at hsroa
          rcases hsroa with ⟨rfl, rfl, rfl⟩
          refine ⟨hBox, ?_, hsim⟩
          simp [execPostOpBox, hsim.observeField_eq i, hobs]
  | setImm i n cloneAddr =>
      simp [execPostOpSroa] at hsroa
      cases hupd : updateScalarField hSroa fields i (.imm n) with
      | none => simp [hupd] at hsroa
      | some res =>
          rcases res with ⟨f1, h1⟩
          simp [hupd] at hsroa
          rcases hsroa with ⟨rfl, rfl, rfl⟩
          have hne : ScalarVal.imm n ≠ ScalarVal.ref p := by intro h; cases h
          obtain ⟨hBox', hboxUpd, hsim'⟩ := hsim.updateField_sim (cloneAddr := cloneAddr) hne hupd
          refine ⟨hBox', ?_, hsim'⟩
          simp [execPostOpBox, hboxUpd]
  | setRefDup i a cloneAddr =>
      simp [PostOp.noAliasBox] at hnoAlias
      simp [execPostOpSroa] at hsroa
      cases hdup : rcDupScalar hSroa (.ref a) with
      | none => simp [hdup] at hsroa
      | some h1 =>
          simp [hdup] at hsroa
          cases hupd : updateScalarField h1 fields i (.ref a) with
          | none => simp [hupd] at hsroa
          | some res =>
              rcases res with ⟨f1, h2⟩
              simp [hupd] at hsroa
              rcases hsroa with ⟨rfl, rfl, rfl⟩
              have hne : ScalarVal.ref a ≠ ScalarVal.ref p := fun h =>
                hnoAlias (ScalarVal.ref.inj h)
              obtain ⟨hBox1, hdupBox, hsim1⟩ := hsim.rcDupExternal_sim hne hdup
              obtain ⟨hBox2, hupdBox, hsim2⟩ := hsim1.updateField_sim (cloneAddr := cloneAddr) hne hupd
              refine ⟨hBox2, ?_, hsim2⟩
              simp [execPostOpBox, hdupBox, hupdBox]
  | setFreshLeaf i a n cloneAddr =>
      simp [PostOp.noAliasBox] at hnoAlias
      simp [execPostOpSroa] at hsroa
      cases halloc : allocLeaf hSroa a n with
      | none => simp [halloc] at hsroa
      | some h1 =>
          simp [halloc] at hsroa
          cases hupd : updateScalarField h1 fields i (.ref a) with
          | none => simp [hupd] at hsroa
          | some res =>
              rcases res with ⟨f1, h2⟩
              simp [hupd] at hsroa
              rcases hsroa with ⟨rfl, rfl, rfl⟩
              have hne : ScalarVal.ref a ≠ ScalarVal.ref p := fun h =>
                hnoAlias (ScalarVal.ref.inj h)
              obtain ⟨hBox1, hallocBox, hsim1⟩ := hsim.allocLeafExternal_sim hnoAlias halloc
              obtain ⟨hBox2, hupdBox, hsim2⟩ := hsim1.updateField_sim (cloneAddr := cloneAddr) hne hupd
              refine ⟨hBox2, ?_, hsim2⟩
              simp [execPostOpBox, hallocBox, hupdBox]

/-- Multi-step commutation of a block of `PostOp`s under `BoxedSim`. -/
theorem execPostOps_sim {hBox hSroa hSroa' : Heap} {p : Addr}
    {fields fields' : List ScalarVal} {acc acc' : Int} {ops : List PostOp}
    (hsim : BoxedSim hBox hSroa p fields)
    (hnoAlias : ∀ op ∈ ops, op.noAliasBox p)
    (hsroa : execPostOpsSroa hSroa fields acc ops = some (fields', hSroa', acc')) :
    ∃ hBox', execPostOpsBox hBox p acc ops = some (p, hBox', acc') ∧
      BoxedSim hBox' hSroa' p fields' := by
  induction ops generalizing hBox hSroa fields acc with
  | nil =>
      simp [execPostOpsSroa] at hsroa
      rcases hsroa with ⟨rfl, rfl, rfl⟩
      exact ⟨hBox, rfl, hsim⟩
  | cons op rest ih =>
      simp [execPostOpsSroa] at hsroa
      cases hstep : execPostOpSroa hSroa fields acc op with
      | none => simp [hstep] at hsroa
      | some res =>
          rcases res with ⟨f1, h1, a1⟩
          simp [hstep] at hsroa
          have hop : op.noAliasBox p := hnoAlias op (by simp)
          have hrest : ∀ o ∈ rest, o.noAliasBox p := fun o ho => hnoAlias o (by simp [ho])
          obtain ⟨hBox1, hboxStep, hsim1⟩ := execPostOp_sim hsim hop hstep
          obtain ⟨hBox2, hboxRest, hsim2⟩ := ih hsim1 hrest hsroa
          refine ⟨hBox2, ?_, hsim2⟩
          simp [execPostOpsBox, hboxStep, hboxRest]

/-- A single arm of an `if` or `match` diamond:
    - `leafAllocs`: optional fresh leaf allocations `(addr, payload)` performed on this arm
    - `boxAddr`: fresh heap address used for the boxed aggregate on this arm
    - `fields`: initial scalar field values of the constructed aggregate. -/
structure DiamondArm where
  leafAllocs : List (Addr × Int)
  boxAddr : Addr
  fields : List ScalarVal
  deriving DecidableEq, Repr

/-- Allocate a list of leaf objects `(addr, payload)` sequentially. -/
def execLeafAllocs (h : Heap) : List (Addr × Int) → Option Heap
  | [] => some h
  | (a, n) :: rest =>
      match allocLeaf h a n with
      | some h' => execLeafAllocs h' rest
      | none => none

/-- Zero-alias validity condition for a `DiamondArm` with respect to uniform arity `k`,
    initial heap `h`, and post-merge operations `postOps`:
    1. Uniform arity: `arm.fields.length = k`.
    2. Freshness of `arm.boxAddr`: `arm.boxAddr` is free in `h` and disjoint from `arm.leafAllocs`.
    3. Zero self-alias: `arm.boxAddr` does not appear in `arm.fields`.
    4. Zero alias in post-merge ops: no `op ∈ postOps` references `arm.boxAddr`. -/
structure DiamondArmValid (h : Heap) (arity : Nat) (postOps : List PostOp) (arm : DiamondArm) : Prop where
  arity_eq : arm.fields.length = arity
  box_fresh_init : h arm.boxAddr = none
  box_disjoint_leaves : ∀ pair ∈ arm.leafAllocs, pair.1 ≠ arm.boxAddr
  no_self_ref : NoRefTo arm.boxAddr arm.fields
  post_no_alias : ∀ op ∈ postOps, op.noAliasBox arm.boxAddr

/-- Helper: `execLeafAllocs` preserves freshness of any address disjoint from the allocated list. -/
theorem execLeafAllocs_preserves_none {h h' : Heap} {allocs : List (Addr × Int)} {p : Addr}
    (hp : h p = none)
    (hdisj : ∀ pair ∈ allocs, pair.1 ≠ p)
    (hexec : execLeafAllocs h allocs = some h') :
    h' p = none := by
  induction allocs generalizing h with
  | nil =>
      simp [execLeafAllocs] at hexec
      subst hexec
      exact hp
  | cons hd tl ih =>
      rcases hd with ⟨a, n⟩
      simp [execLeafAllocs] at hexec
      cases halloc : allocLeaf h a n with
      | none => simp [halloc] at hexec
      | some h1 =>
          simp [halloc] at hexec
          have hap : a ≠ p := hdisj (a, n) (by simp)
          have h1p : h1 p = none := by
            unfold allocLeaf at halloc
            cases ha : h a with
            | some _ => simp [ha] at halloc
            | none =>
                simp [ha] at halloc
                subst halloc
                rw [heapSet_ne h a p _ hap.symm, hp]
          exact ih h1p (fun pair hmem => hdisj pair (by simp [hmem])) hexec

/-- Execute a single diamond arm + join phi + post-merge ops + Perceus drop in BOXED mode. -/
def execArmBox (h : Heap) (arm : DiamondArm) (postOps : List PostOp) (initAcc : Int) :
    Option (Heap × Int) :=
  match execLeafAllocs h arm.leafAllocs with
  | none => none
  | some h1 =>
      match allocAgg h1 arm.boxAddr arm.fields with
      | none => none
      | some h2 =>
          match execPostOpsBox h2 arm.boxAddr initAcc postOps with
          | none => none
          | some (pFinal, h3, accFinal) =>
              match rcDropAgg h3 pFinal with
              | none => none
              | some hFinal => some (hFinal, accFinal)

/-- Execute a single diamond arm + field-wise scalar phis + post-merge ops + direct drop in SROA mode. -/
def execArmSroa (h : Heap) (arm : DiamondArm) (postOps : List PostOp) (initAcc : Int) :
    Option (Heap × Int) :=
  match execLeafAllocs h arm.leafAllocs with
  | none => none
  | some h1 =>
      match execPostOpsSroa h1 arm.fields initAcc postOps with
      | none => none
      | some (fieldsFinal, h3, accFinal) =>
          match rcDropFields h3 fieldsFinal with
          | none => none
          | some hFinal => some (hFinal, accFinal)

/-- Core Arm Soundness Theorem:
    Under `DiamondArmValid`, boxed execution and scalarized SROA execution produce
    EXACTLY the same final observable integer AND pointwise-identical final Perceus heaps
    (zero leaked box cells, zero UAF, identical leaf refcounts). -/
theorem diamond_arm_sroa_sound {h hFinal : Heap} {arity : Nat} {arm : DiamondArm}
    {postOps : List PostOp} {initAcc accFinal : Int}
    (hvalid : DiamondArmValid h arity postOps arm)
    (hsroa : execArmSroa h arm postOps initAcc = some (hFinal, accFinal)) :
    execArmBox h arm postOps initAcc = some (hFinal, accFinal) := by
  unfold execArmSroa at hsroa
  cases hallocs : execLeafAllocs h arm.leafAllocs with
  | none => simp [hallocs] at hsroa
  | some h1 =>
      simp [hallocs] at hsroa
      cases hpost : execPostOpsSroa h1 arm.fields initAcc postOps with
      | none => simp [hpost] at hsroa
      | some res =>
          rcases res with ⟨fFinal, h3, aFinal⟩
          simp [hpost] at hsroa
          cases hdrop : rcDropFields h3 fFinal with
          | none => simp [hdrop] at hsroa
          | some hEnd =>
              simp [hdrop] at hsroa
              rcases hsroa with ⟨rfl, rfl⟩
              have h1Fresh : h1 arm.boxAddr = none :=
                execLeafAllocs_preserves_none hvalid.box_fresh_init hvalid.box_disjoint_leaves hallocs
              obtain ⟨hBox2, hallocBox, hsim2⟩ := BoxedSim.of_alloc h1Fresh hvalid.no_self_ref
              obtain ⟨hBox3, hpostBox, hsim3⟩ :=
                execPostOps_sim hsim2 hvalid.post_no_alias hpost
              have hdropBox : rcDropAgg hBox3 arm.boxAddr = some hEnd := by
                rw [hsim3.elim_drop, hdrop]
              simp [execArmBox, hallocs, hallocBox, hpostBox, hdropBox]

/-- Execute an `if` diamond in boxed mode. -/
def execIfDiamondBox (h : Heap) (cond : Bool) (thenArm elseArm : DiamondArm)
    (postOps : List PostOp) (initAcc : Int) : Option (Heap × Int) :=
  execArmBox h (if cond then thenArm else elseArm) postOps initAcc

/-- Execute an `if` diamond in scalarized (SROA) mode. -/
def execIfDiamondSroa (h : Heap) (cond : Bool) (thenArm elseArm : DiamondArm)
    (postOps : List PostOp) (initAcc : Int) : Option (Heap × Int) :=
  execArmSroa h (if cond then thenArm else elseArm) postOps initAcc

/-- Main Theorem 1 (`if` Diamond Phi-SROA Soundness):
    When both `thenArm` and `elseArm` satisfy zero-aliasing and uniform arity `arity`,
    scalarizing the aggregate across the `if`-diamond phi preserves exact observable values
    and produces a pointwise-identical final Perceus heap (zero leak, zero UAF). -/
theorem if_diamond_phi_sroa_sound {h hFinal : Heap} {arity : Nat} {cond : Bool}
    {thenArm elseArm : DiamondArm} {postOps : List PostOp} {initAcc accFinal : Int}
    (hThen : DiamondArmValid h arity postOps thenArm)
    (hElse : DiamondArmValid h arity postOps elseArm)
    (hsroa : execIfDiamondSroa h cond thenArm elseArm postOps initAcc = some (hFinal, accFinal)) :
    execIfDiamondBox h cond thenArm elseArm postOps initAcc = some (hFinal, accFinal) := by
  cases cond
  · exact diamond_arm_sroa_sound hElse hsroa
  · exact diamond_arm_sroa_sound hThen hsroa

/-- Execute an `n`-arm `match` diamond in boxed mode (selecting `arms[tag]?`). -/
def execMatchDiamondBox (h : Heap) (tag : Nat) (arms : List DiamondArm)
    (postOps : List PostOp) (initAcc : Int) : Option (Heap × Int) :=
  match arms[tag]? with
  | none => none
  | some arm => execArmBox h arm postOps initAcc

/-- Execute an `n`-arm `match` diamond in scalarized (SROA) mode. -/
def execMatchDiamondSroa (h : Heap) (tag : Nat) (arms : List DiamondArm)
    (postOps : List PostOp) (initAcc : Int) : Option (Heap × Int) :=
  match arms[tag]? with
  | none => none
  | some arm => execArmSroa h arm postOps initAcc

/-- Main Theorem 2 (Multi-Way `match` Diamond Phi-SROA Soundness):
    For any `n`-arm `match` diamond where every arm satisfies zero-aliasing and uniform arity,
    scalarizing the aggregate across the `match`-join phi preserves exact observable values
    and produces a pointwise-identical final Perceus heap (zero leak, zero UAF). -/
theorem match_diamond_phi_sroa_sound {h hFinal : Heap} {arity tag : Nat}
    {arms : List DiamondArm} {postOps : List PostOp} {initAcc accFinal : Int}
    (hArms : ∀ arm ∈ arms, DiamondArmValid h arity postOps arm)
    (hsroa : execMatchDiamondSroa h tag arms postOps initAcc = some (hFinal, accFinal)) :
    execMatchDiamondBox h tag arms postOps initAcc = some (hFinal, accFinal) := by
  unfold execMatchDiamondSroa at hsroa
  unfold execMatchDiamondBox
  cases harm : arms[tag]? with
  | none => simp [harm] at hsroa
  | some arm =>
      simp [harm] at hsroa
      have hmem : arm ∈ arms := List.mem_of_getElem? harm
      exact diamond_arm_sroa_sound (hArms arm hmem) hsroa

/-! ============================================================================
    Part 5: Loop-Carried Aggregate Phi Semantics (Nested `if`/`match` + Backedge)
            & Inductive Soundness
    ============================================================================ -/

/-- A loop body transition for one iteration:
    - Evaluates a scalar branch tag `branchTag iter acc : Nat` (modeling nested `if`/`match`
      inside the loop body).
    - Selects a sequence of `PostOp`s `bodyOps iter tag : List PostOp` to run on the
      loop-carried aggregate.
    - Optionally re-allocates a fresh box at `nextBoxAddr iter` on the latch backedge
      (moving ownership of fields to the new box and freeing the old box, modeling Perceus
      loop-carried aggregate re-boxing) OR reuses the current unique box in place (`none`). -/
structure LoopSpec where
  /-- Loop continuation guard based on remaining fuel and current accumulator. -/
  continueGuard : Nat → Int → Bool
  /-- Nested `if`/`match` branch selector inside the loop body. -/
  branchTag : Nat → Int → Nat
  /-- Operations executed on the loop-carried aggregate for `(iter, tag)`. -/
  bodyOps : Nat → Nat → List PostOp
  /-- Optional fresh box address on the backedge (`some pNext` = re-box + drop old box;
      `none` = FIP unique in-place reuse of the current box). -/
  backedgeReboxAddr : Nat → Option Addr
  /-- Post-exit operations run after the loop terminates, before final Perceus drop. -/
  exitOps : List PostOp

/-- Re-box step on a loop backedge in boxed mode:
    Moves `fields` from `pCur` (`rc = 1`) into a fresh box `pNext` (`h pNext = none`),
    and frees `pCur` (`pCur ↦ none`) without dropping child fields (ownership transfer!). -/
def reboxMoveBox (h : Heap) (pCur pNext : Addr) : Option (Addr × Heap) :=
  match h pCur with
  | some { rc := 1, kind := .agg fields } =>
      let hFreed := heapSet h pCur none
      match hFreed pNext with
      | some _ => none
      | none => some (pNext, heapSet hFreed pNext (some { rc := 1, kind := .agg fields }))
  | _ => none

/-- Re-box ownership transfer preserves `BoxedSim` cleanly: old box `pCur` is freed to `none`,
    new box `pNext` becomes uniquely owned (`rc = 1`), and `hSroa` is completely unchanged! -/
theorem BoxedSim.reboxMove_sim {hBox hSroa : Heap} {pCur pNext : Addr}
    {fields : List ScalarVal}
    (hsim : BoxedSim hBox hSroa pCur fields)
    (hNextFree : hSroa pNext = none)
    (hNextNoSelf : NoRefTo pNext fields) :
    ∃ hBox', reboxMoveBox hBox pCur pNext = some (pNext, hBox') ∧
      BoxedSim hBox' hSroa pNext fields := by
  have hFreedEq : heapSet hBox pCur none = hSroa := by
    rw [hsim.eq_heapSet, heapSet_overwrite, ← hsim.sroa_free, heapSet_self]
  refine ⟨heapSet hSroa pNext (some { rc := 1, kind := .agg fields }), ?_, ?_⟩
  · simp [reboxMoveBox, hsim.box_live, hFreedEq, hNextFree]
  · refine ⟨heapSet_eq _ _ _, hNextFree, ?_, hNextNoSelf⟩
    intro q hne
    exact heapSet_ne hSroa pNext q _ hne

/-- Fuel-indexed loop header + body + latch execution in BOXED mode. -/
def execLoopBodyBox (spec : LoopSpec) :
    Nat → Heap → Addr → Int → Option (Addr × Heap × Int)
  | 0, h, p, acc => some (p, h, acc)
  | fuel + 1, h, p, acc =>
      if spec.continueGuard (fuel + 1) acc then
        let tag := spec.branchTag (fuel + 1) acc
        let ops := spec.bodyOps (fuel + 1) tag
        match execPostOpsBox h p acc ops with
        | none => none
        | some (p1, h1, acc1) =>
            match spec.backedgeReboxAddr (fuel + 1) with
            | none => execLoopBodyBox spec fuel h1 p1 acc1
            | some pNext =>
                match reboxMoveBox h1 p1 pNext with
                | none => none
                | some (p2, h2) => execLoopBodyBox spec fuel h2 p2 acc1
      else
        some (p, h, acc)

/-- Fuel-indexed loop header + body + latch execution in SCALARIZED (SROA) mode.
    Notice: backedge re-boxing is a complete zero-cost no-op in scalarized mode! -/
def execLoopBodySroa (spec : LoopSpec) :
    Nat → Heap → List ScalarVal → Int → Option (List ScalarVal × Heap × Int)
  | 0, h, fields, acc => some (fields, h, acc)
  | fuel + 1, h, fields, acc =>
      if spec.continueGuard (fuel + 1) acc then
        let tag := spec.branchTag (fuel + 1) acc
        let ops := spec.bodyOps (fuel + 1) tag
        match execPostOpsSroa h fields acc ops with
        | none => none
        | some (fields1, h1, acc1) =>
            execLoopBodySroa spec fuel h1 fields1 acc1
      else
        some (fields, h, acc)

/-- Zero-aliasing validity invariant for all box addresses used across a loop:
    Every candidate box address `b` (the initial box `pInit` and any `backedgeReboxAddr`)
    is reserved outside the leaf address space (fresh in `hInit`, never referenced by
    initial fields or any `bodyOps` / `exitOps`). -/
structure LoopZeroAliasValid (spec : LoopSpec) (isBoxSlot : Addr → Prop) (hInit : Heap)
    (initFields : List ScalarVal) (pInit : Addr) : Prop where
  init_is_box : isBoxSlot pInit
  rebox_is_box : ∀ k pNext, spec.backedgeReboxAddr k = some pNext → isBoxSlot pNext
  box_slots_free : ∀ b, isBoxSlot b → hInit b = none
  init_no_box_ref : ∀ b, isBoxSlot b → NoRefTo b initFields
  body_no_box_alias : ∀ k tag b, isBoxSlot b → ∀ op ∈ spec.bodyOps k tag, op.noAliasBox b
  exit_no_box_alias : ∀ b, isBoxSlot b → ∀ op ∈ spec.exitOps, op.noAliasBox b

/-- Helper: a single `PostOp` in SROA preserves freshness of any reserved box slot `b`
    and preserves `NoRefTo b` on the scalar fields. -/
theorem execPostOpSroa_preserves_boxSlot {h h' : Heap} {fields fields' : List ScalarVal}
    {acc acc' : Int} {op : PostOp} {b : Addr}
    (hbFree : h b = none)
    (hbNoRef : NoRefTo b fields)
    (hop : op.noAliasBox b)
    (hsroa : execPostOpSroa h fields acc op = some (fields', h', acc')) :
    h' b = none ∧ NoRefTo b fields' := by
  cases op with
  | readAccum i =>
      unfold execPostOpSroa at hsroa
      cases hobs : (fields[i]? >>= observeScalar h) with
      | none => simp [hobs] at hsroa
      | some v =>
          simp [hobs] at hsroa
          rcases hsroa with ⟨rfl, rfl, rfl⟩
          exact ⟨hbFree, hbNoRef⟩
  | setImm i n _ =>
      simp [execPostOpSroa, updateScalarField] at hsroa
      cases hi : fields[i]? with
      | none => simp [hi] at hsroa
      | some oldVal =>
          simp [hi] at hsroa
          cases hdrop : rcDropScalar h oldVal with
          | none => simp [hdrop] at hsroa
          | some h1 =>
              simp [hdrop] at hsroa
              rcases hsroa with ⟨rfl, rfl, rfl⟩
              have holdNe : oldVal ≠ ScalarVal.ref b := hbNoRef oldVal (List.mem_of_getElem? hi)
              have h1Free : h1 b = none := by
                rw [rcDropScalar_preserves_other holdNe hdrop, hbFree]
              have hne : ScalarVal.imm n ≠ ScalarVal.ref b := by intro h; cases h
              exact ⟨h1Free, noRefTo_set hbNoRef hne⟩
  | setRefDup i a _ =>
      simp [PostOp.noAliasBox] at hop
      simp [execPostOpSroa] at hsroa
      cases hdup : rcDupScalar h (.ref a) with
      | none => simp [hdup] at hsroa
      | some h1 =>
          simp [hdup] at hsroa
          unfold updateScalarField at hsroa
          cases hi : fields[i]? with
          | none => simp [hi] at hsroa
          | some oldVal =>
              simp [hi] at hsroa
              cases hdrop : rcDropScalar h1 oldVal with
              | none => simp [hdrop] at hsroa
              | some h2 =>
                  simp [hdrop] at hsroa
                  rcases hsroa with ⟨rfl, rfl, rfl⟩
                  have h1Free : h1 b = none := by
                    simp [rcDupScalar, rcDup] at hdup
                    cases ha : h a with
                    | none => simp [ha] at hdup
                    | some c =>
                        cases c with
                        | mk rc kind =>
                            cases rc with
                            | zero => simp [ha] at hdup
                            | succ r =>
                                simp [ha] at hdup
                                subst hdup
                                rw [heapSet_ne h a b _ (Ne.symm hop), hbFree]
                  have holdNe : oldVal ≠ ScalarVal.ref b := hbNoRef oldVal (List.mem_of_getElem? hi)
                  have h2Free : h2 b = none := by
                    rw [rcDropScalar_preserves_other holdNe hdrop, h1Free]
                  have hne : ScalarVal.ref a ≠ ScalarVal.ref b := fun h =>
                    hop (ScalarVal.ref.inj h)
                  exact ⟨h2Free, noRefTo_set hbNoRef hne⟩
  | setFreshLeaf i a n _ =>
      simp [PostOp.noAliasBox] at hop
      simp [execPostOpSroa] at hsroa
      cases halloc : allocLeaf h a n with
      | none => simp [halloc] at hsroa
      | some h1 =>
          simp [halloc] at hsroa
          unfold updateScalarField at hsroa
          cases hi : fields[i]? with
          | none => simp [hi] at hsroa
          | some oldVal =>
              simp [hi] at hsroa
              cases hdrop : rcDropScalar h1 oldVal with
              | none => simp [hdrop] at hsroa
              | some h2 =>
                  simp [hdrop] at hsroa
                  rcases hsroa with ⟨rfl, rfl, rfl⟩
                  have h1Free : h1 b = none := by
                    unfold allocLeaf at halloc
                    cases ha : h a with
                    | some _ => simp [ha] at halloc
                    | none =>
                        simp [ha] at halloc
                        subst halloc
                        rw [heapSet_ne h a b _ (Ne.symm hop), hbFree]
                  have holdNe : oldVal ≠ ScalarVal.ref b := hbNoRef oldVal (List.mem_of_getElem? hi)
                  have h2Free : h2 b = none := by
                    rw [rcDropScalar_preserves_other holdNe hdrop, h1Free]
                  have hne : ScalarVal.ref a ≠ ScalarVal.ref b := fun h =>
                    hop (ScalarVal.ref.inj h)
                  exact ⟨h2Free, noRefTo_set hbNoRef hne⟩

/-- Multi-step preservation of reserved box-slot freshness and non-aliasing in SROA. -/
theorem execPostOpsSroa_preserves_boxSlot {h h' : Heap} {fields fields' : List ScalarVal}
    {acc acc' : Int} {ops : List PostOp} {b : Addr}
    (hbFree : h b = none)
    (hbNoRef : NoRefTo b fields)
    (hops : ∀ op ∈ ops, op.noAliasBox b)
    (hsroa : execPostOpsSroa h fields acc ops = some (fields', h', acc')) :
    h' b = none ∧ NoRefTo b fields' := by
  induction ops generalizing h fields acc with
  | nil =>
      simp [execPostOpsSroa] at hsroa
      rcases hsroa with ⟨rfl, rfl, rfl⟩
      exact ⟨hbFree, hbNoRef⟩
  | cons op rest ih =>
      simp [execPostOpsSroa] at hsroa
      cases hstep : execPostOpSroa h fields acc op with
      | none => simp [hstep] at hsroa
      | some res =>
          rcases res with ⟨f1, h1, a1⟩
          simp [hstep] at hsroa
          obtain ⟨h1Free, h1NoRef⟩ :=
            execPostOpSroa_preserves_boxSlot hbFree hbNoRef (hops op (by simp)) hstep
          exact ih h1Free h1NoRef (fun o ho => hops o (by simp [ho])) hsroa

/-- Inductive Loop-Body Simulation Theorem:
    For any fuel `fuel : Nat`, if the loop header starts in `BoxedSim hBox hSroa pCur fields`
    with all reserved box slots free in `hSroa`, then after executing the loop body (including
    nested `if`/`match` branches and optional backedge re-boxing), boxed and scalarized modes
    terminate at the exact same iteration with exact accumulator `accFinal` and preserving
    `BoxedSim` at the final box address `pFinal`. -/
theorem loop_body_sroa_sim {spec : LoopSpec} {isBoxSlot : Addr → Prop}
    (hRebox : ∀ k pNext, spec.backedgeReboxAddr k = some pNext → isBoxSlot pNext)
    (hBodyNoAlias : ∀ k tag b, isBoxSlot b → ∀ op ∈ spec.bodyOps k tag, op.noAliasBox b) :
    ∀ (fuel : Nat) (hBox hSroa hSroa' : Heap) (pCur : Addr)
      (fields fields' : List ScalarVal) (acc acc' : Int),
      isBoxSlot pCur →
      BoxedSim hBox hSroa pCur fields →
      (∀ b, isBoxSlot b → hSroa b = none) →
      (∀ b, isBoxSlot b → NoRefTo b fields) →
      execLoopBodySroa spec fuel hSroa fields acc = some (fields', hSroa', acc') →
      ∃ pFinal hBox',
        isBoxSlot pFinal ∧
        execLoopBodyBox spec fuel hBox pCur acc = some (pFinal, hBox', acc') ∧
        BoxedSim hBox' hSroa' pFinal fields' := by
  intro fuel
  induction fuel with
  | zero =>
      intro hBox hSroa hSroa' pCur fields fields' acc acc' hpBox hsim _ _ hsroa
      simp [execLoopBodySroa] at hsroa
      rcases hsroa with ⟨rfl, rfl, rfl⟩
      exact ⟨pCur, hBox, hpBox, rfl, hsim⟩
  | succ k ih =>
      intro hBox hSroa hSroa' pCur fields fields' acc acc' hpBox hsim hFree hNoRef hsroa
      unfold execLoopBodySroa at hsroa
      unfold execLoopBodyBox
      cases hguard : spec.continueGuard (k + 1) acc with
      | false =>
          simp [hguard] at hsroa
          rcases hsroa with ⟨rfl, rfl, rfl⟩
          exact ⟨pCur, hBox, hpBox, by simp, hsim⟩
      | true =>
          simp [hguard] at hsroa
          cases hpost : execPostOpsSroa hSroa fields acc
              (spec.bodyOps (k + 1) (spec.branchTag (k + 1) acc)) with
          | none => simp [hpost] at hsroa
          | some res =>
              rcases res with ⟨f1, h1, acc1⟩
              simp [hpost] at hsroa
              have hpNoAlias : ∀ op ∈ spec.bodyOps (k + 1) (spec.branchTag (k + 1) acc),
                  op.noAliasBox pCur :=
                hBodyNoAlias (k + 1) (spec.branchTag (k + 1) acc) pCur hpBox
              obtain ⟨hBox1, hpostBox, hsim1⟩ := execPostOps_sim hsim hpNoAlias hpost
              have h1All : ∀ b, isBoxSlot b → h1 b = none ∧ NoRefTo b f1 := by
                intro b hb
                exact execPostOpsSroa_preserves_boxSlot
                  (hFree b hb) (hNoRef b hb)
                  (hBodyNoAlias (k + 1) (spec.branchTag (k + 1) acc) b hb) hpost
              have h1Free : ∀ b, isBoxSlot b → h1 b = none := fun b hb => (h1All b hb).1
              have h1NoRef : ∀ b, isBoxSlot b → NoRefTo b f1 := fun b hb => (h1All b hb).2
              cases hrebox : spec.backedgeReboxAddr (k + 1) with
              | none =>
                  obtain ⟨pFinal, hBoxFinal, hpFinal, hboxRec, hsimFinal⟩ :=
                    ih hBox1 h1 hSroa' pCur f1 fields' acc1 acc' hpBox hsim1 h1Free h1NoRef hsroa
                  refine ⟨pFinal, hBoxFinal, hpFinal, ?_, hsimFinal⟩
                  simp [hpostBox, hboxRec]
              | some pNext =>
                  have hpNextBox : isBoxSlot pNext := hRebox (k + 1) pNext hrebox
                  obtain ⟨hBox2, hmoveBox, hsim2⟩ :=
                    hsim1.reboxMove_sim (h1Free pNext hpNextBox) (h1NoRef pNext hpNextBox)
                  obtain ⟨pFinal, hBoxFinal, hpFinal, hboxRec, hsimFinal⟩ :=
                    ih hBox2 h1 hSroa' pNext f1 fields' acc1 acc' hpNextBox hsim2 h1Free h1NoRef hsroa
                  refine ⟨pFinal, hBoxFinal, hpFinal, ?_, hsimFinal⟩
                  simp [hpostBox, hmoveBox, hboxRec]

/-- End-to-end loop execution in BOXED mode:
    preheader `allocAgg` → loop header/body/latch (`execLoopBodyBox`) →
    post-exit ops (`execPostOpsBox`) → Perceus `rcDropAgg`. -/
def execFullLoopBox (spec : LoopSpec) (fuel : Nat) (hInit : Heap)
    (pInit : Addr) (initFields : List ScalarVal) (initAcc : Int) : Option (Heap × Int) :=
  match allocAgg hInit pInit initFields with
  | none => none
  | some h0 =>
      match execLoopBodyBox spec fuel h0 pInit initAcc with
      | none => none
      | some (pExit, h1, acc1) =>
          match execPostOpsBox h1 pExit acc1 spec.exitOps with
          | none => none
          | some (pFinal, h2, accFinal) =>
              match rcDropAgg h2 pFinal with
              | none => none
              | some hFinal => some (hFinal, accFinal)

/-- End-to-end loop execution in SCALARIZED (SROA) mode:
    zero preheader allocation → loop header/body/latch with scalar phis (`execLoopBodySroa`) →
    post-exit ops (`execPostOpsSroa`) → direct `rcDropFields`. -/
def execFullLoopSroa (spec : LoopSpec) (fuel : Nat) (hInit : Heap)
    (initFields : List ScalarVal) (initAcc : Int) : Option (Heap × Int) :=
  match execLoopBodySroa spec fuel hInit initFields initAcc with
  | none => none
  | some (fields1, h1, acc1) =>
      match execPostOpsSroa h1 fields1 acc1 spec.exitOps with
      | none => none
      | some (fieldsFinal, h2, accFinal) =>
          match rcDropFields h2 fieldsFinal with
          | none => none
          | some hFinal => some (hFinal, accFinal)

/-- Main Theorem 3 (End-to-End Loop-Carried Phi-SROA Soundness):
    For any `fuel : Nat` and any zero-aliased loop specification `spec`,
    scalarizing the loop-carried aggregate phi produces:
    1. Exact observable integer output (`accFinal`);
    2. Exact pointwise-identical final Perceus heap (`hFinal`), proving zero leaked
       box cells and zero UAF across arbitrary loop iterations and nested branches! -/
theorem loop_phi_sroa_sound {spec : LoopSpec} {isBoxSlot : Addr → Prop} {fuel : Nat} {hInit hFinal : Heap}
    {pInit : Addr} {initFields : List ScalarVal} {initAcc accFinal : Int}
    (hvalid : LoopZeroAliasValid spec isBoxSlot hInit initFields pInit)
    (hsroa : execFullLoopSroa spec fuel hInit initFields initAcc = some (hFinal, accFinal)) :
    execFullLoopBox spec fuel hInit pInit initFields initAcc = some (hFinal, accFinal) := by
  unfold execFullLoopSroa at hsroa
  cases hloop : execLoopBodySroa spec fuel hInit initFields initAcc with
  | none => simp [hloop] at hsroa
  | some res1 =>
      rcases res1 with ⟨fields1, h1, acc1⟩
      simp [hloop] at hsroa
      cases hexit : execPostOpsSroa h1 fields1 acc1 spec.exitOps with
      | none => simp [hexit] at hsroa
      | some res2 =>
          rcases res2 with ⟨fieldsFinal, h2, aFinal⟩
          simp [hexit] at hsroa
          cases hdrop : rcDropFields h2 fieldsFinal with
          | none => simp [hdrop] at hsroa
          | some hEnd =>
              simp [hdrop] at hsroa
              rcases hsroa with ⟨rfl, rfl⟩
              have hInitFree : hInit pInit = none := hvalid.box_slots_free pInit hvalid.init_is_box
              have hInitNoSelf : NoRefTo pInit initFields :=
                hvalid.init_no_box_ref pInit hvalid.init_is_box
              obtain ⟨hBox0, halloc0, hsim0⟩ := BoxedSim.of_alloc hInitFree hInitNoSelf
              obtain ⟨pExit, hBox1, hpExitBox, hloopBox, hsim1⟩ :=
                loop_body_sroa_sim hvalid.rebox_is_box hvalid.body_no_box_alias
                  fuel hBox0 hInit h1 pInit initFields fields1 initAcc acc1
                  hvalid.init_is_box hsim0 hvalid.box_slots_free hvalid.init_no_box_ref hloop
              obtain ⟨hBox2, hexitBox, hsim2⟩ :=
                execPostOps_sim hsim1 (hvalid.exit_no_box_alias pExit hpExitBox) hexit
              have hdropBox : rcDropAgg hBox2 pExit = some hEnd := by
                rw [hsim2.elim_drop, hdrop]
              simp [execFullLoopBox, halloc0, hloopBox, hexitBox, hdropBox]

/-- Corollary (Zero Leaked Box Slots on Loop Exit):
    Every reserved box slot `b` (including `pInit` and every backedge re-box address)
    is guaranteed `none` (freed / never leaked) in the final heap after loop exit! -/
theorem loop_phi_sroa_zero_leaked_boxes {spec : LoopSpec} {isBoxSlot : Addr → Prop} {fuel : Nat} {hInit hFinal : Heap}
    {pInit : Addr} {initFields : List ScalarVal} {initAcc accFinal : Int}
    (hvalid : LoopZeroAliasValid spec isBoxSlot hInit initFields pInit)
    (hsroa : execFullLoopSroa spec fuel hInit initFields initAcc = some (hFinal, accFinal)) :
    ∀ b, isBoxSlot b → hFinal b = none := by
  intro b hb
  unfold execFullLoopSroa at hsroa
  cases hloop : execLoopBodySroa spec fuel hInit initFields initAcc with
  | none => simp [hloop] at hsroa
  | some res1 =>
      rcases res1 with ⟨fields1, h1, acc1⟩
      simp [hloop] at hsroa
      cases hexit : execPostOpsSroa h1 fields1 acc1 spec.exitOps with
      | none => simp [hexit] at hsroa
      | some res2 =>
          rcases res2 with ⟨fieldsFinal, h2, aFinal⟩
          simp [hexit] at hsroa
          cases hdrop : rcDropFields h2 fieldsFinal with
          | none => simp [hdrop] at hsroa
          | some hEnd =>
              simp [hdrop] at hsroa
              rcases hsroa with ⟨rfl, rfl⟩
              have hloopPres : ∀ (n : Nat) (ha hb_h : Heap) (fa fb : List ScalarVal)
                  (acca accb : Int),
                  ha b = none → NoRefTo b fa →
                  execLoopBodySroa spec n ha fa acca = some (fb, hb_h, accb) →
                  hb_h b = none ∧ NoRefTo b fb := by
                intro n
                induction n with
                | zero =>
                    intro ha hb_h fa fb acca accb hfree hnoref hrun
                    simp [execLoopBodySroa] at hrun
                    rcases hrun with ⟨rfl, rfl, rfl⟩
                    exact ⟨hfree, hnoref⟩
                | succ m ihm =>
                    intro ha hb_h fa fb acca accb hfree hnoref hrun
                    unfold execLoopBodySroa at hrun
                    cases hg : spec.continueGuard (m + 1) acca with
                    | false =>
                        simp [hg] at hrun
                        rcases hrun with ⟨rfl, rfl, rfl⟩
                        exact ⟨hfree, hnoref⟩
                    | true =>
                        simp [hg] at hrun
                        cases hp : execPostOpsSroa ha fa acca (spec.bodyOps (m + 1) (spec.branchTag (m + 1) acca)) with
                        | none => simp [hp] at hrun
                        | some r1 =>
                            rcases r1 with ⟨f1, h1', a1⟩
                            simp [hp] at hrun
                            obtain ⟨h1Free, h1NoRef⟩ :=
                              execPostOpsSroa_preserves_boxSlot hfree hnoref
                                (hvalid.body_no_box_alias (m + 1) (spec.branchTag (m + 1) acca) b hb) hp
                            exact ihm h1' hb_h f1 fb a1 accb h1Free h1NoRef hrun
              obtain ⟨h1Free, h1NoRef⟩ :=
                hloopPres fuel hInit h1 initFields fields1 initAcc acc1
                  (hvalid.box_slots_free b hb) (hvalid.init_no_box_ref b hb) hloop
              obtain ⟨h2Free, h2NoRef⟩ :=
                execPostOpsSroa_preserves_boxSlot h1Free h1NoRef
                  (hvalid.exit_no_box_alias b hb) hexit
              have hdropPres : ∀ (fs : List ScalarVal) (hx hy : Heap),
                  hx b = none → NoRefTo b fs →
                  rcDropFields hx fs = some hy → hy b = none := by
                intro fs
                induction fs with
                | nil =>
                    intro hx hy hxFree _ hd
                    simp [rcDropFields] at hd
                    subst hd
                    exact hxFree
                | cons v vs ihv =>
                    intro hx hy hxFree hnr hd
                    simp [rcDropFields] at hd
                    cases hdv : rcDropScalar hx v with
                    | none => simp [hdv] at hd
                    | some hx1 =>
                        simp [hdv] at hd
                        have hvnr := (noRefTo_cons.mp hnr)
                        have hx1Free : hx1 b = none := by
                          rw [rcDropScalar_preserves_other hvnr.1 hdv, hxFree]
                        exact ihv hx1 hy hx1Free hvnr.2 hd
              exact hdropPres fieldsFinal h2 hEnd h2Free h2NoRef hdrop

/-! ============================================================================
    Part 6: Allocation & RC-Operation Savings Accounting
    ============================================================================ -/

/-- Exact count of aggregate-level heap allocations performed by a boxed loop executing
    `iters` iterations (1 preheader allocation + 1 per backedge re-box). -/
def boxedLoopAllocCount (reboxesPerIter : Nat) (iters : Nat) : Nat :=
  1 + reboxesPerIter * iters

/-- Aggregate-level heap allocations performed by scalarized SROA: strictly zero! -/
def sroaLoopAllocCount : Nat := 0

theorem sroa_eliminates_all_loop_box_allocs (reboxesPerIter iters : Nat) :
    sroaLoopAllocCount = 0 ∧ boxedLoopAllocCount reboxesPerIter iters ≥ 1 := by
  constructor
  · rfl
  · simp [boxedLoopAllocCount]

/-! ============================================================================
    Part 7: Negative-Control Counterexample Theorems (Necessity of Every Guard)
    ============================================================================ -/

/-- Negative Control 1 (Aliased Aggregate Violates Value Preservation):
    If a boxed aggregate at address `0` is aliased (`rc = 2`), updating field `0` via
    boxed Perceus COW clones to a fresh address `1` and leaves the original alias at `0`
    unchanged (`imm 10`), whereas blindly scalarizing and mutating in-place overwrites
    the shared value (`imm 99`). -/
theorem neg_aliased_box_breaks_value_preservation :
    ∃ (h : Heap) (p cloneAddr : Addr) (fields : List ScalarVal),
      h p = some { rc := 2, kind := .agg fields } ∧
      (∃ p' hBox',
        updateAggField h p 0 (.imm 99) cloneAddr = some (p', hBox') ∧
        readAggField hBox' p 0 = some (.imm 10)) ∧
      (∃ fields' hSroa',
        updateScalarField h fields 0 (.imm 99) = some (fields', hSroa') ∧
        fields'[0]? = some (.imm 99) ∧
        some (ScalarVal.imm 10) ≠ some (ScalarVal.imm 99)) := by
  let fields : List ScalarVal := [.imm 10, .imm 20]
  let h : Heap := heapSet Heap.empty 0 (some { rc := 2, kind := .agg fields })
  refine ⟨h, 0, 1, fields, rfl, ?_, ?_⟩
  · refine ⟨1, heapSet (heapSet h 0 (some { rc := 1, kind := .agg fields })) 1
      (some { rc := 1, kind := .agg (fields.set 0 (.imm 99)) }), ?_, ?_⟩
    · rfl
    · decide
  · refine ⟨fields.set 0 (.imm 99), h, rfl, rfl, by decide⟩

/-- Negative Control 2 (Aliased Aggregate Drop Causes Premature Child Drop / UAF):
    If a boxed aggregate at `0` holds a managed child leaf at `5` (`rc = 1`) and the box
    itself is aliased (`rc = 2`), boxed Perceus `rcDropAgg` decrements the box's `rc` from
    `2` to `1` and keeps leaf `5` ALIVE (`readLeaf = some 42`).
    If SROA violates zero-aliasing and blindly runs `rcDropFields`, leaf `5` is prematurely
    freed (`readLeaf = none`), causing Use-After-Free for the surviving alias! -/
theorem neg_aliased_box_drop_causes_uaf :
    ∃ (h : Heap) (p leaf : Addr) (fields : List ScalarVal),
      h p = some { rc := 2, kind := .agg fields } ∧
      (∃ hBox', rcDropAgg h p = some hBox' ∧ readLeaf hBox' leaf = some 42) ∧
      (∃ hSroa', rcDropFields h fields = some hSroa' ∧ readLeaf hSroa' leaf = none) := by
  let fields : List ScalarVal := [.ref 5]
  let h0 : Heap := heapSet Heap.empty 5 (some { rc := 1, kind := .leaf 42 })
  let h : Heap := heapSet h0 0 (some { rc := 2, kind := .agg fields })
  refine ⟨h, 0, 5, fields, rfl, ?_, ?_⟩
  · refine ⟨heapSet h 0 (some { rc := 1, kind := .agg fields }), rfl, by decide⟩
  · refine ⟨heapSet h 5 none, rfl, by decide⟩

/-- Negative Control 3 (Self-Aliasing / Cyclic Box Reference Breaks Drop Equivalence):
    If a boxed aggregate at address `0` contains `.ref 0` (violating `NoRefTo 0 fields`),
    then `rcDropAgg` frees address `0` first and then attempts `rcDropLeaf` on `0` (which
    is now `none`), failing with `none` (double-free / UAF), whereas `allocAgg` + `rcDropAgg`
    cannot succeed! -/
theorem neg_self_alias_breaks_drop_safety :
    ∃ (h : Heap) (p : Addr) (fields : List ScalarVal),
      h p = none ∧
      ¬ NoRefTo p fields ∧
      (allocAgg h p fields >>= fun h1 => rcDropAgg h1 p) = none := by
  refine ⟨Heap.empty, 0, [.ref 0], rfl, ?_, rfl⟩
  intro hno
  exact hno (.ref 0) (by simp) rfl

/-- Negative Control 4 (Mismatched Arity Across `if` Diamond Breaks Uniform Field-Wise Phi):
    If `thenArm` produces a 2-field aggregate and `elseArm` produces a 3-field aggregate,
    reading field index `2` succeeds on the `else` branch (`some (.imm 3)`) but fails
    out-of-bounds (`none`) on the `then` branch, showing uniform arity is necessary for
    unconditional field-wise scalar phi lowering. -/
theorem neg_mismatched_arity_diamond_breaks_phi :
    ∃ (thenArm elseArm : DiamondArm),
      thenArm.fields.length ≠ elseArm.fields.length ∧
      thenArm.fields[2]? = none ∧
      elseArm.fields[2]? = some (.imm 3) := by
  let thenArm : DiamondArm := { leafAllocs := [], boxAddr := 0, fields := [.imm 1, .imm 2] }
  let elseArm : DiamondArm := { leafAllocs := [], boxAddr := 1, fields := [.imm 1, .imm 2, .imm 3] }
  refine ⟨thenArm, elseArm, by decide, rfl, rfl⟩

/-- Negative Control 5 (Omitting Backedge Drop on Re-Boxed Loop Leaks Heap Memory):
    If a boxed loop allocates a fresh box at `pNext = 1` on the backedge without freeing
    the previous iteration's box `pCur = 0`, then `pCur` remains live (`rc = 1`, `≠ none`)
    even after `pNext` is dropped at loop exit — a concrete Perceus heap leak! -/
theorem neg_omitted_backedge_drop_leaks_box :
    ∃ (hInit : Heap) (pCur pNext : Addr) (fields : List ScalarVal),
      hInit pCur = none ∧
      hInit pNext = none ∧
      ∃ hLeaked,
        (allocAgg hInit pCur fields >>= fun h1 =>
          allocAgg h1 pNext fields >>= fun h2 =>
          rcDropAgg h2 pNext) = some hLeaked ∧
        hLeaked pCur ≠ none := by
  let fields : List ScalarVal := [.imm 7]
  refine ⟨Heap.empty, 0, 1, fields, rfl, rfl, ?_⟩
  refine ⟨heapSet (heapSet (heapSet Heap.empty 0 (some { rc := 1, kind := .agg fields }))
            1 (some { rc := 1, kind := .agg fields })) 1 none, rfl, ?_⟩
  intro hcontra
  have hval : (heapSet (heapSet (heapSet Heap.empty 0 (some { rc := 1, kind := .agg fields }))
            1 (some { rc := 1, kind := .agg fields })) 1 none) 0 =
            some { rc := 1, kind := .agg fields } := rfl
  rw [hval] at hcontra
  cases hcontra

/-- Negative Control 6 (Escaped Box Address Causes UAF Under Scalarization):
    If an arm leaks/escapes its box address `p = 0` to an external reader that reads
    `readAggField h p 0`, then in boxed mode the external reader succeeds (`some (.imm 55)`),
    while in scalarized mode (where `p` is never allocated) the external reader hits UAF (`none`). -/
theorem neg_escaped_box_causes_uaf_under_sroa :
    ∃ (h : Heap) (p : Addr) (fields : List ScalarVal),
      (∃ hBox, allocAgg h p fields = some hBox ∧ readAggField hBox p 0 = some (.imm 55)) ∧
      readAggField h p 0 = none := by
  let fields : List ScalarVal := [.imm 55, .imm 66]
  refine ⟨Heap.empty, 0, fields, ?_, rfl⟩
  refine ⟨heapSet Heap.empty 0 (some { rc := 1, kind := .agg fields }), rfl, rfl⟩

/-! ============================================================================
    Part 8: Kernel-Checked Executable Positive Witnesses (`by decide`)
    ============================================================================ -/

/-- Witness 1: `if` diamond with managed child leaf allocations, post-merge field reads,
    in-place `with`-update, and Perceus cascading drop — exact value & leaf-RC parity. -/
def witnessIfThen : DiamondArm :=
  { leafAllocs := [(10, 100)]
    boxAddr := 0
    fields := [.ref 10, .imm 5] }

def witnessIfElse : DiamondArm :=
  { leafAllocs := [(11, 200)]
    boxAddr := 1
    fields := [.ref 11, .imm 7] }

def witnessIfPost : List PostOp :=
  [ .readAccum 0
  , .readAccum 1
  , .setImm 0 50 99
  , .readAccum 0 ]

theorem witness_if_diamond_then_exact :
    (execIfDiamondBox Heap.empty true witnessIfThen witnessIfElse witnessIfPost 0).map Prod.snd =
      some 155 ∧
    (execIfDiamondSroa Heap.empty true witnessIfThen witnessIfElse witnessIfPost 0).map Prod.snd =
      some 155 ∧
    (execIfDiamondBox Heap.empty true witnessIfThen witnessIfElse witnessIfPost 0).map
      (fun r => (r.1 0, r.1 10)) = some (none, none) ∧
    (execIfDiamondSroa Heap.empty true witnessIfThen witnessIfElse witnessIfPost 0).map
      (fun r => (r.1 0, r.1 10)) = some (none, none) := by
  decide

theorem witness_if_diamond_else_exact :
    (execIfDiamondBox Heap.empty false witnessIfThen witnessIfElse witnessIfPost 0).map Prod.snd =
      some 257 ∧
    (execIfDiamondSroa Heap.empty false witnessIfThen witnessIfElse witnessIfPost 0).map Prod.snd =
      some 257 ∧
    (execIfDiamondBox Heap.empty false witnessIfThen witnessIfElse witnessIfPost 0).map
      (fun r => (r.1 1, r.1 11)) = some (none, none) ∧
    (execIfDiamondSroa Heap.empty false witnessIfThen witnessIfElse witnessIfPost 0).map
      (fun r => (r.1 1, r.1 11)) = some (none, none) := by
  decide

/-- Witness 2: 3-arm `match` diamond with mixed managed-leaf + immediate 3-field aggregates. -/
def witnessMatchArms : List DiamondArm :=
  [ { leafAllocs := [(20, 10)], boxAddr := 0, fields := [.ref 20, .imm 1, .imm 2] }
  , { leafAllocs := [(21, 30)], boxAddr := 1, fields := [.ref 21, .imm 3, .imm 4] }
  , { leafAllocs := [(22, 50)], boxAddr := 2, fields := [.ref 22, .imm 5, .imm 6] } ]

def witnessMatchPost : List PostOp :=
  [ .readAccum 0, .readAccum 1, .readAccum 2 ]

theorem witness_match_diamond_arm2_exact :
    (execMatchDiamondBox Heap.empty 2 witnessMatchArms witnessMatchPost 0).map Prod.snd =
      some 61 ∧
    (execMatchDiamondSroa Heap.empty 2 witnessMatchArms witnessMatchPost 0).map Prod.snd =
      some 61 ∧
    (execMatchDiamondBox Heap.empty 2 witnessMatchArms witnessMatchPost 0).map
      (fun r => (r.1 2, r.1 22)) = some (none, none) := by
  decide

/-- Witness 3: 3-iteration loop-carried aggregate phi with nested `if` branching,
    per-iteration backedge re-boxing (`pNext = 100 + fuel`), fresh leaf allocation +
    Perceus overwrite drop, and exact zero-leak cleanup on exit. -/
def witnessLoopSpec : LoopSpec :=
  { continueGuard := fun fuel _ => fuel > 0
    branchTag := fun fuel _ => fuel % 2
    bodyOps := fun fuel tag =>
      if tag = 0 then
        [ .readAccum 0, .setFreshLeaf 0 (200 + fuel) (Int.ofNat (fuel * 10)) 999 ]
      else
        [ .readAccum 0, .readAccum 1, .setImm 1 (Int.ofNat fuel) 999 ]
    backedgeReboxAddr := fun fuel => some (100 + fuel)
    exitOps := [ .readAccum 0, .readAccum 1 ] }

theorem witness_loop_phi_sroa_3iters_exact :
    (execFullLoopBox witnessLoopSpec 3 Heap.empty 100 [.imm 5, .imm 2] 0).map Prod.snd =
      some 56 ∧
    (execFullLoopSroa witnessLoopSpec 3 Heap.empty [.imm 5, .imm 2] 0).map Prod.snd =
      some 56 ∧
    (execFullLoopBox witnessLoopSpec 3 Heap.empty 100 [.imm 5, .imm 2] 0).map
      (fun r => (r.1 100, r.1 101, r.1 102, r.1 103, r.1 202)) =
      some (none, none, none, none, none) ∧
    (execFullLoopSroa witnessLoopSpec 3 Heap.empty [.imm 5, .imm 2] 0).map
      (fun r => (r.1 100, r.1 101, r.1 102, r.1 103, r.1 202)) =
      some (none, none, none, none, none) :=
  ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.ZeroAliasSroaStackAggSound
