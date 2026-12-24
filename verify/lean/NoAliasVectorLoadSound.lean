/-
  Beyond-Perceus #8 — Theorem-Guaranteed NoAlias Load Hoisting & Vectorization Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/NoAliasVectorLoadSound.lean
  Models: `zed/selfhost/opt/rc_specialize/noalias_vec.zed`

  Standalone, zero-import, zero-trust (`--trust=0 -DwarningAsError=true`) Lean 4.36.0
  formal soundness proofs covering Zed's value-origin zero-aliasing invariant and its
  codegen consequences:

    Part 1 — Value-Origin Heap Model, Perceus `rc == 1` Uniqueness & Disjoint `ObjId`s
      * `refCount_ge_two_of_eq_head`, `refCount_ge_two_of_eq_third`
      * `rc1_live_env_implies_disjoint_objIds`
      * `unique_output_ne_readonly_input`
      * `disjoint_objIds_implies_noAlias_addrs`
      * `rc1_output_disjoint_backing_addrs`

    Part 2 — Single-Step Write `out[i] := f(a[i], b[i])` Non-Aliasing & Invariant Preservation
      * `heapReadElem_write_ne`
      * `heapReadElem_write_eq_same`
      * `heapReadElem_write_eq_ne_idx`
      * `heapReadMeta_write_eq`
      * `heapWriteElem_preserves_wf`
      * `stepScalar_preserves_inputs`
      * `stepScalar_preserves_all_meta`
      * `stepScalar_preserves_wf`

    Part 3 — Unconditional Loop-Invariant Metadata & Load Hoisting (Zero Alias Guards)
      * `execLoopUnhoisted_preserves_input`
      * `execLoopUnhoisted_preserves_meta`
      * `execLoopUnhoisted_preserves_wf`
      * `hoisted_loop_equiv_unhoisted`
      * `hoisted_loop_rc1_sound`
      * `hoist_const_input_load_sound`

    Part 4 — 4-Wide Zero-Overlap-Check Vectorization Soundness (AVX2 / NEON)
      * `stepVec4_equiv_4scalar`
      * `execLoopVec4_equiv_unhoisted_4q`
      * `execLoopVec4WithTail_equiv_unhoisted`
      * `vec4_rc1_zero_overlap_check_sound`
      * `vec4_self_aliased_readonly_inputs_sound`

    Part 5 — `noalias_vec.zed` Decision Procedure & `@cryptosafe` Soundness
      * `idxProvablyDisjoint_sound`
      * `computePairRelation_noAlias_sound`
      * `cryptosafe_requires_static_unique`

    Part 6 — Fail-Closed Negative-Control Counterexample Theorems
      * `neg_aliased_output_rc2_breaks_vec4`
      * `neg_aliased_output_breaks_const_hoist`
      * `neg_same_residue_affine_collides`
      * `neg_cryptosafe_rejects_dynamic_rc1`

  Verify with:
    lean --trust=0 -DwarningAsError=true verify/lean/NoAliasVectorLoadSound.lean
-/

namespace ZedVerify.NoAliasVectorLoadSound

/-!
===============================================================================
Part 1 — Value-Origin Heap Model, Perceus `rc == 1` Uniqueness & Disjoint `ObjId`s
===============================================================================
-/

/-- Unique heap allocation identity in Zed's value-origin heap. -/
abbrev ObjId := Nat

/-- Ownership role of a heap buffer participating in loop accesses
    (mirrors `BufferRole` in `noalias_vec.zed`). -/
inductive BufferRole where
  | readOnlyImmutable
  | uniqueOwned
  | dynamicUnproven
  deriving DecidableEq, Repr

/-- Static Perceus cardinality classification (mirrors `StaticCard`). -/
inductive StaticCard where
  | unique
  | shared
  | unknown
  deriving DecidableEq, Repr

/-- Buffer metadata header stored alongside each heap object. -/
structure BufferHeader where
  objId   : ObjId
  rc      : Nat
  dataPtr : Nat
  len     : Nat
  cap     : Nat
  role    : BufferRole
  deriving DecidableEq, Repr

/-- A live heap-allocated flat buffer holding header metadata and element storage. -/
structure BufferObj (Val : Type) where
  hdr   : BufferHeader
  elems : Nat → Val

/-- Value-origin heap mapping each `ObjId` to an optional live `BufferObj`. -/
structure ValueHeap (Val : Type) where
  objs : ObjId → Option (BufferObj Val)

/-- Two half-open address intervals `[p1, p1 + c1)` and `[p2, p2 + c2)` are disjoint. -/
def DisjointRange (p1 c1 p2 c2 : Nat) : Prop :=
  p1 + c1 ≤ p2 ∨ p2 + c2 ≤ p1

/-- Well-formedness of Zed's value-origin heap:
    1. Self-ID coherence (`obj.hdr.objId = id`).
    2. `len ≤ cap` for every live object.
    3. Distinct live `ObjId`s own strictly disjoint backing memory intervals.
    4. Every `uniqueOwned` buffer has `rc = 1`; every `readOnlyImmutable` buffer has `rc ≥ 1`. -/
structure ValueOriginWF {Val : Type} (h : ValueHeap Val) : Prop where
  selfIdCoherent :
    ∀ id obj, h.objs id = some obj → obj.hdr.objId = id
  lenLeCap :
    ∀ id obj, h.objs id = some obj → obj.hdr.len ≤ obj.hdr.cap
  disjointBacking :
    ∀ id1 id2 o1 o2,
      id1 ≠ id2 →
      h.objs id1 = some o1 →
      h.objs id2 = some o2 →
      DisjointRange o1.hdr.dataPtr o1.hdr.cap o2.hdr.dataPtr o2.hdr.cap
  uniqueHasRc1 :
    ∀ id obj, h.objs id = some obj → obj.hdr.role = .uniqueOwned → obj.hdr.rc = 1
  readOnlyLive :
    ∀ id obj, h.objs id = some obj → obj.hdr.role = .readOnlyImmutable → obj.hdr.rc ≥ 1

/-- Count how many live handles in environment `env` point to `target`. -/
def refCount (env : List ObjId) (target : ObjId) : Nat :=
  match env with
  | [] => 0
  | x :: xs => (if x = target then 1 else 0) + refCount xs target

/-- Perceus reference-count soundness for an environment `env` of live handles:
    every live object's stored `rc` is at least the number of live handles to it. -/
def RcSoundForEnv {Val : Type} (h : ValueHeap Val) (env : List ObjId) : Prop :=
  ∀ id obj, h.objs id = some obj → refCount env id ≤ obj.hdr.rc

/-- If `x` appears at least twice in `[x, y, z]` (specifically `x = y`), its refCount is ≥ 2. -/
theorem refCount_ge_two_of_eq_head (x y z : ObjId) (hEq : x = y) :
    2 ≤ refCount [x, y, z] x := by
  subst hEq
  simp [refCount]
  omega

/-- If `x = z` in `[x, y, z]`, its refCount is ≥ 2. -/
theorem refCount_ge_two_of_eq_third (x y z : ObjId) (hEq : x = z) :
    2 ≤ refCount [x, y, z] x := by
  subst hEq
  simp [refCount]
  omega

/-- Core Perceus `rc == 1` Disjointness Theorem:
    When `[outId, aId, bId]` are live handles in the current environment and `outId`
    is uniquely owned (`rc = 1`) under sound reference counting, `outId` CANNOT equal
    `aId` or `bId`. Note that `aId` and `bId` are allowed to alias each other. -/
theorem rc1_live_env_implies_disjoint_objIds {Val : Type}
    (h : ValueHeap Val) (outId aId bId : ObjId) (outObj : BufferObj Val)
    (hOut : h.objs outId = some outObj)
    (hRc1 : outObj.hdr.rc = 1)
    (hRcSound : RcSoundForEnv h [outId, aId, bId]) :
    outId ≠ aId ∧ outId ≠ bId := by
  have hBound : refCount [outId, aId, bId] outId ≤ 1 := by
    have hLe := hRcSound outId outObj hOut
    omega
  constructor
  · intro hEq
    have hTwo := refCount_ge_two_of_eq_head outId aId bId hEq
    omega
  · intro hEq
    have hTwo := refCount_ge_two_of_eq_third outId aId bId hEq
    omega

/-- Role-based Disjointness Theorem:
    A live `uniqueOwned` output buffer and a live `readOnlyImmutable` input buffer
    necessarily have distinct `ObjId`s. -/
theorem unique_output_ne_readonly_input {Val : Type}
    (h : ValueHeap Val) (outId inId : ObjId) (outObj inObj : BufferObj Val)
    (hOut : h.objs outId = some outObj)
    (hIn : h.objs inId = some inObj)
    (hRoleOut : outObj.hdr.role = .uniqueOwned)
    (hRoleIn : inObj.hdr.role = .readOnlyImmutable) :
    outId ≠ inId := by
  intro hEq
  subst hEq
  rw [hOut] at hIn
  injection hIn with hObjEq
  rw [hObjEq] at hRoleOut
  rw [hRoleIn] at hRoleOut
  cases hRoleOut

/-- Backing-address disjointness: distinct live `ObjId`s in a `ValueOriginWF` heap
    never share any element address `dataPtr + idx` within their capacities. -/
theorem disjoint_objIds_implies_noAlias_addrs {Val : Type}
    (h : ValueHeap Val) (wf : ValueOriginWF h)
    (id1 id2 : ObjId) (o1 o2 : BufferObj Val)
    (hNe : id1 ≠ id2)
    (h1 : h.objs id1 = some o1)
    (h2 : h.objs id2 = some o2)
    (i j : Nat) (hi : i < o1.hdr.cap) (hj : j < o2.hdr.cap) :
    o1.hdr.dataPtr + i ≠ o2.hdr.dataPtr + j := by
  have hDisj := wf.disjointBacking id1 id2 o1 o2 hNe h1 h2
  rcases hDisj with hLeft | hRight
  · omega
  · omega

/-- Combined Value-Origin Zero-Aliasing Theorem:
    From Perceus `rc == 1` uniqueness alone on live `[outId, aId, bId]`, every in-bounds
    address of `out` is strictly disjoint from every in-bounds address of `a` and `b`. -/
theorem rc1_output_disjoint_backing_addrs {Val : Type}
    (h : ValueHeap Val) (wf : ValueOriginWF h)
    (outId aId bId : ObjId) (outObj aObj bObj : BufferObj Val)
    (hOut : h.objs outId = some outObj)
    (hA : h.objs aId = some aObj)
    (hB : h.objs bId = some bObj)
    (hRc1 : outObj.hdr.rc = 1)
    (hRcSound : RcSoundForEnv h [outId, aId, bId]) :
    (∀ i j, i < outObj.hdr.cap → j < aObj.hdr.cap →
      outObj.hdr.dataPtr + i ≠ aObj.hdr.dataPtr + j) ∧
    (∀ i j, i < outObj.hdr.cap → j < bObj.hdr.cap →
      outObj.hdr.dataPtr + i ≠ bObj.hdr.dataPtr + j) := by
  have ⟨hNeA, hNeB⟩ := rc1_live_env_implies_disjoint_objIds h outId aId bId outObj hOut hRc1 hRcSound
  constructor
  · intro i j hi hj
    exact disjoint_objIds_implies_noAlias_addrs h wf outId aId outObj aObj hNeA hOut hA i j hi hj
  · intro i j hi hj
    exact disjoint_objIds_implies_noAlias_addrs h wf outId bId outObj bObj hNeB hOut hB i j hi hj

/-!
===============================================================================
Part 2 — Single-Step Write `out[i] := f(a[i], b[i])` Non-Aliasing & Preservation
===============================================================================
-/

/-- Read element `i` from buffer `id` (returns `none` if `id` is absent or `i ≥ len`). -/
def heapReadElem {Val : Type} (h : ValueHeap Val) (id : ObjId) (i : Nat) : Option Val :=
  match h.objs id with
  | none => none
  | some obj => if i < obj.hdr.len then some (obj.elems i) else none

/-- Read buffer metadata `(dataPtr, len, cap)` for `id`. -/
def heapReadMeta {Val : Type} (h : ValueHeap Val) (id : ObjId) : Option (Nat × Nat × Nat) :=
  match h.objs id with
  | none => none
  | some obj => some (obj.hdr.dataPtr, obj.hdr.len, obj.hdr.cap)

/-- In-place element write to buffer `outId` at index `i` (no-op if `outId` absent or `i ≥ len`).
    Preserves header metadata (`objId`, `rc`, `dataPtr`, `len`, `cap`, `role`). -/
def heapWriteElem {Val : Type} (h : ValueHeap Val) (outId : ObjId) (i : Nat) (v : Val) :
    ValueHeap Val :=
  match h.objs outId with
  | none => h
  | some obj =>
      if i < obj.hdr.len then
        { objs := fun q =>
            if q = outId then
              some { obj with elems := fun k => if k = i then v else obj.elems k }
            else
              h.objs q }
      else
        h

/-- Writing to `outId` leaves every distinct buffer `inId ≠ outId` completely unchanged. -/
theorem heapObjs_write_ne {Val : Type} (h : ValueHeap Val)
    (outId inId : ObjId) (i : Nat) (v : Val) (hNe : outId ≠ inId) :
    (heapWriteElem h outId i v).objs inId = h.objs inId := by
  unfold heapWriteElem
  cases hOut : h.objs outId with
  | none => rfl
  | some obj =>
      by_cases hLt : i < obj.hdr.len
      · simp [hLt, Ne.symm hNe]
      · simp [hLt]

/-- Writing to `outId` NEVER changes any element read from a distinct buffer `inId ≠ outId`. -/
theorem heapReadElem_write_ne {Val : Type} (h : ValueHeap Val)
    (outId inId : ObjId) (i j : Nat) (v : Val) (hNe : outId ≠ inId) :
    heapReadElem (heapWriteElem h outId i v) inId j = heapReadElem h inId j := by
  unfold heapReadElem
  rw [heapObjs_write_ne h outId inId i v hNe]

/-- Writing `v` to `outId[i]` (when live and in bounds) sets `outId[i]` to `some v`. -/
theorem heapReadElem_write_eq_same {Val : Type} (h : ValueHeap Val)
    (outId : ObjId) (obj : BufferObj Val) (i : Nat) (v : Val)
    (hOut : h.objs outId = some obj) (hLt : i < obj.hdr.len) :
    heapReadElem (heapWriteElem h outId i v) outId i = some v := by
  unfold heapReadElem heapWriteElem
  simp [hOut, hLt]

/-- Writing to `outId[i]` leaves `outId[j]` unchanged for all `j ≠ i`. -/
theorem heapReadElem_write_eq_ne_idx {Val : Type} (h : ValueHeap Val)
    (outId : ObjId) (i j : Nat) (v : Val) (hNe : j ≠ i) :
    heapReadElem (heapWriteElem h outId i v) outId j = heapReadElem h outId j := by
  unfold heapReadElem heapWriteElem
  cases hOut : h.objs outId with
  | none => simp [hOut]
  | some obj =>
      by_cases hLt : i < obj.hdr.len
      · simp [hLt, hNe]
      · simp [hLt, hOut]

/-- Writing an element to `outId` NEVER modifies the header metadata `(dataPtr, len, cap)`
    of ANY buffer `id` (neither `a`, nor `b`, nor `outId` itself). -/
theorem heapReadMeta_write_eq {Val : Type} (h : ValueHeap Val)
    (outId id : ObjId) (i : Nat) (v : Val) :
    heapReadMeta (heapWriteElem h outId i v) id = heapReadMeta h id := by
  unfold heapReadMeta heapWriteElem
  cases hOut : h.objs outId with
  | none => rfl
  | some obj =>
      by_cases hLt : i < obj.hdr.len
      · by_cases hEq : id = outId
        · subst hEq
          simp [hLt, hOut]
        · simp [hLt, hEq]
      · simp [hLt]

/-- Helper: `heapWriteElem` preserves the header of every live object. -/
theorem heapWriteElem_hdr_preserved {Val : Type} (h : ValueHeap Val)
    (outId id : ObjId) (i : Nat) (v : Val) (obj' : BufferObj Val)
    (hSome : (heapWriteElem h outId i v).objs id = some obj') :
    ∃ obj, h.objs id = some obj ∧ obj'.hdr = obj.hdr := by
  unfold heapWriteElem at hSome
  cases hOut : h.objs outId with
  | none =>
      rw [hOut] at hSome
      exact ⟨obj', hSome, rfl⟩
  | some obj =>
      rw [hOut] at hSome
      by_cases hLt : i < obj.hdr.len
      · simp [hLt] at hSome
        by_cases hEq : id = outId
        · subst hEq
          simp at hSome
          subst hSome
          exact ⟨obj, hOut, rfl⟩
        · simp [hEq] at hSome
          exact ⟨obj', hSome, rfl⟩
      · simp [hLt] at hSome
        exact ⟨obj', hSome, rfl⟩

/-- `heapWriteElem` preserves the full `ValueOriginWF` invariant. -/
theorem heapWriteElem_preserves_wf {Val : Type} (h : ValueHeap Val)
    (wf : ValueOriginWF h) (outId : ObjId) (i : Nat) (v : Val) :
    ValueOriginWF (heapWriteElem h outId i v) where
  selfIdCoherent := by
    intro id obj' hSome
    obtain ⟨obj, hOrig, hHdr⟩ := heapWriteElem_hdr_preserved h outId id i v obj' hSome
    rw [hHdr]
    exact wf.selfIdCoherent id obj hOrig
  lenLeCap := by
    intro id obj' hSome
    obtain ⟨obj, hOrig, hHdr⟩ := heapWriteElem_hdr_preserved h outId id i v obj' hSome
    rw [hHdr]
    exact wf.lenLeCap id obj hOrig
  disjointBacking := by
    intro id1 id2 o1' o2' hNe h1 h2
    obtain ⟨o1, hOrig1, hHdr1⟩ := heapWriteElem_hdr_preserved h outId id1 i v o1' h1
    obtain ⟨o2, hOrig2, hHdr2⟩ := heapWriteElem_hdr_preserved h outId id2 i v o2' h2
    rw [hHdr1, hHdr2]
    exact wf.disjointBacking id1 id2 o1 o2 hNe hOrig1 hOrig2
  uniqueHasRc1 := by
    intro id obj' hSome hRole
    obtain ⟨obj, hOrig, hHdr⟩ := heapWriteElem_hdr_preserved h outId id i v obj' hSome
    rw [hHdr] at hRole ⊢
    exact wf.uniqueHasRc1 id obj hOrig hRole
  readOnlyLive := by
    intro id obj' hSome hRole
    obtain ⟨obj, hOrig, hHdr⟩ := heapWriteElem_hdr_preserved h outId id i v obj' hSome
    rw [hHdr] at hRole ⊢
    exact wf.readOnlyLive id obj hOrig hRole

/-- Single scalar loop step `out[i] := f(a[i], b[i])` reading `a[i]` and `b[i]` from the
    current live heap (unhoisted). -/
def stepScalar {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (i : Nat) (h : ValueHeap Val) : ValueHeap Val :=
  match heapReadElem h aId i, heapReadElem h bId i with
  | some va, some vb => heapWriteElem h outId i (f va vb)
  | _, _ => h

/-- `stepScalar` never modifies any element of `a` or `b` when `outId ≠ aId` and `outId ≠ bId`. -/
theorem stepScalar_preserves_inputs {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (i j : Nat) (h : ValueHeap Val)
    (hNeA : outId ≠ aId) (hNeB : outId ≠ bId) :
    heapReadElem (stepScalar f outId aId bId i h) aId j = heapReadElem h aId j ∧
    heapReadElem (stepScalar f outId aId bId i h) bId j = heapReadElem h bId j := by
  unfold stepScalar
  cases heapReadElem h aId i with
  | none => exact ⟨rfl, rfl⟩
  | some va =>
      cases heapReadElem h bId i with
      | none => exact ⟨rfl, rfl⟩
      | some vb =>
          exact ⟨heapReadElem_write_ne h outId aId i j (f va vb) hNeA,
                 heapReadElem_write_ne h outId bId i j (f va vb) hNeB⟩

/-- `stepScalar` preserves metadata `(dataPtr, len, cap)` for every buffer `id`. -/
theorem stepScalar_preserves_all_meta {Val : Type} (f : Val → Val → Val)
    (outId aId bId id : ObjId) (i : Nat) (h : ValueHeap Val) :
    heapReadMeta (stepScalar f outId aId bId i h) id = heapReadMeta h id := by
  unfold stepScalar
  cases heapReadElem h aId i with
  | none => rfl
  | some va =>
      cases heapReadElem h bId i with
      | none => rfl
      | some vb => exact heapReadMeta_write_eq h outId id i (f va vb)

/-- `stepScalar` preserves `ValueOriginWF`. -/
theorem stepScalar_preserves_wf {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (i : Nat) (h : ValueHeap Val) (wf : ValueOriginWF h) :
    ValueOriginWF (stepScalar f outId aId bId i h) := by
  unfold stepScalar
  cases heapReadElem h aId i with
  | none => exact wf
  | some va =>
      cases heapReadElem h bId i with
      | none => exact wf
      | some vb => exact heapWriteElem_preserves_wf h wf outId i (f va vb)

/-!
===============================================================================
Part 3 — Unconditional Loop-Invariant Metadata & Load Hoisting (Zero Alias Guards)
===============================================================================
-/

/-- Unhoisted scalar loop executing `out[start + k] := f(a[start + k], b[start + k])`
    for `k = 0, 1, ..., n - 1`, re-reading `a` and `b` metadata and elements from the
    live heap on every single iteration. -/
def execLoopUnhoisted {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (start : Nat) : Nat → ValueHeap Val → ValueHeap Val
  | 0, h => h
  | n + 1, h =>
      let h1 := stepScalar f outId aId bId start h
      execLoopUnhoisted f outId aId bId (start + 1) n h1

/-- Hoisted scalar step using pre-loop snapshots `snapA`, `snapB` (hoisted `dataPtr`/`len`
    and immutable element reads) with ZERO per-iteration heap reloads of `a` or `b`. -/
def stepScalarHoisted {Val : Type} (f : Val → Val → Val)
    (outId : ObjId) (snapA snapB : Nat → Option Val) (i : Nat) (h : ValueHeap Val) :
    ValueHeap Val :=
  match snapA i, snapB i with
  | some va, some vb => heapWriteElem h outId i (f va vb)
  | _, _ => h

/-- Hoisted loop: captures `a` and `b` read-only metadata/snapshots ONCE at the loop
    preheader and executes `n` iterations with zero per-iteration alias checks or
    metadata reloads. -/
def execLoopHoistedFrom {Val : Type} (f : Val → Val → Val)
    (outId : ObjId) (snapA snapB : Nat → Option Val) (start : Nat) :
    Nat → ValueHeap Val → ValueHeap Val
  | 0, h => h
  | n + 1, h =>
      let h1 := stepScalarHoisted f outId snapA snapB start h
      execLoopHoistedFrom f outId snapA snapB (start + 1) n h1

/-- Full hoisted loop entry point: hoists `a` and `b` reads from initial heap `h0` once. -/
def execLoopHoisted {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (start n : Nat) (h0 : ValueHeap Val) : ValueHeap Val :=
  execLoopHoistedFrom f outId (heapReadElem h0 aId) (heapReadElem h0 bId) start n h0

/-- Loop-invariant preservation of any distinct buffer `inId ≠ outId` across `n` iterations. -/
theorem execLoopUnhoisted_preserves_input {Val : Type} (f : Val → Val → Val)
    (outId aId bId inId : ObjId) (start n j : Nat) (h : ValueHeap Val)
    (hNe : outId ≠ inId) :
    heapReadElem (execLoopUnhoisted f outId aId bId start n h) inId j =
      heapReadElem h inId j := by
  induction n generalizing start h with
  | zero => rfl
  | succ n ih =>
      simp only [execLoopUnhoisted]
      rw [ih (start + 1) (stepScalar f outId aId bId start h)]
      unfold stepScalar
      cases heapReadElem h aId start with
      | none => rfl
      | some va =>
          cases heapReadElem h bId start with
          | none => rfl
          | some vb => exact heapReadElem_write_ne h outId inId start j (f va vb) hNe

/-- Loop-invariant preservation of metadata `(dataPtr, len, cap)` for EVERY buffer `id`
    across `n` iterations — licensing unconditional hoisting of `a.dataPtr`, `a.len`,
    `b.dataPtr`, `b.len`, `out.dataPtr`, and `out.len` out of the loop header. -/
theorem execLoopUnhoisted_preserves_meta {Val : Type} (f : Val → Val → Val)
    (outId aId bId id : ObjId) (start n : Nat) (h : ValueHeap Val) :
    heapReadMeta (execLoopUnhoisted f outId aId bId start n h) id = heapReadMeta h id := by
  induction n generalizing start h with
  | zero => rfl
  | succ n ih =>
      simp only [execLoopUnhoisted]
      rw [ih (start + 1) (stepScalar f outId aId bId start h)]
      exact stepScalar_preserves_all_meta f outId aId bId id start h

/-- `execLoopUnhoisted` preserves `ValueOriginWF` across any number of iterations `n`. -/
theorem execLoopUnhoisted_preserves_wf {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (start n : Nat) (h : ValueHeap Val) (wf : ValueOriginWF h) :
    ValueOriginWF (execLoopUnhoisted f outId aId bId start n h) := by
  induction n generalizing start h with
  | zero => exact wf
  | succ n ih =>
      simp only [execLoopUnhoisted]
      exact ih (start + 1) (stepScalar f outId aId bId start h)
        (stepScalar_preserves_wf f outId aId bId start h wf)

/-- Auxiliary equivalence: if `snapA` and `snapB` agree with `h` on `aId` and `bId`,
    then `execLoopHoistedFrom` equals `execLoopUnhoisted`. -/
private theorem execLoopHoistedFrom_equiv {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (snapA snapB : Nat → Option Val) (start n : Nat)
    (h : ValueHeap Val)
    (hNeA : outId ≠ aId) (hNeB : outId ≠ bId)
    (hSnapA : ∀ k, snapA k = heapReadElem h aId k)
    (hSnapB : ∀ k, snapB k = heapReadElem h bId k) :
    execLoopHoistedFrom f outId snapA snapB start n h =
      execLoopUnhoisted f outId aId bId start n h := by
  induction n generalizing start h with
  | zero => rfl
  | succ n ih =>
      simp only [execLoopHoistedFrom, execLoopUnhoisted]
      have hStepEq : stepScalarHoisted f outId snapA snapB start h =
          stepScalar f outId aId bId start h := by
        unfold stepScalarHoisted stepScalar
        rw [hSnapA start, hSnapB start]
      rw [hStepEq]
      apply ih (start + 1) (stepScalar f outId aId bId start h)
      · intro k
        rw [hSnapA k]
        exact (stepScalar_preserves_inputs f outId aId bId start k h hNeA hNeB).1.symm
      · intro k
        rw [hSnapB k]
        exact (stepScalar_preserves_inputs f outId aId bId start k h hNeA hNeB).2.symm

/-- Unconditional Loop-Invariant Hoisting Soundness Theorem:
    When `outId ≠ aId` and `outId ≠ bId`, hoisting `a` and `b` metadata and loads
    out of the loop produces the EXACT same heap as the unhoisted loop — with zero
    runtime alias checks. -/
theorem hoisted_loop_equiv_unhoisted {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (start n : Nat) (h0 : ValueHeap Val)
    (hNeA : outId ≠ aId) (hNeB : outId ≠ bId) :
    execLoopHoisted f outId aId bId start n h0 =
      execLoopUnhoisted f outId aId bId start n h0 :=
  execLoopHoistedFrom_equiv f outId aId bId
    (heapReadElem h0 aId) (heapReadElem h0 bId) start n h0 hNeA hNeB
    (fun _ => rfl) (fun _ => rfl)

/-- End-to-End Perceus `rc == 1` Hoisting Soundness Corollary:
    Directly discharges `outId ≠ aId` and `outId ≠ bId` from `rc == 1` uniqueness. -/
theorem hoisted_loop_rc1_sound {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (outObj : BufferObj Val) (start n : Nat) (h0 : ValueHeap Val)
    (hOut : h0.objs outId = some outObj)
    (hRc1 : outObj.hdr.rc = 1)
    (hRcSound : RcSoundForEnv h0 [outId, aId, bId]) :
    execLoopHoisted f outId aId bId start n h0 =
      execLoopUnhoisted f outId aId bId start n h0 := by
  have ⟨hNeA, hNeB⟩ :=
    rc1_live_env_implies_disjoint_objIds h0 outId aId bId outObj hOut hRc1 hRcSound
  exact hoisted_loop_equiv_unhoisted f outId aId bId start n h0 hNeA hNeB

/-- Constant-Index Loop-Invariant Load Hoisting Soundness:
    Hoisting a loop-invariant read `a[c]` (e.g., broadcast scalar `a[c]` into a vector
    register before the loop) always returns the exact same value as reloading `a[c]`
    after any `k` iterations of `out[i] := f(a[i], b[i])`. -/
theorem hoist_const_input_load_sound {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (start k c : Nat) (h0 : ValueHeap Val)
    (hNeA : outId ≠ aId) :
    heapReadElem (execLoopUnhoisted f outId aId bId start k h0) aId c =
      heapReadElem h0 aId c :=
  execLoopUnhoisted_preserves_input f outId aId bId aId start k c h0 hNeA

/-!
===============================================================================
Part 4 — 4-Wide Zero-Overlap-Check Vectorization Soundness (AVX2 / NEON)
===============================================================================
-/

/-- 4-wide SIMD vector register value (`f64x4` AVX2 `ymm` or 2x `f64x2` NEON `v` pair).
    No algebraic laws (commutativity, associativity, distributivity) are assumed on `Val`
    or `f`, preserving exact IEEE-754 bit-for-bit semantics. -/
structure Vec4 (Val : Type) where
  l0 : Val
  l1 : Val
  l2 : Val
  l3 : Val
  deriving DecidableEq, Repr

/-- 4-wide contiguous vector load of lanes `base, base+1, base+2, base+3`. -/
def vload4 {Val : Type} (h : ValueHeap Val) (id : ObjId) (base : Nat) : Option (Vec4 Val) :=
  match heapReadElem h id base,
        heapReadElem h id (base + 1),
        heapReadElem h id (base + 2),
        heapReadElem h id (base + 3) with
  | some v0, some v1, some v2, some v3 => some ⟨v0, v1, v2, v3⟩
  | _, _, _, _ => none

/-- Lane-wise binary vector map `vmap4 f va vb`. -/
def vmap4 {Val : Type} (f : Val → Val → Val) (va vb : Vec4 Val) : Vec4 Val :=
  ⟨f va.l0 vb.l0, f va.l1 vb.l1, f va.l2 vb.l2, f va.l3 vb.l3⟩

/-- 4-wide contiguous vector store of lanes `base, base+1, base+2, base+3`. -/
def vstore4 {Val : Type} (h : ValueHeap Val) (outId : ObjId) (base : Nat) (v : Vec4 Val) :
    ValueHeap Val :=
  let h1 := heapWriteElem h outId base v.l0
  let h2 := heapWriteElem h1 outId (base + 1) v.l1
  let h3 := heapWriteElem h2 outId (base + 2) v.l2
  heapWriteElem h3 outId (base + 3) v.l3

/-- Single 4-wide vectorized iteration with ZERO runtime overlap checks:
    loads all 4 lanes of `a` and all 4 lanes of `b` BEFORE storing any lane of `out`. -/
def stepVec4 {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (base : Nat) (h : ValueHeap Val) : ValueHeap Val :=
  match vload4 h aId base, vload4 h bId base with
  | some va, some vb => vstore4 h outId base (vmap4 f va vb)
  | _, _ => h

/-- Execute `q` full 4-wide vectorized blocks starting at `start` (covering `4 * q` elements). -/
def execLoopVec4Blocks {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (start : Nat) : Nat → ValueHeap Val → ValueHeap Val
  | 0, h => h
  | q + 1, h =>
      let h1 := stepVec4 f outId aId bId start h
      execLoopVec4Blocks f outId aId bId (start + 4) q h1

/-- Full arbitrary-length 4-wide vectorized loop with scalar tail (`n = 4 * (n / 4) + (n % 4)`),
    ZERO runtime pointer-overlap version checks. -/
def execLoopVec4WithTail {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (start n : Nat) (h : ValueHeap Val) : ValueHeap Val :=
  let q := n / 4
  let r := n % 4
  let hMain := execLoopVec4Blocks f outId aId bId start q h
  execLoopUnhoisted f outId aId bId (start + 4 * q) r hMain

/-- Helper: splitting `execLoopUnhoisted` across `m + k` iterations. -/
theorem execLoopUnhoisted_add {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (start m k : Nat) (h : ValueHeap Val) :
    execLoopUnhoisted f outId aId bId start (m + k) h =
      execLoopUnhoisted f outId aId bId (start + m) k
        (execLoopUnhoisted f outId aId bId start m h) := by
  induction m generalizing start h with
  | zero =>
      simp [execLoopUnhoisted]
  | succ m ih =>
      have hAdd : m + 1 + k = (m + k) + 1 := by omega
      rw [hAdd]
      simp only [execLoopUnhoisted]
      rw [ih (start + 1) (stepScalar f outId aId bId start h)]
      have hIdx : start + 1 + m = start + (m + 1) := by omega
      rw [hIdx]

/-- Core 4-Wide Zero-Overlap-Check Vectorization Soundness Theorem (Single Block):
    When `a` and `b` are in bounds for lanes `[base, base + 4)` and `outId ≠ aId`,
    `outId ≠ bId`, loading all 4 lanes of `a` and `b` upfront and issuing a 4-wide
    vector store produces the EXACT same heap as 4 sequential scalar iterations —
    with ZERO runtime alias guards! -/
theorem stepVec4_equiv_4scalar {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (base : Nat) (h : ValueHeap Val)
    (hNeA : outId ≠ aId) (hNeB : outId ≠ bId)
    (hInBounds :
      (∃ va, vload4 h aId base = some va) ∧ (∃ vb, vload4 h bId base = some vb)) :
    stepVec4 f outId aId bId base h =
      execLoopUnhoisted f outId aId bId base 4 h := by
  rcases hInBounds with ⟨⟨va, hLoadA⟩, ⟨vb, hLoadB⟩⟩
  -- Unpack the 4 lane reads from vload4 h aId base and vload4 h bId base
  unfold vload4 at hLoadA hLoadB
  cases hA0 : heapReadElem h aId base with
  | none => simp [hA0] at hLoadA
  | some a0 =>
    cases hA1 : heapReadElem h aId (base + 1) with
    | none => simp [hA0, hA1] at hLoadA
    | some a1 =>
      cases hA2 : heapReadElem h aId (base + 2) with
      | none => simp [hA0, hA1, hA2] at hLoadA
      | some a2 =>
        cases hA3 : heapReadElem h aId (base + 3) with
        | none => simp [hA0, hA1, hA2, hA3] at hLoadA
        | some a3 =>
          cases hB0 : heapReadElem h bId base with
          | none => simp [hB0] at hLoadB
          | some b0 =>
            cases hB1 : heapReadElem h bId (base + 1) with
            | none => simp [hB0, hB1] at hLoadB
            | some b1 =>
              cases hB2 : heapReadElem h bId (base + 2) with
              | none => simp [hB0, hB1, hB2] at hLoadB
              | some b2 =>
                cases hB3 : heapReadElem h bId (base + 3) with
                | none => simp [hB0, hB1, hB2, hB3] at hLoadB
                | some b3 =>
                  simp [hA0, hA1, hA2, hA3] at hLoadA
                  simp [hB0, hB1, hB2, hB3] at hLoadB
                  subst hLoadA
                  subst hLoadB
                  -- Show LHS = vstore4
                  have hLHS : stepVec4 f outId aId bId base h =
                      vstore4 h outId base ⟨f a0 b0, f a1 b1, f a2 b2, f a3 b3⟩ := by
                    unfold stepVec4 vload4 vmap4
                    simp [hA0, hA1, hA2, hA3, hB0, hB1, hB2, hB3]
                  rw [hLHS]
                  -- Evaluate the 4 sequential scalar steps via NoAlias input preservation
                  have hS0 : stepScalar f outId aId bId base h =
                      heapWriteElem h outId base (f a0 b0) := by
                    unfold stepScalar
                    rw [hA0, hB0]
                  have hS1 : stepScalar f outId aId bId (base + 1)
                      (heapWriteElem h outId base (f a0 b0)) =
                      heapWriteElem (heapWriteElem h outId base (f a0 b0)) outId (base + 1) (f a1 b1) := by
                    unfold stepScalar
                    rw [heapReadElem_write_ne h outId aId base (base + 1) (f a0 b0) hNeA, hA1]
                    rw [heapReadElem_write_ne h outId bId base (base + 1) (f a0 b0) hNeB, hB1]
                  have hS2 : stepScalar f outId aId bId (base + 2)
                      (heapWriteElem (heapWriteElem h outId base (f a0 b0)) outId (base + 1) (f a1 b1)) =
                      heapWriteElem (heapWriteElem (heapWriteElem h outId base (f a0 b0)) outId (base + 1) (f a1 b1))
                        outId (base + 2) (f a2 b2) := by
                    unfold stepScalar
                    rw [heapReadElem_write_ne _ outId aId (base + 1) (base + 2) (f a1 b1) hNeA]
                    rw [heapReadElem_write_ne h outId aId base (base + 2) (f a0 b0) hNeA, hA2]
                    rw [heapReadElem_write_ne _ outId bId (base + 1) (base + 2) (f a1 b1) hNeB]
                    rw [heapReadElem_write_ne h outId bId base (base + 2) (f a0 b0) hNeB, hB2]
                  have hS3 : stepScalar f outId aId bId (base + 3)
                      (heapWriteElem (heapWriteElem (heapWriteElem h outId base (f a0 b0)) outId (base + 1) (f a1 b1))
                        outId (base + 2) (f a2 b2)) =
                      heapWriteElem (heapWriteElem (heapWriteElem (heapWriteElem h outId base (f a0 b0))
                        outId (base + 1) (f a1 b1)) outId (base + 2) (f a2 b2)) outId (base + 3) (f a3 b3) := by
                    unfold stepScalar
                    rw [heapReadElem_write_ne _ outId aId (base + 2) (base + 3) (f a2 b2) hNeA]
                    rw [heapReadElem_write_ne _ outId aId (base + 1) (base + 3) (f a1 b1) hNeA]
                    rw [heapReadElem_write_ne h outId aId base (base + 3) (f a0 b0) hNeA, hA3]
                    rw [heapReadElem_write_ne _ outId bId (base + 2) (base + 3) (f a2 b2) hNeB]
                    rw [heapReadElem_write_ne _ outId bId (base + 1) (base + 3) (f a1 b1) hNeB]
                    rw [heapReadElem_write_ne h outId bId base (base + 3) (f a0 b0) hNeB, hB3]
                  have h2_eq : base + 1 + 1 = base + 2 := by omega
                  have h3_eq : base + 2 + 1 = base + 3 := by omega
                  simp only [execLoopUnhoisted, vstore4]
                  rw [hS0, hS1, h2_eq, hS2, h3_eq, hS3]

/-- Helper: in-bounds condition on `a` and `b` implies `vload4` succeeds at `base`. -/
private theorem vload4_some_of_in_bounds {Val : Type} (h : ValueHeap Val)
    (id : ObjId) (obj : BufferObj Val) (base : Nat)
    (hObj : h.objs id = some obj) (hBound : base + 4 ≤ obj.hdr.len) :
    ∃ v, vload4 h id base = some v := by
  have h0 : base < obj.hdr.len := by omega
  have h1 : base + 1 < obj.hdr.len := by omega
  have h2 : base + 2 < obj.hdr.len := by omega
  have h3 : base + 3 < obj.hdr.len := by omega
  refine ⟨⟨obj.elems base, obj.elems (base + 1), obj.elems (base + 2), obj.elems (base + 3)⟩, ?_⟩
  unfold vload4 heapReadElem
  simp [hObj, h0, h1, h2, h3]

/-- Helper: `stepVec4` preserves any distinct buffer `inId ≠ outId`. -/
theorem stepVec4_preserves_input_obj {Val : Type} (f : Val → Val → Val)
    (outId aId bId inId : ObjId) (base : Nat) (h : ValueHeap Val)
    (hNe : outId ≠ inId) :
    (stepVec4 f outId aId bId base h).objs inId = h.objs inId := by
  unfold stepVec4
  cases vload4 h aId base with
  | none => rfl
  | some va =>
      cases vload4 h bId base with
      | none => rfl
      | some vb =>
          unfold vstore4
          rw [heapObjs_write_ne _ outId inId (base + 3) _ hNe]
          rw [heapObjs_write_ne _ outId inId (base + 2) _ hNe]
          rw [heapObjs_write_ne _ outId inId (base + 1) _ hNe]
          rw [heapObjs_write_ne _ outId inId base _ hNe]

/-- Multi-block 4-wide vectorization soundness: `q` blocks of `stepVec4` equal
    `4 * q` sequential scalar iterations. -/
theorem execLoopVec4_equiv_unhoisted_4q {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (aObj bObj : BufferObj Val) (start q : Nat) (h : ValueHeap Val)
    (hNeA : outId ≠ aId) (hNeB : outId ≠ bId)
    (hA : h.objs aId = some aObj) (hB : h.objs bId = some bObj)
    (hBoundA : start + 4 * q ≤ aObj.hdr.len)
    (hBoundB : start + 4 * q ≤ bObj.hdr.len) :
    execLoopVec4Blocks f outId aId bId start q h =
      execLoopUnhoisted f outId aId bId start (4 * q) h := by
  induction q generalizing start h with
  | zero =>
      simp [execLoopVec4Blocks, execLoopUnhoisted]
  | succ q ih =>
      simp only [execLoopVec4Blocks]
      have h4q : 4 * (q + 1) = 4 + 4 * q := by omega
      rw [h4q, execLoopUnhoisted_add]
      have hInA : ∃ va, vload4 h aId start = some va :=
        vload4_some_of_in_bounds h aId aObj start hA (by omega)
      have hInB : ∃ vb, vload4 h bId start = some vb :=
        vload4_some_of_in_bounds h bId bObj start hB (by omega)
      have hStep := stepVec4_equiv_4scalar f outId aId bId start h hNeA hNeB ⟨hInA, hInB⟩
      have hA' : (stepVec4 f outId aId bId start h).objs aId = some aObj := by
        rw [stepVec4_preserves_input_obj f outId aId bId aId start h hNeA, hA]
      have hB' : (stepVec4 f outId aId bId start h).objs bId = some bObj := by
        rw [stepVec4_preserves_input_obj f outId aId bId bId start h hNeB, hB]
      rw [ih (start + 4) (stepVec4 f outId aId bId start h) hA' hB' (by omega) (by omega)]
      rw [hStep]

/-- Full Arbitrary-Length 4-Wide Vectorization + Scalar Tail Soundness Theorem:
    For ANY length `n` (whether a multiple of 4 or not), `execLoopVec4WithTail`
    produces the EXACT same heap as `execLoopUnhoisted` — with ZERO runtime overlap checks. -/
theorem execLoopVec4WithTail_equiv_unhoisted {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (aObj bObj : BufferObj Val) (start n : Nat) (h : ValueHeap Val)
    (hNeA : outId ≠ aId) (hNeB : outId ≠ bId)
    (hA : h.objs aId = some aObj) (hB : h.objs bId = some bObj)
    (hBoundA : start + n ≤ aObj.hdr.len)
    (hBoundB : start + n ≤ bObj.hdr.len) :
    execLoopVec4WithTail f outId aId bId start n h =
      execLoopUnhoisted f outId aId bId start n h := by
  unfold execLoopVec4WithTail
  dsimp only
  have hDivMod : 4 * (n / 4) + n % 4 = n := Nat.div_add_mod n 4
  have hMain := execLoopVec4_equiv_unhoisted_4q f outId aId bId aObj bObj start (n / 4) h
    hNeA hNeB hA hB (by omega) (by omega)
  rw [hMain]
  rw [← execLoopUnhoisted_add f outId aId bId start (4 * (n / 4)) (n % 4) h]
  rw [hDivMod]

/-- End-to-End Beyond-Perceus #8 Theorem:
    Zed's `rc == 1` value-origin invariant on `outId` ALONE licenses unconditional
    4-wide vectorization with scalar tail and ZERO runtime alias guards! -/
theorem vec4_rc1_zero_overlap_check_sound {Val : Type} (f : Val → Val → Val)
    (outId aId bId : ObjId) (outObj aObj bObj : BufferObj Val)
    (start n : Nat) (h : ValueHeap Val)
    (hOut : h.objs outId = some outObj)
    (hA : h.objs aId = some aObj)
    (hB : h.objs bId = some bObj)
    (hRc1 : outObj.hdr.rc = 1)
    (hRcSound : RcSoundForEnv h [outId, aId, bId])
    (hBoundA : start + n ≤ aObj.hdr.len)
    (hBoundB : start + n ≤ bObj.hdr.len) :
    execLoopVec4WithTail f outId aId bId start n h =
      execLoopUnhoisted f outId aId bId start n h := by
  have ⟨hNeA, hNeB⟩ :=
    rc1_live_env_implies_disjoint_objIds h outId aId bId outObj hOut hRc1 hRcSound
  exact execLoopVec4WithTail_equiv_unhoisted f outId aId bId aObj bObj start n h
    hNeA hNeB hA hB hBoundA hBoundB

/-- Self-Aliased Read-Only Input Corollary (`aId = bId`, e.g., `out[i] := f(a[i], a[i])`):
    Even when the two immutable input buffers `a` and `b` alias each other, `rc == 1`
    uniqueness on `out` guarantees `outId ≠ aId`, so 4-wide vectorization without
    runtime alias guards remains 100% sound! -/
theorem vec4_self_aliased_readonly_inputs_sound {Val : Type} (f : Val → Val → Val)
    (outId aId : ObjId) (outObj aObj : BufferObj Val)
    (start n : Nat) (h : ValueHeap Val)
    (hOut : h.objs outId = some outObj)
    (hA : h.objs aId = some aObj)
    (hRc1 : outObj.hdr.rc = 1)
    (hRcSound : RcSoundForEnv h [outId, aId, aId])
    (hBoundA : start + n ≤ aObj.hdr.len) :
    execLoopVec4WithTail f outId aId aId start n h =
      execLoopUnhoisted f outId aId aId start n h :=
  vec4_rc1_zero_overlap_check_sound f outId aId aId outObj aObj aObj start n h
    hOut hA hA hRc1 hRcSound hBoundA hBoundA

/-!
===============================================================================
Part 5 — `noalias_vec.zed` Decision Procedure & `@cryptosafe` Soundness
===============================================================================
-/

/-- Loop-normalized index expression (mirrors `IndexExpr` in `noalias_vec.zed`). -/
inductive IndexExpr where
  | constIdx (c : Nat)
  | affine (stride : Nat) (offset : Nat)
  | unknownIdx
  deriving DecidableEq, Repr

/-- Evaluate a deterministic `IndexExpr` at loop iteration `i`. -/
def evalIndex : IndexExpr → Nat → Option Nat
  | .constIdx c, _ => some c
  | .affine s o, i => some (s * i + o)
  | .unknownIdx, _ => none

/-- Decidable index disjointness predicate (mirrors `idx_provably_disjoint` in `noalias_vec.zed`). -/
def idxProvablyDisjoint (a b : IndexExpr) : Bool :=
  match a, b with
  | .constIdx c1, .constIdx c2 => decide (c1 ≠ c2)
  | .affine s1 o1, .affine s2 o2 =>
      decide (s1 = s2) && decide (s1 > 1) && decide (o1 % s1 ≠ o2 % s1)
  | _, _ => false

/-- Soundness of `idxProvablyDisjoint`: whenever it returns `true`, the two index
    expressions NEVER collide for ANY pair of loop iterations `(i, j)`. -/
theorem idxProvablyDisjoint_sound (a b : IndexExpr) (hDisj : idxProvablyDisjoint a b = true)
    (i j : Nat) (va vb : Nat)
    (ha : evalIndex a i = some va) (hb : evalIndex b j = some vb) :
    va ≠ vb := by
  cases a with
  | constIdx c1 =>
      cases b with
      | constIdx c2 =>
          simp [idxProvablyDisjoint] at hDisj
          simp [evalIndex] at ha hb
          omega
      | affine _ _ => simp [idxProvablyDisjoint] at hDisj
      | unknownIdx => simp [idxProvablyDisjoint] at hDisj
  | affine s1 o1 =>
      cases b with
      | constIdx _ => simp [idxProvablyDisjoint] at hDisj
      | affine s2 o2 =>
          simp [idxProvablyDisjoint] at hDisj
          rcases hDisj with ⟨⟨hEqS, hGt1⟩, hModNe⟩
          subst hEqS
          simp [evalIndex] at ha hb
          intro hEq
          have hValEq : s1 * i + o1 = s1 * j + o2 := by omega
          have hModEq : (s1 * i + o1) % s1 = (s1 * j + o2) % s1 := congrArg (· % s1) hValEq
          rw [Nat.mul_add_mod, Nat.mul_add_mod] at hModEq
          exact hModNe hModEq
      | unknownIdx => simp [idxProvablyDisjoint] at hDisj
  | unknownIdx =>
      simp [idxProvablyDisjoint] at hDisj

/-- Buffer declaration for the static `noalias_vec.zed` analyzer. -/
structure BufferDecl where
  bufId     : ObjId
  role      : BufferRole
  card      : StaticCard
  rc1Proven : Bool
  deriving DecidableEq, Repr

/-- Mirrors `buffer_is_proven_unique` in `noalias_vec.zed`:
    under `@cryptosafe`, only static `Card == 1` (`StaticCard.unique`) qualifies so no
    secret-dependent runtime `rc == 1` branch is ever emitted. -/
def bufferIsProvenUnique (b : BufferDecl) (inCryptosafe : Bool) : Bool :=
  match b.role with
  | .uniqueOwned => decide (b.card = .unique) || (b.rc1Proven && !inCryptosafe)
  | _ => false

/-- Memory access direction (mirrors `AccessKind`). -/
inductive AccessKind where
  | read
  | write
  deriving DecidableEq, Repr

/-- Pairwise aliasing relation (mirrors `AliasRelation`). -/
inductive AliasRelation where
  | noAlias
  | mustAlias
  | mayAlias
  deriving DecidableEq, Repr

/-- Static pairwise alias relation (mirrors `compute_pair_relation` in `noalias_vec.zed`). -/
def computePairRelation (ba bb : BufferDecl) (ka kb : AccessKind)
    (ia ib : IndexExpr) (inCryptosafe : Bool) : AliasRelation :=
  if ba.bufId = bb.bufId then
    if idxProvablyDisjoint ia ib then .noAlias else .mayAlias
  else
    let aRead := decide (ka = .read)
    let bRead := decide (kb = .read)
    if aRead && bRead then
      .noAlias
    else
      let aOk :=
        if ka = .write then bufferIsProvenUnique ba inCryptosafe
        else decide (ba.role = .readOnlyImmutable) || bufferIsProvenUnique ba inCryptosafe
      let bOk :=
        if kb = .write then bufferIsProvenUnique bb inCryptosafe
        else decide (bb.role = .readOnlyImmutable) || bufferIsProvenUnique bb inCryptosafe
      if aOk && bOk then .noAlias else .mayAlias

/-- Soundness of `computePairRelation` returning `.noAlias` on a `ValueOriginWF` heap:
    any write-involving pair classified as `.noAlias` never collides in backing memory
    across ANY pair of iterations `(i, j)`. -/
theorem computePairRelation_noAlias_sound {Val : Type}
    (h : ValueHeap Val) (wf : ValueOriginWF h)
    (ba bb : BufferDecl) (oa ob : BufferObj Val)
    (ka kb : AccessKind) (ia ib : IndexExpr) (inCryptosafe : Bool)
    (hA : h.objs ba.bufId = some oa) (hB : h.objs bb.bufId = some ob)
    (hRel : computePairRelation ba bb ka kb ia ib inCryptosafe = .noAlias)
    (i j vi vj : Nat)
    (hEvalA : evalIndex ia i = some vi) (hEvalB : evalIndex ib j = some vj)
    (hCapA : vi < oa.hdr.cap) (hCapB : vj < ob.hdr.cap) :
    oa.hdr.dataPtr + vi ≠ ob.hdr.dataPtr + vj := by
  unfold computePairRelation at hRel
  by_cases hSame : ba.bufId = bb.bufId
  · simp [hSame] at hRel
    cases hDisj : idxProvablyDisjoint ia ib with
    | false => simp [hDisj] at hRel
    | true =>
        have hViNeVj := idxProvablyDisjoint_sound ia ib hDisj i j vi vj hEvalA hEvalB
        rw [hSame] at hA
        rw [hA] at hB
        injection hB with hObjEq
        subst hObjEq
        omega
  · exact disjoint_objIds_implies_noAlias_addrs h wf ba.bufId bb.bufId oa ob hSame hA hB
      vi vj hCapA hCapB

/-- `@cryptosafe` Constant-Time Policy Theorem:
    When `inCryptosafe = true`, `bufferIsProvenUnique` can ONLY return `true` if the
    buffer has static `Card == 1` (`StaticCard.unique`), guaranteeing zero dynamic RC branches. -/
theorem cryptosafe_requires_static_unique (b : BufferDecl)
    (hOk : bufferIsProvenUnique b true = true) :
    b.role = .uniqueOwned ∧ b.card = .unique := by
  unfold bufferIsProvenUnique at hOk
  cases hRole : b.role with
  | uniqueOwned =>
      rw [hRole] at hOk
      simp at hOk
      exact ⟨rfl, hOk⟩
  | readOnlyImmutable =>
      rw [hRole] at hOk
      cases hOk
  | dynamicUnproven =>
      rw [hRole] at hOk
      cases hOk

/-!
===============================================================================
Part 6 — Fail-Closed Negative-Control Counterexample Theorems
===============================================================================
-/

/-- Concrete 5-element buffer initialized to `[1, 0, 0, 0, 0]` with `rc = 2` (aliased!). -/
private def aliasedBuf : BufferObj Nat :=
  { hdr := { objId := 0, rc := 2, dataPtr := 1000, len := 5, cap := 5, role := .dynamicUnproven }
    elems := fun k => if k = 0 then 1 else 0 }

/-- Concrete heap containing a single aliased `rc = 2` buffer at `ObjId = 0`. -/
private def aliasedHeap : ValueHeap Nat :=
  { objs := fun q => if q = 0 then some aliasedBuf else none }

/-- Shifted scalar recurrence `buf[i + 1] := buf[i] + 1` executed sequentially for 4 steps. -/
private def shiftedScalar4 (h : ValueHeap Nat) : ValueHeap Nat :=
  let step := fun (i : Nat) (st : ValueHeap Nat) =>
    match heapReadElem st 0 i with
    | some v => heapWriteElem st 0 (i + 1) (v + 1)
    | none => st
  step 3 (step 2 (step 1 (step 0 h)))

/-- Shifted 4-wide vectorized recurrence loading `[0, 1, 2, 3]` upfront before storing `[1, 2, 3, 4]`. -/
private def shiftedVec4 (h : ValueHeap Nat) : ValueHeap Nat :=
  match vload4 h 0 0 with
  | some va =>
      vstore4 h 0 1 ⟨va.l0 + 1, va.l1 + 1, va.l2 + 1, va.l3 + 1⟩
  | none => h

/-- Negative Control 1 (`neg_aliased_output_rc2_breaks_vec4`):
    When `out` and `a` alias (`ObjId = 0`, `rc = 2`), a loop-carried shifted recurrence
    `buf[i + 1] := buf[i] + 1` gives `buf[4] = 5` sequentially, whereas 4-wide vectorization
    without a runtime overlap guard gives `buf[4] = 1` — proving `outId ≠ aId` (from `rc == 1`)
    is strictly necessary! -/
theorem neg_aliased_output_rc2_breaks_vec4 :
    heapReadElem (shiftedScalar4 aliasedHeap) 0 4 = some 5 ∧
    heapReadElem (shiftedVec4 aliasedHeap) 0 4 = some 1 ∧
    heapReadElem (shiftedScalar4 aliasedHeap) 0 4 ≠
      heapReadElem (shiftedVec4 aliasedHeap) 0 4 := by
  decide

/-- Negative Control 2 (`neg_aliased_output_breaks_const_hoist`):
    When `outId = aId = 0` (aliased!), writing `out[0] := a[0] + b[0]` clobbers `a[0]`,
    so hoisting `a[0]` out of the loop disagrees with the unhoisted loop after iteration 1! -/
theorem neg_aliased_output_breaks_const_hoist :
    let h1 := execLoopUnhoisted (fun x y => x + y) 0 0 0 0 1 aliasedHeap
    heapReadElem aliasedHeap 0 0 = some 1 ∧
    heapReadElem h1 0 0 = some 2 ∧
    heapReadElem aliasedHeap 0 0 ≠ heapReadElem h1 0 0 := by
  decide

/-- Negative Control 3 (`neg_same_residue_affine_collides`):
    Two affine indices `4 * i + 1` and `4 * j + 5` share the same residue mod 4 (`1 % 4 = 5 % 4`),
    so `idxProvablyDisjoint` MUST return `false`, and indeed they collide at `(i = 1, j = 0)`. -/
theorem neg_same_residue_affine_collides :
    idxProvablyDisjoint (.affine 4 1) (.affine 4 5) = false ∧
    evalIndex (.affine 4 1) 1 = evalIndex (.affine 4 5) 0 := by
  decide

/-- Negative Control 4 (`neg_cryptosafe_rejects_dynamic_rc1`):
    Under `@cryptosafe`, a buffer with dynamic `rc1Proven = true` but `card = .shared`
    is strictly rejected by `bufferIsProvenUnique`. -/
theorem neg_cryptosafe_rejects_dynamic_rc1 :
    bufferIsProvenUnique
      { bufId := 7, role := .uniqueOwned, card := .shared, rc1Proven := true }
      true = false := by
  decide

end ZedVerify.NoAliasVectorLoadSound
