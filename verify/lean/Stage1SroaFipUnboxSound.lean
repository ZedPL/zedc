/-
  Wave 39 — Stage 1 Loop-Carried Struct/Tuple SROA & Unique-RC FIP In-Place Store Soundness
  (`w39_lean_sroa_fip_unbox_sound`).

  Models the self-hosted Stage 1 optimization pipeline in:
  - `zed/selfhost/stage1_driver/ir_opt_escape_sroa.zed`
  - `zed/selfhost/stage1_driver/ir_opt_sroa_ext.zed`
  - `zed/selfhost/stage1_driver/ir_opt_zero_alias_sroa.zed`
  - `zed/selfhost/stage1_driver/ir_opt_fip_reuse.zed`
  - `zed/selfhost/stage1_driver/ir_opt_static_uniq_fip.zed`

  Formally proves:
  1. Perceus RC Heap & Unique-Ownership (`rc == 1`) FIP In-Place Store Soundness:
     - Exact Perceus reference-count invariant (`PerceusEnvConsistent`) links heap `rc` to live
       environment bindings and implies zero aliasing (`rc == 1` => no other live variable aliases
       the box).
     - `fip_unique_in_place_sound`: when `rc == 1`, FIP in-place field store performs zero heap
       allocations, zero frees, zero UAF faults, preserves `HeapWF`, and frames all other heap cells.
     - `fip_unique_obs_equiv_cow` & `fip_guarded_always_obs_equiv_cow`: guarded FIP update is
       observationally equivalent to pure functional copy-on-write (`heapCowUpdate`) across the
       entire live environment (both on the `rc == 1` in-place fast path and the `rc >= 2` COW
       fallback).
     - `fip_multi_field_in_place_sound`: batched multi-field in-place updates on a unique box
       preserve observational equivalence with zero allocations and zero UAF.
  2. Loop-Carried Struct/Tuple SROA & FIP Loop Soundness:
     - Models three semantics for `n`-iteration loops over a non-escaping `k`-field struct/tuple:
       (a) `execBoxedLoop` (Perceus heap-boxed alloc/read/drop every iteration: `n + 1` allocs),
       (b) `execFipLoop` (preheader alloc + `rc == 1` FIP in-place updates: `1` alloc, `0` in-loop),
       (c) `execSroaLoop` (scalarized SSA registers/PHIs: `0` allocs, heap untouched).
     - `sroa_loop_obs_equiv_boxed`: bit-exact observational equivalence between scalarized SSA/PHI
       execution and Perceus heap-boxed execution, with zero UAF and full heap-frame preservation.
     - `sroa_loop_zero_alloc`: scalarized SSA/PHI execution performs strictly 0 allocations and 0
       frees (vs `n + 1` in the boxed loop).
     - `fip_loop_obs_equiv_boxed_and_sroa`: FIP loop matches both boxed and SROA results with 0
       in-loop allocations and zero UAF.
     - `loop_sroa_fip_unified_soundness`: unified master theorem combining all three representations.
  3. Constructive Negative-Control Counterexamples:
     - `neg_alias_fip_corrupts_shared_box`: omitting the `rc == 1` guard on a shared (`rc = 2`)
       box corrupts the aliased observer; guarded FIP avoids corruption.
     - `neg_unchecked_fip_breaks_env_obs_equiv`: proves unchecked FIP violates observational
       equivalence with COW on a well-formed Perceus environment with `rc = 2`.
     - `neg_uaf_read_and_write_after_drop`: reading or FIP-updating a dropped (`rc = 0`) box
       triggers UAF (`none` / `uafFault = true`).
     - `neg_double_drop_uaf`: double-dropping a unique box triggers UAF.
     - `neg_escaping_box_sroa_diverges`: scalarizing an escaping/externally-aliased loop box
       without the non-escape guard diverges from heap semantics.

  Standalone zero-trust Lean 4.36 proof (zero imports, standard Lean 4 core only).
-/

namespace ZedVerify.Stage1SroaFipUnboxSound

/-! ============================================================================
    PART 1: PERCEUS RC HEAP & BOXED AGGREGATE OPERATIONAL SEMANTICS
    ============================================================================ -/

/-- Heap cell address. -/
abbrev Addr := Nat

/-- Struct/tuple field index. -/
abbrev FieldIdx := Nat

/-- Variable identifier in a live SSA/register environment. -/
abbrev VarId := Nat

/-- Unboxed 64-bit scalar word stored in registers or aggregate fields. -/
abbrev Scalar := Int

/-- A heap-allocated aggregate (struct or tuple) with Perceus reference-count header. -/
structure BoxHeader where
  rc     : Nat
  tag    : Nat
  fields : List Scalar
  live   : Bool
  deriving DecidableEq, Repr

/-- Heap state tracking cells, monotonic allocator frontier, allocation/free counters, and UAF flag. -/
structure HeapState where
  nextAddr   : Addr
  cells      : Addr → Option BoxHeader
  allocCount : Nat
  freeCount  : Nat
  uafFault   : Bool

/-- Empty initial heap with zero allocations and no faults. -/
def HeapState.empty : HeapState :=
  { nextAddr := 0
    cells := fun _ => none
    allocCount := 0
    freeCount := 0
    uafFault := false }

/-- Pointwise cell update on a heap map. -/
def updateCell (cells : Addr → Option BoxHeader) (a : Addr) (v : Option BoxHeader) :
    Addr → Option BoxHeader :=
  fun x => if x = a then v else cells x

@[simp] theorem updateCell_same (cells : Addr → Option BoxHeader) (a : Addr) (v : Option BoxHeader) :
    updateCell cells a v a = v := by
  simp [updateCell]

@[simp] theorem updateCell_ne (cells : Addr → Option BoxHeader) (a x : Addr) (v : Option BoxHeader)
    (h : x ≠ a) : updateCell cells a v x = cells x := by
  simp [updateCell, h]

/-- Structural well-formedness invariant of the Perceus RC heap. -/
structure HeapWF (h : HeapState) : Prop where
  fresh     : ∀ a, h.nextAddr ≤ a → h.cells a = none
  live_iff  : ∀ a b, h.cells a = some b → (b.live = true ↔ b.rc > 0)
  no_fault  : h.uafFault = false

theorem heapWF_empty : HeapWF HeapState.empty := by
  refine ⟨?_, ?_, ?_⟩
  · intro a _; rfl
  · intro a b hb; cases hb
  · rfl

/-- Any allocated cell in a well-formed heap lies strictly below `h.nextAddr`. -/
theorem heapWF_addr_lt (h : HeapState) (a : Addr) (b : BoxHeader)
    (hwf : HeapWF h) (hcell : h.cells a = some b) : a < h.nextAddr := by
  match Nat.lt_or_ge a h.nextAddr with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
      have hnone := hwf.fresh a hge
      rw [hnone] at hcell
      cases hcell

/-- Predicate: address `a` holds a live box with given tag and fields. -/
def LiveBoxAt (h : HeapState) (a : Addr) (tag : Nat) (fs : List Scalar) : Prop :=
  ∃ b, h.cells a = some b ∧ b.live = true ∧ b.rc > 0 ∧ b.tag = tag ∧ b.fields = fs

/-- Predicate: address `a` holds a uniquely owned (`rc = 1`) live box. -/
def UniqueBoxAt (h : HeapState) (a : Addr) (tag : Nat) (fs : List Scalar) : Prop :=
  ∃ b, h.cells a = some b ∧ b.live = true ∧ b.rc = 1 ∧ b.tag = tag ∧ b.fields = fs

theorem uniqueBoxAt_implies_live (h : HeapState) (a : Addr) (tag : Nat) (fs : List Scalar)
    (hu : UniqueBoxAt h a tag fs) : LiveBoxAt h a tag fs := by
  rcases hu with ⟨b, hcell, hlive, hrc, htag, hfs⟩
  exact ⟨b, hcell, hlive, by omega, htag, hfs⟩

/-- Allocate a fresh heap-boxed aggregate with `rc = 1`. -/
def heapAlloc (h : HeapState) (tag : Nat) (fs : List Scalar) : HeapState × Addr :=
  let a := h.nextAddr
  let box : BoxHeader := { rc := 1, tag := tag, fields := fs, live := true }
  let h' : HeapState :=
    { nextAddr := a + 1
      cells := updateCell h.cells a (some box)
      allocCount := h.allocCount + 1
      freeCount := h.freeCount
      uafFault := h.uafFault }
  (h', a)

/-- Read field `i` of box at `a`; returns `none` on UAF (dead/missing) or out-of-bounds field. -/
def heapReadField (h : HeapState) (a : Addr) (i : FieldIdx) : Option Scalar :=
  match h.cells a with
  | some b => if b.live && b.rc > 0 then b.fields[i]? else none
  | none   => none

/-- Read all fields of box at `a`; returns `none` on UAF. -/
def heapReadAll (h : HeapState) (a : Addr) : Option (List Scalar) :=
  match h.cells a with
  | some b => if b.live && b.rc > 0 then some b.fields else none
  | none   => none

/-- Perceus `dup`: increment reference count of a live box; latch `uafFault` if dead/missing. -/
def heapDup (h : HeapState) (a : Addr) : HeapState :=
  match h.cells a with
  | some b =>
      if b.live && b.rc > 0 then
        { h with cells := updateCell h.cells a (some { b with rc := b.rc + 1 }) }
      else
        { h with uafFault := true }
  | none =>
      { h with uafFault := true }

/-- Perceus `drop`: decrement RC; free when `rc == 1`; latch `uafFault` if already dead/missing. -/
def heapDrop (h : HeapState) (a : Addr) : HeapState :=
  match h.cells a with
  | some b =>
      if b.live && b.rc > 0 then
        if b.rc = 1 then
          { h with
            cells := updateCell h.cells a (some { b with rc := 0, live := false })
            freeCount := h.freeCount + 1 }
        else
          { h with
            cells := updateCell h.cells a (some { b with rc := b.rc - 1 }) }
      else
        { h with uafFault := true }
  | none =>
      { h with uafFault := true }

/-- Pure functional copy-on-write field update: allocates a fresh box with updated field and drops `a`. -/
def heapCowUpdate (h : HeapState) (a : Addr) (i : FieldIdx) (v : Scalar) : HeapState × Addr :=
  match h.cells a with
  | some b =>
      if b.live && b.rc > 0 then
        let newFields := b.fields.set i v
        let (h1, a') := heapAlloc h b.tag newFields
        let h2 := heapDrop h1 a
        (h2, a')
      else
        ({ h with uafFault := true }, a)
  | none =>
      ({ h with uafFault := true }, a)

/-- Guarded FIP (Functional-In-Place) field update:
    - Fast path (`rc == 1`): mutates field `i` in place at address `a` with ZERO allocations.
    - Slow path (`rc > 1`): falls back to `heapCowUpdate` to preserve shared aliases.
    - Fault path (dead/missing): latches `uafFault = true`. -/
def heapFipUpdate (h : HeapState) (a : Addr) (i : FieldIdx) (v : Scalar) : HeapState × Addr :=
  match h.cells a with
  | some b =>
      if b.live && b.rc > 0 then
        if b.rc = 1 then
          let b' : BoxHeader := { b with fields := b.fields.set i v }
          ({ h with cells := updateCell h.cells a (some b') }, a)
        else
          heapCowUpdate h a i v
      else
        ({ h with uafFault := true }, a)
  | none =>
      ({ h with uafFault := true }, a)

/-- BUGGY Unchecked FIP update (omits the `rc == 1` uniqueness guard):
    mutates in place even when `rc >= 2`. Used for negative-control counterexamples. -/
def heapFipUpdateUnchecked (h : HeapState) (a : Addr) (i : FieldIdx) (v : Scalar) : HeapState × Addr :=
  match h.cells a with
  | some b =>
      if b.live && b.rc > 0 then
        let b' : BoxHeader := { b with fields := b.fields.set i v }
        ({ h with cells := updateCell h.cells a (some b') }, a)
      else
        ({ h with uafFault := true }, a)
  | none =>
      ({ h with uafFault := true }, a)

/-- Batched multi-field FIP update (models fused multi-field `with` / `ir_opt_with_fuse.zed`). -/
def heapFipUpdateFields (h : HeapState) (a : Addr) (updates : List (FieldIdx × Scalar)) :
    HeapState × Addr :=
  match updates with
  | [] => (h, a)
  | (i, v) :: rest =>
      let (h1, a1) := heapFipUpdate h a i v
      heapFipUpdateFields h1 a1 rest

/-- Batched multi-field pure COW update for observational-equivalence specification. -/
def applyFieldUpdates (fs : List Scalar) (updates : List (FieldIdx × Scalar)) : List Scalar :=
  match updates with
  | [] => fs
  | (i, v) :: rest => applyFieldUpdates (fs.set i v) rest

/-! ### Basic Heap Primitive Preservation Lemmas -/

theorem heapAlloc_wf (h : HeapState) (tag : Nat) (fs : List Scalar) (hwf : HeapWF h) :
    let r := heapAlloc h tag fs
    HeapWF r.1 ∧ UniqueBoxAt r.1 r.2 tag fs ∧ r.2 = h.nextAddr ∧
    r.1.allocCount = h.allocCount + 1 ∧ r.1.freeCount = h.freeCount ∧
    (∀ x, x ≠ r.2 → r.1.cells x = h.cells x) := by
  refine ⟨?_, ?_, rfl, rfl, rfl, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      dsimp only [heapAlloc] at hx ⊢
      have hne : x ≠ h.nextAddr := Nat.ne_of_gt (Nat.lt_of_succ_le hx)
      rw [updateCell_ne _ _ _ _ hne]
      exact hwf.fresh x (Nat.le_of_succ_le hx)
    · intro x b hx
      dsimp only [heapAlloc] at hx
      by_cases hxa : x = h.nextAddr
      · subst hxa
        simp at hx
        subst hx
        simp
      · simp [hxa] at hx
        exact hwf.live_iff x b hx
    · exact hwf.no_fault
  · refine ⟨{ rc := 1, tag := tag, fields := fs, live := true }, ?_, rfl, rfl, rfl, rfl⟩
    simp [heapAlloc]
  · intro x hx
    dsimp only [heapAlloc] at hx ⊢
    exact updateCell_ne h.cells h.nextAddr x _ hx

theorem heapReadAll_live (h : HeapState) (a : Addr) (tag : Nat) (fs : List Scalar)
    (hl : LiveBoxAt h a tag fs) : heapReadAll h a = some fs := by
  rcases hl with ⟨b, hcell, hlive, hrc, _, hfs⟩
  simp [heapReadAll, hcell, hlive, hrc, hfs]

theorem heapReadField_live (h : HeapState) (a : Addr) (tag : Nat) (fs : List Scalar) (i : FieldIdx)
    (hl : LiveBoxAt h a tag fs) : heapReadField h a i = fs[i]? := by
  rcases hl with ⟨b, hcell, hlive, hrc, _, hfs⟩
  simp [heapReadField, hcell, hlive, hrc, hfs]

theorem heapDup_wf (h : HeapState) (a : Addr) (tag : Nat) (fs : List Scalar)
    (hwf : HeapWF h) (hl : LiveBoxAt h a tag fs) :
    let h' := heapDup h a
    HeapWF h' ∧ h'.allocCount = h.allocCount ∧ h'.freeCount = h.freeCount ∧
    (∀ x, x ≠ a → h'.cells x = h.cells x) := by
  rcases hl with ⟨b, hcell, hlive, hrc, _, _⟩
  have ha_lt : a < h.nextAddr := heapWF_addr_lt h a b hwf hcell
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [heapDup, hcell, hlive, hrc] at hx
      have hne : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_lt hx)
      simp [heapDup, hcell, hlive, hrc, hne]
      exact hwf.fresh x hx
    · intro x bx hbx
      by_cases hxa : x = a
      · subst hxa
        simp [heapDup, hcell, hlive, hrc] at hbx
        subst hbx
        simp
      · simp [heapDup, hcell, hlive, hrc, hxa] at hbx
        exact hwf.live_iff x bx hbx
    · simp [heapDup, hcell, hlive, hrc, hwf.no_fault]
  · simp [heapDup, hcell, hlive, hrc]
  · simp [heapDup, hcell, hlive, hrc]
  · intro x hne
    simp [heapDup, hcell, hlive, hrc, hne]

theorem heapDrop_unique_wf (h : HeapState) (a : Addr) (tag : Nat) (fs : List Scalar)
    (hwf : HeapWF h) (hu : UniqueBoxAt h a tag fs) :
    let h' := heapDrop h a
    HeapWF h' ∧ h'.allocCount = h.allocCount ∧ h'.freeCount = h.freeCount + 1 ∧
    h'.nextAddr = h.nextAddr ∧
    (∀ x, x ≠ a → h'.cells x = h.cells x) ∧
    (∃ b', h'.cells a = some b' ∧ b'.live = false ∧ b'.rc = 0) := by
  rcases hu with ⟨b, hcell, hlive, hrc, _, _⟩
  have ha_lt : a < h.nextAddr := heapWF_addr_lt h a b hwf hcell
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [heapDrop, hcell, hlive, hrc] at hx
      have hne : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_lt hx)
      simp [heapDrop, hcell, hlive, hrc, hne]
      exact hwf.fresh x hx
    · intro x bx hbx
      by_cases hxa : x = a
      · subst hxa
        simp [heapDrop, hcell, hlive, hrc] at hbx
        subst hbx
        simp
      · simp [heapDrop, hcell, hlive, hrc, hxa] at hbx
        exact hwf.live_iff x bx hbx
    · simp [heapDrop, hcell, hlive, hrc, hwf.no_fault]
  · simp [heapDrop, hcell, hlive, hrc]
  · simp [heapDrop, hcell, hlive, hrc]
  · simp [heapDrop, hcell, hlive, hrc]
  · intro x hne
    simp [heapDrop, hcell, hlive, hrc, hne]
  · refine ⟨{ b with rc := 0, live := false }, ?_, rfl, rfl⟩
    simp [heapDrop, hcell, hlive, hrc]

theorem heapDrop_shared_wf (h : HeapState) (a : Addr) (b : BoxHeader)
    (hwf : HeapWF h) (hcell : h.cells a = some b) (hlive : b.live = true) (hrc : b.rc > 1) :
    let h' := heapDrop h a
    HeapWF h' ∧ h'.allocCount = h.allocCount ∧ h'.freeCount = h.freeCount ∧
    h'.nextAddr = h.nextAddr ∧
    (∀ x, x ≠ a → h'.cells x = h.cells x) ∧
    h'.cells a = some { b with rc := b.rc - 1 } := by
  have hrc0 : b.rc > 0 := by omega
  have hrcne1 : b.rc ≠ 1 := by omega
  have ha_lt : a < h.nextAddr := heapWF_addr_lt h a b hwf hcell
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [heapDrop, hcell, hlive, hrc0, hrcne1] at hx
      have hne : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_lt hx)
      simp [heapDrop, hcell, hlive, hrc0, hrcne1, hne]
      exact hwf.fresh x hx
    · intro x bx hbx
      by_cases hxa : x = a
      · subst hxa
        simp [heapDrop, hcell, hlive, hrc0, hrcne1] at hbx
        subst hbx
        simp
        omega
      · simp [heapDrop, hcell, hlive, hrc0, hrcne1, hxa] at hbx
        exact hwf.live_iff x bx hbx
    · simp [heapDrop, hcell, hlive, hrc0, hrcne1, hwf.no_fault]
  · simp [heapDrop, hcell, hlive, hrc0, hrcne1]
  · simp [heapDrop, hcell, hlive, hrc0, hrcne1]
  · simp [heapDrop, hcell, hlive, hrc0, hrcne1]
  · intro x hne
    simp [heapDrop, hcell, hlive, hrc0, hrcne1, hne]
  · simp [heapDrop, hcell, hlive, hrc0, hrcne1]

/-! ============================================================================
    PART 2: PERCEUS RC ENVIRONMENT OWNERSHIP, ZERO ALIASING & FIP SOUNDNESS
    ============================================================================ -/

/-- Live variable environment mapping SSA variable IDs to heap addresses. -/
abbrev Env := List (VarId × Addr)

/-- Lookup variable `x` in environment `env`. -/
def envLookup (env : Env) (x : VarId) : Option Addr :=
  match env with
  | [] => none
  | (y, a) :: rest => if y = x then some a else envLookup rest x

/-- Update variable `x`'s binding to address `a'` (preserving order and distinctness). -/
def envUpdate (env : Env) (x : VarId) (a' : Addr) : Env :=
  match env with
  | [] => []
  | (y, a) :: rest => if y = x then (y, a') :: rest else (y, a) :: envUpdate rest x a'

/-- Count how many live bindings in `env` reference heap address `a`. -/
def refCountInEnv (env : Env) (a : Addr) : Nat :=
  match env with
  | [] => 0
  | (_, a') :: rest => (if a' = a then 1 else 0) + refCountInEnv rest a

/-- Distinct variable names in an environment. -/
def EnvNodup (env : Env) : Prop :=
  match env with
  | [] => True
  | (x, _) :: rest => envLookup rest x = none ∧ EnvNodup rest

/-- Observable fields of variable `x` under `(h, env)`. -/
def obsVar (h : HeapState) (env : Env) (x : VarId) : Option (List Scalar) :=
  match envLookup env x with
  | some a => heapReadAll h a
  | none   => none

/-- Exact Perceus reference-count invariant connecting heap `h` and live environment `env`. -/
structure PerceusEnvConsistent (h : HeapState) (env : Env) : Prop where
  wf      : HeapWF h
  nodup   : EnvNodup env
  rc_eq   : ∀ a b, h.cells a = some b → b.live = true → b.rc = refCountInEnv env a
  all_live : ∀ x a, envLookup env x = some a →
      ∃ b, h.cells a = some b ∧ b.live = true ∧ b.rc > 0

/-- Helper: if `envLookup env x = some a`, then `refCountInEnv env a ≥ 1`. -/
theorem refCountInEnv_pos_of_lookup (env : Env) (x : VarId) (a : Addr)
    (hl : envLookup env x = some a) : refCountInEnv env a ≥ 1 := by
  induction env with
  | nil => simp [envLookup] at hl
  | cons hd rest ih =>
      rcases hd with ⟨y, a'⟩
      by_cases hyx : y = x
      · subst hyx
        simp [envLookup] at hl
        subst hl
        simp [refCountInEnv]
      · simp [envLookup, hyx] at hl
        have hrest := ih hl
        simp [refCountInEnv]
        omega

/-- Key Aliasing Lemma: If two distinct variables `x ≠ y` both map to the same address `a`,
    then `refCountInEnv env a ≥ 2`. -/
theorem refCountInEnv_ge_two_of_alias (env : Env) (x y : VarId) (a : Addr)
    (hne : x ≠ y) (hx : envLookup env x = some a) (hy : envLookup env y = some a) :
    refCountInEnv env a ≥ 2 := by
  induction env with
  | nil => simp [envLookup] at hx
  | cons hd rest ih =>
      rcases hd with ⟨z, a'⟩
      by_cases hzx : z = x
      · subst hzx
        simp [envLookup] at hx
        subst hx
        have hzy : z ≠ y := hne
        simp [envLookup, hzy] at hy
        have hpos := refCountInEnv_pos_of_lookup rest y a' hy
        simp [refCountInEnv]
        omega
      · simp [envLookup, hzx] at hx
        by_cases hzy : z = y
        · subst hzy
          simp [envLookup] at hy
          subst hy
          have hpos := refCountInEnv_pos_of_lookup rest x a' hx
          simp [refCountInEnv]
          omega
        · simp [envLookup, hzy] at hy
          have h2 := ih hx hy
          simp [refCountInEnv]
          omega

/-- **Core Uniqueness Theorem (`unique_rc_implies_no_other_alias`)**:
    Under the Perceus RC invariant, if `x` points to a box with `rc = 1`, then NO distinct live
    variable `y ≠ x` in `env` can alias `x`'s address! -/
theorem unique_rc_implies_no_other_alias (h : HeapState) (env : Env) (x y : VarId) (a ay : Addr)
    (b : BoxHeader)
    (hcons : PerceusEnvConsistent h env)
    (hx : envLookup env x = some a)
    (hy : envLookup env y = some ay)
    (hxy : x ≠ y)
    (hcell : h.cells a = some b)
    (hlive : b.live = true)
    (hrc1 : b.rc = 1) :
    ay ≠ a := by
  intro heq
  rw [heq] at hy
  have hge2 := refCountInEnv_ge_two_of_alias env x y a hxy hx hy
  have hrc_eq := hcons.rc_eq a b hcell hlive
  omega

/-- Helper: `envUpdate` lookup on the updated variable. -/
theorem envLookup_update_same (env : Env) (x : VarId) (a a' : Addr)
    (hx : envLookup env x = some a) :
    envLookup (envUpdate env x a') x = some a' := by
  induction env with
  | nil => simp [envLookup] at hx
  | cons hd rest ih =>
      rcases hd with ⟨z, az⟩
      by_cases hzx : z = x
      · subst hzx; simp [envUpdate, envLookup]
      · simp [envLookup, hzx] at hx
        simp [envUpdate, envLookup, hzx, ih hx]

/-- Helper: `envUpdate` lookup on any distinct variable `y ≠ x`. -/
theorem envLookup_update_ne (env : Env) (x y : VarId) (a' : Addr) (hxy : y ≠ x) :
    envLookup (envUpdate env x a') y = envLookup env y := by
  induction env with
  | nil => simp [envUpdate, envLookup]
  | cons hd rest ih =>
      rcases hd with ⟨z, az⟩
      by_cases hzx : z = x
      · subst hzx
        have hzy : z ≠ y := Ne.symm hxy
        simp [envUpdate, envLookup, hzy]
      · by_cases hzy : z = y
        · subst hzy; simp [envUpdate, envLookup, hzx]
        · simp [envUpdate, envLookup, hzx, hzy, ih]

/-- Helper: `envUpdate` preserves `EnvNodup`. -/
theorem envNodup_update (env : Env) (x : VarId) (a' : Addr) (hnd : EnvNodup env) :
    EnvNodup (envUpdate env x a') := by
  induction env with
  | nil => trivial
  | cons hd rest ih =>
      rcases hd with ⟨z, az⟩
      rcases hnd with ⟨hnone, hnd_rest⟩
      by_cases hzx : z = x
      · subst hzx
        simp [envUpdate, EnvNodup, hnone, hnd_rest]
      · simp only [envUpdate, hzx, ite_false, EnvNodup]
        refine ⟨?_, ih hnd_rest⟩
        rw [envLookup_update_ne rest x z a' hzx]
        exact hnone

/-- Helper: `envUpdate` with the same address is a no-op. -/
theorem envUpdate_same_addr (env : Env) (x : VarId) (a : Addr)
    (hx : envLookup env x = some a) :
    envUpdate env x a = env := by
  induction env with
  | nil => simp [envLookup] at hx
  | cons hd rest ih =>
      rcases hd with ⟨z, az⟩
      by_cases hzx : z = x
      · subst hzx
        simp [envLookup] at hx
        subst hx
        simp [envUpdate]
      · simp [envLookup, hzx] at hx
        simp [envUpdate, hzx, ih hx]

/-- **Master Theorem 1a (`fip_unique_in_place_sound`)**:
    When `UniqueBoxAt h a tag fs` holds (`rc == 1`), `heapFipUpdate h a i v`:
    1. Reuses address `a` in place (zero allocations, zero frees),
    2. Never triggers UAF (`uafFault = false`) and preserves `HeapWF`,
    3. Produces `UniqueBoxAt h' a tag (fs.set i v)`,
    4. Leaves every other heap cell `x ≠ a` bit-for-bit identical. -/
theorem fip_unique_in_place_sound (h : HeapState) (a : Addr) (tag : Nat) (fs : List Scalar)
    (i : FieldIdx) (v : Scalar) (hwf : HeapWF h) (hu : UniqueBoxAt h a tag fs) :
    let r := heapFipUpdate h a i v
    r.2 = a ∧
    r.1.allocCount = h.allocCount ∧
    r.1.freeCount = h.freeCount ∧
    r.1.nextAddr = h.nextAddr ∧
    HeapWF r.1 ∧
    UniqueBoxAt r.1 a tag (fs.set i v) ∧
    (∀ x, x ≠ a → r.1.cells x = h.cells x) := by
  rcases hu with ⟨b, hcell, hlive, hrc, htag, hfs⟩
  have ha_lt : a < h.nextAddr := heapWF_addr_lt h a b hwf hcell
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [heapFipUpdate, hcell, hlive, hrc]
  · simp [heapFipUpdate, hcell, hlive, hrc]
  · simp [heapFipUpdate, hcell, hlive, hrc]
  · simp [heapFipUpdate, hcell, hlive, hrc]
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [heapFipUpdate, hcell, hlive, hrc] at hx
      have hne : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_lt hx)
      simp [heapFipUpdate, hcell, hlive, hrc, hne]
      exact hwf.fresh x hx
    · intro x bx hbx
      by_cases hxa : x = a
      · subst hxa
        simp [heapFipUpdate, hcell, hlive, hrc] at hbx
        subst hbx
        simp
      · simp [heapFipUpdate, hcell, hlive, hrc, hxa] at hbx
        exact hwf.live_iff x bx hbx
    · simp [heapFipUpdate, hcell, hlive, hrc, hwf.no_fault]
  · refine ⟨{ b with fields := b.fields.set i v }, ?_, hlive, hrc, htag, by simp [hfs]⟩
    simp [heapFipUpdate, hcell, hlive, hrc]
  · intro x hne
    simp [heapFipUpdate, hcell, hlive, hrc, hne]

/-- **Master Theorem 1b (`fip_unique_obs_equiv_cow`)**:
    Under the Perceus RC invariant, when `x` points to a unique (`rc == 1`) box,
    updating `x` in place via `heapFipUpdate` is **observationally equivalent** to pure
    functional `heapCowUpdate` for EVERY variable `y` in `env`, preserves `PerceusEnvConsistent`
    with zero UAF faults, and saves 1 heap allocation and 1 heap free! -/
theorem fip_unique_obs_equiv_cow (h : HeapState) (env : Env) (x : VarId) (a : Addr)
    (tag : Nat) (fs : List Scalar) (i : FieldIdx) (v : Scalar)
    (hcons : PerceusEnvConsistent h env)
    (hx : envLookup env x = some a)
    (hu : UniqueBoxAt h a tag fs) :
    let (hFip, aFip) := heapFipUpdate h a i v
    let (hCow, aCow) := heapCowUpdate h a i v
    let envFip := envUpdate env x aFip
    let envCow := envUpdate env x aCow
    (∀ y, obsVar hFip envFip y = obsVar hCow envCow y) ∧
    PerceusEnvConsistent hFip envFip ∧
    hFip.allocCount = h.allocCount ∧
    hCow.allocCount = h.allocCount + 1 ∧
    hFip.uafFault = false ∧
    hCow.uafFault = false := by
  rcases hu with ⟨b, hcell, hlive, hrc, htag, hfs⟩
  have hwf := hcons.wf
  have ha_lt : a < h.nextAddr := heapWF_addr_lt h a b hwf hcell
  have hne_fresh : a ≠ h.nextAddr := Nat.ne_of_lt ha_lt
  have hfip := fip_unique_in_place_sound h a tag fs i v hwf ⟨b, hcell, hlive, hrc, htag, hfs⟩
  have hcow_eq : heapCowUpdate h a i v =
      (heapDrop (heapAlloc h b.tag (b.fields.set i v)).1 a, h.nextAddr) := by
    simp [heapCowUpdate, hcell, hlive, hrc, heapAlloc]
  have hfip_eq : heapFipUpdate h a i v =
      ({ h with cells := updateCell h.cells a (some { b with fields := b.fields.set i v }) }, a) := by
    simp [heapFipUpdate, hcell, hlive, hrc]
  rw [hfip_eq, hcow_eq]
  dsimp only
  have halloc := heapAlloc_wf h b.tag (b.fields.set i v) hwf
  have hcell_after_alloc : (heapAlloc h b.tag (b.fields.set i v)).1.cells a = some b := by
    rw [halloc.2.2.2.2.2 a hne_fresh]
    exact hcell
  have hdrop := heapDrop_unique_wf (heapAlloc h b.tag (b.fields.set i v)).1 a b.tag b.fields
    halloc.1 ⟨b, hcell_after_alloc, hlive, hrc, rfl, rfl⟩
  refine ⟨?_, ?_, rfl, ?_, hwf.no_fault, hdrop.1.no_fault⟩
  · intro y
    by_cases hyx : y = x
    · subst hyx
      have hl1 : envLookup (envUpdate env y a) y = some a := envLookup_update_same env y a a hx
      have hl2 : envLookup (envUpdate env y h.nextAddr) y = some h.nextAddr :=
        envLookup_update_same env y a h.nextAddr hx
      simp only [obsVar, hl1, hl2]
      have hread_fip : heapReadAll
          { h with cells := updateCell h.cells a (some { b with fields := b.fields.set i v }) } a =
          some (b.fields.set i v) := by
        simp [heapReadAll, hlive, hrc]
      have hread_cow : heapReadAll (heapDrop (heapAlloc h b.tag (b.fields.set i v)).1 a) h.nextAddr =
          some (b.fields.set i v) := by
        have hcell_new :
            (heapDrop (heapAlloc h b.tag (b.fields.set i v)).1 a).cells h.nextAddr =
            some { rc := 1, tag := b.tag, fields := b.fields.set i v, live := true } := by
          rw [hdrop.2.2.2.2.1 h.nextAddr (Ne.symm hne_fresh)]
          simp [heapAlloc]
        simp [heapReadAll, hcell_new]
      rw [hread_fip, hread_cow]
    · have hl1 := envLookup_update_ne env x y a hyx
      have hl2 := envLookup_update_ne env x y h.nextAddr hyx
      simp only [obsVar, hl1, hl2]
      cases hly : envLookup env y with
      | none => rfl
      | some ay =>
          have hay_ne_a : ay ≠ a :=
            unique_rc_implies_no_other_alias h env x y a ay b hcons hx hly (Ne.symm hyx)
              hcell hlive hrc
          have hay_lt : ay < h.nextAddr := by
            rcases hcons.all_live y ay hly with ⟨by_, hcy, _, _⟩
            exact heapWF_addr_lt h ay by_ hwf hcy
          have hay_ne_fresh : ay ≠ h.nextAddr := Nat.ne_of_lt hay_lt
          have hcc :
              (heapDrop (heapAlloc h b.tag (b.fields.set i v)).1 a).cells ay = h.cells ay := by
            rw [hdrop.2.2.2.2.1 ay hay_ne_a]
            rw [halloc.2.2.2.2.2 ay hay_ne_fresh]
          simp [heapReadAll, hay_ne_a, hcc]
  · have henv_same : envUpdate env x a = env := envUpdate_same_addr env x a hx
    rw [henv_same]
    refine ⟨?_, hcons.nodup, ?_, ?_⟩
    · have hwff := hfip.2.2.2.2.1
      rw [hfip_eq] at hwff
      exact hwff
    · intro addr bx hbx hblive
      by_cases had : addr = a
      · rw [had] at hbx ⊢
        simp at hbx
        subst hbx
        exact hcons.rc_eq a b hcell hlive
      · simp [had] at hbx
        exact hcons.rc_eq addr bx hbx hblive
    · intro y ay hly
      by_cases had : ay = a
      · rw [had]
        exact ⟨{ b with fields := b.fields.set i v }, by simp, hlive, by simp [hrc]⟩
      · rcases hcons.all_live y ay hly with ⟨by_, hcy, hlyb, hrcy⟩
        exact ⟨by_, by simp [had, hcy], hlyb, hrcy⟩
  · rw [hdrop.2.1, halloc.2.2.2.1]

/-- **Master Theorem 1c (`fip_guarded_always_obs_equiv_cow`)**:
    For ANY live box (whether `rc == 1` unique OR `rc >= 2` shared), the guarded `heapFipUpdate`
    is observationally equivalent to `heapCowUpdate` for every variable in `env` with zero UAF. -/
theorem fip_guarded_always_obs_equiv_cow (h : HeapState) (env : Env) (x : VarId) (a : Addr)
    (i : FieldIdx) (v : Scalar)
    (hcons : PerceusEnvConsistent h env)
    (hx : envLookup env x = some a) :
    let (hFip, aFip) := heapFipUpdate h a i v
    let (hCow, aCow) := heapCowUpdate h a i v
    (∀ y, obsVar hFip (envUpdate env x aFip) y = obsVar hCow (envUpdate env x aCow) y) ∧
    hFip.uafFault = false := by
  rcases hcons.all_live x a hx with ⟨b, hcell, hlive, hrc⟩
  by_cases hrc1 : b.rc = 1
  · have hmain := fip_unique_obs_equiv_cow h env x a b.tag b.fields i v hcons hx
      ⟨b, hcell, hlive, hrc1, rfl, rfl⟩
    exact ⟨hmain.1, hmain.2.2.2.2.1⟩
  · have hgt1 : b.rc > 1 := by omega
    have hsame : heapFipUpdate h a i v = heapCowUpdate h a i v := by
      simp [heapFipUpdate, hcell, hlive, hrc, hrc1]
    have hwf := hcons.wf
    have ha_lt : a < h.nextAddr := heapWF_addr_lt h a b hwf hcell
    have halloc := heapAlloc_wf h b.tag (b.fields.set i v) hwf
    have hcell_after_alloc : (heapAlloc h b.tag (b.fields.set i v)).1.cells a = some b := by
      rw [halloc.2.2.2.2.2 a (Nat.ne_of_lt ha_lt)]
      exact hcell
    have hdrop := heapDrop_shared_wf (heapAlloc h b.tag (b.fields.set i v)).1 a b
      halloc.1 hcell_after_alloc hlive hgt1
    rw [hsame]
    refine ⟨fun _ => rfl, ?_⟩
    simp [hcell, hlive, hrc, hdrop.1.no_fault]

/-- **Master Theorem 1d (`fip_multi_field_in_place_sound`)**:
    Sequential multi-field FIP updates (`heapFipUpdateFields`) on a unique (`rc = 1`) box perform
    zero allocations, zero frees, zero UAF faults, preserve `HeapWF` and all other heap cells, and
    leave the box with `applyFieldUpdates fs updates`. -/
theorem fip_multi_field_in_place_sound (updates : List (FieldIdx × Scalar))
    (h : HeapState) (a : Addr) (tag : Nat) (fs : List Scalar)
    (hwf : HeapWF h) (hu : UniqueBoxAt h a tag fs) :
    let r := heapFipUpdateFields h a updates
    r.2 = a ∧
    r.1.allocCount = h.allocCount ∧
    r.1.freeCount = h.freeCount ∧
    r.1.nextAddr = h.nextAddr ∧
    HeapWF r.1 ∧
    UniqueBoxAt r.1 a tag (applyFieldUpdates fs updates) ∧
    (∀ x, x ≠ a → r.1.cells x = h.cells x) := by
  induction updates generalizing h fs with
  | nil =>
      exact ⟨rfl, rfl, rfl, rfl, hwf, hu, fun _ _ => rfl⟩
  | cons hd rest ih =>
      rcases hd with ⟨i, v⟩
      have h1 := fip_unique_in_place_sound h a tag fs i v hwf hu
      rcases h1 with ⟨ha1, halloc1, hfree1, hnext1, hwf1, hu1, hframe1⟩
      dsimp only [heapFipUpdateFields, applyFieldUpdates]
      rw [ha1]
      have hrest := ih (heapFipUpdate h a i v).1 (fs.set i v) hwf1 hu1
      rcases hrest with ⟨ha2, halloc2, hfree2, hnext2, hwf2, hu2, hframe2⟩
      refine ⟨ha2, by rw [halloc2, halloc1], by rw [hfree2, hfree1], by rw [hnext2, hnext1],
        hwf2, hu2, ?_⟩
      intro x hx
      rw [hframe2 x hx, hframe1 x hx]

/-! ============================================================================
    PART 3: LOOP-CARRIED STRUCT/TUPLE SROA & FIP LOOP SOUNDNESS
    ============================================================================ -/

/-- Specification of a counted loop carrying a non-escaping `arity`-field struct/tuple.
    Models loop-carried aggregate PHI groups in `ir_opt_escape_sroa.zed` + `ir_opt_sroa_ext.zed`. -/
structure LoopBodySpec where
  tag      : Nat
  arity    : Nat
  step     : Nat → List Scalar → List Scalar
  exitProj : List Scalar → Scalar
  arity_ok : ∀ k fs, fs.length = arity → (step k fs).length = arity

/-- Pure mathematical iteration of `spec.step` from iteration `start` for `rem` steps. -/
def iterFields (spec : LoopBodySpec) (start rem : Nat) (fs : List Scalar) : List Scalar :=
  match rem with
  | 0      => fs
  | rem'+1 => iterFields spec (start + 1) rem' (spec.step start fs)

/-- 1. **Scalarized SSA Register/PHI Loop (`execSroaLoop`)**:
    Carries all `arity` fields purely in SSA registers/PHIs.
    Zero heap allocations, zero RC ops, zero heap reads/writes! -/
def execSroaLoop (h0 : HeapState) (spec : LoopBodySpec) (initFields : List Scalar) (n : Nat) :
    HeapState × Option Scalar :=
  let finalFields := iterFields spec 0 n initFields
  (h0, some (spec.exitProj finalFields))

/-- Inner loop for Perceus heap-boxed execution: each iteration reads fields from `curAddr`,
    allocates a fresh box for the next iteration, and drops `curAddr`. -/
def execBoxedLoopIter (h : HeapState) (spec : LoopBodySpec) (curAddr : Addr)
    (start rem : Nat) : HeapState × Option Addr :=
  match rem with
  | 0 => (h, some curAddr)
  | rem'+1 =>
      match heapReadAll h curAddr with
      | none => ({ h with uafFault := true }, none)
      | some fs =>
          let nextFs := spec.step start fs
          let (h1, nextAddr) := heapAlloc h spec.tag nextFs
          let h2 := heapDrop h1 curAddr
          execBoxedLoopIter h2 spec nextAddr (start + 1) rem'

/-- 2. **Heap-Boxed Perceus RC Loop (`execBoxedLoop`)**:
    Preheader allocates initial box; each iteration allocates next box & drops previous;
    exit projects `exitProj` and drops final box. -/
def execBoxedLoop (h0 : HeapState) (spec : LoopBodySpec) (initFields : List Scalar) (n : Nat) :
    HeapState × Option Scalar :=
  let (h1, a0) := heapAlloc h0 spec.tag initFields
  let (h2, oa) := execBoxedLoopIter h1 spec a0 0 n
  match oa with
  | none => (h2, none)
  | some af =>
      match heapReadAll h2 af with
      | none => ({ h2 with uafFault := true }, none)
      | some fs =>
          let h3 := heapDrop h2 af
          (h3, some (spec.exitProj fs))

/-- Helper: overwrite all fields of box `a` in place via guarded FIP (requires `rc == 1`). -/
def heapFipOverwriteBox (h : HeapState) (a : Addr) (newFs : List Scalar) : HeapState × Addr :=
  match h.cells a with
  | some b =>
      if b.live && b.rc > 0 then
        if b.rc = 1 then
          ({ h with cells := updateCell h.cells a (some { b with fields := newFs }) }, a)
        else
          let (h1, a') := heapAlloc h b.tag newFs
          (heapDrop h1 a, a')
      else
        ({ h with uafFault := true }, a)
  | none =>
      ({ h with uafFault := true }, a)

/-- Inner loop for Unique-RC FIP execution: reuses `curAddr` in place every iteration (`0` allocs). -/
def execFipLoopIter (h : HeapState) (spec : LoopBodySpec) (curAddr : Addr)
    (start rem : Nat) : HeapState × Option Addr :=
  match rem with
  | 0 => (h, some curAddr)
  | rem'+1 =>
      match heapReadAll h curAddr with
      | none => ({ h with uafFault := true }, none)
      | some fs =>
          let nextFs := spec.step start fs
          let (h1, nextAddr) := heapFipOverwriteBox h curAddr nextFs
          execFipLoopIter h1 spec nextAddr (start + 1) rem'

/-- 3. **Unique-RC FIP In-Place Loop (`execFipLoop`)**:
    Preheader allocates 1 box; every iteration reuses it in place (`rc == 1`, zero in-loop allocs);
    exit projects `exitProj` and drops the box. -/
def execFipLoop (h0 : HeapState) (spec : LoopBodySpec) (initFields : List Scalar) (n : Nat) :
    HeapState × Option Scalar :=
  let (h1, a0) := heapAlloc h0 spec.tag initFields
  let (h2, oa) := execFipLoopIter h1 spec a0 0 n
  match oa with
  | none => (h2, none)
  | some af =>
      match heapReadAll h2 af with
      | none => ({ h2 with uafFault := true }, none)
      | some fs =>
          let h3 := heapDrop h2 af
          (h3, some (spec.exitProj fs))

/-! ### Simulation & Invariant Lemmas for Boxed and FIP Loops -/

theorem execBoxedLoopIter_sound (spec : LoopBodySpec) (rem : Nat) :
    ∀ (start : Nat) (h : HeapState) (curAddr : Addr) (fs : List Scalar) (frontier : Addr),
      HeapWF h →
      UniqueBoxAt h curAddr spec.tag fs →
      frontier ≤ curAddr →
      curAddr < h.nextAddr →
      let r := execBoxedLoopIter h spec curAddr start rem
      ∃ af, r.2 = some af ∧
        HeapWF r.1 ∧
        UniqueBoxAt r.1 af spec.tag (iterFields spec start rem fs) ∧
        frontier ≤ af ∧
        af < r.1.nextAddr ∧
        r.1.allocCount = h.allocCount + rem ∧
        r.1.freeCount = h.freeCount + rem ∧
        (∀ x, x < frontier → r.1.cells x = h.cells x) := by
  induction rem with
  | zero =>
      intro start h curAddr fs frontier hwf hu hle hlt
      dsimp only [execBoxedLoopIter, iterFields]
      exact ⟨curAddr, rfl, hwf, hu, hle, hlt, by omega, by omega, fun _ _ => rfl⟩
  | succ rem' ih =>
      intro start h curAddr fs frontier hwf hu hle hlt
      have hread : heapReadAll h curAddr = some fs :=
        heapReadAll_live h curAddr spec.tag fs (uniqueBoxAt_implies_live h curAddr spec.tag fs hu)
      have halloc := heapAlloc_wf h spec.tag (spec.step start fs) hwf
      have hne_cur : curAddr ≠ h.nextAddr := Nat.ne_of_lt hlt
      rcases hu with ⟨b, hcell, hlive, hrc, htag, hfs⟩
      have hcell1 : (heapAlloc h spec.tag (spec.step start fs)).1.cells curAddr = some b := by
        rw [halloc.2.2.2.2.2 curAddr hne_cur]
        exact hcell
      have hdrop := heapDrop_unique_wf (heapAlloc h spec.tag (spec.step start fs)).1 curAddr
        spec.tag fs halloc.1 ⟨b, hcell1, hlive, hrc, htag, hfs⟩
      have hu_next : UniqueBoxAt
          (heapDrop (heapAlloc h spec.tag (spec.step start fs)).1 curAddr)
          h.nextAddr spec.tag (spec.step start fs) := by
        rcases halloc.2.1 with ⟨bn, hcn, hln, hrcn, htn, hfn⟩
        refine ⟨bn, ?_, hln, hrcn, htn, hfn⟩
        rw [hdrop.2.2.2.2.1 h.nextAddr (Ne.symm hne_cur)]
        exact hcn
      have hle_next : frontier ≤ h.nextAddr := Nat.le_trans hle (Nat.le_of_lt hlt)
      have hlt_next : h.nextAddr <
          (heapDrop (heapAlloc h spec.tag (spec.step start fs)).1 curAddr).nextAddr := by
        rw [hdrop.2.2.2.1]
        simp [heapAlloc]
      have hstep := ih (start + 1)
        (heapDrop (heapAlloc h spec.tag (spec.step start fs)).1 curAddr)
        h.nextAddr (spec.step start fs) frontier hdrop.1 hu_next hle_next hlt_next
      rcases hstep with ⟨af, haf, hwf_f, hu_f, hle_f, hlt_f, halloc_f, hfree_f, hframe_f⟩
      dsimp only [execBoxedLoopIter, iterFields]
      rw [hread]
      dsimp only
      have ha_next : (heapAlloc h spec.tag (spec.step start fs)).2 = h.nextAddr := halloc.2.2.1
      rw [ha_next]
      refine ⟨af, haf, hwf_f, hu_f, hle_f, hlt_f, ?_, ?_, ?_⟩
      · rw [halloc_f, hdrop.2.1, halloc.2.2.2.1]; omega
      · rw [hfree_f, hdrop.2.2.1, halloc.2.2.2.2.1]; omega
      · intro x hx
        rw [hframe_f x hx]
        have hx_ne_cur : x ≠ curAddr := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hle)
        have hx_ne_next : x ≠ h.nextAddr := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hle_next)
        rw [hdrop.2.2.2.2.1 x hx_ne_cur]
        rw [halloc.2.2.2.2.2 x hx_ne_next]

theorem heapFipOverwriteBox_unique_sound (h : HeapState) (a : Addr) (tag : Nat)
    (fs newFs : List Scalar) (hwf : HeapWF h) (hu : UniqueBoxAt h a tag fs) :
    let r := heapFipOverwriteBox h a newFs
    r.2 = a ∧
    r.1.allocCount = h.allocCount ∧
    r.1.freeCount = h.freeCount ∧
    r.1.nextAddr = h.nextAddr ∧
    HeapWF r.1 ∧
    UniqueBoxAt r.1 a tag newFs ∧
    (∀ x, x ≠ a → r.1.cells x = h.cells x) := by
  rcases hu with ⟨b, hcell, hlive, hrc, htag, _⟩
  have ha_lt : a < h.nextAddr := heapWF_addr_lt h a b hwf hcell
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [heapFipOverwriteBox, hcell, hlive, hrc]
  · simp [heapFipOverwriteBox, hcell, hlive, hrc]
  · simp [heapFipOverwriteBox, hcell, hlive, hrc]
  · simp [heapFipOverwriteBox, hcell, hlive, hrc]
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx
      simp only [heapFipOverwriteBox, hcell, hlive, hrc] at hx
      have hne : x ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_lt hx)
      simp [heapFipOverwriteBox, hcell, hlive, hrc, hne]
      exact hwf.fresh x hx
    · intro x bx hbx
      by_cases hxa : x = a
      · subst hxa
        simp [heapFipOverwriteBox, hcell, hlive, hrc] at hbx
        subst hbx
        simp
      · simp [heapFipOverwriteBox, hcell, hlive, hrc, hxa] at hbx
        exact hwf.live_iff x bx hbx
    · simp [heapFipOverwriteBox, hcell, hlive, hrc, hwf.no_fault]
  · refine ⟨{ b with fields := newFs }, ?_, hlive, hrc, htag, rfl⟩
    simp [heapFipOverwriteBox, hcell, hlive, hrc]
  · intro x hne
    simp [heapFipOverwriteBox, hcell, hlive, hrc, hne]

theorem execFipLoopIter_sound (spec : LoopBodySpec) (rem : Nat) :
    ∀ (start : Nat) (h : HeapState) (curAddr : Addr) (fs : List Scalar),
      HeapWF h →
      UniqueBoxAt h curAddr spec.tag fs →
      let r := execFipLoopIter h spec curAddr start rem
      r.2 = some curAddr ∧
      HeapWF r.1 ∧
      UniqueBoxAt r.1 curAddr spec.tag (iterFields spec start rem fs) ∧
      r.1.allocCount = h.allocCount ∧
      r.1.freeCount = h.freeCount ∧
      r.1.nextAddr = h.nextAddr ∧
      (∀ x, x ≠ curAddr → r.1.cells x = h.cells x) := by
  induction rem with
  | zero =>
      intro start h curAddr fs hwf hu
      dsimp only [execFipLoopIter, iterFields]
      exact ⟨rfl, hwf, hu, rfl, rfl, rfl, fun _ _ => rfl⟩
  | succ rem' ih =>
      intro start h curAddr fs hwf hu
      have hread : heapReadAll h curAddr = some fs :=
        heapReadAll_live h curAddr spec.tag fs (uniqueBoxAt_implies_live h curAddr spec.tag fs hu)
      have hov := heapFipOverwriteBox_unique_sound h curAddr spec.tag fs (spec.step start fs) hwf hu
      rcases hov with ⟨ha1, halloc1, hfree1, hnext1, hwf1, hu1, hframe1⟩
      have hstep := ih (start + 1) (heapFipOverwriteBox h curAddr (spec.step start fs)).1 curAddr
        (spec.step start fs) hwf1 hu1
      rcases hstep with ⟨ha2, hwf2, hu2, halloc2, hfree2, hnext2, hframe2⟩
      dsimp only [execFipLoopIter, iterFields]
      rw [hread]
      dsimp only
      rw [ha1]
      refine ⟨ha2, hwf2, hu2, by rw [halloc2, halloc1], by rw [hfree2, hfree1],
        by rw [hnext2, hnext1], ?_⟩
      intro x hx
      rw [hframe2 x hx, hframe1 x hx]

/-! ### Master Theorems for Loop-Carried Struct/Tuple SROA & FIP -/

/-- **Master Theorem 2 (`sroa_loop_obs_equiv_boxed`)**:
    For ANY well-formed initial heap `h0`, ANY `LoopBodySpec`, ANY initial fields, and ANY trip
    count `n`, the scalarized SSA register/PHI loop (`execSroaLoop`) produces the **exact same
    observable result** as the Perceus heap-boxed loop (`execBoxedLoop`), while `execBoxedLoop`
    experiences zero UAF faults, preserves `HeapWF`, and preserves every pre-existing heap cell. -/
theorem sroa_loop_obs_equiv_boxed (h0 : HeapState) (spec : LoopBodySpec)
    (initFields : List Scalar) (n : Nat) (hwf : HeapWF h0) :
    let rBox := execBoxedLoop h0 spec initFields n
    let rSroa := execSroaLoop h0 spec initFields n
    rSroa.2 = rBox.2 ∧
    rSroa.2 = some (spec.exitProj (iterFields spec 0 n initFields)) ∧
    HeapWF rBox.1 ∧
    rBox.1.uafFault = false ∧
    (∀ x, x < h0.nextAddr → rBox.1.cells x = h0.cells x) := by
  have halloc := heapAlloc_wf h0 spec.tag initFields hwf
  have hlt0 : h0.nextAddr < (heapAlloc h0 spec.tag initFields).1.nextAddr := by
    simp [heapAlloc]
  have hiter := execBoxedLoopIter_sound spec n 0 (heapAlloc h0 spec.tag initFields).1
    h0.nextAddr initFields h0.nextAddr halloc.1 halloc.2.1 (Nat.le_refl _) hlt0
  rcases hiter with ⟨af, haf, hwf_f, hu_f, hle_f, _, _, _, hframe_f⟩
  have hread_f : heapReadAll (execBoxedLoopIter (heapAlloc h0 spec.tag initFields).1 spec h0.nextAddr 0 n).1 af =
      some (iterFields spec 0 n initFields) :=
    heapReadAll_live _ af spec.tag _ (uniqueBoxAt_implies_live _ af spec.tag _ hu_f)
  have hdrop_f := heapDrop_unique_wf _ af spec.tag _ hwf_f hu_f
  dsimp only [execBoxedLoop, execSroaLoop]
  have ha0 : (heapAlloc h0 spec.tag initFields).2 = h0.nextAddr := halloc.2.2.1
  rw [ha0, haf]
  dsimp only
  rw [hread_f]
  refine ⟨rfl, rfl, hdrop_f.1, hdrop_f.1.no_fault, ?_⟩
  intro x hx
  have hx_ne_af : x ≠ af := Nat.ne_of_lt (Nat.lt_of_lt_of_le hx hle_f)
  have hx_ne_a0 : x ≠ h0.nextAddr := Nat.ne_of_lt hx
  rw [hdrop_f.2.2.2.2.1 x hx_ne_af]
  rw [hframe_f x hx]
  rw [halloc.2.2.2.2.2 x hx_ne_a0]

/-- **Master Theorem 3 (`sroa_loop_zero_alloc`)**:
    Scalarizing a non-escaping loop-carried struct/tuple into SSA registers/PHIs achieves strictly
    **zero heap allocations** and **zero frees** (leaving the heap identical to `h0`), eliminating
    all `n + 1` heap allocations and `n + 1` Perceus frees performed by `execBoxedLoop`. -/
theorem sroa_loop_zero_alloc (h0 : HeapState) (spec : LoopBodySpec)
    (initFields : List Scalar) (n : Nat) (hwf : HeapWF h0) :
    let rBox := execBoxedLoop h0 spec initFields n
    let rSroa := execSroaLoop h0 spec initFields n
    rSroa.1 = h0 ∧
    rSroa.1.allocCount = h0.allocCount ∧
    rSroa.1.freeCount = h0.freeCount ∧
    rBox.1.allocCount = h0.allocCount + (n + 1) ∧
    rBox.1.freeCount = h0.freeCount + (n + 1) := by
  have halloc := heapAlloc_wf h0 spec.tag initFields hwf
  have hlt0 : h0.nextAddr < (heapAlloc h0 spec.tag initFields).1.nextAddr := by
    simp [heapAlloc]
  have hiter := execBoxedLoopIter_sound spec n 0 (heapAlloc h0 spec.tag initFields).1
    h0.nextAddr initFields h0.nextAddr halloc.1 halloc.2.1 (Nat.le_refl _) hlt0
  rcases hiter with ⟨af, haf, hwf_f, hu_f, _, _, halloc_f, hfree_f, _⟩
  have hread_f : heapReadAll (execBoxedLoopIter (heapAlloc h0 spec.tag initFields).1 spec h0.nextAddr 0 n).1 af =
      some (iterFields spec 0 n initFields) :=
    heapReadAll_live _ af spec.tag _ (uniqueBoxAt_implies_live _ af spec.tag _ hu_f)
  have hdrop_f := heapDrop_unique_wf _ af spec.tag _ hwf_f hu_f
  dsimp only [execBoxedLoop, execSroaLoop]
  have ha0 : (heapAlloc h0 spec.tag initFields).2 = h0.nextAddr := halloc.2.2.1
  rw [ha0, haf]
  dsimp only
  rw [hread_f]
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · rw [hdrop_f.2.1, halloc_f, halloc.2.2.2.1]; omega
  · rw [hdrop_f.2.2.1, hfree_f, halloc.2.2.2.2.1]; omega

/-- **Master Theorem 4 (`fip_loop_obs_equiv_boxed_and_sroa`)**:
    When a loop-carried struct/tuple remains boxed in the preheader (e.g., behind a uniform ABI)
    and uses `rc == 1` FIP in-place updates in the loop body, `execFipLoop` is observationally
    equivalent to BOTH `execBoxedLoop` and `execSroaLoop`, performs **zero allocations inside the
    loop** (1 preheader alloc + 1 exit free total regardless of `n`), has zero UAF faults, and
    preserves every pre-existing heap cell. -/
theorem fip_loop_obs_equiv_boxed_and_sroa (h0 : HeapState) (spec : LoopBodySpec)
    (initFields : List Scalar) (n : Nat) (hwf : HeapWF h0) :
    let rBox  := execBoxedLoop h0 spec initFields n
    let rFip  := execFipLoop h0 spec initFields n
    let rSroa := execSroaLoop h0 spec initFields n
    rFip.2 = rBox.2 ∧
    rFip.2 = rSroa.2 ∧
    rFip.1.allocCount = h0.allocCount + 1 ∧
    rFip.1.freeCount = h0.freeCount + 1 ∧
    HeapWF rFip.1 ∧
    rFip.1.uafFault = false ∧
    (∀ x, x < h0.nextAddr → rFip.1.cells x = h0.cells x) := by
  have hsroa := sroa_loop_obs_equiv_boxed h0 spec initFields n hwf
  have halloc := heapAlloc_wf h0 spec.tag initFields hwf
  have hiter := execFipLoopIter_sound spec n 0 (heapAlloc h0 spec.tag initFields).1
    h0.nextAddr initFields halloc.1 halloc.2.1
  rcases hiter with ⟨haf, hwf_f, hu_f, halloc_f, hfree_f, _, hframe_f⟩
  have hread_f : heapReadAll (execFipLoopIter (heapAlloc h0 spec.tag initFields).1 spec h0.nextAddr 0 n).1 h0.nextAddr =
      some (iterFields spec 0 n initFields) :=
    heapReadAll_live _ h0.nextAddr spec.tag _ (uniqueBoxAt_implies_live _ h0.nextAddr spec.tag _ hu_f)
  have hdrop_f := heapDrop_unique_wf _ h0.nextAddr spec.tag _ hwf_f hu_f
  dsimp only [execFipLoop, execSroaLoop]
  have ha0 : (heapAlloc h0 spec.tag initFields).2 = h0.nextAddr := halloc.2.2.1
  rw [ha0, haf]
  dsimp only
  rw [hread_f]
  refine ⟨?_, rfl, ?_, ?_, hdrop_f.1, hdrop_f.1.no_fault, ?_⟩
  · exact hsroa.1
  · rw [hdrop_f.2.1, halloc_f, halloc.2.2.2.1]
  · rw [hdrop_f.2.2.1, hfree_f, halloc.2.2.2.2.1]
  · intro x hx
    have hx_ne : x ≠ h0.nextAddr := Nat.ne_of_lt hx
    rw [hdrop_f.2.2.2.2.1 x hx_ne]
    rw [hframe_f x hx_ne]
    rw [halloc.2.2.2.2.2 x hx_ne]

/-- **Master Theorem 5 (`loop_sroa_fip_unified_soundness`)**:
    Unified soundness theorem certifying observational equivalence across all three representations
    (`Boxed = FIP = SROA`), exact allocation counts (`n + 1` vs `1` vs `0`), zero UAF faults, and
    pre-existing heap frame preservation. -/
theorem loop_sroa_fip_unified_soundness (h0 : HeapState) (spec : LoopBodySpec)
    (initFields : List Scalar) (n : Nat) (hwf : HeapWF h0) :
    let rBox  := execBoxedLoop h0 spec initFields n
    let rFip  := execFipLoop h0 spec initFields n
    let rSroa := execSroaLoop h0 spec initFields n
    -- 1. Observational equivalence across all 3 representations
    rSroa.2 = rBox.2 ∧
    rFip.2 = rBox.2 ∧
    -- 2. Allocation elimination: SROA = 0, FIP = 1 (0 in-loop), Boxed = n + 1
    rSroa.1.allocCount = h0.allocCount ∧
    rFip.1.allocCount = h0.allocCount + 1 ∧
    rBox.1.allocCount = h0.allocCount + (n + 1) ∧
    -- 3. Zero UAF faults in all 3 executions
    rSroa.1.uafFault = false ∧
    rFip.1.uafFault = false ∧
    rBox.1.uafFault = false ∧
    -- 4. Full heap-frame preservation for pre-existing live objects
    (∀ x, x < h0.nextAddr → rFip.1.cells x = h0.cells x ∧ rBox.1.cells x = h0.cells x) := by
  have hs := sroa_loop_obs_equiv_boxed h0 spec initFields n hwf
  have hz := sroa_loop_zero_alloc h0 spec initFields n hwf
  have hf := fip_loop_obs_equiv_boxed_and_sroa h0 spec initFields n hwf
  exact ⟨hs.1, hf.1, hz.2.1, hf.2.2.1, hz.2.2.2.1, hwf.no_fault, hf.2.2.2.2.2.1, hs.2.2.2.1,
    fun x hx => ⟨hf.2.2.2.2.2.2 x hx, hs.2.2.2.2 x hx⟩⟩

/-! ============================================================================
    PART 4: POSITIVE CONCRETE WITNESS & NEGATIVE-CONTROL COUNTEREXAMPLES
    ============================================================================ -/

/-- Concrete 2-field accumulator tuple `(sum, step_val)`: `sum' = sum + step_val + k`, `step_val' = step_val + 1`. -/
def demoAccumSpec : LoopBodySpec :=
  { tag := 7
    arity := 2
    step := fun k fs =>
      match fs with
      | [s, v] => [s + v + Int.ofNat k, v + 1]
      | _ => fs
    exitProj := fun fs => fs[0]?.getD 0
    arity_ok := by
      intro k fs hlen
      match fs with
      | [s, v] => rfl
      | [] => simp at hlen
      | [_] => simp at hlen
      | _ :: _ :: _ :: _ => simp at hlen }

/-- **Positive Witness (`pos_witness_loop_sroa_fip_5_iters`)**:
    5-iteration loop over 2-field tuple `[0, 1]`:
    Boxed, FIP, and SROA all return `some 25`, with allocation counts `6`, `1`, and `0` respectively
    and zero UAF faults. -/
theorem pos_witness_loop_sroa_fip_5_iters :
    let rBox  := execBoxedLoop HeapState.empty demoAccumSpec [0, 1] 5
    let rFip  := execFipLoop HeapState.empty demoAccumSpec [0, 1] 5
    let rSroa := execSroaLoop HeapState.empty demoAccumSpec [0, 1] 5
    rBox.2 = some 25 ∧
    rFip.2 = some 25 ∧
    rSroa.2 = some 25 ∧
    rBox.1.allocCount = 6 ∧
    rFip.1.allocCount = 1 ∧
    rSroa.1.allocCount = 0 ∧
    rBox.1.uafFault = false ∧
    rFip.1.uafFault = false ∧
    rSroa.1.uafFault = false := by
  decide

/-- **Negative Control 1 (`neg_alias_fip_corrupts_shared_box`)**:
    Aliasing corruption counterexample!
    Allocate box `a = 0` with fields `[10, 20]`, then `dup` it so `rc = 2` (shared by `x` and `y`).
    - Omitting the `rc == 1` guard (`heapFipUpdateUnchecked`) mutates field 0 to `99` in place,
      silently corrupting the shared alias `y` (`heapReadField = some 99 ≠ some 10`)!
    - Guarded `heapFipUpdate` detects `rc = 2 ≠ 1`, falls back to COW, leaves `y` intact at
      `some 10`, and writes `some 99` to `x`'s fresh box `a' = 1`! -/
theorem neg_alias_fip_corrupts_shared_box :
    let (h1, a) := heapAlloc HeapState.empty 1 [10, 20]
    let hShared := heapDup h1 a
    -- Unchecked FIP corrupts the shared alias at `a`:
    let (hBad, aBad) := heapFipUpdateUnchecked hShared a 0 99
    -- Guarded FIP preserves the shared alias at `a` and allocates fresh box `aGood`:
    let (hGood, aGood) := heapFipUpdate hShared a 0 99
    aBad = a ∧
    heapReadField hBad a 0 = some 99 ∧
    heapReadField hBad a 0 ≠ some 10 ∧
    aGood ≠ a ∧
    heapReadField hGood a 0 = some 10 ∧
    heapReadField hGood aGood 0 = some 99 := by
  decide

/-- **Negative Control 2 (`neg_unchecked_fip_breaks_env_obs_equiv`)**:
    Constructs a concrete `PerceusEnvConsistent` state where `env = [(1, 0), (2, 0)]` (`rc = 2`)
    and proves that unchecked FIP violates observational equivalence with `heapCowUpdate` on
    variable `2`, whereas guarded FIP preserves observational equivalence on both variables `1` and `2`. -/
theorem neg_unchecked_fip_breaks_env_obs_equiv :
    let (h1, a) := heapAlloc HeapState.empty 1 [10, 20]
    let hShared := heapDup h1 a
    let env : Env := [(1, a), (2, a)]
    let (hBad, aBad) := heapFipUpdateUnchecked hShared a 0 99
    let (hCow, aCow) := heapCowUpdate hShared a 0 99
    let (hGood, aGood) := heapFipUpdate hShared a 0 99
    obsVar hBad (envUpdate env 1 aBad) 2 ≠ obsVar hCow (envUpdate env 1 aCow) 2 ∧
    obsVar hGood (envUpdate env 1 aGood) 1 = obsVar hCow (envUpdate env 1 aCow) 1 ∧
    obsVar hGood (envUpdate env 1 aGood) 2 = obsVar hCow (envUpdate env 1 aCow) 2 := by
  decide

/-- **Negative Control 3 (`neg_uaf_read_and_write_after_drop`)**:
    Use-After-Free (UAF) counterexample!
    Allocating a unique box `a = 0` (`rc = 1`) and dropping it transitions it to `rc = 0, live = false`.
    Subsequent field reads return `none` and FIP updates latch `uafFault = true`. -/
theorem neg_uaf_read_and_write_after_drop :
    let (h1, a) := heapAlloc HeapState.empty 1 [42, 7]
    let hFreed := heapDrop h1 a
    let (hAfterFip, _) := heapFipUpdate hFreed a 0 100
    heapReadField hFreed a 0 = none ∧
    heapReadAll hFreed a = none ∧
    hFreed.uafFault = false ∧
    hAfterFip.uafFault = true := by
  decide

/-- **Negative Control 4 (`neg_double_drop_uaf`)**:
    Double-free / double-drop counterexample!
    Dropping a unique box (`rc = 1`) twice latches `uafFault = true` on the second drop. -/
theorem neg_double_drop_uaf :
    let (h1, a) := heapAlloc HeapState.empty 1 [5, 6]
    let hFreed1 := heapDrop h1 a
    let hFreed2 := heapDrop hFreed1 a
    hFreed1.uafFault = false ∧
    hFreed2.uafFault = true := by
  decide

/-- **Negative Control 5 (`neg_escaping_box_sroa_diverges`)**:
    Escaping-box SROA counterexample!
    If a loop-allocated box escapes to an external alias (`extRef = a`) that observes or mutates
    field 0 via the shared heap address, scalarizing the box into private SSA registers without
    checking non-escape diverges from the heap-aliased execution (`obs_sroa = some 25` vs
    `obs_aliased_heap = some 100`). -/
theorem neg_escaping_box_sroa_diverges :
    let (h1, a) := heapAlloc HeapState.empty 7 [0, 1]
    -- External alias `ext` shares `a` (`rc = 2`) and mutates field 0 to 100 through shared heap.
    let hShared := heapDup h1 a
    let (hMut, _) := heapFipUpdateUnchecked hShared a 0 100
    let obsAliased := heapReadField hMut a 0
    -- Unguarded SROA ignores external heap mutation and continues from scalarized `[0, 1]`:
    let obsSroa := (execSroaLoop HeapState.empty demoAccumSpec [0, 1] 5).2
    obsAliased = some 100 ∧
    obsSroa = some 25 ∧
    obsSroa ≠ obsAliased := by
  decide

/-! ============================================================================
    PART 5: ZERO-TRUST KERNEL AXIOM AUDIT (`#print axioms`)
    ============================================================================ -/

#print axioms ZedVerify.Stage1SroaFipUnboxSound.unique_rc_implies_no_other_alias
#print axioms ZedVerify.Stage1SroaFipUnboxSound.fip_unique_in_place_sound
#print axioms ZedVerify.Stage1SroaFipUnboxSound.fip_unique_obs_equiv_cow
#print axioms ZedVerify.Stage1SroaFipUnboxSound.fip_guarded_always_obs_equiv_cow
#print axioms ZedVerify.Stage1SroaFipUnboxSound.fip_multi_field_in_place_sound
#print axioms ZedVerify.Stage1SroaFipUnboxSound.sroa_loop_obs_equiv_boxed
#print axioms ZedVerify.Stage1SroaFipUnboxSound.sroa_loop_zero_alloc
#print axioms ZedVerify.Stage1SroaFipUnboxSound.fip_loop_obs_equiv_boxed_and_sroa
#print axioms ZedVerify.Stage1SroaFipUnboxSound.loop_sroa_fip_unified_soundness
#print axioms ZedVerify.Stage1SroaFipUnboxSound.pos_witness_loop_sroa_fip_5_iters
#print axioms ZedVerify.Stage1SroaFipUnboxSound.neg_alias_fip_corrupts_shared_box
#print axioms ZedVerify.Stage1SroaFipUnboxSound.neg_unchecked_fip_breaks_env_obs_equiv
#print axioms ZedVerify.Stage1SroaFipUnboxSound.neg_uaf_read_and_write_after_drop
#print axioms ZedVerify.Stage1SroaFipUnboxSound.neg_double_drop_uaf
#print axioms ZedVerify.Stage1SroaFipUnboxSound.neg_escaping_box_sroa_diverges

end ZedVerify.Stage1SroaFipUnboxSound
