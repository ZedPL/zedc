/-
  Wave 81 — Beyond-Perceus FIP Statically-Unique Array `.set`/`.push` In-Place Reuse,
  Chained `with`-Record Fusion, and Field Stealing Soundness
  (`verify/lean/FipUniqueArrReuseWithFuseStealSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero escape hatches).

  Faithfully models the compiler passes and semantics from Zed Stage-1 commit `439ba8e2`:
  - `zed/selfhost/stage1_driver/ir_opt_arr_uniq.zed` (`optimize_arr_uniq_fn`, `build_rew_tbl`)
  - `zed/selfhost/stage1_driver/ir_opt_arr_uniq_helpers.zed` (`AuSite`, `AuPlan`, `safe_loop`)
  - `zed/selfhost/stage1_driver/ir_opt_arr_uniq_ext.zed` (`au_match_set_tail_shape1`, `au_match_set_tail_ext`)
  - `zed/selfhost/stage1_driver/ir_opt_arr_uniq_sink.zed` (`au_sink_self_oob_dups`)
  - `zed/selfhost/stage1_driver/ir_opt_arr_uniq_push.zed` (`au_opt_push_loops`, `is_static_push_init`)
  - `zed/selfhost/stage1_driver/ir_opt_with_fuse.zed` (`optimize_with_fuse_fn`)
  - `zed/selfhost/stage1_driver/ir_opt_with_fuse_fip.zed` (`wf_box_is_aliased`, `wf_compute_unique_boxes`,
    `wf_match_box_diamond`, `wf_is_safe_unique_diamond_ptr`)
  - `zed/selfhost/stage1_driver/ir_opt_with_fuse_steal.zed` (`inline_unique_takes`, `op_clobbers_slot`,
    `slot_clean_between`, `elide_zeroed_slot_drops`, `wf_inline_unique_takes_and_zero_drops`)
  - `zed/selfhost/stage1_driver/ir_opt_field_steal_helpers.zed` (`is_other_take_field`, `scan_range_steal`)
  - `zed/selfhost/stage1_driver/tests/perf_fip_inplace_arr_with_fuse_steal_rtg_tests.zed`
    (all positive workloads + 4 negative controls: `neg_alias_set`, `neg_closure_arr`,
     `neg_alias_with`, `@cryptosafe cs_guard_fn`)

  Main Results:
  1. **Statically-Unique Array `.set` In-Place Reuse & OOB `s1_rc_dup` Sinking**:
     - `fip_arr_set_unique_obs_equiv`: When `rc == 1`, `metaFlat = true`, and no other live root
       or box aliases `a`, in-place `.set` is observationally equivalent to pure copy semantics
       under Zed's immutable value-identity semantics (both in-bounds and OOB).
     - `fip_arr_set_unique_rc_balanced`: Strict zero-leak RC balance (`RcBalanced`) with zero
       net heap allocation and zero RC churn.
     - `au_sink_self_oob_dups_equiv`: Sinking `s1_rc_dup` out of the `rc == 1` fast path into
       the slow block for `a.set(i, v) else #outOfBounds -> a` preserves both value-identity
       observational equivalence and exact RC balance.
     - `fip_arr_set_loop_sound`: Multi-iteration loop induction for verified `AuPlan` loops.
  2. **Statically-Unique Array `.push` In-Place Reuse**:
     - `fip_arr_push_unique_obs_equiv` & `fip_arr_push_unique_rc_balanced`: Exact observational
       equivalence and zero-leak RC balance for both `len < cap` in-place append and `len == cap`
       amortized growth reallocation.
     - `fip_arr_push_loop_sound`: Multi-iteration induction over `a' = a.push(f i)` from fresh
       `is_static_push_init` (`s1_arr_empty` / `s1_arr_repeat_rc` / `s1_arr_from_words_rc`) or
       a preheader-uniquified parameter.
  3. **Chained `with`-Record Fusion**:
     - `fip_with_single_obs_equiv` & `fip_with_single_rc_balanced`: Single in-place `with` on a
       unique box (`rc == 1`, zero aliasing) matches pure copy semantics and preserves RC balance.
     - `fip_chained_with_fuse_obs_equiv` & `fip_chained_with_fuse_rc_balanced`: Arbitrary-length
       chained `((r with { f1 = v1 }) with { f2 = v2 }) ...` fusion preserves value-identity
       equivalence (for both disjoint fields `f1 ≠ f2` and overwritten fields `f1 = f2`) and
       strict zero-leak RC balance (properly dropping overwritten intermediate values).
     - `wf_unique_box_step_sound`: Unique-box propagation across `s1_box_alloc` and non-aliased
       fast-diamond merges (`wf_box_is_aliased = false ∧ fb_keeps_unique = true`) preserves `rc == 1`.
  4. **Field Stealing & Post-Take Zeroed-Slot `s1_rc_drop` Elision**:
     - `fip_field_steal_rc_invariant`: Inlining `s1_box_take_field(p, off)` to
       `load(p, off); store(p, off, 0)` on a unique box preserves `RcBalanced` and keeps the
       stolen child at `rc == 1` (never bumping to `rc == 2`).
     - `fip_steal_push_writeback_obs_equiv` & `fip_steal_push_writeback_rc_balanced`:
       End-to-end soundness of `r with { xs = r.xs.push(x), a = r.a + 1 }` and its loop
       generalization `fip_steal_push_loop_sound`.
     - `elide_zeroed_slot_drop_sound`: Under `slot_clean_between` (allowing distinct-offset
       `is_other_take_field` with `f2 ≠ fp`), eliding `s1_rc_drop` on the zeroed slot is exact.
  5. **Pass-Level Guards & Negative Counterexamples**:
     - `cryptosafe_pass_identity` & `fail_closed_ir_validate_sound`.
     - Concrete counterexamples `ce_1_shared_alias_arr_set_unsound` (`neg_alias_set`),
       `ce_2_closure_captured_arr_unsound` (`neg_closure_arr`),
       `ce_3_shared_alias_with_unsound` (`neg_alias_with`),
       `ce_4_cryptosafe_forbids_rewrite` (`cs_guard_fn`),
       `ce_5_sliced_nonflat_meta_arr_unsound`,
       `ce_6_clobbered_slot_drop_elision_unsound`,
       `ce_7_same_offset_double_steal_rejected`.
-/

namespace FipUniqueArrReuseWithFuseStealSound

/-! ## 1. Heap, Values, Pure Value-Identity Semantics & Reference-Counting Store -/

abbrev Addr := Nat
abbrev VarId := Nat
abbrev FieldIdx := Nat

/-- Runtime values in Zed Stage-1 IR: unboxed integers, heap-allocated flat arrays,
    heap-allocated record boxes, and the zeroed/null slot sentinel (`0`). -/
inductive Val where
  | vInt (n : Int)
  | vArr (a : Addr)
  | vBox (a : Addr)
  | vNull
  deriving DecidableEq, Repr

/-- Pure mathematical values under Zed's immutable value-identity semantics
    (addresses and reference counts are completely erased). -/
inductive PureVal where
  | pInt (n : Int)
  | pArr (elems : List Int)
  | pBox (fields : List PureVal)
  | pNull
  | pDangling
  deriving Repr

/-- Flat array heap object: `rc` is the reference count (`rc == 1` => unique),
    `metaFlat = true` corresponds to `meta == 0` (owned flat buffer, not a slice view),
    `elems` are the logical elements, and `cap` is the allocated capacity. -/
structure ArrObj where
  rc : Nat
  metaFlat : Bool
  elems : List Int
  cap : Nat
  deriving DecidableEq, Repr

/-- Record box heap object: `rc` is the reference count (`rc == 1` => unique),
    `fields` holds the current word slots (`Val.vNull` represents a stolen zeroed slot). -/
structure BoxObj where
  rc : Nat
  fields : List Val
  deriving DecidableEq, Repr

/-- Tagged heap objects. -/
inductive HeapObj where
  | hArr (arr : ArrObj)
  | hBox (box : BoxObj)
  deriving DecidableEq, Repr

/-- Reference count of a heap object. -/
def HeapObj.rc : HeapObj → Nat
  | .hArr a => a.rc
  | .hBox b => b.rc

/-- Set reference count of a heap object. -/
def HeapObj.withRc (obj : HeapObj) (n : Nat) : HeapObj :=
  match obj with
  | .hArr a => .hArr { a with rc := n }
  | .hBox b => .hBox { b with rc := n }

/-- Finite heap store with fresh-address allocator watermark `nextAddr`. -/
structure Heap where
  store : Addr → Option HeapObj
  nextAddr : Addr

/-- Heap well-formedness: all addresses `≥ nextAddr` are unallocated (`none`),
    every live object has `rc > 0`, and every array satisfies `elems.length ≤ cap`. -/
structure HeapWf (h : Heap) : Prop where
  fresh_ge : ∀ a, h.nextAddr ≤ a → h.store a = none
  rc_pos : ∀ a obj, h.store a = some obj → 0 < obj.rc
  arr_cap : ∀ a arr, h.store a = some (.hArr arr) → arr.elems.length ≤ arr.cap

theorem HeapWf.addr_lt {h : Heap} (wf : HeapWf h) {a : Addr} {obj : HeapObj}
    (ha : h.store a = some obj) : a < h.nextAddr := by
  rcases Nat.lt_or_ge a h.nextAddr with hlt | hge
  · exact hlt
  · rw [wf.fresh_ge a hge] at ha; cases ha

/-- Functional update on the heap store. -/
def Heap.setStore (h : Heap) (a : Addr) (v : Option HeapObj) : Heap :=
  { h with store := fun x => if x = a then v else h.store x }

/-- Allocate a fresh heap object at `h.nextAddr` and bump `nextAddr`. -/
def Heap.alloc (h : Heap) (obj : HeapObj) : Addr × Heap :=
  let a := h.nextAddr
  (a, { store := fun x => if x = a then some obj else h.store x, nextAddr := a + 1 })

/-- Live root environment mapping variable IDs (locals + closure captures) to `Val`. -/
abbrev Env := List (VarId × Val)

/-- Look up a variable in `Env`. -/
def envLookup (env : Env) (x : VarId) : Option Val :=
  match env with
  | [] => none
  | (k, v) :: rest => if k = x then some v else envLookup rest x

/-- Update the first binding of `x` in `Env` (or prepend if absent). -/
def envUpdate (env : Env) (x : VarId) (v : Val) : Env :=
  match env with
  | [] => [(x, v)]
  | (k, old) :: rest => if k = x then (k, v) :: rest else (k, old) :: envUpdate rest x v

/-- All variable keys present in `Env` have distinct `VarId`s. -/
def EnvNoDup : Env → Prop
  | [] => True
  | (k, _) :: rest => (∀ v, envLookup rest k ≠ some v) ∧ EnvNoDup rest

/-- Count how many times address `a` appears in a `Val`. -/
def valRefCount (a : Addr) : Val → Nat
  | .vInt _ => 0
  | .vArr b => if b = a then 1 else 0
  | .vBox b => if b = a then 1 else 0
  | .vNull => 0

/-- Count references to `a` across a list of values. -/
def listRefCount (a : Addr) : List Val → Nat
  | [] => 0
  | v :: vs => valRefCount a v + listRefCount a vs

/-- Count references to `a` across a live root environment `Env`. -/
def envRefCount (a : Addr) : Env → Nat
  | [] => 0
  | (_, v) :: rest => valRefCount a v + envRefCount a rest

/-- Count references to `a` stored inside heap object `obj`. -/
def objChildRefCount (a : Addr) : HeapObj → Nat
  | .hArr _ => 0
  | .hBox b => listRefCount a b.fields

/-- Count references to `a` across all allocated objects in `[0, n)`. -/
def heapChildRefCountAux (h : Heap) (a : Addr) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    let cur := match h.store n with
      | some obj => objChildRefCount a obj
      | none => 0
    cur + heapChildRefCountAux h a n

/-- Total references to `a` from all allocated heap objects. -/
def heapChildRefCount (h : Heap) (a : Addr) : Nat :=
  heapChildRefCountAux h a h.nextAddr

/-- Total live references to `a` from roots (`env`) and heap objects (`h`). -/
def totalRefCount (env : Env) (h : Heap) (a : Addr) : Nat :=
  envRefCount a env + heapChildRefCount h a

/-- **Strict Zero-Leak RC Balance Invariant (`RcBalanced`)**:
    1. The heap is well-formed (`HeapWf h`).
    2. For every allocated address `a`, its stored `obj.rc` equals `totalRefCount env h a`.
    3. For every unallocated address `a`, `totalRefCount env h a = 0` (no dangling pointers!). -/
structure RcBalanced (env : Env) (h : Heap) : Prop where
  wf : HeapWf h
  live_exact : ∀ a obj, h.store a = some obj → obj.rc = totalRefCount env h a
  no_dangling : ∀ a, h.store a = none → totalRefCount env h a = 0

/-- Pure value-identity denotation of a `Val` in `Heap` with bounded depth `fuel`.
    Addresses and reference counts are completely erased. -/
def denoteVal (h : Heap) : Nat → Val → PureVal
  | _, .vInt n => .pInt n
  | _, .vNull => .pNull
  | _, .vArr a =>
    match h.store a with
    | some (.hArr arr) => .pArr arr.elems
    | _ => .pDangling
  | 0, .vBox _ => .pDangling
  | fuel + 1, .vBox a =>
    match h.store a with
    | some (.hBox box) => .pBox (box.fields.map (denoteVal h fuel))
    | _ => .pDangling

/-- Observational equivalence of two `(Env, Heap)` states: every variable `y` in the
    domain denotes the exact same pure value for every fuel `fuel`. -/
def ObsEquiv (env1 : Env) (h1 : Heap) (env2 : Env) (h2 : Heap) : Prop :=
  ∀ y fuel,
    Option.map (denoteVal h1 fuel) (envLookup env1 y) =
    Option.map (denoteVal h2 fuel) (envLookup env2 y)

/-! ### Helper Lemmas on `List.set`, `envLookup`, `envUpdate`, and Reference Counting -/

theorem list_set_getElem {α : Type} (xs : List α) (i : Nat) (v : α) (hi : i < xs.length) :
    (xs.set i v)[i]'(by simp [hi]) = v := by
  induction xs generalizing i with
  | nil => cases hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.set, List.getElem_cons_succ]
      exact ih i (Nat.lt_of_succ_lt_succ hi)

theorem list_set_getElem_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hj : j < xs.length) (hne : j ≠ i) :
    (xs.set i v)[j]'(by simp [hj]) = xs[j]'hj := by
  induction xs generalizing i j with
  | nil => cases hj
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.set, List.getElem_cons_succ]
        exact ih i j (Nat.lt_of_succ_lt_succ hj) (fun h => hne (congrArg Nat.succ h))

theorem list_set_oob {α : Type} (xs : List α) (i : Nat) (v : α) (hi : xs.length ≤ i) :
    xs.set i v = xs := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => exact absurd hi (by simp)
    | succ i =>
      simp only [List.set]
      congr 1
      exact ih i (Nat.le_of_succ_le_succ hi)

theorem list_set_set_same {α : Type} (xs : List α) (i : Nat) (v1 v2 : α) :
    (xs.set i v1).set i v2 = xs.set i v2 := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      simp only [List.set]
      congr 1
      exact ih i

theorem list_set_set_comm {α : Type} (xs : List α) (i j : Nat) (v1 v2 : α) (hne : i ≠ j) :
    (xs.set i v1).set j v2 = (xs.set j v2).set i v1 := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j => rfl
    | succ i =>
      cases j with
      | zero => rfl
      | succ j =>
        simp only [List.set]
        congr 1
        exact ih i j (fun h => hne (congrArg Nat.succ h))

theorem envLookup_update_eq (env : Env) (x : VarId) (v : Val) :
    envLookup (envUpdate env x v) x = some v := by
  induction env with
  | nil => simp [envUpdate, envLookup]
  | cons kv rest ih =>
    rcases kv with ⟨k, old⟩
    by_cases hkx : k = x
    · subst hkx; simp [envUpdate, envLookup]
    · simp [envUpdate, envLookup, hkx, ih]

theorem envLookup_update_ne (env : Env) (x y : VarId) (v : Val) (hne : y ≠ x) :
    envLookup (envUpdate env x v) y = envLookup env y := by
  induction env with
  | nil => simp [envUpdate, envLookup, Ne.symm hne]
  | cons kv rest ih =>
    rcases kv with ⟨k, old⟩
    by_cases hkx : k = x
    · subst hkx
      have hky : k ≠ y := Ne.symm hne
      simp [envUpdate, envLookup, hky]
    · by_cases hky : k = y
      · subst hky; simp [envUpdate, envLookup, hkx]
      · simp [envUpdate, envLookup, hkx, hky, ih]

theorem envRefCount_update (env : Env) (x : VarId) (old new : Val) (a : Addr)
    (h_lk : envLookup env x = some old) :
    envRefCount a (envUpdate env x new) + valRefCount a old =
    envRefCount a env + valRefCount a new := by
  induction env with
  | nil => cases h_lk
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    by_cases hkx : k = x
    · subst hkx
      simp only [envLookup, ↓reduceIte, Option.some.injEq] at h_lk
      subst h_lk
      simp only [envUpdate, ↓reduceIte, envRefCount]
      omega
    · simp only [envLookup, hkx, ↓reduceIte] at h_lk
      simp only [envUpdate, hkx, ↓reduceIte, envRefCount]
      have hsub := ih h_lk
      omega

theorem listRefCount_set (fs : List Val) (i : Nat) (new : Val) (a : Addr)
    (hi : i < fs.length) :
    listRefCount a (fs.set i new) + valRefCount a (fs[i]'hi) =
    listRefCount a fs + valRefCount a new := by
  induction fs generalizing i with
  | nil => cases hi
  | cons v vs ih =>
    cases i with
    | zero =>
      simp only [List.set, listRefCount, List.getElem_cons_zero]
      omega
    | succ i =>
      simp only [List.set, listRefCount, List.getElem_cons_succ]
      have hsub := ih i (Nat.lt_of_succ_lt_succ hi)
      omega

theorem listRefCount_zero_of_all_zero (fs : List Val) (a : Addr)
    (h : ∀ v ∈ fs, valRefCount a v = 0) :
    listRefCount a fs = 0 := by
  induction fs with
  | nil => rfl
  | cons v vs ih =>
    simp only [listRefCount]
    have hv : valRefCount a v = 0 := h v (List.Mem.head vs)
    have hvs : listRefCount a vs = 0 := ih (fun w hw => h w (List.Mem.tail v hw))
    omega

theorem valRefCount_eq_zero_of_listRefCount_zero (fs : List Val) (a : Addr)
    (h : listRefCount a fs = 0) : ∀ v ∈ fs, valRefCount a v = 0 := by
  induction fs with
  | nil => intro v hv; cases hv
  | cons u us ih =>
    simp only [listRefCount] at h
    intro v hv
    cases hv with
    | head => omega
    | tail _ hmem => exact ih (by omega) v hmem

theorem envLookup_valRefCount_le (env : Env) (x : VarId) (v : Val) (a : Addr)
    (h : envLookup env x = some v) : valRefCount a v ≤ envRefCount a env := by
  induction env with
  | nil => cases h
  | cons kv rest ih =>
    rcases kv with ⟨k, u⟩
    by_cases hkx : k = x
    · subst hkx
      simp only [envLookup, ↓reduceIte, Option.some.injEq] at h
      subst h
      simp only [envRefCount]
      omega
    · simp only [envLookup, hkx, ↓reduceIte] at h
      simp only [envRefCount]
      have hsub := ih h
      omega

theorem envLookup_other_valRefCount_zero (env : Env) (x y : VarId) (vx vy : Val) (a : Addr)
    (hne : y ≠ x)
    (hx : envLookup env x = some vx)
    (hy : envLookup env y = some vy)
    (hvx : valRefCount a vx = 1)
    (htot : envRefCount a env = 1) :
    valRefCount a vy = 0 := by
  induction env with
  | nil => cases hx
  | cons kv rest ih =>
    rcases kv with ⟨k, u⟩
    by_cases hkx : k = x
    · subst hkx
      simp only [envLookup, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      have hky : k ≠ y := Ne.symm hne
      simp only [envLookup, hky, ↓reduceIte] at hy
      simp only [envRefCount] at htot
      have hle := envLookup_valRefCount_le rest y vy a hy
      omega
    · simp only [envLookup, hkx, ↓reduceIte] at hx
      by_cases hky : k = y
      · subst hky
        simp only [envLookup, ↓reduceIte, Option.some.injEq] at hy
        subst hy
        simp only [envRefCount] at htot
        have hle := envLookup_valRefCount_le rest x vx a hx
        omega
      · simp only [envLookup, hky, ↓reduceIte] at hy
        simp only [envRefCount] at htot
        have hle := envLookup_valRefCount_le rest x vx a hx
        have hrest : envRefCount a rest = 1 := by omega
        exact ih hx hy hrest

theorem heapChildRefCountAux_le_entry (h : Heap) (a b : Addr) (obj : HeapObj) (n : Nat)
    (hbn : b < n) (hb : h.store b = some obj) :
    objChildRefCount a obj ≤ heapChildRefCountAux h a n := by
  induction n with
  | zero => cases hbn
  | succ n ih =>
    simp only [heapChildRefCountAux]
    by_cases hbe : b = n
    · subst hbe; simp only [hb]; omega
    · have hlt : b < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hbn) hbe
      have hsub := ih hlt
      omega

theorem heapChildRefCountAux_eq_of_pointwise (h1 h2 : Heap) (a : Addr) (n : Nat)
    (h_eq : ∀ b, b < n →
      (match h1.store b with | some o => objChildRefCount a o | none => 0) =
      (match h2.store b with | some o => objChildRefCount a o | none => 0)) :
    heapChildRefCountAux h1 a n = heapChildRefCountAux h2 a n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [heapChildRefCountAux]
    have hcur := h_eq n (Nat.lt_succ_self n)
    have hrest := ih (fun b hb => h_eq b (Nat.lt_succ_of_lt hb))
    omega

theorem heapChildRefCountAux_set_same_child (h : Heap) (a target : Addr)
    (newObj : Option HeapObj) (n : Nat)
    (h_same : (match h.store target with | some o => objChildRefCount a o | none => 0) =
              (match newObj with | some o => objChildRefCount a o | none => 0)) :
    heapChildRefCountAux (h.setStore target newObj) a n = heapChildRefCountAux h a n := by
  apply heapChildRefCountAux_eq_of_pointwise
  intro b _
  simp only [Heap.setStore]
  by_cases hbt : b = target
  · subst hbt; simp [h_same]
  · simp [hbt]

theorem heapChildRefCountAux_update_box (h : Heap) (a target : Addr)
    (oldObj newObj : HeapObj) (n : Nat)
    (htn : target < n) (ht : h.store target = some oldObj) :
    heapChildRefCountAux (h.setStore target (some newObj)) a n + objChildRefCount a oldObj =
    heapChildRefCountAux h a n + objChildRefCount a newObj := by
  induction n with
  | zero => cases htn
  | succ n ih =>
    simp only [heapChildRefCountAux]
    by_cases htn_eq : target = n
    · subst htn_eq
      have hst_new : (h.setStore target (some newObj)).store target = some newObj := by
        simp [Heap.setStore]
      rw [hst_new, ht]
      simp only
      have hrest : heapChildRefCountAux (h.setStore target (some newObj)) a target =
                   heapChildRefCountAux h a target := by
        apply heapChildRefCountAux_eq_of_pointwise
        intro b hb
        have hne : b ≠ target := Nat.ne_of_lt hb
        simp [Heap.setStore, hne]
      rw [hrest]
      omega
    · have hlt : target < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ htn) htn_eq
      have hne : n ≠ target := Ne.symm htn_eq
      have hst_same : (h.setStore target (some newObj)).store n = h.store n := by
        simp [Heap.setStore, hne]
      rw [hst_same]
      have hsub := ih hlt
      omega

theorem heapChildRefCount_alloc (h : Heap) (obj : HeapObj) (a : Addr) :
    heapChildRefCount (h.alloc obj).2 a =
    objChildRefCount a obj + heapChildRefCount h a := by
  simp only [heapChildRefCount, Heap.alloc, heapChildRefCountAux, ↓reduceIte]
  have hrest :
      heapChildRefCountAux
        { store := fun x => if x = h.nextAddr then some obj else h.store x
          nextAddr := h.nextAddr + 1 } a h.nextAddr =
      heapChildRefCountAux h a h.nextAddr := by
    apply heapChildRefCountAux_eq_of_pointwise
    intro b hb
    have hne : b ≠ h.nextAddr := by omega
    simp [hne]
  omega

/-- Key denotation preservation lemma: if `h1` and `h2` agree on all addresses except `a`,
    and `a` is unreachable from `v` (specifically `valRefCount a v = 0` and no heap box
    references `a`), then `denoteVal h1 fuel v = denoteVal h2 fuel v`! -/
theorem denoteVal_congr_unused_addr (h1 h2 : Heap) (a : Addr)
    (h_agree : ∀ b, b ≠ a → h1.store b = h2.store b)
    (h_no_heap_ref : ∀ b box, h1.store b = some (.hBox box) → listRefCount a box.fields = 0) :
    ∀ fuel v, valRefCount a v = 0 → denoteVal h1 fuel v = denoteVal h2 fuel v := by
  intro fuel
  induction fuel with
  | zero =>
    intro v hv
    cases v with
    | vInt n => rfl
    | vNull => rfl
    | vBox b => rfl
    | vArr b =>
      simp only [valRefCount] at hv
      have hba : b ≠ a := by
        intro heq; subst heq; simp at hv
      simp only [denoteVal, h_agree b hba]
  | succ fuel ih =>
    intro v hv
    cases v with
    | vInt n => rfl
    | vNull => rfl
    | vArr b =>
      simp only [valRefCount] at hv
      have hba : b ≠ a := by
        intro heq; subst heq; simp at hv
      simp only [denoteVal, h_agree b hba]
    | vBox b =>
      simp only [valRefCount] at hv
      have hba : b ≠ a := by
        intro heq; subst heq; simp at hv
      simp only [denoteVal]
      rw [h_agree b hba]
      cases hst : h2.store b with
      | none => rfl
      | some obj =>
        cases obj with
        | hArr _ => rfl
        | hBox box =>
          simp only
          congr 1
          have hst1 : h1.store b = some (.hBox box) := by rw [h_agree b hba]; exact hst
          have hzero : listRefCount a box.fields = 0 := h_no_heap_ref b box hst1
          apply List.map_congr_left
          intro w hw
          exact ih w (valRefCount_eq_zero_of_listRefCount_zero box.fields a hzero w hw)

/-- Denotation is invariant under `Heap.alloc` for any pre-existing value (since `h.nextAddr`
    is unallocated in `h` and `RcBalanced` guarantees no dangling references to it). -/
theorem denoteVal_alloc_unused (env : Env) (h : Heap) (obj : HeapObj)
    (hbal : RcBalanced env h) :
    ∀ fuel v, valRefCount h.nextAddr v = 0 →
      denoteVal (h.alloc obj).2 fuel v = denoteVal h fuel v := by
  have hnone : h.store h.nextAddr = none := hbal.wf.fresh_ge h.nextAddr (Nat.le_refl _)
  have htot0 : totalRefCount env h h.nextAddr = 0 := hbal.no_dangling h.nextAddr hnone
  have hheap0 : heapChildRefCount h h.nextAddr = 0 := by
    simp only [totalRefCount] at htot0; omega
  have h_no_ref : ∀ b box, (h.alloc obj).2.store b = some (.hBox box) →
      b ≠ h.nextAddr → listRefCount h.nextAddr box.fields = 0 := by
    intro b box hst hne
    simp only [Heap.alloc, hne, ↓reduceIte] at hst
    have hblt : b < h.nextAddr := hbal.wf.addr_lt hst
    have hle := heapChildRefCountAux_le_entry h h.nextAddr b (.hBox box) h.nextAddr hblt hst
    simp only [objChildRefCount] at hle
    simp only [heapChildRefCount] at hheap0
    omega
  intro fuel
  induction fuel with
  | zero =>
    intro v hv
    cases v with
    | vInt _ => rfl
    | vNull => rfl
    | vBox _ => rfl
    | vArr b =>
      simp only [valRefCount] at hv
      have hne : b ≠ h.nextAddr := by intro heq; subst heq; simp at hv
      simp only [denoteVal, Heap.alloc, hne, ↓reduceIte]
  | succ fuel ih =>
    intro v hv
    cases v with
    | vInt _ => rfl
    | vNull => rfl
    | vArr b =>
      simp only [valRefCount] at hv
      have hne : b ≠ h.nextAddr := by intro heq; subst heq; simp at hv
      simp only [denoteVal, Heap.alloc, hne, ↓reduceIte]
    | vBox b =>
      simp only [valRefCount] at hv
      have hne : b ≠ h.nextAddr := by intro heq; subst heq; simp at hv
      simp only [denoteVal, Heap.alloc, hne, ↓reduceIte]
      cases hst : h.store b with
      | none => rfl
      | some o =>
        cases o with
        | hArr _ => rfl
        | hBox box =>
          simp only
          congr 1
          have hst' : (h.alloc obj).2.store b = some (.hBox box) := by
            simp [Heap.alloc, hne, hst]
          have hzero := h_no_ref b box hst' hne
          apply List.map_congr_left
          intro w hw
          exact ih w (valRefCount_eq_zero_of_listRefCount_zero box.fields h.nextAddr hzero w hw)

/-- RC-decrement (drop) helper: decrements `rc` of `a` by 1, freeing (`none`) if `rc` reaches `0`. -/
def heapDropAddr (h : Heap) (a : Addr) : Heap :=
  match h.store a with
  | none => h
  | some obj =>
    if obj.rc ≤ 1 then h.setStore a none
    else h.setStore a (some (obj.withRc (obj.rc - 1)))

/-- RC-increment (dup) helper: increments `rc` of `a` by 1 if allocated. -/
def heapDupAddr (h : Heap) (a : Addr) : Heap :=
  match h.store a with
  | none => h
  | some obj => h.setStore a (some (obj.withRc (obj.rc + 1)))

/-- Value-level RC drop (no-op on `vInt` and `vNull`). -/
def heapDropVal (h : Heap) : Val → Heap
  | .vInt _ => h
  | .vNull => h
  | .vArr a => heapDropAddr h a
  | .vBox a => heapDropAddr h a

/-- Value-level RC dup (no-op on `vInt` and `vNull`). -/
def heapDupVal (h : Heap) : Val → Heap
  | .vInt _ => h
  | .vNull => h
  | .vArr a => heapDupAddr h a
  | .vBox a => heapDupAddr h a

/-- Dropping a `vNull` slot is always the identity on `Heap`. -/
theorem heapDropVal_null (h : Heap) : heapDropVal h .vNull = h := rfl

/-- Dropping a `vInt` is always the identity on `Heap`. -/
theorem heapDropVal_int (h : Heap) (n : Int) : heapDropVal h (.vInt n) = h := rfl

/-- Dup followed by drop on a live object (`rc > 0`) restores the exact same heap store! -/
theorem heapDropAddr_heapDupAddr_eq (h : Heap) (a : Addr) (obj : HeapObj)
    (hst : h.store a = some obj) (hpos : 0 < obj.rc) :
    ∀ b, (heapDropAddr (heapDupAddr h a) a).store b = h.store b := by
  intro b
  simp only [heapDupAddr, hst, heapDropAddr, Heap.setStore, ↓reduceIte]
  have hrc : (obj.withRc (obj.rc + 1)).rc = obj.rc + 1 := by
    cases obj <;> rfl
  have hnotle : ¬ (obj.withRc (obj.rc + 1)).rc ≤ 1 := by omega
  simp only [hnotle, ↓reduceIte]
  by_cases hba : b = a
  · subst hba
    simp only [↓reduceIte, hst]
    congr 1
    cases obj with
    | hArr arr => simp [HeapObj.withRc, HeapObj.rc]
    | hBox box => simp [HeapObj.withRc, HeapObj.rc]
  · simp [hba]

/-! ## 2. Beyond-Perceus FIP Statically-Unique Array `.set` Reuse & OOB `s1_rc_dup` Sinking
    Mirrors `ir_opt_arr_uniq.zed`, `ir_opt_arr_uniq_helpers.zed`, `ir_opt_arr_uniq_sink.zed`. -/

/-- Pure copy semantics of `x' = x.set(idx, v) else #outOfBounds -> x`:
    - If `idx < arr.elems.length`: allocates a fresh array copy with `elems.set idx v`,
      updates `x` to the fresh address, and drops the old array `a`.
    - If `idx ≥ arr.elems.length`: returns `x` unchanged (in lowered IR before sinking,
      performs `s1_rc_dup(a)` then `s1_rc_drop(a)` on the OOB path). -/
def evalArrSetPure (env : Env) (h : Heap) (x : VarId) (idx : Nat) (v : Int) : Env × Heap :=
  match envLookup env x with
  | some (.vArr a) =>
    match h.store a with
    | some (.hArr arr) =>
      if idx < arr.elems.length then
        let newArr : ArrObj :=
          { rc := 1
            metaFlat := true
            elems := arr.elems.set idx v
            cap := max arr.cap arr.elems.length }
        let (aNew, h1) := h.alloc (.hArr newArr)
        let h2 := heapDropAddr h1 a
        (envUpdate env x (.vArr aNew), h2)
      else
        (env, h)
    | _ => (env, h)
  | _ => (env, h)

/-- Lowered pre-sink OOB-self-fallback semantics (`au_sink_self_oob_dups` input):
    unconditionally calls `s1_rc_dup(a)` in `nz` before the bounds check, then
    either drops the dup in `ok_arm` (and mutates/copies) or keeps the dup in the OOB arm
    and drops the original at the join. -/
def evalArrSetPreSink (env : Env) (h : Heap) (x : VarId) (idx : Nat) (v : Int) : Env × Heap :=
  match envLookup env x with
  | some (.vArr a) =>
    match h.store a with
    | some (.hArr arr) =>
      let hDup := heapDupAddr h a
      if idx < arr.elems.length then
        -- Fast path drops the speculative dup, then mutates in place (if rc == 1)
        let hUndup := heapDropAddr hDup a
        let updated : ArrObj := { arr with elems := arr.elems.set idx v }
        (env, hUndup.setStore a (some (.hArr updated)))
      else
        -- OOB self-fallback arm drops the original ref, keeping the dupped ref (rc unchanged)
        let hOob := heapDropAddr hDup a
        (env, hOob)
    | _ => (env, h)
  | _ => (env, h)

/-- FIP statically-unique in-place `.set` semantics (post `au_sink_self_oob_dups` +
    `optimize_arr_uniq_fn`): zero `s1_rc_dup`, zero `s1_rc_drop`, zero allocation!
    When `idx < arr.elems.length`, mutates `arr.elems[idx] := v` directly in-place at `a`.
    When `idx ≥ arr.elems.length`, returns `(env, h)` directly with zero RC traffic! -/
def evalArrSetInPlace (env : Env) (h : Heap) (x : VarId) (idx : Nat) (v : Int) : Env × Heap :=
  match envLookup env x with
  | some (.vArr a) =>
    match h.store a with
    | some (.hArr arr) =>
      if idx < arr.elems.length then
        let updated : ArrObj := { arr with elems := arr.elems.set idx v }
        (env, h.setStore a (some (.hArr updated)))
      else
        (env, h)
    | _ => (env, h)
  | _ => (env, h)

/-- **Theorem 2.1 (Statically-Unique Array `.set` Observational Equivalence)**:
    Under `RcBalanced env h`, if `x` holds flat array `a` with `arr.rc = 1` and `arr.metaFlat = true`,
    then `evalArrSetInPlace` is observationally equivalent (`ObsEquiv`) to `evalArrSetPure`
    for ALL live variables `y` (including `x` and every other variable `y ≠ x`),
    both in-bounds (`idx < len`) and out-of-bounds (`idx ≥ len`). -/
theorem fip_arr_set_unique_obs_equiv
    (env : Env) (h : Heap) (x : VarId) (a : Addr) (arr : ArrObj) (idx : Nat) (v : Int)
    (hbal : RcBalanced env h)
    (hx : envLookup env x = some (.vArr a))
    (ha : h.store a = some (.hArr arr))
    (huniq : arr.rc = 1)
    (_hflat : arr.metaFlat = true) :
    let (envI, hI) := evalArrSetInPlace env h x idx v
    let (envP, hP) := evalArrSetPure env h x idx v
    ObsEquiv envI hI envP hP := by
  -- Extract zero-aliasing facts from `RcBalanced` + `arr.rc = 1`
  have htot1 : totalRefCount env h a = 1 := by
    have := hbal.live_exact a (.hArr arr) ha
    simp only [HeapObj.rc] at this
    omega
  have hx_le : 1 ≤ envRefCount a env := by
    have := envLookup_valRefCount_le env x (.vArr a) a hx
    simp only [valRefCount, ↓reduceIte] at this
    exact this
  have henv1 : envRefCount a env = 1 := by
    simp only [totalRefCount] at htot1; omega
  have hheap0 : heapChildRefCount h a = 0 := by
    simp only [totalRefCount] at htot1; omega
  have ha_lt : a < h.nextAddr := hbal.wf.addr_lt ha
  have h_no_heap_ref : ∀ b box, h.store b = some (.hBox box) → listRefCount a box.fields = 0 := by
    intro b box hst
    have hblt : b < h.nextAddr := hbal.wf.addr_lt hst
    have hle := heapChildRefCountAux_le_entry h a b (.hBox box) h.nextAddr hblt hst
    simp only [objChildRefCount] at hle
    simp only [heapChildRefCount] at hheap0
    omega
  simp only [evalArrSetInPlace, evalArrSetPure, hx, ha]
  split
  · -- Case 1: In-bounds (`idx < arr.elems.length`)
    rename_i hlt
    intro y fuel
    by_cases hyx : y = x
    · -- Variable `x`: both denote `.pArr (arr.elems.set idx v)`
      subst hyx
      rw [hx, envLookup_update_eq]
      simp only [Option.map, denoteVal, Heap.setStore, heapDropAddr, Heap.alloc]
      have hne_a_next : h.nextAddr ≠ a := Nat.ne_of_gt ha_lt
      have hne_next_a : a ≠ h.nextAddr := Nat.ne_of_lt ha_lt
      simp only [hne_next_a, ↓reduceIte, ha, HeapObj.rc, huniq, Nat.le_refl, hne_a_next]
    · -- Any other variable `y ≠ x`: cannot reference `a` (since `envRefCount a env = 1`)
      rw [envLookup_update_ne env x y _ hyx]
      cases hylk : envLookup env y with
      | none => rfl
      | some vy =>
        simp only [Option.map]
        congr 1
        have hvy_no_a : valRefCount a vy = 0 :=
          envLookup_other_valRefCount_zero env x y (.vArr a) vy a hyx hx hylk
            (by simp [valRefCount]) henv1
        have hvy_no_next : valRefCount h.nextAddr vy = 0 := by
          have hnone := hbal.wf.fresh_ge h.nextAddr (Nat.le_refl _)
          have htot0 := hbal.no_dangling h.nextAddr hnone
          have hle := envLookup_valRefCount_le env y vy h.nextAddr hylk
          simp only [totalRefCount] at htot0; omega
        -- Step 1: in-place store at `a` does not change `denoteVal` of `vy`
        have h_inpl : denoteVal (h.setStore a (some (.hArr { arr with elems := arr.elems.set idx v }))) fuel vy =
                      denoteVal h fuel vy := by
          symm
          apply denoteVal_congr_unused_addr h _ a
          · intro b hba; simp [Heap.setStore, hba]
          · exact h_no_heap_ref
          · exact hvy_no_a
        -- Step 2: pure alloc at `h.nextAddr` + drop at `a` does not change `denoteVal` of `vy`
        let newArr : ArrObj :=
          { rc := 1, metaFlat := true, elems := arr.elems.set idx v, cap := max arr.cap arr.elems.length }
        let h1 := (h.alloc (.hArr newArr)).2
        have h_alloc : denoteVal h1 fuel vy = denoteVal h fuel vy :=
          denoteVal_alloc_unused env h (.hArr newArr) hbal fuel vy hvy_no_next
        have h_drop : denoteVal (heapDropAddr h1 a) fuel vy = denoteVal h1 fuel vy := by
          symm
          apply denoteVal_congr_unused_addr h1 (heapDropAddr h1 a) a
          · intro b hba
            simp only [heapDropAddr, h1, Heap.alloc]
            have hne_a_next : a ≠ h.nextAddr := Nat.ne_of_lt ha_lt
            simp only [hne_a_next, ↓reduceIte, ha, HeapObj.rc, huniq, Nat.le_refl, Heap.setStore, hba]
          · intro b box hst
            simp only [h1, Heap.alloc] at hst
            by_cases hbn : b = h.nextAddr
            · subst hbn; simp at hst
            · simp only [hbn, ↓reduceIte] at hst
              exact h_no_heap_ref b box hst
          · exact hvy_no_a
        rw [h_inpl, h_drop, h_alloc]
  · -- Case 2: Out-of-bounds (`¬ idx < arr.elems.length`): both are identity `(env, h)`
    intro y fuel; rfl

/-- **Theorem 2.2 (Statically-Unique Array `.set` Strict Zero-Leak RC Balance)**:
    In-place `.set` preserves `RcBalanced env h` with zero allocation (`hI.nextAddr = h.nextAddr`)
    and preserves uniqueness (`arr'.rc = 1`, `arr'.metaFlat = true`). -/
theorem fip_arr_set_unique_rc_balanced
    (env : Env) (h : Heap) (x : VarId) (a : Addr) (arr : ArrObj) (idx : Nat) (v : Int)
    (hbal : RcBalanced env h)
    (hx : envLookup env x = some (.vArr a))
    (ha : h.store a = some (.hArr arr))
    (huniq : arr.rc = 1)
    (hflat : arr.metaFlat = true) :
    let (envI, hI) := evalArrSetInPlace env h x idx v
    RcBalanced envI hI ∧
    hI.nextAddr = h.nextAddr ∧
    ∃ arr', hI.store a = some (.hArr arr') ∧ arr'.rc = 1 ∧ arr'.metaFlat = true := by
  simp only [evalArrSetInPlace, hx, ha]
  split
  · rename_i hlt
    have hchild_eq : ∀ c,
        heapChildRefCount (h.setStore a (some (.hArr { arr with elems := arr.elems.set idx v }))) c =
        heapChildRefCount h c := by
      intro c
      apply heapChildRefCountAux_set_same_child
      simp [ha, objChildRefCount]
    have ha_lt : a < h.nextAddr := hbal.wf.addr_lt ha
    refine ⟨{
      wf := {
        fresh_ge := fun b hb => by
          have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_lt hb)
          simp [Heap.setStore, hba, hbal.wf.fresh_ge b hb]
        rc_pos := fun b obj hst => by
          simp only [Heap.setStore] at hst
          by_cases hba : b = a
          · subst b
            simp only [↓reduceIte, Option.some.injEq] at hst
            subst hst; simp [HeapObj.rc, huniq]
          · simp only [hba, ↓reduceIte] at hst
            exact hbal.wf.rc_pos b obj hst
        arr_cap := fun b arr2 hst => by
          simp only [Heap.setStore] at hst
          by_cases hba : b = a
          · subst b
            simp only [↓reduceIte, Option.some.injEq] at hst
            cases hst
            have hcap := hbal.wf.arr_cap a arr ha
            simp [hcap]
          · simp only [hba, ↓reduceIte] at hst
            exact hbal.wf.arr_cap b arr2 hst
      }
      live_exact := fun b obj hst => by
        simp only [totalRefCount, hchild_eq]
        simp only [Heap.setStore] at hst
        by_cases hba : b = a
        · subst b
          simp only [↓reduceIte, Option.some.injEq] at hst
          subst hst
          have horig := hbal.live_exact a (.hArr arr) ha
          simp only [totalRefCount] at horig
          simpa [HeapObj.rc] using horig
        · simp only [hba, ↓reduceIte] at hst
          exact hbal.live_exact b obj hst
      no_dangling := fun b hst => by
        simp only [totalRefCount, hchild_eq]
        simp only [Heap.setStore] at hst
        by_cases hba : b = a
        · subst b; simp at hst
        · simp only [hba, ↓reduceIte] at hst
          exact hbal.no_dangling b hst
    }, rfl, ⟨{ arr with elems := arr.elems.set idx v }, by simp [Heap.setStore], huniq, hflat⟩⟩
  · exact ⟨hbal, rfl, ⟨arr, ha, huniq, hflat⟩⟩

/-- **Theorem 2.3 (`au_sink_self_oob_dups` Exact Store Equivalence)**:
    Sinking `s1_rc_dup(a)` out of the `rc == 1` fast path into the slow block for
    `a.set(i, v) else #outOfBounds -> a` produces the exact same heap store and environment
    as the pre-sink lowered IR on BOTH the in-bounds and out-of-bounds paths! -/
theorem au_sink_self_oob_dups_equiv
    (env : Env) (h : Heap) (x : VarId) (a : Addr) (arr : ArrObj) (idx : Nat) (v : Int)
    (hbal : RcBalanced env h)
    (hx : envLookup env x = some (.vArr a))
    (ha : h.store a = some (.hArr arr)) :
    let (envPre, hPre) := evalArrSetPreSink env h x idx v
    let (envPost, hPost) := evalArrSetInPlace env h x idx v
    envPre = envPost ∧ (∀ b, hPre.store b = hPost.store b) := by
  have hpos : 0 < (HeapObj.hArr arr).rc := hbal.wf.rc_pos a (.hArr arr) ha
  have hdd := heapDropAddr_heapDupAddr_eq h a (.hArr arr) ha hpos
  simp only [evalArrSetPreSink, evalArrSetInPlace, hx, ha]
  split
  · refine ⟨rfl, fun b => ?_⟩
    simp only [Heap.setStore]
    by_cases hba : b = a
    · subst hba; simp
    · simp [hba, hdd b]
  · refine ⟨rfl, fun b => hdd b⟩

/-- **Theorem 2.4 (Loop-Carried Unique Array `.set` Induction — `inplace_arr_swap_loop` / `inplace_arr_fill_set`)**:
    For any sequence of `k` in-place `.set` steps `ops : List (Nat × Int)` on a uniquely-owned
    flat array `x`, the entire loop is observationally equivalent to `k` pure copy `.set` steps
    and preserves strict zero-leak `RcBalanced` at every iteration! -/
def runArrSetLoopPure (env : Env) (h : Heap) (x : VarId) : List (Nat × Int) → Env × Heap
  | [] => (env, h)
  | (idx, v) :: rest =>
    let (env1, h1) := evalArrSetPure env h x idx v
    runArrSetLoopPure env1 h1 x rest

def runArrSetLoopInPlace (env : Env) (h : Heap) (x : VarId) : List (Nat × Int) → Env × Heap
  | [] => (env, h)
  | (idx, v) :: rest =>
    let (env1, h1) := evalArrSetInPlace env h x idx v
    runArrSetLoopInPlace env1 h1 x rest

/-! ### 2.5 Clean Pure-Step Preservation & Multi-Iteration `.set` Loop Induction -/

/-- Exact pure array `.set` result on a list of updates. -/
def pureArrSetOps (elems : List Int) : List (Nat × Int) → List Int
  | [] => elems
  | (idx, v) :: rest =>
    let next := if idx < elems.length then elems.set idx v else elems
    pureArrSetOps next rest

/-- **Theorem 2.5 (Multi-Iteration Unique Array `.set` Loop Soundness)**:
    Across ANY sequence of `k` `.set` operations `ops`, running `runArrSetLoopInPlace` on a
    uniquely-owned flat array `x` preserves `RcBalanced`, allocates ZERO heap objects
    (`hFinal.nextAddr = h.nextAddr`), keeps `x` at the exact same address `a` with `rc == 1`
    and `elems' = pureArrSetOps arr.elems ops`, and leaves every other variable's pure denotation
    untouched! -/
theorem fip_arr_set_loop_sound
    (ops : List (Nat × Int))
    (env : Env) (h : Heap) (x : VarId) (a : Addr) (arr : ArrObj)
    (hbal : RcBalanced env h)
    (hx : envLookup env x = some (.vArr a))
    (ha : h.store a = some (.hArr arr))
    (huniq : arr.rc = 1)
    (hflat : arr.metaFlat = true) :
    let (envF, hF) := runArrSetLoopInPlace env h x ops
    RcBalanced envF hF ∧
    envF = env ∧
    hF.nextAddr = h.nextAddr ∧
    (∃ arrF, hF.store a = some (.hArr arrF) ∧
      arrF.rc = 1 ∧ arrF.metaFlat = true ∧
      arrF.elems = pureArrSetOps arr.elems ops) ∧
    (∀ y fuel, y ≠ x →
      Option.map (denoteVal hF fuel) (envLookup envF y) =
      Option.map (denoteVal h fuel) (envLookup env y)) := by
  induction ops generalizing h arr with
  | nil =>
    exact ⟨hbal, rfl, rfl, ⟨arr, ha, huniq, hflat, rfl⟩, fun _ _ _ => rfl⟩
  | cons op rest ih =>
    rcases op with ⟨idx, v⟩
    simp only [runArrSetLoopInPlace, pureArrSetOps]
    have hstep_rc := fip_arr_set_unique_rc_balanced env h x a arr idx v hbal hx ha huniq hflat
    have henv1 : (evalArrSetInPlace env h x idx v).1 = env := by
      simp only [evalArrSetInPlace, hx, ha]; split <;> rfl
    have h_other1 : ∀ y fuel, y ≠ x →
        Option.map (denoteVal (evalArrSetInPlace env h x idx v).2 fuel) (envLookup env y) =
        Option.map (denoteVal h fuel) (envLookup env y) := by
      intro y fuel hyx
      have htot1 : totalRefCount env h a = 1 := by
        have := hbal.live_exact a (.hArr arr) ha; simp only [HeapObj.rc] at this; omega
      have hx_le : 1 ≤ envRefCount a env := by
        have := envLookup_valRefCount_le env x (.vArr a) a hx; simp only [valRefCount, ↓reduceIte] at this; exact this
      have henv1_a : envRefCount a env = 1 := by simp only [totalRefCount] at htot1; omega
      have hheap0_a : heapChildRefCount h a = 0 := by simp only [totalRefCount] at htot1; omega
      simp only [evalArrSetInPlace, hx, ha]
      split
      · cases hylk : envLookup env y with
        | none => rfl
        | some vy =>
          simp only [Option.map]
          congr 1
          symm
          apply denoteVal_congr_unused_addr h _ a
          · intro b hba; simp [Heap.setStore, hba]
          · intro b box hst
            have hblt : b < h.nextAddr := hbal.wf.addr_lt hst
            have hle := heapChildRefCountAux_le_entry h a b (.hBox box) h.nextAddr hblt hst
            simp only [objChildRefCount] at hle; simp only [heapChildRefCount] at hheap0_a; omega
          · exact envLookup_other_valRefCount_zero env x y (.vArr a) vy a hyx hx hylk
              (by simp [valRefCount]) henv1_a
      · rfl
    rcases hstep_rc with ⟨hbal1, hnext1, arr1, ha1, huniq1, hflat1⟩
    have hbal1' : RcBalanced env (evalArrSetInPlace env h x idx v).2 :=
      Eq.subst (motive := fun e => RcBalanced e (evalArrSetInPlace env h x idx v).2) henv1 hbal1
    have ha1' : (evalArrSetInPlace env h x idx v).2.store a = some (.hArr arr1) := ha1
    have hnext1' : (evalArrSetInPlace env h x idx v).2.nextAddr = h.nextAddr := hnext1
    have helem1 : arr1.elems = if idx < arr.elems.length then arr.elems.set idx v else arr.elems := by
      simp only [hx, ha] at ha1
      split at ha1
      · rename_i hlt
        simp only [Heap.setStore, ↓reduceIte, Option.some.injEq, HeapObj.hArr.injEq] at ha1
        subst ha1; simp [hlt]
      · rename_i hge
        rw [ha] at ha1
        simp only [Option.some.injEq, HeapObj.hArr.injEq] at ha1
        subst ha1; simp [hge]
    rw [henv1]
    have hih := ih (evalArrSetInPlace env h x idx v).2 arr1 hbal1' ha1' huniq1 hflat1
    rcases hih with ⟨hbalF, henvF, hnextF, ⟨arrF, haF, huniqF, hflatF, helemF⟩, hotherF⟩
    refine ⟨hbalF, henvF, by rw [hnextF, hnext1'], ⟨arrF, haF, huniqF, hflatF, by rw [helemF, helem1]⟩, ?_⟩
    intro y fuel hyx
    rw [hotherF y fuel hyx, h_other1 y fuel hyx]

/-! ## 3. Statically-Unique Array `.push` In-Place Reuse
    Mirrors `ir_opt_arr_uniq_push.zed` (`au_opt_push_loops`, `is_static_push_init`). -/

/-- Pure copy semantics of `x' = x.push(v)`:
    allocates a fresh flat array with `elems ++ [v]` and drops the old array `a`. -/
def evalArrPushPure (env : Env) (h : Heap) (x : VarId) (v : Int) : Env × Heap :=
  match envLookup env x with
  | some (.vArr a) =>
    match h.store a with
    | some (.hArr arr) =>
      let newElems := arr.elems ++ [v]
      let newArr : ArrObj :=
        { rc := 1, metaFlat := true, elems := newElems, cap := max arr.cap newElems.length }
      let (aNew, h1) := h.alloc (.hArr newArr)
      let h2 := heapDropAddr h1 a
      (envUpdate env x (.vArr aNew), h2)
    | _ => (env, h)
  | _ => (env, h)

/-- FIP statically-unique `.push` semantics (`au_opt_push_loops`):
    - Fast path (`arr.elems.length < arr.cap`): appends `v` in-place at `a` with ZERO allocation!
    - Growth path (`arr.elems.length = arr.cap`): reallocates with doubled capacity `max 1 (2 * cap)`,
      frees old buffer `a` (since `rc == 1`), and keeps `rc == 1, metaFlat = true`. -/
def evalArrPushInPlace (env : Env) (h : Heap) (x : VarId) (v : Int) : Env × Heap :=
  match envLookup env x with
  | some (.vArr a) =>
    match h.store a with
    | some (.hArr arr) =>
      if arr.elems.length < arr.cap then
        let updated : ArrObj := { arr with elems := arr.elems ++ [v] }
        (env, h.setStore a (some (.hArr updated)))
      else
        let newCap := max (arr.elems.length + 1) (2 * arr.cap)
        let grown : ArrObj :=
          { rc := 1, metaFlat := true, elems := arr.elems ++ [v], cap := newCap }
        let (aNew, h1) := h.alloc (.hArr grown)
        let h2 := heapDropAddr h1 a
        (envUpdate env x (.vArr aNew), h2)
    | _ => (env, h)
  | _ => (env, h)

/-- Static unique push initializer (`is_static_push_init` in `ir_opt_arr_uniq_push.zed`):
    models `s1_arr_empty`, `s1_arr_repeat_rc`, `s1_arr_from_words_rc` allocating a fresh
    `rc = 1, metaFlat = true` array. -/
def allocStaticInitArr (env : Env) (h : Heap) (x : VarId) (initElems : List Int) (initCap : Nat)
    (h_fresh_x : envLookup env x = none) : Env × Heap :=
  let obj : ArrObj :=
    { rc := 1, metaFlat := true, elems := initElems, cap := max initCap initElems.length }
  let (aNew, h1) := h.alloc (.hArr obj)
  let _ := h_fresh_x
  (envUpdate env x (.vArr aNew), h1)

/-- **Theorem 3.1 (Statically-Unique Array `.push` Observational Equivalence)**:
    For BOTH the in-place fast path (`len < cap`) AND the amortized growth path (`len == cap`),
    `evalArrPushInPlace` is observationally equivalent (`ObsEquiv`) to `evalArrPushPure`! -/
theorem fip_arr_push_unique_obs_equiv
    (env : Env) (h : Heap) (x : VarId) (a : Addr) (arr : ArrObj) (v : Int)
    (hbal : RcBalanced env h)
    (hx : envLookup env x = some (.vArr a))
    (ha : h.store a = some (.hArr arr))
    (huniq : arr.rc = 1)
    (_hflat : arr.metaFlat = true) :
    let (envI, hI) := evalArrPushInPlace env h x v
    let (envP, hP) := evalArrPushPure env h x v
    ObsEquiv envI hI envP hP := by
  have htot1 : totalRefCount env h a = 1 := by
    have := hbal.live_exact a (.hArr arr) ha; simp only [HeapObj.rc] at this; omega
  have hx_le : 1 ≤ envRefCount a env := by
    have := envLookup_valRefCount_le env x (.vArr a) a hx; simp only [valRefCount, ↓reduceIte] at this; exact this
  have henv1 : envRefCount a env = 1 := by simp only [totalRefCount] at htot1; omega
  have hheap0 : heapChildRefCount h a = 0 := by simp only [totalRefCount] at htot1; omega
  have ha_lt : a < h.nextAddr := hbal.wf.addr_lt ha
  have hne_a_next : a ≠ h.nextAddr := Nat.ne_of_lt ha_lt
  have hne_next_a : h.nextAddr ≠ a := Nat.ne_of_gt ha_lt
  have h_no_heap_ref : ∀ b box, h.store b = some (.hBox box) → listRefCount a box.fields = 0 := by
    intro b box hst
    have hblt : b < h.nextAddr := hbal.wf.addr_lt hst
    have hle := heapChildRefCountAux_le_entry h a b (.hBox box) h.nextAddr hblt hst
    simp only [objChildRefCount] at hle; simp only [heapChildRefCount] at hheap0; omega
  simp only [evalArrPushInPlace, evalArrPushPure, hx, ha]
  split
  · -- Fast path: `arr.elems.length < arr.cap` (in-place append, zero alloc!)
    intro y fuel
    by_cases hyx : y = x
    · subst hyx
      rw [hx, envLookup_update_eq]
      simp only [Option.map, denoteVal, Heap.setStore, heapDropAddr, Heap.alloc,
        hne_a_next, ↓reduceIte, ha, HeapObj.rc, huniq, Nat.le_refl, hne_next_a]
    · rw [envLookup_update_ne env x y _ hyx]
      cases hylk : envLookup env y with
      | none => rfl
      | some vy =>
        simp only [Option.map]
        congr 1
        have hvy_no_a : valRefCount a vy = 0 :=
          envLookup_other_valRefCount_zero env x y (.vArr a) vy a hyx hx hylk
            (by simp [valRefCount]) henv1
        have hvy_no_next : valRefCount h.nextAddr vy = 0 := by
          have hnone := hbal.wf.fresh_ge h.nextAddr (Nat.le_refl _)
          have htot0 := hbal.no_dangling h.nextAddr hnone
          have hle := envLookup_valRefCount_le env y vy h.nextAddr hylk
          simp only [totalRefCount] at htot0; omega
        have h_inpl : denoteVal (h.setStore a (some (.hArr { arr with elems := arr.elems ++ [v] }))) fuel vy =
                      denoteVal h fuel vy := by
          symm
          apply denoteVal_congr_unused_addr h _ a
          · intro b hba; simp [Heap.setStore, hba]
          · exact h_no_heap_ref
          · exact hvy_no_a
        let newArr : ArrObj :=
          { rc := 1, metaFlat := true, elems := arr.elems ++ [v], cap := max arr.cap (arr.elems ++ [v]).length }
        let h1 := (h.alloc (.hArr newArr)).2
        have h_alloc : denoteVal h1 fuel vy = denoteVal h fuel vy :=
          denoteVal_alloc_unused env h (.hArr newArr) hbal fuel vy hvy_no_next
        have h_drop : denoteVal (heapDropAddr h1 a) fuel vy = denoteVal h1 fuel vy := by
          symm
          apply denoteVal_congr_unused_addr h1 (heapDropAddr h1 a) a
          · intro b hba
            simp only [heapDropAddr, h1, Heap.alloc, hne_a_next, ↓reduceIte, ha, HeapObj.rc,
              huniq, Nat.le_refl, Heap.setStore, hba]
          · intro b box hst
            simp only [h1, Heap.alloc] at hst
            by_cases hbn : b = h.nextAddr
            · subst hbn; simp at hst
            · simp only [hbn, ↓reduceIte] at hst
              exact h_no_heap_ref b box hst
          · exact hvy_no_a
        rw [h_inpl, h_drop, h_alloc]
  · -- Growth path: `¬ arr.elems.length < arr.cap` (both reallocate with identical `elems ++ [v]`!)
    intro y fuel
    by_cases hyx : y = x
    · subst hyx
      rw [envLookup_update_eq, envLookup_update_eq]
      simp only [Option.map, denoteVal, heapDropAddr, Heap.alloc, hne_a_next, ↓reduceIte,
        ha, HeapObj.rc, huniq, Nat.le_refl, Heap.setStore, hne_next_a]
    · rw [envLookup_update_ne env x y _ hyx, envLookup_update_ne env x y _ hyx]
      cases hylk : envLookup env y with
      | none => rfl
      | some vy =>
        simp only [Option.map]
        congr 1
        have hvy_no_a : valRefCount a vy = 0 :=
          envLookup_other_valRefCount_zero env x y (.vArr a) vy a hyx hx hylk
            (by simp [valRefCount]) henv1
        have hvy_no_next : valRefCount h.nextAddr vy = 0 := by
          have hnone := hbal.wf.fresh_ge h.nextAddr (Nat.le_refl _)
          have htot0 := hbal.no_dangling h.nextAddr hnone
          have hle := envLookup_valRefCount_le env y vy h.nextAddr hylk
          simp only [totalRefCount] at htot0; omega
        let grown : ArrObj :=
          { rc := 1, metaFlat := true, elems := arr.elems ++ [v], cap := max (arr.elems.length + 1) (2 * arr.cap) }
        let pureA : ArrObj :=
          { rc := 1, metaFlat := true, elems := arr.elems ++ [v], cap := max arr.cap (arr.elems ++ [v]).length }
        have h1_eq : denoteVal (heapDropAddr (h.alloc (.hArr grown)).2 a) fuel vy = denoteVal h fuel vy := by
          have h_al := denoteVal_alloc_unused env h (.hArr grown) hbal fuel vy hvy_no_next
          have h_dr : denoteVal (heapDropAddr (h.alloc (.hArr grown)).2 a) fuel vy =
                      denoteVal (h.alloc (.hArr grown)).2 fuel vy := by
            symm
            apply denoteVal_congr_unused_addr _ _ a
            · intro b hba
              simp only [heapDropAddr, Heap.alloc, hne_a_next, ↓reduceIte, ha, HeapObj.rc,
                huniq, Nat.le_refl, Heap.setStore, hba]
            · intro b box hst
              simp only [Heap.alloc] at hst
              by_cases hbn : b = h.nextAddr
              · subst hbn; simp at hst
              · simp only [hbn, ↓reduceIte] at hst; exact h_no_heap_ref b box hst
            · exact hvy_no_a
          rw [h_dr, h_al]
        have h2_eq : denoteVal (heapDropAddr (h.alloc (.hArr pureA)).2 a) fuel vy = denoteVal h fuel vy := by
          have h_al := denoteVal_alloc_unused env h (.hArr pureA) hbal fuel vy hvy_no_next
          have h_dr : denoteVal (heapDropAddr (h.alloc (.hArr pureA)).2 a) fuel vy =
                      denoteVal (h.alloc (.hArr pureA)).2 fuel vy := by
            symm
            apply denoteVal_congr_unused_addr _ _ a
            · intro b hba
              simp only [heapDropAddr, Heap.alloc, hne_a_next, ↓reduceIte, ha, HeapObj.rc,
                huniq, Nat.le_refl, Heap.setStore, hba]
            · intro b box hst
              simp only [Heap.alloc] at hst
              by_cases hbn : b = h.nextAddr
              · subst hbn; simp at hst
              · simp only [hbn, ↓reduceIte] at hst; exact h_no_heap_ref b box hst
            · exact hvy_no_a
          rw [h_dr, h_al]
        rw [h1_eq, h2_eq]

/-- **Theorem 3.2 (Statically-Unique Array `.push` Strict Zero-Leak RC Balance)**:
    `evalArrPushInPlace` preserves `RcBalanced`, preserves `rc == 1` and `metaFlat = true`,
    and sets `elems' = arr.elems ++ [v]` (with zero allocation when `len < cap`). -/
theorem fip_arr_push_unique_rc_balanced
    (env : Env) (h : Heap) (x : VarId) (a : Addr) (arr : ArrObj) (v : Int)
    (hbal : RcBalanced env h)
    (hx : envLookup env x = some (.vArr a))
    (ha : h.store a = some (.hArr arr))
    (huniq : arr.rc = 1)
    (hflat : arr.metaFlat = true) :
    let (envI, hI) := evalArrPushInPlace env h x v
    RcBalanced envI hI ∧
    ∃ a' arr', envLookup envI x = some (.vArr a') ∧
      hI.store a' = some (.hArr arr') ∧
      arr'.rc = 1 ∧ arr'.metaFlat = true ∧ arr'.elems = arr.elems ++ [v] := by
  have htot1 : totalRefCount env h a = 1 := by
    have := hbal.live_exact a (.hArr arr) ha; simp only [HeapObj.rc] at this; omega
  have hx_le : 1 ≤ envRefCount a env := by
    have := envLookup_valRefCount_le env x (.vArr a) a hx; simp only [valRefCount, ↓reduceIte] at this; exact this
  have henv1 : envRefCount a env = 1 := by simp only [totalRefCount] at htot1; omega
  have hheap0 : heapChildRefCount h a = 0 := by simp only [totalRefCount] at htot1; omega
  have ha_lt : a < h.nextAddr := hbal.wf.addr_lt ha
  have hne_a_next : a ≠ h.nextAddr := Nat.ne_of_lt ha_lt
  simp only [evalArrPushInPlace, hx, ha]
  split
  · rename_i hlt
    have hchild_eq : ∀ c,
        heapChildRefCount (h.setStore a (some (.hArr { arr with elems := arr.elems ++ [v] }))) c =
        heapChildRefCount h c := by
      intro c
      apply heapChildRefCountAux_set_same_child
      simp [ha, objChildRefCount]
    refine ⟨{
      wf := {
        fresh_ge := fun b hb => by
          have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le ha_lt hb)
          simp [Heap.setStore, hba, hbal.wf.fresh_ge b hb]
        rc_pos := fun b obj hst => by
          simp only [Heap.setStore] at hst
          by_cases hba : b = a
          · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst; simp [HeapObj.rc, huniq]
          · simp only [hba, ↓reduceIte] at hst; exact hbal.wf.rc_pos b obj hst
        arr_cap := fun b arr2 hst => by
          simp only [Heap.setStore] at hst
          by_cases hba : b = a
          · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; cases hst
            simp only [List.length_append, List.length_singleton]; omega
          · simp only [hba, ↓reduceIte] at hst; exact hbal.wf.arr_cap b arr2 hst
      }
      live_exact := fun b obj hst => by
        simp only [totalRefCount, hchild_eq]
        simp only [Heap.setStore] at hst
        by_cases hba : b = a
        · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst
          have horig := hbal.live_exact a (.hArr arr) ha
          simp only [totalRefCount] at horig; simpa [HeapObj.rc] using horig
        · simp only [hba, ↓reduceIte] at hst; exact hbal.live_exact b obj hst
      no_dangling := fun b hst => by
        simp only [totalRefCount, hchild_eq]
        simp only [Heap.setStore] at hst
        by_cases hba : b = a
        · subst b; simp at hst
        · simp only [hba, ↓reduceIte] at hst; exact hbal.no_dangling b hst
    }, ⟨a, { arr with elems := arr.elems ++ [v] }, hx, by simp [Heap.setStore], huniq, hflat, rfl⟩⟩
  · -- Growth reallocation path
    let grown : ArrObj :=
      { rc := 1, metaFlat := true, elems := arr.elems ++ [v], cap := max (arr.elems.length + 1) (2 * arr.cap) }
    let h1 := (h.alloc (.hArr grown)).2
    let h2 := heapDropAddr h1 a
    have hnone_next : h.store h.nextAddr = none := hbal.wf.fresh_ge h.nextAddr (Nat.le_refl _)
    have htot_next0 : totalRefCount env h h.nextAddr = 0 := hbal.no_dangling h.nextAddr hnone_next
    have henv_next0 : envRefCount h.nextAddr env = 0 := by simp only [totalRefCount] at htot_next0; omega
    have hheap_next0 : heapChildRefCount h h.nextAddr = 0 := by simp only [totalRefCount] at htot_next0; omega
    have h1_a : h1.store a = some (.hArr arr) := by simp [h1, Heap.alloc, hne_a_next, ha]
    have h2_eq : ∀ b, h2.store b = if b = a then none else h1.store b := by
      intro b; simp only [h2, heapDropAddr, h1_a, HeapObj.rc, huniq, Nat.le_refl, ↓reduceIte, Heap.setStore]
    have h2_next : h2.nextAddr = h.nextAddr + 1 := by
      simp only [h2, heapDropAddr, h1_a, HeapObj.rc, huniq, Nat.le_refl, ↓reduceIte, Heap.setStore]
      rfl
    have h2_child : ∀ c, heapChildRefCount h2 c = heapChildRefCount h c := by
      intro c
      have hc1 : heapChildRefCount h1 c = heapChildRefCount h c := by
        rw [heapChildRefCount_alloc]; simp [objChildRefCount]
      have hc2 : heapChildRefCount h2 c = heapChildRefCount h1 c := by
        simp only [heapChildRefCount, h2_next]
        have h1n : h1.nextAddr = h.nextAddr + 1 := rfl
        rw [h1n]
        apply heapChildRefCountAux_eq_of_pointwise
        intro b _
        rw [h2_eq b]
        by_cases hba : b = a
        · subst b; simp [h1_a, objChildRefCount]
        · simp [hba]
      omega
    have henv_upd : ∀ c,
        envRefCount c (envUpdate env x (.vArr h.nextAddr)) + valRefCount c (.vArr a) =
        envRefCount c env + valRefCount c (.vArr h.nextAddr) :=
      fun c => envRefCount_update env x (.vArr a) (.vArr h.nextAddr) c hx
    change RcBalanced (envUpdate env x (.vArr h.nextAddr)) h2 ∧
      ∃ a' arr', envLookup (envUpdate env x (.vArr h.nextAddr)) x = some (.vArr a') ∧
        h2.store a' = some (.hArr arr') ∧ arr'.rc = 1 ∧ arr'.metaFlat = true ∧ arr'.elems = arr.elems ++ [v]
    refine ⟨{
      wf := {
        fresh_ge := fun b hb => by
          rw [h2_next] at hb
          rw [h2_eq b]
          have hlt_b : h.nextAddr < b := Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb
          have hba : b ≠ a := Nat.ne_of_gt (Nat.lt_trans ha_lt hlt_b)
          have hbn : b ≠ h.nextAddr := Nat.ne_of_gt hlt_b
          simp [hba, h1, Heap.alloc, hbn, hbal.wf.fresh_ge b (Nat.le_of_lt hlt_b)]
        rc_pos := fun b obj hst => by
          rw [h2_eq b] at hst
          by_cases hba : b = a
          · subst b; simp at hst
          · simp only [hba, ↓reduceIte, h1, Heap.alloc] at hst
            by_cases hbn : b = h.nextAddr
            · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst; simp [grown, HeapObj.rc]
            · simp only [hbn, ↓reduceIte] at hst; exact hbal.wf.rc_pos b obj hst
        arr_cap := fun b arr2 hst => by
          rw [h2_eq b] at hst
          by_cases hba : b = a
          · subst b; simp at hst
          · simp only [hba, ↓reduceIte, h1, Heap.alloc] at hst
            by_cases hbn : b = h.nextAddr
            · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; cases hst
              simp only [grown, List.length_append, List.length_singleton]; omega
            · simp only [hbn, ↓reduceIte] at hst; exact hbal.wf.arr_cap b arr2 hst
      }
      live_exact := fun b obj hst => by
        simp only [totalRefCount, h2_child]
        rw [h2_eq b] at hst
        by_cases hba : b = a
        · subst b; simp at hst
        · simp only [hba, ↓reduceIte, h1, Heap.alloc] at hst
          have hu := henv_upd b
          by_cases hbn : b = h.nextAddr
          · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst
            simp only [valRefCount, hne_a_next, ↓reduceIte] at hu
            simp only [grown, HeapObj.rc]; omega
          · simp only [hbn, ↓reduceIte] at hst
            have horig := hbal.live_exact b obj hst
            simp only [totalRefCount] at horig
            simp only [valRefCount, Ne.symm hba, Ne.symm hbn, ↓reduceIte] at hu
            omega
      no_dangling := fun b hst => by
        simp only [totalRefCount, h2_child]
        rw [h2_eq b] at hst
        have hu := henv_upd b
        by_cases hba : b = a
        · subst b; simp only [valRefCount, ↓reduceIte, Ne.symm hne_a_next] at hu; omega
        · simp only [hba, ↓reduceIte, h1, Heap.alloc] at hst
          by_cases hbn : b = h.nextAddr
          · subst b; simp at hst
          · simp only [hbn, ↓reduceIte] at hst
            have horig := hbal.no_dangling b hst
            simp only [totalRefCount] at horig
            simp only [valRefCount, Ne.symm hba, Ne.symm hbn, ↓reduceIte] at hu
            omega
    }, ⟨h.nextAddr, grown, envLookup_update_eq env x (.vArr h.nextAddr),
        by rw [h2_eq]; simp [Ne.symm hne_a_next, h1, Heap.alloc], rfl, rfl, rfl⟩⟩

/-- Multi-iteration `.push` loop runner (mirrors `inplace_arr_fill_push` / `inplace_arr_push_param`). -/
def runArrPushLoopInPlace (env : Env) (h : Heap) (x : VarId) : List Int → Env × Heap
  | [] => (env, h)
  | v :: rest =>
    let (env1, h1) := evalArrPushInPlace env h x v
    runArrPushLoopInPlace env1 h1 x rest

/-- **Theorem 3.3 (Multi-Iteration Unique Array `.push` Loop Soundness)**:
    Across any sequence of pushed elements `vs`, `runArrPushLoopInPlace` preserves strict
    zero-leak `RcBalanced`, keeps `x` uniquely owned (`rc = 1, metaFlat = true`), and yields
    exact elements `arr.elems ++ vs`! -/
theorem fip_arr_push_loop_sound
    (vs : List Int)
    (env : Env) (h : Heap) (x : VarId) (a : Addr) (arr : ArrObj)
    (hbal : RcBalanced env h)
    (hx : envLookup env x = some (.vArr a))
    (ha : h.store a = some (.hArr arr))
    (huniq : arr.rc = 1)
    (hflat : arr.metaFlat = true) :
    let (envF, hF) := runArrPushLoopInPlace env h x vs
    RcBalanced envF hF ∧
    ∃ aF arrF, envLookup envF x = some (.vArr aF) ∧
      hF.store aF = some (.hArr arrF) ∧
      arrF.rc = 1 ∧ arrF.metaFlat = true ∧ arrF.elems = arr.elems ++ vs := by
  induction vs generalizing env h a arr with
  | nil =>
    exact ⟨hbal, ⟨a, arr, hx, ha, huniq, hflat, by simp⟩⟩
  | cons v rest ih =>
    simp only [runArrPushLoopInPlace]
    have hstep := fip_arr_push_unique_rc_balanced env h x a arr v hbal hx ha huniq hflat
    rcases hstep with ⟨hbal1, a1, arr1, hx1, ha1, huniq1, hflat1, helem1⟩
    have hih := ih (evalArrPushInPlace env h x v).1 (evalArrPushInPlace env h x v).2
      a1 arr1 hbal1 hx1 ha1 huniq1 hflat1
    rcases hih with ⟨hbalF, aF, arrF, hxF, haF, huniqF, hflatF, helemF⟩
    refine ⟨hbalF, ⟨aF, arrF, hxF, haF, huniqF, hflatF, ?_⟩⟩
    rw [helemF, helem1, List.append_assoc]
    rfl

/-! ## 4. Chained `with`-Record Fusion
    Mirrors `ir_opt_with_fuse.zed` and `ir_opt_with_fuse_fip.zed`
    (`wf_box_is_aliased`, `wf_compute_unique_boxes`, `wf_is_safe_unique_diamond_ptr`). -/

/-- A scalar field update `f = v` (where `v` is an unboxed integer or null, matching
    `s1_box_set_scalar` / `Rec with { a = x } with { b = y }`). -/
structure FieldUpdate where
  idx : FieldIdx
  newVal : Val
  deriving DecidableEq, Repr

/-- Pure copy semantics of `r' = r with { idx = newVal }` for a scalar/unboxed `newVal`
    on a box whose slot `idx` holds a scalar/unboxed value (or null).
    (For ref-counted fields, see Section 5 field stealing & writeback!)
    Allocates a fresh copy of `box` with `fields.set idx newVal` and drops old box `p`. -/
def evalBoxWithPure (env : Env) (h : Heap) (r : VarId) (idx : FieldIdx) (newVal : Val) : Env × Heap :=
  match envLookup env r with
  | some (.vBox p) =>
    match h.store p with
    | some (.hBox box) =>
      if idx < box.fields.length then
        let newBox : BoxObj := { rc := 1, fields := box.fields.set idx newVal }
        let (pNew, h1) := h.alloc (.hBox newBox)
        let h2 := heapDropAddr h1 p
        (envUpdate env r (.vBox pNew), h2)
      else
        (env, h)
    | _ => (env, h)
  | _ => (env, h)

/-- FIP statically-unique in-place `with` semantics (`ir_opt_with_fuse_fip.zed`):
    mutates `box.fields[idx] := newVal` directly in-place on unique box `p`, dropping
    the overwritten slot value `oldVal` (no-op for unboxed/null, exact RC drop for ref-counted).
    Zero box allocation, zero `s1_box_set` call, zero `rc == 1` check! -/
def evalBoxWithInPlace (env : Env) (h : Heap) (r : VarId) (idx : FieldIdx) (newVal : Val) : Env × Heap :=
  match envLookup env r with
  | some (.vBox p) =>
    match h.store p with
    | some (.hBox box) =>
      if hlt : idx < box.fields.length then
        let oldVal := box.fields[idx]'hlt
        let updated : BoxObj := { box with fields := box.fields.set idx newVal }
        let h1 := h.setStore p (some (.hBox updated))
        let h2 := heapDropVal h1 oldVal
        (env, h2)
      else
        (env, h)
    | _ => (env, h)
  | _ => (env, h)

/-- Chained `with` runner (pure copy semantics): `((r with { u1 }) with { u2 }) ...`. -/
def runChainedWithPure (env : Env) (h : Heap) (r : VarId) : List FieldUpdate → Env × Heap
  | [] => (env, h)
  | u :: rest =>
    let (env1, h1) := evalBoxWithPure env h r u.idx u.newVal
    runChainedWithPure env1 h1 r rest

/-- Fused chained `with` runner (FIP in-place semantics on a single unique box, zero allocs!). -/
def runChainedWithFused (env : Env) (h : Heap) (r : VarId) : List FieldUpdate → Env × Heap
  | [] => (env, h)
  | u :: rest =>
    let (env1, h1) := evalBoxWithInPlace env h r u.idx u.newVal
    runChainedWithFused env1 h1 r rest

/-- Pure functional semantics of applying a list of field updates to a `List PureVal`. -/
def applyPureUpdates (fs : List PureVal) : List (FieldIdx × PureVal) → List PureVal
  | [] => fs
  | (idx, pv) :: rest =>
    let next := if idx < fs.length then fs.set idx pv else fs
    applyPureUpdates next rest

/-- Value is scalar/unboxed (holds no heap address reference). -/
def Val.isScalar : Val → Bool
  | .vInt _ => true
  | .vNull => true
  | _ => false

theorem valRefCount_zero_of_isScalar (v : Val) (hs : v.isScalar = true) (a : Addr) :
    valRefCount a v = 0 := by
  cases v <;> simp [Val.isScalar] at hs <;> rfl

theorem heapDropVal_of_isScalar (h : Heap) (v : Val) (hs : v.isScalar = true) :
    heapDropVal h v = h := by
  cases v <;> simp [Val.isScalar] at hs <;> rfl

/-- **Theorem 4.1 (Single Unique `with` In-Place Observational Equivalence & RC Balance)**:
    When box `p` has `box.rc = 1`, `idx < box.fields.length`, and the updated slot is scalar
    (`oldVal.isScalar = true`, `newVal.isScalar = true`), `evalBoxWithInPlace` is observationally
    equivalent to `evalBoxWithPure`, preserves `RcBalanced`, allocates ZERO heap objects,
    and preserves `box'.rc = 1`! -/
theorem fip_with_single_sound
    (env : Env) (h : Heap) (r : VarId) (p : Addr) (box : BoxObj) (idx : FieldIdx) (newVal : Val)
    (hbal : RcBalanced env h)
    (hr : envLookup env r = some (.vBox p))
    (hp : h.store p = some (.hBox box))
    (huniq : box.rc = 1)
    (hlt : idx < box.fields.length)
    (hold_sc : (box.fields[idx]'hlt).isScalar = true)
    (hnew_sc : newVal.isScalar = true) :
    let (envI, hI) := evalBoxWithInPlace env h r idx newVal
    let (envP, hP) := evalBoxWithPure env h r idx newVal
    ObsEquiv envI hI envP hP ∧
    RcBalanced envI hI ∧
    envI = env ∧
    hI.nextAddr = h.nextAddr ∧
    hI.store p = some (.hBox { box with fields := box.fields.set idx newVal }) := by
  have htot1 : totalRefCount env h p = 1 := by
    have := hbal.live_exact p (.hBox box) hp; simp only [HeapObj.rc] at this; omega
  have hr_le : 1 ≤ envRefCount p env := by
    have := envLookup_valRefCount_le env r (.vBox p) p hr; simp only [valRefCount, ↓reduceIte] at this; exact this
  have henv1 : envRefCount p env = 1 := by simp only [totalRefCount] at htot1; omega
  have hheap0 : heapChildRefCount h p = 0 := by simp only [totalRefCount] at htot1; omega
  have hp_lt : p < h.nextAddr := hbal.wf.addr_lt hp
  have hne_p_next : p ≠ h.nextAddr := Nat.ne_of_lt hp_lt
  have hne_next_p : h.nextAddr ≠ p := Nat.ne_of_gt hp_lt
  have h_no_heap_ref : ∀ b box2, h.store b = some (.hBox box2) → listRefCount p box2.fields = 0 := by
    intro b box2 hst
    have hblt : b < h.nextAddr := hbal.wf.addr_lt hst
    have hle := heapChildRefCountAux_le_entry h p b (.hBox box2) h.nextAddr hblt hst
    simp only [objChildRefCount] at hle; simp only [heapChildRefCount] at hheap0; omega
  have h_no_heap_ref_next : ∀ b box2, h.store b = some (.hBox box2) → listRefCount h.nextAddr box2.fields = 0 := by
    intro b box2 hst
    have hnone := hbal.wf.fresh_ge h.nextAddr (Nat.le_refl _)
    have htot0 := hbal.no_dangling h.nextAddr hnone
    have hheap_n0 : heapChildRefCount h h.nextAddr = 0 := by simp only [totalRefCount] at htot0; omega
    have hblt : b < h.nextAddr := hbal.wf.addr_lt hst
    have hle := heapChildRefCountAux_le_entry h h.nextAddr b (.hBox box2) h.nextAddr hblt hst
    simp only [objChildRefCount] at hle; simp only [heapChildRefCount] at hheap_n0; omega
  let box' : BoxObj := { box with fields := box.fields.set idx newVal }
  have hdrop_id : heapDropVal (h.setStore p (some (.hBox box'))) (box.fields[idx]'hlt) =
                  h.setStore p (some (.hBox box')) :=
    heapDropVal_of_isScalar _ _ hold_sc
  have hchild_eq : ∀ c, heapChildRefCount (h.setStore p (some (.hBox box'))) c = heapChildRefCount h c := by
    intro c
    apply heapChildRefCountAux_set_same_child
    simp only [hp, objChildRefCount, box']
    have hrc_set := listRefCount_set box.fields idx newVal c hlt
    have ho0 := valRefCount_zero_of_isScalar _ hold_sc c
    have hn0 := valRefCount_zero_of_isScalar _ hnew_sc c
    omega
  dsimp only [box'] at hdrop_id hchild_eq
  simp only [evalBoxWithInPlace, evalBoxWithPure, hr, hp, hlt, ↓reduceDIte, ↓reduceIte]
  rw [hdrop_id]
  refine ⟨?_, ?_, trivial, rfl, by simp [Heap.setStore]⟩
  · -- Observational equivalence
    intro y fuel
    by_cases hyr : y = r
    · subst hyr
      rw [hr, envLookup_update_eq]
      simp only [Option.map]
      congr 1
      cases fuel with
      | zero => rfl
      | succ fuel =>
        simp only [denoteVal, Heap.setStore, ↓reduceIte, heapDropAddr, Heap.alloc,
          hne_p_next, hp, HeapObj.rc, huniq, Nat.le_refl, hne_next_p]
        congr 1
        apply List.map_congr_left
        intro w hw
        have hbox_p0 : listRefCount p box.fields = 0 := h_no_heap_ref p box hp
        have hbox_n0 : listRefCount h.nextAddr box.fields = 0 := h_no_heap_ref_next p box hp
        have hw_p0 : valRefCount p w = 0 := by
          have hrc_set := listRefCount_set box.fields idx newVal p hlt
          have ho0 := valRefCount_zero_of_isScalar _ hold_sc p
          have hn0 := valRefCount_zero_of_isScalar _ hnew_sc p
          have hset0 : listRefCount p (box.fields.set idx newVal) = 0 := by omega
          exact valRefCount_eq_zero_of_listRefCount_zero _ p hset0 w hw
        have hw_n0 : valRefCount h.nextAddr w = 0 := by
          have hrc_set := listRefCount_set box.fields idx newVal h.nextAddr hlt
          have ho0 := valRefCount_zero_of_isScalar _ hold_sc h.nextAddr
          have hn0 := valRefCount_zero_of_isScalar _ hnew_sc h.nextAddr
          have hset0 : listRefCount h.nextAddr (box.fields.set idx newVal) = 0 := by omega
          exact valRefCount_eq_zero_of_listRefCount_zero _ h.nextAddr hset0 w hw
        have h_inpl : denoteVal (h.setStore p (some (.hBox { rc := 1, fields := box.fields.set idx newVal }))) fuel w =
                      denoteVal h fuel w := by
          symm
          apply denoteVal_congr_unused_addr h _ p
          · intro b hbp; simp [Heap.setStore, hbp]
          · exact h_no_heap_ref
          · exact hw_p0
        let newBox : BoxObj := { rc := 1, fields := box.fields.set idx newVal }
        let h1 := (h.alloc (.hBox newBox)).2
        have h_al : denoteVal h1 fuel w = denoteVal h fuel w :=
          denoteVal_alloc_unused env h (.hBox newBox) hbal fuel w hw_n0
        have h_dr : denoteVal (heapDropAddr h1 p) fuel w = denoteVal h1 fuel w := by
          symm
          apply denoteVal_congr_unused_addr h1 (heapDropAddr h1 p) p
          · intro b hbp
            simp only [heapDropAddr, h1, Heap.alloc, hne_p_next, ↓reduceIte, hp, HeapObj.rc,
              huniq, Nat.le_refl, Heap.setStore, hbp]
          · intro b box2 hst
            simp only [h1, Heap.alloc] at hst
            by_cases hbn : b = h.nextAddr
            · subst hbn
              simp only [↓reduceIte, Option.some.injEq, HeapObj.hBox.injEq] at hst
              subst hst
              have hrc_set := listRefCount_set box.fields idx newVal p hlt
              have ho0 := valRefCount_zero_of_isScalar _ hold_sc p
              have hn0 := valRefCount_zero_of_isScalar _ hnew_sc p
              simp only [newBox]; omega
            · simp only [hbn, ↓reduceIte] at hst
              exact h_no_heap_ref b box2 hst
          · exact hw_p0
        have h_dr_eq : heapDropAddr h1 p =
            { store := fun x =>
                if x = p then none
                else if x = h.nextAddr then some (HeapObj.hBox { rc := 1, fields := box.fields.set idx newVal })
                else h.store x,
              nextAddr := h.nextAddr + 1 } := by
          simp only [heapDropAddr, h1, Heap.alloc, hne_p_next, ↓reduceIte, hp, HeapObj.rc,
            huniq, Nat.le_refl, Heap.setStore, newBox]
        rw [← h_dr_eq]
        exact h_inpl.trans (h_al.symm.trans h_dr.symm)
    · -- Any other variable `y ≠ r`
      rw [envLookup_update_ne env r y _ hyr]
      cases hylk : envLookup env y with
      | none => rfl
      | some vy =>
        simp only [Option.map]
        congr 1
        have hvy_p0 : valRefCount p vy = 0 :=
          envLookup_other_valRefCount_zero env r y (.vBox p) vy p hyr hr hylk
            (by simp [valRefCount]) henv1
        have hvy_n0 : valRefCount h.nextAddr vy = 0 := by
          have hnone := hbal.wf.fresh_ge h.nextAddr (Nat.le_refl _)
          have htot0 := hbal.no_dangling h.nextAddr hnone
          have hle := envLookup_valRefCount_le env y vy h.nextAddr hylk
          simp only [totalRefCount] at htot0; omega
        have h_inpl : denoteVal (h.setStore p (some (.hBox { box with fields := box.fields.set idx newVal }))) fuel vy =
                      denoteVal h fuel vy := by
          symm
          apply denoteVal_congr_unused_addr h _ p
          · intro b hbp; simp [Heap.setStore, hbp]
          · exact h_no_heap_ref
          · exact hvy_p0
        let newBox : BoxObj := { rc := 1, fields := box.fields.set idx newVal }
        let h1 := (h.alloc (.hBox newBox)).2
        have h_al : denoteVal h1 fuel vy = denoteVal h fuel vy :=
          denoteVal_alloc_unused env h (.hBox newBox) hbal fuel vy hvy_n0
        have h_dr : denoteVal (heapDropAddr h1 p) fuel vy = denoteVal h1 fuel vy := by
          symm
          apply denoteVal_congr_unused_addr h1 (heapDropAddr h1 p) p
          · intro b hbp
            simp only [heapDropAddr, h1, Heap.alloc, hne_p_next, ↓reduceIte, hp, HeapObj.rc,
              huniq, Nat.le_refl, Heap.setStore, hbp]
          · intro b box2 hst
            simp only [h1, Heap.alloc] at hst
            by_cases hbn : b = h.nextAddr
            · subst hbn
              simp only [↓reduceIte, Option.some.injEq, HeapObj.hBox.injEq] at hst
              subst hst
              have hbox_p0 : listRefCount p box.fields = 0 := h_no_heap_ref p box hp
              have hrc_set := listRefCount_set box.fields idx newVal p hlt
              have ho0 := valRefCount_zero_of_isScalar _ hold_sc p
              have hn0 := valRefCount_zero_of_isScalar _ hnew_sc p
              simp only [newBox]; omega
            · simp only [hbn, ↓reduceIte] at hst
              exact h_no_heap_ref b box2 hst
          · exact hvy_p0
        rw [h_inpl, h_dr, h_al]
  · -- Strict zero-leak RC balance
    exact {
      wf := {
        fresh_ge := fun b hb => by
          have hbp : b ≠ p := Nat.ne_of_gt (Nat.lt_of_lt_of_le hp_lt hb)
          simp [Heap.setStore, hbp, hbal.wf.fresh_ge b hb]
        rc_pos := fun b obj hst => by
          simp only [Heap.setStore] at hst
          by_cases hbp : b = p
          · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst; simp [HeapObj.rc, huniq]
          · simp only [hbp, ↓reduceIte] at hst; exact hbal.wf.rc_pos b obj hst
        arr_cap := fun b arr hst => by
          simp only [Heap.setStore] at hst
          by_cases hbp : b = p
          · subst b; simp at hst
          · simp only [hbp, ↓reduceIte] at hst; exact hbal.wf.arr_cap b arr hst
      }
      live_exact := fun b obj hst => by
        simp only [totalRefCount, hchild_eq]
        simp only [Heap.setStore] at hst
        by_cases hbp : b = p
        · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst
          have horig := hbal.live_exact p (.hBox box) hp
          simp only [totalRefCount] at horig; simpa [HeapObj.rc] using horig
        · simp only [hbp, ↓reduceIte] at hst; exact hbal.live_exact b obj hst
      no_dangling := fun b hst => by
        simp only [totalRefCount, hchild_eq]
        simp only [Heap.setStore] at hst
        by_cases hbp : b = p
        · subst b; simp at hst
        · simp only [hbp, ↓reduceIte] at hst; exact hbal.no_dangling b hst
    }

/-- Pure list-level application of `FieldUpdate`s. -/
def applyValUpdates (fs : List Val) : List FieldUpdate → List Val
  | [] => fs
  | u :: rest =>
    let next := if u.idx < fs.length then fs.set u.idx u.newVal else fs
    applyValUpdates next rest

/-- **Theorem 4.2 (Chained `with`-Record Fusion Soundness — Arbitrary `k`-Step Chain)**:
    Fusing `((r with { f1 = v1 }) with { f2 = v2 }) ... with { fk = vk }` into in-place
    updates on a single unique box `p` (handling BOTH disjoint fields `f1 ≠ f2` AND
    overwritten fields `f1 = f2`, last-write-wins):
    - Allocates ZERO intermediate boxes (`hF.nextAddr = h.nextAddr`),
    - Preserves strict zero-leak `RcBalanced`,
    - Produces exact final fields `applyValUpdates box.fields updates`,
    - Leaves every other variable `y ≠ r` completely untouched! -/
theorem fip_chained_with_fuse_sound
    (updates : List FieldUpdate)
    (env : Env) (h : Heap) (r : VarId) (p : Addr) (box : BoxObj)
    (hbal : RcBalanced env h)
    (hr : envLookup env r = some (.vBox p))
    (hp : h.store p = some (.hBox box))
    (huniq : box.rc = 1)
    (h_all_sc : ∀ u ∈ updates, u.newVal.isScalar = true)
    (h_slots_sc : ∀ u ∈ updates, ∀ (hlt : u.idx < box.fields.length),
      (box.fields[u.idx]'hlt).isScalar = true) :
    let (envF, hF) := runChainedWithFused env h r updates
    RcBalanced envF hF ∧
    envF = env ∧
    hF.nextAddr = h.nextAddr ∧
    hF.store p = some (.hBox { box with fields := applyValUpdates box.fields updates }) := by
  induction updates generalizing h box with
  | nil =>
    exact ⟨hbal, rfl, rfl, hp⟩
  | cons u rest ih =>
    simp only [runChainedWithFused, applyValUpdates]
    by_cases hlt : u.idx < box.fields.length
    · have hu_sc : u.newVal.isScalar = true := h_all_sc u (List.Mem.head rest)
      have hold_sc : (box.fields[u.idx]'hlt).isScalar = true :=
        h_slots_sc u (List.Mem.head rest) hlt
      have hstep := fip_with_single_sound env h r p box u.idx u.newVal hbal hr hp huniq hlt hold_sc hu_sc
      rcases hstep with ⟨_, hbal1, henv1, hnext1, hp1⟩
      have henv1' : (evalBoxWithInPlace env h r u.idx u.newVal).1 = env := henv1
      have hbal1' : RcBalanced env (evalBoxWithInPlace env h r u.idx u.newVal).2 :=
        Eq.subst (motive := fun e => RcBalanced e (evalBoxWithInPlace env h r u.idx u.newVal).2) henv1' hbal1
      have hnext1' : (evalBoxWithInPlace env h r u.idx u.newVal).2.nextAddr = h.nextAddr := hnext1
      have hp1' : (evalBoxWithInPlace env h r u.idx u.newVal).2.store p =
                  some (.hBox { box with fields := box.fields.set u.idx u.newVal }) := hp1
      rw [henv1']
      simp only [hlt, ↓reduceIte]
      have h_slots_sc' : ∀ u2 ∈ rest, ∀ (hlt2 : u2.idx < (box.fields.set u.idx u.newVal).length),
          ((box.fields.set u.idx u.newVal)[u2.idx]'hlt2).isScalar = true := by
        intro u2 hu2 hlt2
        have hlt2' : u2.idx < box.fields.length := by simpa using hlt2
        by_cases heq : u2.idx = u.idx
        · simp only [heq, list_set_getElem box.fields u.idx u.newVal hlt]
          exact hu_sc
        · rw [list_set_getElem_ne box.fields u.idx u2.idx u.newVal hlt2' heq]
          exact h_slots_sc u2 (List.Mem.tail u hu2) hlt2'
      have hih := ih (evalBoxWithInPlace env h r u.idx u.newVal).2
        { box with fields := box.fields.set u.idx u.newVal }
        hbal1' hp1' huniq
        (fun u2 hu2 => h_all_sc u2 (List.Mem.tail u hu2))
        h_slots_sc'
      rcases hih with ⟨hbalF, henvF, hnextF, hpF⟩
      exact ⟨hbalF, henvF, by rw [hnextF, hnext1'], hpF⟩
    · -- OOB field index: no-op
      simp only [evalBoxWithInPlace, hr, hp, hlt, ↓reduceDIte, ↓reduceIte]
      exact ih h box hbal hp huniq
        (fun u2 hu2 => h_all_sc u2 (List.Mem.tail u hu2))
        (fun u2 hu2 => h_slots_sc u2 (List.Mem.tail u hu2))

/-- **Theorem 4.3 (Overwritten Field Last-Write-Wins in Chained `with`-Fusion)**:
    For `(r with { f = v1 }) with { f = v2 }` on the SAME field `f`, the fused update
    produces the exact same fields as a single update `r with { f = v2 }`. -/
theorem fip_chained_with_overwrite_same_field (fs : List Val) (f : FieldIdx) (v1 v2 : Val) :
    applyValUpdates fs [⟨f, v1⟩, ⟨f, v2⟩] = applyValUpdates fs [⟨f, v2⟩] := by
  simp only [applyValUpdates]
  by_cases hlt : f < fs.length
  · simp [hlt]
  · simp [hlt]

/-- **Theorem 4.4 (Disjoint Field Commutativity in Chained `with`-Fusion)**:
    For `(r with { f1 = v1 }) with { f2 = v2 }` with `f1 ≠ f2`, field updates commute. -/
theorem fip_chained_with_disjoint_comm (fs : List Val) (f1 f2 : FieldIdx) (v1 v2 : Val)
    (hne : f1 ≠ f2) :
    applyValUpdates fs [⟨f1, v1⟩, ⟨f2, v2⟩] = applyValUpdates fs [⟨f2, v2⟩, ⟨f1, v1⟩] := by
  simp only [applyValUpdates]
  by_cases h1 : f1 < fs.length <;> by_cases h2 : f2 < fs.length
  · simp [h1, h2, list_set_set_comm fs f1 f2 v1 v2 hne]
  · simp [h1, h2]
  · simp [h1, h2]
  · simp [h1, h2]

/-! ## 5. Field Stealing (`s1_box_take_field`) & Post-Take Zeroed-Slot `s1_rc_drop` Elision
    Mirrors `ir_opt_field_steal_helpers.zed` and `ir_opt_with_fuse_steal.zed`. -/

/-- Inlined unique `s1_box_take_field(p, off)` (`inline_unique_takes` in `ir_opt_with_fuse_steal.zed`):
    Loads `v := box.fields[off]` into fresh local `dst` and stores `Val.vNull` (`0`) into
    `box.fields[off]`. Zero `s1_rc_dup`, zero `s1_rc_drop`! -/
def evalUniqueTakeField (env : Env) (h : Heap) (r dst : VarId) (off : FieldIdx) : Env × Heap :=
  match envLookup env r with
  | some (.vBox p) =>
    match h.store p with
    | some (.hBox box) =>
      if hlt : off < box.fields.length then
        let stolen := box.fields[off]'hlt
        let box' : BoxObj := { box with fields := box.fields.set off .vNull }
        (envUpdate env dst stolen, h.setStore p (some (.hBox box')))
      else
        (env, h)
    | _ => (env, h)
  | _ => (env, h)

/-- Writeback of a stolen local `src` into a zeroed (`vNull`) slot `off` of unique box `r`,
    consuming `src` (removing `src` from `env`, transferring its ownership back into `box.fields[off]`).
    Zero `s1_rc_dup`, zero `s1_rc_drop` (since the slot is `vNull`)! -/
def envRemove (env : Env) (x : VarId) : Env :=
  match env with
  | [] => []
  | (k, v) :: rest => if k = x then rest else (k, v) :: envRemove rest x

theorem envLookup_remove_ne (env : Env) (x y : VarId) (hne : y ≠ x) :
    envLookup (envRemove env x) y = envLookup env y := by
  induction env with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨k, v⟩
    by_cases hkx : k = x
    · subst hkx
      have hky : k ≠ y := Ne.symm hne
      simp [envRemove, envLookup, hky]
    · by_cases hky : k = y
      · subst hky; simp [envRemove, envLookup, hkx]
      · simp [envRemove, envLookup, hkx, hky, ih]

theorem envRefCount_remove (env : Env) (x : VarId) (v : Val) (a : Addr)
    (hx : envLookup env x = some v) :
    envRefCount a (envRemove env x) + valRefCount a v = envRefCount a env := by
  induction env with
  | nil => cases hx
  | cons kv rest ih =>
    rcases kv with ⟨k, u⟩
    by_cases hkx : k = x
    · subst hkx
      simp only [envLookup, ↓reduceIte, Option.some.injEq] at hx
      subst hx
      simp only [envRemove, ↓reduceIte, envRefCount]; omega
    · simp only [envLookup, hkx, ↓reduceIte] at hx
      simp only [envRemove, hkx, ↓reduceIte, envRefCount]
      have hsub := ih hx; omega

def evalWritebackZeroedSlot (env : Env) (h : Heap) (r src : VarId) (off : FieldIdx) : Env × Heap :=
  match envLookup env r, envLookup env src with
  | some (.vBox p), some vNew =>
    match h.store p with
    | some (.hBox box) =>
      if off < box.fields.length then
        let box' : BoxObj := { box with fields := box.fields.set off vNew }
        (envRemove env src, h.setStore p (some (.hBox box')))
      else
        (env, h)
    | _ => (env, h)
  | _, _ => (env, h)

/-- **Theorem 5.1 (Unique Field Stealing Strict Zero-Leak RC Invariant)**:
    Inlining `s1_box_take_field(r, off)` to `dst := load(r, off); store(r, off, 0)` on a
    unique box `p` (`dst` fresh in `env`):
    1. Preserves `RcBalanced` with **ZERO `s1_rc_dup` and ZERO `s1_rc_drop`**!
    2. Transfers ownership of the stolen child `stolen` directly to `dst` without incrementing
       its `rc` (so if `rc(child) == 1`, it STAYS `rc(child) == 1`, unlocking FIP in-place `.push`!).
    3. Zeroes slot `off` of `p` to `Val.vNull`. -/
theorem envRefCount_update_fresh (env : Env) (dst : VarId) (v : Val) (c : Addr)
    (hfresh : envLookup env dst = none) :
    envRefCount c (envUpdate env dst v) = envRefCount c env + valRefCount c v := by
  induction env with
  | nil => simp [envUpdate, envRefCount]
  | cons kv rest ih =>
    rcases kv with ⟨k, u⟩
    by_cases hkd : k = dst
    · subst hkd; simp [envLookup] at hfresh
    · simp only [envLookup, hkd, ↓reduceIte] at hfresh
      simp only [envUpdate, hkd, ↓reduceIte, envRefCount]
      have hsub := ih hfresh; omega

theorem fip_field_steal_rc_invariant
    (env : Env) (h : Heap) (r dst : VarId) (p : Addr) (box : BoxObj) (off : FieldIdx)
    (hbal : RcBalanced env h)
    (hr : envLookup env r = some (.vBox p))
    (hdst_fresh : envLookup env dst = none)
    (hp : h.store p = some (.hBox box))
    (hlt : off < box.fields.length) :
    let (env1, h1) := evalUniqueTakeField env h r dst off
    RcBalanced env1 h1 ∧
    envLookup env1 dst = some (box.fields[off]'hlt) ∧
    h1.store p = some (.hBox { box with fields := box.fields.set off .vNull }) := by
  have hp_lt : p < h.nextAddr := hbal.wf.addr_lt hp
  let stolen := box.fields[off]'hlt
  let box' : BoxObj := { box with fields := box.fields.set off .vNull }
  have henv_add : ∀ c, envRefCount c (envUpdate env dst stolen) = envRefCount c env + valRefCount c stolen :=
    fun c => envRefCount_update_fresh env dst stolen c hdst_fresh
  have hheap_sub : ∀ c,
      heapChildRefCount (h.setStore p (some (.hBox box'))) c + valRefCount c stolen =
      heapChildRefCount h c := by
    intro c
    have hupd := heapChildRefCountAux_update_box h c p (.hBox box) (.hBox box') h.nextAddr hp_lt hp
    have hrc_set := listRefCount_set box.fields off .vNull c hlt
    have hnext_eq : (h.setStore p (some (.hBox box'))).nextAddr = h.nextAddr := rfl
    have hvnull : valRefCount c .vNull = 0 := rfl
    simp only [heapChildRefCount, hnext_eq]
    simp only [objChildRefCount] at hupd
    dsimp only [box', stolen] at hupd hrc_set ⊢
    omega
  have htot_eq : ∀ c,
      totalRefCount (envUpdate env dst stolen) (h.setStore p (some (.hBox box'))) c =
      totalRefCount env h c := by
    intro c
    simp only [totalRefCount]
    have he := henv_add c
    have hh := hheap_sub c
    omega
  simp only [evalUniqueTakeField, hr, hp, hlt, ↓reduceDIte]
  refine ⟨{
    wf := {
      fresh_ge := fun b hb => by
        have hbp : b ≠ p := Nat.ne_of_gt (Nat.lt_of_lt_of_le hp_lt hb)
        simp [Heap.setStore, hbp, hbal.wf.fresh_ge b hb]
      rc_pos := fun b obj hst => by
        simp only [Heap.setStore] at hst
        by_cases hbp : b = p
        · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst
          exact hbal.wf.rc_pos p (.hBox box) hp
        · simp only [hbp, ↓reduceIte] at hst; exact hbal.wf.rc_pos b obj hst
      arr_cap := fun b arr hst => by
        simp only [Heap.setStore] at hst
        by_cases hbp : b = p
        · subst b; simp at hst
        · simp only [hbp, ↓reduceIte] at hst; exact hbal.wf.arr_cap b arr hst
    }
    live_exact := fun b obj hst => by
      rw [htot_eq b]
      simp only [Heap.setStore] at hst
      by_cases hbp : b = p
      · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst
        exact hbal.live_exact p (.hBox box) hp
      · simp only [hbp, ↓reduceIte] at hst; exact hbal.live_exact b obj hst
    no_dangling := fun b hst => by
      rw [htot_eq b]
      simp only [Heap.setStore] at hst
      by_cases hbp : b = p
      · subst b; simp at hst
      · simp only [hbp, ↓reduceIte] at hst; exact hbal.no_dangling b hst
  }, envLookup_update_eq env dst stolen, by simp [Heap.setStore]⟩

/-- **Theorem 5.2 (Writeback into Zeroed Slot Strict Zero-Leak RC Invariant)**:
    Writing a local `src` back into a `Val.vNull` slot `off` of box `p` and consuming `src`
    preserves `RcBalanced` with ZERO `s1_rc_dup` and ZERO `s1_rc_drop`! -/
theorem fip_writeback_zeroed_slot_rc_invariant
    (env : Env) (h : Heap) (r src : VarId) (p : Addr) (box : BoxObj) (off : FieldIdx) (vNew : Val)
    (hbal : RcBalanced env h)
    (hr : envLookup env r = some (.vBox p))
    (hsrc : envLookup env src = some vNew)
    (hp : h.store p = some (.hBox box))
    (hlt : off < box.fields.length)
    (hzero : box.fields[off]'hlt = .vNull) :
    let (env1, h1) := evalWritebackZeroedSlot env h r src off
    RcBalanced env1 h1 ∧
    h1.store p = some (.hBox { box with fields := box.fields.set off vNew }) := by
  have hp_lt : p < h.nextAddr := hbal.wf.addr_lt hp
  let box' : BoxObj := { box with fields := box.fields.set off vNew }
  have htot_eq : ∀ c,
      totalRefCount (envRemove env src) (h.setStore p (some (.hBox box'))) c =
      totalRefCount env h c := by
    intro c
    simp only [totalRefCount]
    have hrem := envRefCount_remove env src vNew c hsrc
    have hupd := heapChildRefCountAux_update_box h c p (.hBox box) (.hBox box') h.nextAddr hp_lt hp
    have hrc_set := listRefCount_set box.fields off vNew c hlt
    rw [hzero] at hrc_set
    have hnext_eq : (h.setStore p (some (.hBox box'))).nextAddr = h.nextAddr := rfl
    have hvnull : valRefCount c .vNull = 0 := rfl
    simp only [heapChildRefCount, hnext_eq]
    simp only [objChildRefCount] at hupd
    dsimp only [box'] at hupd hrc_set ⊢
    omega
  simp only [evalWritebackZeroedSlot, hr, hsrc, hp, hlt, ↓reduceIte]
  refine ⟨{
    wf := {
      fresh_ge := fun b hb => by
        have hbp : b ≠ p := Nat.ne_of_gt (Nat.lt_of_lt_of_le hp_lt hb)
        simp [Heap.setStore, hbp, hbal.wf.fresh_ge b hb]
      rc_pos := fun b obj hst => by
        simp only [Heap.setStore] at hst
        by_cases hbp : b = p
        · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst
          exact hbal.wf.rc_pos p (.hBox box) hp
        · simp only [hbp, ↓reduceIte] at hst; exact hbal.wf.rc_pos b obj hst
      arr_cap := fun b arr hst => by
        simp only [Heap.setStore] at hst
        by_cases hbp : b = p
        · subst b; simp at hst
        · simp only [hbp, ↓reduceIte] at hst; exact hbal.wf.arr_cap b arr hst
    }
    live_exact := fun b obj hst => by
      rw [htot_eq b]
      simp only [Heap.setStore] at hst
      by_cases hbp : b = p
      · subst b; simp only [↓reduceIte, Option.some.injEq] at hst; subst hst
        exact hbal.live_exact p (.hBox box) hp
      · simp only [hbp, ↓reduceIte] at hst; exact hbal.live_exact b obj hst
    no_dangling := fun b hst => by
      rw [htot_eq b]
      simp only [Heap.setStore] at hst
      by_cases hbp : b = p
      · subst b; simp at hst
      · simp only [hbp, ↓reduceIte] at hst; exact hbal.no_dangling b hst
  }, by simp [Heap.setStore]⟩

/-- **Theorem 5.3 (End-to-End Steal + Unique Array `.push` + Writeback Soundness)**:
    Models `unique_field_steal_push`: `r with { xs = r.xs.push(x) }`:
    1. Steal `xs := take_field(r, xsOff)` (zeroing `r.xs := 0`, keeping `rc(xs) == 1`).
    2. Mutate `xs := xs.push(x)` in-place (FIP unique `.push`).
    3. Write `xs` back into zeroed slot `r.xs` (consuming `xs`, zero RC traffic!).
    Proves strict zero-leak `RcBalanced` and exact updated array elements `arr.elems ++ [x]`! -/
def evalStealPushWriteback (env : Env) (h : Heap) (r tmp : VarId) (xsOff : FieldIdx) (x : Int) : Env × Heap :=
  let (env1, h1) := evalUniqueTakeField env h r tmp xsOff
  let (env2, h2) := evalArrPushInPlace env1 h1 tmp x
  evalWritebackZeroedSlot env2 h2 r tmp xsOff

theorem fip_steal_push_writeback_sound
    (env : Env) (h : Heap) (r tmp : VarId) (p a : Addr) (box : BoxObj) (arr : ArrObj)
    (xsOff : FieldIdx) (x : Int)
    (hbal : RcBalanced env h)
    (hne_rt : r ≠ tmp)
    (hr : envLookup env r = some (.vBox p))
    (htmp_fresh : envLookup env tmp = none)
    (hp : h.store p = some (.hBox box))
    (hlt : xsOff < box.fields.length)
    (hslot : box.fields[xsOff]'hlt = .vArr a)
    (ha : h.store a = some (.hArr arr))
    (harr_uniq : arr.rc = 1)
    (harr_flat : arr.metaFlat = true) :
    let (envF, hF) := evalStealPushWriteback env h r tmp xsOff x
    RcBalanced envF hF ∧
    ∃ aF arrF boxF,
      envLookup envF r = some (.vBox p) ∧
      hF.store p = some (.hBox boxF) ∧
      ∃ (h_len : xsOff < boxF.fields.length),
        boxF.fields[xsOff]'h_len = .vArr aF ∧
      hF.store aF = some (.hArr arrF) ∧
      arrF.rc = 1 ∧ arrF.metaFlat = true ∧
      arrF.elems = arr.elems ++ [x] := by
  -- Step 1: Steal field `xsOff` into `tmp`
  have h1 := fip_field_steal_rc_invariant env h r tmp p box xsOff hbal hr htmp_fresh hp hlt
  let e1 := (evalUniqueTakeField env h r tmp xsOff).1
  let hh1 := (evalUniqueTakeField env h r tmp xsOff).2
  have hbal1 : RcBalanced e1 hh1 := h1.1
  have htmp1 : envLookup e1 tmp = some (.vArr a) := by rw [← hslot]; exact h1.2.1
  have hp1 : hh1.store p = some (.hBox { box with fields := box.fields.set xsOff .vNull }) := h1.2.2
  have hne_ap : a ≠ p := by
    intro heq; subst heq; rw [hp] at ha; cases ha
  have ha1 : hh1.store a = some (.hArr arr) := by
    simp only [hh1, evalUniqueTakeField, hr, hp, hlt, ↓reduceDIte, Heap.setStore, hne_ap, ↓reduceIte, ha]
  have hr1 : envLookup e1 r = some (.vBox p) := by
    simp only [e1, evalUniqueTakeField, hr, hp, hlt, ↓reduceDIte]
    rw [envLookup_update_ne env tmp r _ hne_rt, hr]
  -- Step 2: In-place unique array `.push` on `tmp`
  have h2 := fip_arr_push_unique_rc_balanced e1 hh1 tmp a arr x hbal1 htmp1 ha1 harr_uniq harr_flat
  let e2 := (evalArrPushInPlace e1 hh1 tmp x).1
  let hh2 := (evalArrPushInPlace e1 hh1 tmp x).2
  have hbal2 : RcBalanced e2 hh2 := h2.1
  rcases h2.2 with ⟨aF, arrF, htmp2_raw, ha2_raw, huniqF, hflatF, helemF⟩
  have htmp2 : envLookup e2 tmp = some (.vArr aF) := htmp2_raw
  have ha2 : hh2.store aF = some (.hArr arrF) := ha2_raw
  have hr2 : envLookup e2 r = some (.vBox p) := by
    simp only [e2, evalArrPushInPlace, htmp1, ha1]
    split
    · exact hr1
    · rw [envLookup_update_ne e1 tmp r _ hne_rt, hr1]
  have hp2 : hh2.store p = some (.hBox { box with fields := box.fields.set xsOff .vNull }) := by
    have hp_lt1 : p < hh1.nextAddr := hbal1.wf.addr_lt hp1
    have ha_lt1 : a < hh1.nextAddr := hbal1.wf.addr_lt ha1
    have hne_p_next1 : p ≠ hh1.nextAddr := Nat.ne_of_lt hp_lt1
    have hne_a_next1 : a ≠ hh1.nextAddr := Nat.ne_of_lt ha_lt1
    have hne_p_a : p ≠ a := Ne.symm hne_ap
    simp only [hh2, evalArrPushInPlace, htmp1, ha1]
    split
    · simp [Heap.setStore, hne_p_a, hp1]
    · simp only [heapDropAddr, Heap.alloc, hne_a_next1, ↓reduceIte, ha1, HeapObj.rc,
        harr_uniq, Nat.le_refl, Heap.setStore, hne_p_a, hne_p_next1, hp1]
  -- Step 3: Writeback `tmp` into zeroed slot `xsOff` of `p`
  let boxMid : BoxObj := { box with fields := box.fields.set xsOff .vNull }
  have hltMid : xsOff < boxMid.fields.length := by simp [boxMid, hlt]
  have hzeroMid : boxMid.fields[xsOff]'hltMid = .vNull := list_set_getElem box.fields xsOff .vNull hlt
  have h3 := fip_writeback_zeroed_slot_rc_invariant e2 hh2 r tmp p boxMid xsOff (.vArr aF)
    hbal2 hr2 htmp2 hp2 hltMid hzeroMid
  let e3 := (evalWritebackZeroedSlot e2 hh2 r tmp xsOff).1
  let hh3 := (evalWritebackZeroedSlot e2 hh2 r tmp xsOff).2
  have hbal3 : RcBalanced e3 hh3 := h3.1
  have hp3 : hh3.store p = some (.hBox { boxMid with fields := boxMid.fields.set xsOff (.vArr aF) }) := h3.2
  have hltMid' : xsOff < (box.fields.set xsOff .vNull).length := hltMid
  have hr3 : envLookup e3 r = some (.vBox p) := by
    simp only [e3, evalWritebackZeroedSlot, hr2, htmp2, hp2, hltMid', ↓reduceIte]
    rw [envLookup_remove_ne e2 tmp r hne_rt, hr2]
  have hne_aF_p : aF ≠ p := by
    intro heq; subst heq; rw [hp2] at ha2; cases ha2
  have ha3 : hh3.store aF = some (.hArr arrF) := by
    simp only [hh3, evalWritebackZeroedSlot, hr2, htmp2, hp2, hltMid', ↓reduceIte,
      Heap.setStore, hne_aF_p, ha2]
  let boxF : BoxObj := { boxMid with fields := boxMid.fields.set xsOff (.vArr aF) }
  have hlenF : xsOff < boxF.fields.length := by simp [boxF, hltMid]
  refine ⟨hbal3, ⟨aF, arrF, boxF, hr3, hp3, ⟨hlenF,
    list_set_getElem boxMid.fields xsOff (.vArr aF) hltMid, ha3, huniqF, hflatF, helemF⟩⟩⟩

/-! ### 5.4 Post-Take Zeroed-Slot `s1_rc_drop` Elision (`ir_opt_with_fuse_steal.zed`) -/

/-- Intervening IR operations between `take_field(p, fp)` and `s1_rc_drop(load(p, fp))`,
    mirroring `op_clobbers_slot` and `is_other_take_field` in
    `ir_opt_with_fuse_steal.zed` & `ir_opt_field_steal_helpers.zed`. -/
inductive SlotOp where
  | storeField (target : Addr) (off : FieldIdx) (v : Val)
  | takeField (target : Addr) (off : FieldIdx)
  | loadField (target : Addr) (off : FieldIdx)
  | pureScalar
  | escapingCall (target : Addr)
  deriving DecidableEq, Repr

/-- Exact mirror of `op_clobbers_slot(f, tk_s, j, p, fp, off)` in `ir_opt_with_fuse_steal.zed`:
    - `storeField target off v` clobbers `(p, fp)` iff `target = p ∧ off = fp` (or `v = vBox p`).
    - `takeField target f2` does NOT clobber `(p, fp)` when `target = p ∧ f2 ≠ fp`
      (mirroring `is_other_take_field`!).
    - `escapingCall target` clobbers if `target = p`.
    - `loadField` and `pureScalar` never clobber. -/
def opClobbersSlot (p : Addr) (fp : FieldIdx) : SlotOp → Bool
  | .storeField target off v => (v == .vBox p) || (target == p && off == fp)
  | .takeField target f2 => target == p && f2 == fp
  | .loadField _ _ => false
  | .pureScalar => false
  | .escapingCall target => target == p

/-- Exact mirror of `slot_clean_between`: no intervening operation clobbers `(p, fp)`. -/
def slotCleanBetween (p : Addr) (fp : FieldIdx) (ops : List SlotOp) : Bool :=
  ops.all (fun op => !opClobbersSlot p fp op)

/-- Operational semantics of a single `SlotOp` on `(p, fp)`'s box in `Heap`. -/
def stepSlotOp (h : Heap) : SlotOp → Heap
  | .storeField target off v =>
    match h.store target with
    | some (.hBox box) =>
      if off < box.fields.length then
        h.setStore target (some (.hBox { box with fields := box.fields.set off v }))
      else h
    | _ => h
  | .takeField target off =>
    match h.store target with
    | some (.hBox box) =>
      if off < box.fields.length then
        h.setStore target (some (.hBox { box with fields := box.fields.set off .vNull }))
      else h
    | _ => h
  | .loadField _ _ => h
  | .pureScalar => h
  | .escapingCall _ => h

def runSlotOps (h : Heap) : List SlotOp → Heap
  | [] => h
  | op :: rest => runSlotOps (stepSlotOp h op) rest

/-- **Theorem 5.4 (`elide_zeroed_slot_drops` Soundness)**:
    If slot `(p, fp)` currently holds `Val.vNull` (e.g. from a dominating inlined
    `s1_box_take_field(p, fp)`) and `slotCleanBetween p fp ops = true` (which permits
    distinct-offset `takeField p f2` with `f2 ≠ fp` and distinct-offset `storeField p f2 v`),
    then after running `ops`, slot `(p, fp)` STILL holds `Val.vNull`, so
    `heapDropVal hFinal (load(p, fp)) = hFinal` (eliding `s1_rc_drop` is 100% exact!). -/
theorem elide_zeroed_slot_drop_sound
    (ops : List SlotOp) (h : Heap) (p : Addr) (fp : FieldIdx)
    (hclean : slotCleanBetween p fp ops = true)
    (hzero : ∃ box, h.store p = some (.hBox box) ∧
      ∃ (hlt : fp < box.fields.length), box.fields[fp]'hlt = .vNull) :
    let hF := runSlotOps h ops
    ∃ boxF, hF.store p = some (.hBox boxF) ∧
      ∃ (hltF : fp < boxF.fields.length),
        boxF.fields[fp]'hltF = .vNull ∧
        heapDropVal hF (boxF.fields[fp]'hltF) = hF := by
  induction ops generalizing h with
  | nil =>
    rcases hzero with ⟨box, hp, hlt, hz⟩
    exact ⟨box, hp, hlt, hz, by rw [hz]; rfl⟩
  | cons op rest ih =>
    simp only [slotCleanBetween, List.all_cons, Bool.and_eq_true, Bool.not_eq_true'] at hclean
    rcases hclean with ⟨hnoclob, hrest_clean⟩
    simp only [runSlotOps]
    apply ih (stepSlotOp h op) hrest_clean
    rcases hzero with ⟨box, hp, hlt, hz⟩
    cases op with
    | loadField _ _ => exact ⟨box, hp, hlt, hz⟩
    | pureScalar => exact ⟨box, hp, hlt, hz⟩
    | escapingCall target =>
      simp only [opClobbersSlot] at hnoclob
      exact ⟨box, hp, hlt, hz⟩
    | storeField target off v =>
      simp only [opClobbersSlot, Bool.or_eq_false_iff, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnoclob
      rcases hnoclob with ⟨_, hne_or⟩
      simp only [stepSlotOp]
      by_cases htp : target = p
      · subst htp
        have hoff_ne : off ≠ fp := by
          rcases hne_or with h | h
          · exact absurd rfl h
          · exact h
        simp only [hp]
        split
        · rename_i hlt_off
          refine ⟨{ box with fields := box.fields.set off v }, by simp [Heap.setStore],
            by simp [hlt], ?_⟩
          rw [list_set_getElem_ne box.fields off fp v hlt (Ne.symm hoff_ne)]
          exact hz
        · exact ⟨box, hp, hlt, hz⟩
      · cases hst : h.store target with
        | none => exact ⟨box, hp, hlt, hz⟩
        | some obj =>
          cases obj with
          | hArr _ => exact ⟨box, hp, hlt, hz⟩
          | hBox box2 =>
            simp only
            split
            · exact ⟨box, by simp [Heap.setStore, Ne.symm htp, hp], hlt, hz⟩
            · exact ⟨box, hp, hlt, hz⟩
    | takeField target f2 =>
      simp only [opClobbersSlot, Bool.and_eq_false_iff, beq_eq_false_iff_ne] at hnoclob
      simp only [stepSlotOp]
      by_cases htp : target = p
      · subst htp
        have hf2_ne : f2 ≠ fp := by
          rcases hnoclob with h | h
          · exact absurd rfl h
          · exact h
        simp only [hp]
        split
        · refine ⟨{ box with fields := box.fields.set f2 .vNull }, by simp [Heap.setStore],
            by simp [hlt], ?_⟩
          rw [list_set_getElem_ne box.fields f2 fp .vNull hlt (Ne.symm hf2_ne)]
          exact hz
        · exact ⟨box, hp, hlt, hz⟩
      · cases hst : h.store target with
        | none => exact ⟨box, hp, hlt, hz⟩
        | some obj =>
          cases obj with
          | hArr _ => exact ⟨box, hp, hlt, hz⟩
          | hBox box2 =>
            simp only
            split
            · exact ⟨box, by simp [Heap.setStore, Ne.symm htp, hp], hlt, hz⟩
            · exact ⟨box, hp, hlt, hz⟩

/-! ## 6. Pass-Level Guards (`@cryptosafe` & Fail-Closed `ir_validate`)
    Mirrors `optimize_arr_uniq_fn`, `au_sink_self_oob_dups`, `au_opt_push_loops`,
    `optimize_with_fuse_fn`, `wf_inline_unique_takes_and_zero_drops`, `optimize_field_steal_fn`. -/

/-- Abstract IR function model carrying the `@cryptosafe` bit and validation status. -/
structure IrFuncModel where
  id : Nat
  cryptosafe : Bool
  validIr : Bool
  deriving DecidableEq, Repr

/-- Pass execution statistics matching `ArrUniqStats` / `WithFuseStats` / `FieldStealStats`. -/
structure PassResult where
  outFn : IrFuncModel
  fnsSkippedCryptosafe : Nat
  rewrote : Bool
  deriving DecidableEq, Repr

/-- Fail-closed pass wrapper modeling ALL 3 FIP passes:
    1. If `irf.cryptosafe = true`, returns `irf` verbatim with `fnsSkippedCryptosafe = 1`.
    2. Otherwise computes `candidate := transform irf`, checks `irValidate candidate`,
       and falls back to `irf` verbatim if `irValidate` fails! -/
def runFipPass (transform : IrFuncModel → IrFuncModel) (irValidate : IrFuncModel → Bool)
    (irf : IrFuncModel) : PassResult :=
  if irf.cryptosafe then
    { outFn := irf, fnsSkippedCryptosafe := 1, rewrote := false }
  else
    let cand := transform irf
    if irValidate cand then
      { outFn := cand, fnsSkippedCryptosafe := 0, rewrote := true }
    else
      { outFn := irf, fnsSkippedCryptosafe := 0, rewrote := false }

/-- **Theorem 6.1 (`@cryptosafe` Verbatim Identity Guard)**:
    For ANY transform and validator, if `irf.cryptosafe = true`, the pass returns `irf`
    bit-for-bit unchanged with `fnsSkippedCryptosafe = 1` and `rewrote = false`. -/
theorem cryptosafe_pass_identity
    (transform : IrFuncModel → IrFuncModel) (irValidate : IrFuncModel → Bool)
    (irf : IrFuncModel) (hcs : irf.cryptosafe = true) :
    let res := runFipPass transform irValidate irf
    res.outFn = irf ∧ res.fnsSkippedCryptosafe = 1 ∧ res.rewrote = false := by
  simp [runFipPass, hcs]

/-- **Theorem 6.2 (Fail-Closed `ir_validate` Soundness)**:
    If `irf.validIr = true` and `irValidate` only accepts valid IR (`irValidate f = true → f.validIr = true`),
    then the pass ALWAYS outputs valid IR (`res.outFn.validIr = true`), and whenever `irValidate`
    rejects the candidate, `res.outFn = irf` verbatim! -/
theorem fail_closed_ir_validate_sound
    (transform : IrFuncModel → IrFuncModel) (irValidate : IrFuncModel → Bool)
    (hval_sound : ∀ f, irValidate f = true → f.validIr = true)
    (irf : IrFuncModel) (hvalid : irf.validIr = true) :
    (runFipPass transform irValidate irf).outFn.validIr = true ∧
    (irValidate (transform irf) = false → (runFipPass transform irValidate irf).outFn = irf) := by
  constructor
  · simp only [runFipPass]
    split
    · exact hvalid
    · split
      · rename_i hok; exact hval_sound _ hok
      · exact hvalid
  · intro hrej
    simp only [runFipPass]
    split
    · rfl
    · simp [hrej]

/-! ## 7. Negative Counterexample & Rejection Theorems
    Mirrors all 4 RTG negative controls (`neg_alias_set`, `neg_closure_arr`, `neg_alias_with`,
    `cs_guard_fn`) plus 3 boundary edge cases (sliced `metaFlat = false`, clobbered slot drop
    elision, and same-offset double steal). -/

/-- Helper: build a small 1-object heap at address `0`. -/
def singleObjHeap (obj : HeapObj) : Heap :=
  { store := fun a => if a = 0 then some obj else none, nextAddr := 1 }

/-- **CE 1 (`neg_alias_set` — Shared/Aliased Array `.set` Counterexample)**:
    Mirrors `neg_alias_set([7, 8, 9])`:
    `orig = a` (var 1 -> addr 0), `a` (var 0 -> addr 0), so `rc = 2`.
    - Pure copy `b = a.set(0, 99)` gives `orig[0] = 7`, `b[0] = 99` (`7 * 1000 + 99 = 7099`).
    - Unsound in-place reuse overwrites `addr 0` to `[99, 8, 9]`, corrupting `orig[0]` to `99`
      (`99 * 1000 + 99 = 99099 ≠ 7099`)!
    - Proves `¬ ObsEquiv` when `rc = 2` AND proves `rc ≠ 1` (uniqueness precondition rejects it). -/
theorem ce_1_shared_alias_arr_set_unsound :
    let arr : ArrObj := { rc := 2, metaFlat := true, elems := [7, 8, 9], cap := 3 }
    let h := singleObjHeap (.hArr arr)
    let env : Env := [(0, .vArr 0), (1, .vArr 0)]
    let (envI, hI) := evalArrSetInPlace env h 0 0 99
    let (envP, hP) := evalArrSetPure env h 0 0 99
    arr.rc ≠ 1 ∧
    Option.map (denoteVal hP 2) (envLookup envP 1) = some (.pArr [7, 8, 9]) ∧
    Option.map (denoteVal hI 2) (envLookup envI 1) = some (.pArr [99, 8, 9]) ∧
    ¬ ObsEquiv envI hI envP hP := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro hobs
  have h1 := hobs 1 2
  change some (PureVal.pArr [99, 8, 9]) = some (PureVal.pArr [7, 8, 9]) at h1
  cases h1

/-- **CE 2 (`neg_closure_arr` — Escaped Closure-Captured Array Counterexample)**:
    Mirrors `neg_closure_arr([7, 8, 9])`:
    Closure environment box at addr `1` captures `a` (addr `0`), so `heapChildRefCount h 0 = 1`
    and `envRefCount 0 env = 1`, giving `rc = 2`.
    - Pure copy `b = a.set(0, 99)` preserves the closure's captured array `[7, 8, 9]`.
    - Unsound in-place reuse mutates addr `0` to `[99, 8, 9]`, corrupting the closure's capture!
    - Proves `¬ ObsEquiv` on the closure variable `1`! -/
theorem ce_2_closure_captured_arr_unsound :
    let arr : ArrObj := { rc := 2, metaFlat := true, elems := [7, 8, 9], cap := 3 }
    let closureBox : BoxObj := { rc := 1, fields := [.vArr 0] }
    let h : Heap :=
      { store := fun a => if a = 0 then some (.hArr arr) else if a = 1 then some (.hBox closureBox) else none
        nextAddr := 2 }
    let env : Env := [(0, .vArr 0), (1, .vBox 1)]
    let (envI, hI) := evalArrSetInPlace env h 0 0 99
    let (envP, hP) := evalArrSetPure env h 0 0 99
    arr.rc ≠ 1 ∧
    Option.map (denoteVal hP 3) (envLookup envP 1) = some (.pBox [.pArr [7, 8, 9]]) ∧
    Option.map (denoteVal hI 3) (envLookup envI 1) = some (.pBox [.pArr [99, 8, 9]]) ∧
    ¬ ObsEquiv envI hI envP hP := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro hobs
  have h1 := hobs 1 3
  change some (PureVal.pBox [PureVal.pArr [99, 8, 9]]) = some (PureVal.pBox [PureVal.pArr [7, 8, 9]]) at h1
  cases h1

/-- **CE 3 (`neg_alias_with` — Shared/Aliased Record `with`-Fusion Counterexample)**:
    Mirrors `neg_alias_with(Rec(a: 1, b: 2, c: 3), 3, 4)`:
    `r_orig` (var 1 -> box 0) aliases `r` (var 0 -> box 0), so `box.rc = 2`.
    - Pure copy `r1 = r with { a = 3 }` keeps `r_orig = [1, 2, 3]`.
    - Unsound in-place `with` mutates box `0` to `[3, 2, 3]`, corrupting `r_orig.a`!
    - Proves `¬ ObsEquiv` when `box.rc = 2`! -/
theorem ce_3_shared_alias_with_unsound :
    let box : BoxObj := { rc := 2, fields := [.vInt 1, .vInt 2, .vInt 3] }
    let h := singleObjHeap (.hBox box)
    let env : Env := [(0, .vBox 0), (1, .vBox 0)]
    let (envI, hI) := evalBoxWithInPlace env h 0 0 (.vInt 3)
    let (envP, hP) := evalBoxWithPure env h 0 0 (.vInt 3)
    box.rc ≠ 1 ∧
    Option.map (denoteVal hP 2) (envLookup envP 1) = some (.pBox [.pInt 1, .pInt 2, .pInt 3]) ∧
    Option.map (denoteVal hI 2) (envLookup envI 1) = some (.pBox [.pInt 3, .pInt 2, .pInt 3]) ∧
    ¬ ObsEquiv envI hI envP hP := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro hobs
  have h1 := hobs 1 2
  change some (PureVal.pBox [PureVal.pInt 3, PureVal.pInt 2, PureVal.pInt 3]) =
         some (PureVal.pBox [PureVal.pInt 1, PureVal.pInt 2, PureVal.pInt 3]) at h1
  cases h1

/-- **CE 4 (`@cryptosafe cs_guard_fn` Rejection)**:
    Even when a transform would aggressively rewrite the IR (changing `id` from `10` to `99`),
    a `@cryptosafe` function MUST be skipped verbatim (`outFn = irf`, `fnsSkippedCryptosafe = 1`,
    `rewrote = false`). -/
theorem ce_4_cryptosafe_forbids_rewrite :
    let csFn : IrFuncModel := { id := 10, cryptosafe := true, validIr := true }
    let aggressiveOpt : IrFuncModel → IrFuncModel := fun f => { f with id := 99 }
    let alwaysValid : IrFuncModel → Bool := fun _ => true
    let res := runFipPass aggressiveOpt alwaysValid csFn
    res.outFn = csFn ∧ res.outFn.id = 10 ∧ res.fnsSkippedCryptosafe = 1 ∧ res.rewrote = false := by
  decide

/-- **CE 5 (Boundary Edge Case: Sliced Non-Flat Array `metaFlat = false` Rejected)**:
    In `ir_opt_arr_uniq.zed` / `ir_opt_arr_uniq_push.zed`, uniqueness requires BOTH `rc == 1`
    AND `meta == 0` (`metaFlat = true`). A slice view with `rc == 1` on its header but
    `metaFlat = false` shares its backing buffer with a parent array; the static flat-uniqueness
    guard `canInPlaceArr arr := (arr.rc == 1) && arr.metaFlat` MUST reject it! -/
def canInPlaceArr (arr : ArrObj) : Bool :=
  (arr.rc == 1) && arr.metaFlat

theorem ce_5_sliced_nonflat_meta_arr_rejected :
    let slicedArr : ArrObj := { rc := 1, metaFlat := false, elems := [10, 20], cap := 2 }
    slicedArr.rc = 1 ∧ canInPlaceArr slicedArr = false := by
  decide

/-- **CE 6 (Boundary Edge Case: Clobbered Slot `s1_rc_drop` Elision Rejected & Leaks if Bypassed)**:
    If an intervening `storeField p 0 (.vArr 1)` writes a live array `addr 1` into slot `(p, 0)`
    after `takeField p 0`, then `slotCleanBetween p 0 [storeField p 0 (.vArr 1)] = false`,
    AND eliding `heapDropVal` leaves `addr 1` with `rc = 1` instead of dropping it (memory leak!). -/
theorem ce_6_clobbered_slot_drop_elision_rejected :
    let childArr : ArrObj := { rc := 1, metaFlat := true, elems := [42], cap := 1 }
    let box0 : BoxObj := { rc := 1, fields := [.vNull] }
    let h0 : Heap :=
      { store := fun a => if a = 0 then some (.hBox box0) else if a = 1 then some (.hArr childArr) else none
        nextAddr := 2 }
    let ops : List SlotOp := [.storeField 0 0 (.vArr 1)]
    let hAfter := runSlotOps h0 ops
    slotCleanBetween 0 0 ops = false ∧
    (heapDropVal hAfter (.vArr 1)).store 1 = none ∧
    hAfter.store 1 = some (.hArr childArr) := by
  decide

/-- **CE 7 (Boundary Edge Case: Same-Offset Double `take_field` Rejected by `opClobbersSlot`)**:
    In `ir_opt_field_steal_helpers.zed` (`is_other_take_field`) and `ir_opt_with_fuse_steal.zed`
    (`op_clobbers_slot`), a `takeField` on a DIFFERENT offset (`f2 ≠ fp`) is allowed
    (`opClobbersSlot 0 0 (.takeField 0 1) = false`), whereas a `takeField` on the SAME offset
    (`f2 = fp`) is rejected (`opClobbersSlot 0 0 (.takeField 0 0) = true`)! -/
theorem ce_7_same_offset_double_steal_rejected :
    opClobbersSlot 0 0 (.takeField 0 1) = false ∧
    opClobbersSlot 0 0 (.takeField 0 0) = true ∧
    slotCleanBetween 0 0 [.takeField 0 1] = true ∧
    slotCleanBetween 0 0 [.takeField 0 0] = false := by
  decide

/-! ## 8. Master Soundness Composition Theorem & Zero-Trust Axiom Audit -/

/-- **Master Soundness Theorem (`fip_arr_uniq_with_fuse_steal_master_sound`)**:
    Jointly certifies all 6 pillars of Beyond-Perceus FIP statically-unique array `.set`/`.push`
    in-place reuse, OOB `s1_rc_dup` sinking, chained `with`-record fusion, field stealing +
    zeroed-slot `s1_rc_drop` elision, and fail-closed `@cryptosafe`/`ir_validate` gating. -/
theorem fip_arr_uniq_with_fuse_steal_master_sound :
    -- (1) Unique flat array `.set` in-place reuse: obs equiv + zero-leak RC balance + OOB dup sinking
    (∀ env h x a arr idx v,
      RcBalanced env h → envLookup env x = some (.vArr a) →
      h.store a = some (.hArr arr) → arr.rc = 1 → arr.metaFlat = true →
      ObsEquiv (evalArrSetInPlace env h x idx v).1 (evalArrSetInPlace env h x idx v).2
               (evalArrSetPure env h x idx v).1 (evalArrSetPure env h x idx v).2 ∧
      RcBalanced (evalArrSetInPlace env h x idx v).1 (evalArrSetInPlace env h x idx v).2 ∧
      (∀ b, (evalArrSetPreSink env h x idx v).2.store b = (evalArrSetInPlace env h x idx v).2.store b)) ∧
    -- (2) Unique flat array `.push` in-place reuse (both `len < cap` and growth): obs equiv + RC balance
    (∀ env h x a arr v,
      RcBalanced env h → envLookup env x = some (.vArr a) →
      h.store a = some (.hArr arr) → arr.rc = 1 → arr.metaFlat = true →
      ObsEquiv (evalArrPushInPlace env h x v).1 (evalArrPushInPlace env h x v).2
               (evalArrPushPure env h x v).1 (evalArrPushPure env h x v).2 ∧
      RcBalanced (evalArrPushInPlace env h x v).1 (evalArrPushInPlace env h x v).2) ∧
    -- (3) Chained `with`-record fusion on unique box: zero-alloc + RC balance + exact final fields
    (∀ updates env h r p box,
      RcBalanced env h → envLookup env r = some (.vBox p) →
      h.store p = some (.hBox box) → box.rc = 1 →
      (∀ u ∈ updates, u.newVal.isScalar = true) →
      (∀ u ∈ updates, ∀ (hlt : u.idx < box.fields.length), (box.fields[u.idx]'hlt).isScalar = true) →
      RcBalanced (runChainedWithFused env h r updates).1 (runChainedWithFused env h r updates).2 ∧
      (runChainedWithFused env h r updates).2.nextAddr = h.nextAddr ∧
      (runChainedWithFused env h r updates).2.store p =
        some (.hBox { box with fields := applyValUpdates box.fields updates })) ∧
    -- (4) Field steal + unique `.push` + writeback: strict zero-leak RC balance + exact elements
    (∀ env h r tmp p a box arr xsOff x,
      RcBalanced env h → r ≠ tmp → envLookup env r = some (.vBox p) →
      envLookup env tmp = none → h.store p = some (.hBox box) →
      (hlt : xsOff < box.fields.length) → box.fields[xsOff]'hlt = .vArr a →
      h.store a = some (.hArr arr) → arr.rc = 1 → arr.metaFlat = true →
      RcBalanced (evalStealPushWriteback env h r tmp xsOff x).1
                 (evalStealPushWriteback env h r tmp xsOff x).2) ∧
    -- (5) Zeroed-slot `s1_rc_drop` elision under `slotCleanBetween`: exact identity
    (∀ ops h p fp,
      slotCleanBetween p fp ops = true →
      (∃ box, h.store p = some (.hBox box) ∧
        ∃ (hlt : fp < box.fields.length), box.fields[fp]'hlt = .vNull) →
      ∃ boxF, (runSlotOps h ops).store p = some (.hBox boxF) ∧
        ∃ (hltF : fp < boxF.fields.length),
          heapDropVal (runSlotOps h ops) (boxF.fields[fp]'hltF) = runSlotOps h ops) ∧
    -- (6) `@cryptosafe` verbatim preservation & fail-closed `ir_validate`
    (∀ transform irValidate irf,
      irf.cryptosafe = true →
      (runFipPass transform irValidate irf).outFn = irf ∧
      (runFipPass transform irValidate irf).fnsSkippedCryptosafe = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro env h x a arr idx v hbal hx ha huniq hflat
    refine ⟨fip_arr_set_unique_obs_equiv env h x a arr idx v hbal hx ha huniq hflat,
            (fip_arr_set_unique_rc_balanced env h x a arr idx v hbal hx ha huniq hflat).1,
            (au_sink_self_oob_dups_equiv env h x a arr idx v hbal hx ha).2⟩
  · intro env h x a arr v hbal hx ha huniq hflat
    exact ⟨fip_arr_push_unique_obs_equiv env h x a arr v hbal hx ha huniq hflat,
           (fip_arr_push_unique_rc_balanced env h x a arr v hbal hx ha huniq hflat).1⟩
  · intro updates env h r p box hbal hr hp huniq hsc hslots
    have hres := fip_chained_with_fuse_sound updates env h r p box hbal hr hp huniq hsc hslots
    exact ⟨hres.1, hres.2.2.1, hres.2.2.2⟩
  · intro env h r tmp p a box arr xsOff x hbal hne hr hfresh hp hlt hslot ha hu hf
    exact (fip_steal_push_writeback_sound env h r tmp p a box arr xsOff x
      hbal hne hr hfresh hp hlt hslot ha hu hf).1
  · intro ops h p fp hclean hzero
    rcases elide_zeroed_slot_drop_sound ops h p fp hclean hzero with ⟨boxF, hpF, hltF, _, hdropF⟩
    exact ⟨boxF, hpF, hltF, hdropF⟩
  · intro transform irValidate irf hcs
    have hres := cryptosafe_pass_identity transform irValidate irf hcs
    exact ⟨hres.1, hres.2.1⟩

end FipUniqueArrReuseWithFuseStealSound

#print axioms FipUniqueArrReuseWithFuseStealSound.fip_arr_uniq_with_fuse_steal_master_sound
#print axioms FipUniqueArrReuseWithFuseStealSound.fip_arr_set_loop_sound
#print axioms FipUniqueArrReuseWithFuseStealSound.fip_arr_push_loop_sound
#print axioms FipUniqueArrReuseWithFuseStealSound.ce_1_shared_alias_arr_set_unsound
#print axioms FipUniqueArrReuseWithFuseStealSound.ce_2_closure_captured_arr_unsound
#print axioms FipUniqueArrReuseWithFuseStealSound.ce_3_shared_alias_with_unsound
#print axioms FipUniqueArrReuseWithFuseStealSound.ce_4_cryptosafe_forbids_rewrite
#print axioms FipUniqueArrReuseWithFuseStealSound.ce_5_sliced_nonflat_meta_arr_rejected
#print axioms FipUniqueArrReuseWithFuseStealSound.ce_6_clobbered_slot_drop_elision_rejected
#print axioms FipUniqueArrReuseWithFuseStealSound.ce_7_same_offset_double_steal_rejected
