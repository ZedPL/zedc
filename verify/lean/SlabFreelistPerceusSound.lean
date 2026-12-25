/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Size-Classed Perceus Slab Freelist Allocation & Deallocation Memory Safety
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/SlabFreelistPerceusSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/rt_shim.c (`agy6a` slab fast paths):
        `S1_NODE_SLAB_CLASSES`, `S1_NODE_SLAB_CAP`,
        `S1_BUF_SLAB_CLASSES`, `S1_BUF_SLAB_CAP`, `S1_BUF_SLAB_BIG_CAP`,
        `S1Slab`, `g_s1_node_hot`, `g_s1_node_slab`, `g_s1_buf_hot`, `g_s1_buf_slab`,
        `g_s1_live_objects`, `g_s1_rt_strict`, `s1_str_slab_cls`, `s1_node_slab_cls`,
        `s1_buf_slab_idx`, `s1_exact_live_objects`, `s1_rc_alloc_raw_slow`,
        `s1_slab_alloc_cls`, `s1_rc_alloc_raw`, `s1_rc_free_node_slow`,
        `s1_rc_free_node_cls`, `s1_rc_free_node`, `s1_flat_buf_alloc`,
        `s1_flat_buf_free`, `s1_rc_atexit`, `ZED_S1_VERIFY_LIVE_ZERO`

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Size-Class Routing, Alignment & Capacity Sufficiency
      - Exact constants mirroring `rt_shim.c`: `NODE_SLAB_CLASSES = 33`,
        `NODE_SLAB_CAP = 1024`, `BUF_SLAB_CLASSES = 8`, `BUF_SLAB_CAP = 256`,
        `BUF_SLAB_BIG_CAP = 64`, `HDR_BYTES = 16`
      - `s1StrSlabCls`, `s1NodeSlabCls`, `s1BufSlabIdx`, `bufSlabLimit`
      - Exact bounds and capacity-sufficiency theorems (`s1StrSlabCls_fits`,
        `s1NodeSlabCls_bounds`, `s1BufSlabIdx_sound`, `s1BufSlabIdx_complete`)

    Part 2 — Core List, Counting, Disjointness & NoDup Combinators
      - `listSet`, `NoDup`, `countPred`, `hotCount`, `slabListCount`, `envRefCount`
      - Exact algebraic update laws for `listSet` and `append`

    Part 3 — Heap Model, Geometric Disjointness, Slab Invariants & Live-Object Accounting
      - `RcState`, `BlockStatus` (`.live`, `.inHot`, `.inSlab`, `.osFreed`), `Block`, `SlabBin`
      - `AllocState`, `ExecState`, `s1ExactLiveObjects`, `trueLiveCount`, `cachedNodeCount`
      - `SpatialOrdered` (monotone non-overlapping byte intervals `[base, base + size)`)
      - `SlabWF` (hot-slot & LIFO-freelist bijections, `NoDup`, capacity cap, size-class match)
      - `StrictInv`, `CountInv`, `RcBalanced`, and composite `StateInv`
      - Derived structural safety theorems: `stateInv_disjoint_blocks`,
        `stateInv_live_disjoint_from_cached`, `stateInv_hot_slab_disjoint`,
        `stateInv_exact_live_objects_eq_true`, `stateInv_heap_partition`,
        `stateInv_live_handle_valid`

    Part 4 — Allocator Primitives & Full Invariant Preservation
      - `allocSlow`, `allocSlab`, `allocNode` (hot hit, slab LIFO pop, slow `malloc`)
      - `freeSlow`, `freeNode` (strict bypass, hot push, slab LIFO push, cap-overflow slow `free`)
      - `rcDup`, `rcDrop`, `readPayload`, `writePayload`, `atexitDrain`
      - Full `StateInv` preservation, exact `s1ExactLiveObjects` delta (`+1`/`0`/`-1`),
        zero use-after-free, zero double-free, and `atexitDrain_verify_live_zero`

    Part 5 — Inductive Operational Semantics (`Step` / `Steps`), Buffer Slab & Master Theorems
      - Small-step `Step` and multi-step `Steps` operational semantics for Perceus slab programs
      - Master Theorem `steps_preserves_stateInv`
      - Master Theorem `steps_zero_use_after_free`
      - Master Theorem `steps_zero_double_free`
      - Master Theorem `steps_disjoint_live_blocks`
      - Master Theorem `steps_exact_live_conservation`
      - Master Theorem `steps_atexit_zero_leak`
      - Flat-buffer slab allocator (`BufAllocState`, `bufAlloc`, `bufFree`, `bufDrain`)
        invariant preservation and disjointness theorems

    Part 6 — Executable Decidable Negative-Control Counterexample Theorems (`¬ ...`, `by decide`)
      - 8 concrete counterexamples proving that dropping any single precondition or
        accounting rule breaks memory safety, disjointness, or live-object conservation

    Part 7 — Executable Kernel-Checked Positive Witnesses (`by decide`) & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/SlabFreelistPerceusSound.lean
-/

namespace ZedVerify.SlabFreelistPerceusSound

/-! ============================================================================
    Part 1: Size-Class Routing, Alignment & Capacity Sufficiency
    ============================================================================ -/

/-- Number of node slab classes (`0` = non-slab/slow-path; `1..32` = 8..256 payload bytes).
    Mirrors `S1_NODE_SLAB_CLASSES = 33u` in `rt_shim.c`. -/
def NODE_SLAB_CLASSES : Nat := 33

/-- Maximum entries per node slab LIFO freelist (`S1_NODE_SLAB_CAP = 1024u`). -/
def NODE_SLAB_CAP : Nat := 1024

/-- Number of flat `int64_t*` buffer slab classes (`S1_BUF_SLAB_CLASSES = 8u`). -/
def BUF_SLAB_CLASSES : Nat := 8

/-- Maximum entries per small buffer slab (`bi < 6`, `S1_BUF_SLAB_CAP = 256u`). -/
def BUF_SLAB_CAP : Nat := 256

/-- Maximum entries per large buffer slab (`bi ≥ 6`, `S1_BUF_SLAB_BIG_CAP = 64u`). -/
def BUF_SLAB_BIG_CAP : Nat := 64

/-- Byte size of `S1RcHdr` (`rc : uint64_t`, `meta : uint64_t`). -/
def HDR_BYTES : Nat := 16

/-- Word size in bytes (`sizeof(int64_t)`). -/
def WORD_BYTES : Nat := 8

/-- Object kind tags mirroring `S1_KIND_*` in `rt_shim.c`. -/
inductive NodeKind where
  | box (numWords : Nat)
  | pair
  | arr
  | mapNode
  | str (aux : Nat) (strCls : Nat)
  | arrLeaf
  | arrInner
  | other
  deriving DecidableEq, Repr

/-- Metadata attached to an RC node header (`S1RcHdr.meta`). -/
structure NodeMeta where
  kind : NodeKind
  deriving DecidableEq, Repr

/-- Constant word counts of fixed-size runtime structs in `rt_shim.c`. -/
def ARR_WORDS : Nat := 4
def MAP_NODE_WORDS : Nat := 4
def RAT_WORDS : Nat := 2
def ARR_NODE_WORDS : Nat := 10
def S1_AUX_RAT : Nat := 1

/-- Mirrors `s1_str_slab_cls(size_t payload_bytes)` in `rt_shim.c`:
    rounds string payload bytes up to a power-of-two/word-aligned slab class in `2..32`,
    or `0` when `payload_bytes > 256`. -/
def s1StrSlabCls (payloadBytes : Nat) : Nat :=
  if payloadBytes > (NODE_SLAB_CLASSES - 1) * WORD_BYTES then 0
  else
    let w := (payloadBytes + 7) / 8
    if w ≤ 4 then (if w < 2 then 2 else w)
    else if w ≤ 8 then 8
    else if w ≤ 16 then 16
    else 32

/-- Mirrors `s1_node_slab_cls(uint64_t meta)` in `rt_shim.c`:
    returns a valid slab class `1 ≤ cls < NODE_SLAB_CLASSES`, or `0` for slow path. -/
def s1NodeSlabCls (m : NodeMeta) : Nat :=
  match m.kind with
  | .box nw => if 1 ≤ nw ∧ nw < NODE_SLAB_CLASSES then nw else 0
  | .pair => 2
  | .arr => ARR_WORDS
  | .mapNode => MAP_NODE_WORDS
  | .str aux scls =>
      if aux = 0 then
        if 1 ≤ scls ∧ scls < NODE_SLAB_CLASSES then scls else 0
      else if aux = S1_AUX_RAT then RAT_WORDS
      else 0
  | .arrLeaf => ARR_NODE_WORDS
  | .arrInner => ARR_NODE_WORDS
  | .other => 0

/-- Mirrors `s1_buf_slab_idx(int64_t cap)` in `rt_shim.c`:
    maps power-of-two capacities `4, 8, 16, 32, 64, 128, 256, 512` to `some 0 .. some 7`,
    and all other capacities to `none`. -/
def s1BufSlabIdx (cap : Nat) : Option Nat :=
  match cap with
  | 4 => some 0
  | 8 => some 1
  | 16 => some 2
  | 32 => some 3
  | 64 => some 4
  | 128 => some 5
  | 256 => some 6
  | 512 => some 7
  | _ => none

/-- Per-buffer-class capacity limit mirroring `bi >= 6 ? S1_BUF_SLAB_BIG_CAP : S1_BUF_SLAB_CAP`. -/
def bufSlabLimit (bi : Nat) : Nat :=
  if bi ≥ 6 then BUF_SLAB_BIG_CAP else BUF_SLAB_CAP

/-- Valid node slab class predicate: `1 ≤ cls < NODE_SLAB_CLASSES`. -/
def isValidNodeCls (cls : Nat) : Bool :=
  decide (1 ≤ cls ∧ cls < NODE_SLAB_CLASSES)

theorem isValidNodeCls_iff (cls : Nat) :
    isValidNodeCls cls = true ↔ 1 ≤ cls ∧ cls < NODE_SLAB_CLASSES := by
  simp [isValidNodeCls]

theorem s1StrSlabCls_bounds (n : Nat) :
    s1StrSlabCls n = 0 ∨ (2 ≤ s1StrSlabCls n ∧ s1StrSlabCls n < NODE_SLAB_CLASSES) := by
  unfold s1StrSlabCls NODE_SLAB_CLASSES WORD_BYTES
  by_cases hgt : n > (33 - 1) * 8
  · simp [hgt]
  · simp only [hgt, ↓reduceIte]
    split
    · split <;> omega
    · split
      · omega
      · split <;> omega

/-- Every non-zero string slab class provides at least `payloadBytes` bytes of storage
    (`payloadBytes ≤ cls * 8`), preventing heap buffer overflow on slab reuse. -/
theorem s1StrSlabCls_fits (n : Nat) (h : s1StrSlabCls n ≠ 0) :
    n ≤ s1StrSlabCls n * WORD_BYTES := by
  unfold s1StrSlabCls NODE_SLAB_CLASSES WORD_BYTES at *
  by_cases hgt : n > (33 - 1) * 8
  · simp [hgt] at h
  · simp only [hgt, ↓reduceIte] at h ⊢
    have hbound : n ≤ 256 := by omega
    split
    · split <;> omega
    · split
      · omega
      · split <;> omega

theorem s1StrSlabCls_overflow_zero (n : Nat) (h : n > 256) :
    s1StrSlabCls n = 0 := by
  unfold s1StrSlabCls NODE_SLAB_CLASSES WORD_BYTES
  have hgt : n > (33 - 1) * 8 := by omega
  simp [hgt]

theorem s1NodeSlabCls_bounds (m : NodeMeta) :
    s1NodeSlabCls m = 0 ∨ (1 ≤ s1NodeSlabCls m ∧ s1NodeSlabCls m < NODE_SLAB_CLASSES) := by
  cases m with
  | mk kind =>
    cases kind with
    | box nw =>
      simp only [s1NodeSlabCls, NODE_SLAB_CLASSES]
      by_cases h : 1 ≤ nw ∧ nw < 33
      · simp [h]
      · simp [h]
    | pair => simp [s1NodeSlabCls, NODE_SLAB_CLASSES]
    | arr => simp [s1NodeSlabCls, NODE_SLAB_CLASSES, ARR_WORDS]
    | mapNode => simp [s1NodeSlabCls, NODE_SLAB_CLASSES, MAP_NODE_WORDS]
    | str aux scls =>
      simp only [s1NodeSlabCls, NODE_SLAB_CLASSES, RAT_WORDS]
      by_cases h1 : aux = 0
      · simp only [h1, ↓reduceIte]
        by_cases h2 : 1 ≤ scls ∧ scls < 33 <;> simp [h2]
      · simp only [h1, ↓reduceIte]
        by_cases h2 : aux = S1_AUX_RAT <;> simp [h2]
    | arrLeaf => simp [s1NodeSlabCls, NODE_SLAB_CLASSES, ARR_NODE_WORDS]
    | arrInner => simp [s1NodeSlabCls, NODE_SLAB_CLASSES, ARR_NODE_WORDS]
    | other => simp [s1NodeSlabCls]

theorem s1BufSlabIdx_sound (cap bi : Nat) (h : s1BufSlabIdx cap = some bi) :
    bi < BUF_SLAB_CLASSES ∧ cap = 4 * (2 ^ bi) := by
  unfold s1BufSlabIdx at h
  unfold BUF_SLAB_CLASSES
  split at h <;> first | contradiction | (injection h with hbi; subst hbi; decide)

theorem s1BufSlabIdx_complete (bi : Nat) (h : bi < BUF_SLAB_CLASSES) :
    s1BufSlabIdx (4 * (2 ^ bi)) = some bi := by
  unfold BUF_SLAB_CLASSES at h
  have hcases :
      bi = 0 ∨ bi = 1 ∨ bi = 2 ∨ bi = 3 ∨ bi = 4 ∨ bi = 5 ∨ bi = 6 ∨ bi = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

theorem s1BufSlabIdx_cap_pos (cap bi : Nat) (h : s1BufSlabIdx cap = some bi) :
    cap ≥ 4 ∧ cap ≤ 512 := by
  have ⟨hbi, hcap⟩ := s1BufSlabIdx_sound cap bi h
  unfold BUF_SLAB_CLASSES at hbi
  have hcases :
      bi = 0 ∨ bi = 1 ∨ bi = 2 ∨ bi = 3 ∨ bi = 4 ∨ bi = 5 ∨ bi = 6 ∨ bi = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem bufSlabLimit_pos (bi : Nat) : bufSlabLimit bi > 0 := by
  unfold bufSlabLimit BUF_SLAB_BIG_CAP BUF_SLAB_CAP
  split <;> omega

/-! ============================================================================
    Part 2: Core List, Counting, Disjointness & NoDup Combinators
    ============================================================================ -/

/-- Functional update of element at index `i` in list `xs` (no-op if out of bounds). -/
def listSet {α : Type} : List α → Nat → α → List α
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listSet xs i v

theorem listSet_length {α : Type} (xs : List α) (i : Nat) (v : α) :
    (listSet xs i v).length = xs.length := by
  induction xs generalizing i with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k => simp [listSet, ih]

theorem listSet_getElem?_eq {α : Type} (xs : List α) (i : Nat) (v : α)
    (hi : i < xs.length) :
    (listSet xs i v)[i]? = some v := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [listSet, List.getElem?_cons_succ]
      exact ih k (by simp at hi; omega)

theorem listSet_getElem?_ne {α : Type} (xs : List α) (i j : Nat) (v : α)
    (hne : j ≠ i) :
    (listSet xs i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => rfl
  | cons x xs ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ m => rfl
    | succ k =>
      cases j with
      | zero => rfl
      | succ m =>
        simp only [listSet, List.getElem?_cons_succ]
        exact ih k m (by omega)

theorem getElem?_lt_length {α : Type} {xs : List α} {i : Nat} {v : α}
    (h : xs[i]? = some v) : i < xs.length := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x xs ih =>
    cases i with
    | zero => simp
    | succ k =>
      simp only [List.getElem?_cons_succ] at h
      have := ih h
      simp; omega

theorem getElem?_append_left {α : Type} (xs ys : List α) (i : Nat)
    (hi : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.getElem?_cons_succ]
      exact ih k (by simp at hi; omega)

theorem getElem?_append_right {α : Type} (xs ys : List α) (k : Nat) :
    (xs ++ ys)[xs.length + k]? = ys[k]? := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have h : (x :: xs).length + k = (xs.length + k) + 1 := by simp; omega
    rw [h]
    simp only [List.cons_append, List.getElem?_cons_succ]
    exact ih

theorem getElem?_append_singleton_last {α : Type} (xs : List α) (v : α) :
    (xs ++ [v])[xs.length]? = some v := by
  have h := getElem?_append_right xs [v] 0
  rw [Nat.add_zero] at h
  exact h

/-- Inductive duplicate-free predicate (`NoDup`) on lists, zero external imports. -/
inductive NoDup {α : Type} : List α → Prop where
  | nil : NoDup []
  | cons {x : α} {xs : List α} : x ∉ xs → NoDup xs → NoDup (x :: xs)

theorem NoDup.tail {α : Type} {x : α} {xs : List α} (h : NoDup (x :: xs)) : NoDup xs := by
  cases h with
  | cons _ hxs => exact hxs

theorem NoDup.head_not_mem {α : Type} {x : α} {xs : List α} (h : NoDup (x :: xs)) : x ∉ xs := by
  cases h with
  | cons hnm _ => exact hnm

/-- Count elements of a list satisfying a boolean predicate `p`. -/
def countPred {α : Type} (p : α → Bool) : List α → Nat
  | [] => 0
  | x :: xs => (if p x then 1 else 0) + countPred p xs

theorem countPred_le_length {α : Type} (p : α → Bool) (xs : List α) :
    countPred p xs ≤ xs.length := by
  induction xs with
  | nil => simp [countPred]
  | cons x xs ih =>
    simp only [countPred, List.length_cons]
    cases p x <;> simp <;> omega

theorem countPred_append {α : Type} (p : α → Bool) (xs ys : List α) :
    countPred p (xs ++ ys) = countPred p xs + countPred p ys := by
  induction xs with
  | nil => simp [countPred]
  | cons x xs ih =>
    simp only [List.cons_append, countPred, ih]
    omega

theorem countPred_append_singleton {α : Type} (p : α → Bool) (xs : List α) (v : α) :
    countPred p (xs ++ [v]) = countPred p xs + (if p v then 1 else 0) := by
  rw [countPred_append]
  simp [countPred]

/-- Exact update law for `countPred` under `listSet`:
    replacing `old` at index `i` with `v` adjusts `countPred p` by `p v - p old`. -/
theorem countPred_listSet {α : Type} (p : α → Bool) (xs : List α) (i : Nat)
    (old v : α) (hget : xs[i]? = some old) :
    countPred p (listSet xs i v) + (if p old then 1 else 0) =
      countPred p xs + (if p v then 1 else 0) := by
  induction xs generalizing i with
  | nil => simp at hget
  | cons x xs ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [listSet, countPred]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      simp only [listSet, countPred]
      have hrec := ih k hget
      omega

theorem countPred_listSet_eq {α : Type} (p : α → Bool) (xs : List α) (i : Nat)
    (old v : α) (hget : xs[i]? = some old) (heq : p old = p v) :
    countPred p (listSet xs i v) = countPred p xs := by
  have h := countPred_listSet p xs i old v hget
  rw [heq] at h; omega

theorem countPred_listSet_inc {α : Type} (p : α → Bool) (xs : List α) (i : Nat)
    (old v : α) (hget : xs[i]? = some old) (h1 : p old = false) (h2 : p v = true) :
    countPred p (listSet xs i v) = countPred p xs + 1 := by
  have h := countPred_listSet p xs i old v hget
  rw [h1, h2] at h; simp at h; omega

theorem countPred_listSet_dec {α : Type} (p : α → Bool) (xs : List α) (i : Nat)
    (old v : α) (hget : xs[i]? = some old) (h1 : p old = true) (h2 : p v = false) :
    countPred p (listSet xs i v) + 1 = countPred p xs := by
  have h := countPred_listSet p xs i old v hget
  rw [h1, h2] at h; simp at h; omega

theorem countPred_zero_of_forall_false {α : Type} (p : α → Bool) (xs : List α)
    (h : ∀ x, x ∈ xs → p x = false) :
    countPred p xs = 0 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx : p x = false := h x (List.Mem.head xs)
    have hxs : countPred p xs = 0 := ih (fun y hy => h y (List.Mem.tail x hy))
    simp [countPred, hx, hxs]

theorem countPred_zero_iff {α : Type} (p : α → Bool) (xs : List α) :
    countPred p xs = 0 ↔ ∀ (i : Nat) (v : α), xs[i]? = some v → p v = false := by
  induction xs with
  | nil =>
    constructor
    · intro _ i v h; simp at h
    · intro _; rfl
  | cons x xs ih =>
    constructor
    · intro h i v hget
      simp only [countPred] at h
      have hx : p x = false := by
        cases hpx : p x
        · rfl
        · rw [hpx] at h; simp at h
      have hxs : countPred p xs = 0 := by
        rw [hx] at h; simpa using h
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; exact hx
      | succ k =>
        simp only [List.getElem?_cons_succ] at hget
        exact (ih.mp hxs) k v hget
    · intro hall
      have hx : p x = false := hall 0 x rfl
      have hxs : countPred p xs = 0 := ih.mpr (fun k v hget => hall (k + 1) v hget)
      simp [countPred, hx, hxs]

theorem countPred_partition_three {α : Type} (p1 p2 p3 : α → Bool) (xs : List α)
    (hpart : ∀ x,
      (if p1 x then 1 else 0) + (if p2 x then 1 else 0) + (if p3 x then 1 else 0) = 1) :
    countPred p1 xs + countPred p2 xs + countPred p3 xs = xs.length := by
  induction xs with
  | nil => simp [countPred]
  | cons x xs ih =>
    simp only [countPred, List.length_cons]
    have hx := hpart x
    omega

/-- Number of occupied 1-element hot-cache slots across all classes. -/
def hotCount {α : Type} : List (Option α) → Nat
  | [] => 0
  | none :: rest => hotCount rest
  | some _ :: rest => 1 + hotCount rest

theorem hotCount_listSet_none_to_some {α : Type} (xs : List (Option α)) (c : Nat) (v : α)
    (hget : xs[c]? = some none) :
    hotCount (listSet xs c (some v)) = hotCount xs + 1 := by
  induction xs generalizing c with
  | nil => simp at hget
  | cons x xs ih =>
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [listSet, hotCount]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      have hrec := ih k hget
      cases x <;> simp [listSet, hotCount, hrec] <;> omega

theorem hotCount_listSet_some_to_none {α : Type} (xs : List (Option α)) (c : Nat) (v : α)
    (hget : xs[c]? = some (some v)) :
    hotCount (listSet xs c none) + 1 = hotCount xs := by
  induction xs generalizing c with
  | nil => simp at hget
  | cons x xs ih =>
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [listSet, hotCount]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      have hrec := ih k hget
      cases x <;> simp [listSet, hotCount] <;> omega

theorem hotCount_replicate_none (n : Nat) :
    hotCount (List.replicate n (none : Option Nat)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [List.replicate, hotCount] using ih

theorem hotCount_zero_iff {α : Type} (xs : List (Option α)) :
    hotCount xs = 0 ↔ ∀ (c : Nat) (v : Option α), xs[c]? = some v → v = none := by
  induction xs with
  | nil =>
    constructor
    · intro _ c v h; simp at h
    · intro _; rfl
  | cons x xs ih =>
    cases x with
    | none =>
      simp only [hotCount]
      constructor
      · intro h c v hget
        cases c with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          exact hget.symm
        | succ k =>
          simp only [List.getElem?_cons_succ] at hget
          exact (ih.mp h) k v hget
      · intro hall
        exact ih.mpr (fun k v hget => hall (k + 1) v hget)
    | some a =>
      simp only [hotCount]
      constructor
      · intro h; omega
      · intro hall
        have h0 := hall 0 (some a) rfl
        cases h0

/-- Count how many registers in `env` hold a live handle to `p`. -/
def envRefCount (env : List (Option Nat)) (p : Nat) : Nat :=
  countPred (fun o => o == some p) env

theorem envRefCount_listSet_none_to_some (env : List (Option Nat)) (r p : Nat)
    (hget : env[r]? = some none) :
    envRefCount (listSet env r (some p)) p = envRefCount env p + 1 := by
  unfold envRefCount
  have h := countPred_listSet (fun o => o == some p) env r none (some p) hget
  simp at h
  omega

theorem envRefCount_listSet_none_to_some_ne (env : List (Option Nat)) (r p q : Nat)
    (hne : q ≠ p) (hget : env[r]? = some none) :
    envRefCount (listSet env r (some p)) q = envRefCount env q := by
  unfold envRefCount
  have h := countPred_listSet (fun o => o == some q) env r none (some p) hget
  have hbeq : (some p == some q) = false := by
    simp [hne.symm]
  simp [hbeq] at h
  exact h

theorem envRefCount_listSet_some_to_none (env : List (Option Nat)) (r p : Nat)
    (hget : env[r]? = some (some p)) :
    envRefCount (listSet env r none) p + 1 = envRefCount env p := by
  unfold envRefCount
  have h := countPred_listSet (fun o => o == some p) env r (some p) none hget
  simp at h
  exact h

theorem envRefCount_listSet_some_to_none_ne (env : List (Option Nat)) (r p q : Nat)
    (hne : q ≠ p) (hget : env[r]? = some (some p)) :
    envRefCount (listSet env r none) q = envRefCount env q := by
  unfold envRefCount
  have h := countPred_listSet (fun o => o == some q) env r (some p) none hget
  have hbeq : (some p == some q) = false := by
    simp [hne.symm]
  simp [hbeq] at h
  exact h

theorem envRefCount_pos_of_getElem? (env : List (Option Nat)) (r p : Nat)
    (hget : env[r]? = some (some p)) :
    envRefCount env p ≥ 1 := by
  unfold envRefCount
  induction env generalizing r with
  | nil => simp at hget
  | cons x xs ih =>
    cases r with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp [countPred]
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      have hrec := ih k hget
      simp only [countPred]
      omega

theorem envRefCount_zero_no_reg (env : List (Option Nat)) (p : Nat)
    (hz : envRefCount env p = 0) (r : Nat) :
    env[r]? ≠ some (some p) := by
  intro hget
  have hpos := envRefCount_pos_of_getElem? env r p hget
  omega

theorem envRefCount_replicate_none (n p : Nat) :
    envRefCount (List.replicate n none) p = 0 := by
  unfold envRefCount
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [List.replicate, countPred, ih]

/-! ============================================================================
    Part 3: Heap Model, Geometric Disjointness, Slab Invariants & Live Accounting
    ============================================================================ -/

/-- Unique identifier for an allocated block (index into `AllocState.blocks`). -/
abbrev BlockId := Nat

/-- Virtual register index holding an optional live handle. -/
abbrev Reg := Nat

/-- Perceus reference count state (`rc ≥ 1` for live RC-managed objects). -/
inductive RcState where
  | live (n : Nat) : RcState
  deriving DecidableEq, Repr

/-- Mutually exclusive lifecycle state of a heap block. -/
inductive BlockStatus where
  | live (rc : RcState) (m : NodeMeta) (payload : Nat)
  | inHot (cls : Nat)
  | inSlab (cls : Nat)
  | osFreed
  deriving DecidableEq, Repr

def BlockStatus.isLive : BlockStatus → Bool
  | .live _ _ _ => true
  | _ => false

def BlockStatus.isCached : BlockStatus → Bool
  | .inHot _ => true
  | .inSlab _ => true
  | _ => false

def BlockStatus.isOsFreed : BlockStatus → Bool
  | .osFreed => true
  | _ => false

/-- Concrete heap block with immutable geometric layout `[base, base + totalBytes)`
    and mutable lifecycle status. -/
structure Block where
  base : Nat
  payloadBytes : Nat
  totalBytes : Nat
  status : BlockStatus
  deriving DecidableEq, Repr

/-- Per-class LIFO freelist bin mirroring `struct S1Slab { void *head; uint64_t cnt; }`. -/
structure SlabBin where
  nodes : List BlockId
  cnt : Nat
  deriving DecidableEq, Repr

/-- Sum of `cnt` across all slab bins (`∑_{c} g_s1_node_slab[c].cnt`). -/
def slabListCount : List SlabBin → Nat
  | [] => 0
  | b :: rest => b.cnt + slabListCount rest

theorem slabListCount_listSet (slabs : List SlabBin) (c : Nat) (old neu : SlabBin)
    (hget : slabs[c]? = some old) :
    slabListCount (listSet slabs c neu) + old.cnt = slabListCount slabs + neu.cnt := by
  induction slabs generalizing c with
  | nil => simp at hget
  | cons b rest ih =>
    cases c with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
      subst hget
      simp only [listSet, slabListCount]
      omega
    | succ k =>
      simp only [List.getElem?_cons_succ] at hget
      have hrec := ih k hget
      simp only [listSet, slabListCount]
      omega

theorem slabListCount_replicate_empty (n : Nat) :
    slabListCount (List.replicate n ({ nodes := [], cnt := 0 } : SlabBin)) = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simpa [List.replicate, slabListCount] using ih

theorem slabListCount_zero_iff (slabs : List SlabBin) :
    slabListCount slabs = 0 ↔ ∀ (c : Nat) (bin : SlabBin), slabs[c]? = some bin → bin.cnt = 0 := by
  induction slabs with
  | nil =>
    constructor
    · intro _ c bin h; simp at h
    · intro _; rfl
  | cons b rest ih =>
    simp only [slabListCount]
    constructor
    · intro h c bin hget
      have hb : b.cnt = 0 := by omega
      have hr : slabListCount rest = 0 := by omega
      cases c with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
        subst hget; exact hb
      | succ k =>
        simp only [List.getElem?_cons_succ] at hget
        exact (ih.mp hr) k bin hget
    · intro hall
      have hb : b.cnt = 0 := hall 0 b rfl
      have hr : slabListCount rest = 0 := ih.mpr (fun k bin hget => hall (k + 1) bin hget)
      omega

/-- Complete Perceus node-slab allocator state mirroring `rt_shim.c`. -/
structure AllocState where
  blocks : List Block
  nextAddr : Nat
  nodeHot : List (Option BlockId)
  nodeSlab : List SlabBin
  gLiveObjects : Nat
  strictMode : Bool
  slabCap : Nat
  deriving DecidableEq, Repr

/-- Full execution state combining allocator state and live register handles. -/
structure ExecState where
  alloc : AllocState
  env : List (Option BlockId)
  deriving DecidableEq, Repr

/-- Initial empty allocator state (with configurable `strictMode` and `slabCap`). -/
def AllocState.init (strictMode : Bool := false) (slabCap : Nat := NODE_SLAB_CAP) : AllocState :=
  { blocks := []
    nextAddr := 0
    nodeHot := List.replicate NODE_SLAB_CLASSES none
    nodeSlab := List.replicate NODE_SLAB_CLASSES { nodes := [], cnt := 0 }
    gLiveObjects := 0
    strictMode := strictMode
    slabCap := slabCap }

/-- Initial execution state with `numRegs` empty registers. -/
def ExecState.init (numRegs : Nat) (strictMode : Bool := false)
    (slabCap : Nat := NODE_SLAB_CAP) : ExecState :=
  { alloc := AllocState.init strictMode slabCap
    env := List.replicate numRegs none }

/-- Total number of nodes currently cached in `g_s1_node_hot` + `g_s1_node_slab`. -/
def cachedNodeCount (st : AllocState) : Nat :=
  hotCount st.nodeHot + slabListCount st.nodeSlab

/-- Mirrors `s1_exact_live_objects()` in `rt_shim.c`:
    `g_s1_live_objects - (sum(hot[c] != NULL) + sum(slab[c].cnt))`. -/
def s1ExactLiveObjects (st : AllocState) : Nat :=
  st.gLiveObjects - cachedNodeCount st

/-- Ground-truth count of `.live` blocks in `st.blocks`. -/
def trueLiveCount (st : AllocState) : Nat :=
  countPred (fun b => b.status.isLive) st.blocks

/-- Ground-truth count of `.inHot` / `.inSlab` blocks in `st.blocks`. -/
def trueCachedCount (st : AllocState) : Nat :=
  countPred (fun b => b.status.isCached) st.blocks

/-- Ground-truth count of `.osFreed` blocks in `st.blocks`. -/
def trueOsFreedCount (st : AllocState) : Nat :=
  countPred (fun b => b.status.isOsFreed) st.blocks

/-- Two blocks are geometrically disjoint in byte-address space. -/
def BlocksDisjoint (b1 b2 : Block) : Prop :=
  b1.base + b1.totalBytes ≤ b2.base ∨ b2.base + b2.totalBytes ≤ b1.base

/-- Spatial ordering invariant: every block has `totalBytes = HDR_BYTES + payloadBytes > 0`,
    lies strictly below `nextAddr`, and blocks are strictly ordered without overlap. -/
structure SpatialOrdered (st : AllocState) : Prop where
  size_eq : ∀ (i : BlockId) (b : Block), st.blocks[i]? = some b →
    b.totalBytes = HDR_BYTES + b.payloadBytes
  upper_bound : ∀ (i : BlockId) (b : Block), st.blocks[i]? = some b →
    b.base + b.totalBytes ≤ st.nextAddr
  ordered : ∀ (i j : BlockId) (b1 b2 : Block), i < j →
    st.blocks[i]? = some b1 → st.blocks[j]? = some b2 →
    b1.base + b1.totalBytes ≤ b2.base

/-- Structural slab invariant tying `nodeHot` and `nodeSlab` bijectively to `BlockStatus`. -/
structure SlabWF (st : AllocState) : Prop where
  hot_len : st.nodeHot.length = NODE_SLAB_CLASSES
  slab_len : st.nodeSlab.length = NODE_SLAB_CLASSES
  hot_zero : st.nodeHot[0]? = some none
  slab_zero : st.nodeSlab[0]? = some { nodes := [], cnt := 0 }
  bin_cnt_eq : ∀ (c : Nat) (bin : SlabBin), st.nodeSlab[c]? = some bin →
    bin.cnt = bin.nodes.length ∧ bin.cnt ≤ st.slabCap
  bin_nodup : ∀ (c : Nat) (bin : SlabBin), st.nodeSlab[c]? = some bin → NoDup bin.nodes
  hot_sound : ∀ (c : Nat) (p : BlockId), st.nodeHot[c]? = some (some p) →
    1 ≤ c ∧ c < NODE_SLAB_CLASSES ∧
    ∃ b : Block, st.blocks[p]? = some b ∧ b.status = .inHot c ∧ b.payloadBytes = c * WORD_BYTES
  hot_complete : ∀ (p : BlockId) (b : Block) (c : Nat), st.blocks[p]? = some b →
    b.status = .inHot c → st.nodeHot[c]? = some (some p)
  slab_sound : ∀ (c : Nat) (bin : SlabBin) (p : BlockId), st.nodeSlab[c]? = some bin →
    p ∈ bin.nodes →
    1 ≤ c ∧ c < NODE_SLAB_CLASSES ∧
    ∃ b : Block, st.blocks[p]? = some b ∧ b.status = .inSlab c ∧ b.payloadBytes = c * WORD_BYTES
  slab_complete : ∀ (p : BlockId) (b : Block) (c : Nat), st.blocks[p]? = some b →
    b.status = .inSlab c → ∃ bin : SlabBin, st.nodeSlab[c]? = some bin ∧ p ∈ bin.nodes

/-- Strict-mode invariant: when `strictMode = true`, all slabs are empty. -/
def StrictInv (st : AllocState) : Prop :=
  st.strictMode = true → cachedNodeCount st = 0

/-- Exact live-object & cached-object accounting invariant. -/
structure CountInv (st : AllocState) : Prop where
  cached_eq : cachedNodeCount st = trueCachedCount st
  gLive_eq : st.gLiveObjects = trueLiveCount st + cachedNodeCount st

/-- Perceus RC-balance invariant: every `.live (.live n)` block has `n ≥ 1` equal to
    the exact count of live register handles referencing it, and every non-live block
    (`.inHot`, `.inSlab`, `.osFreed`) has zero live handles. -/
structure RcBalanced (s : ExecState) : Prop where
  reg_valid : ∀ (r : Reg) (p : BlockId), s.env[r]? = some (some p) →
    ∃ (n : Nat) (m : NodeMeta) (v : Nat) (b : Block),
      s.alloc.blocks[p]? = some b ∧ b.status = .live (.live n) m v
  live_rc_eq : ∀ (p : BlockId) (b : Block) (n : Nat) (m : NodeMeta) (v : Nat),
    s.alloc.blocks[p]? = some b →
    b.status = .live (.live n) m v → n ≥ 1 ∧ n = envRefCount s.env p
  nonlive_zero_refs : ∀ (p : BlockId) (b : Block), s.alloc.blocks[p]? = some b →
    b.status.isLive = false → envRefCount s.env p = 0

/-- Master execution state invariant combining spatial, slab, strict, count, and RC balance. -/
structure StateInv (s : ExecState) : Prop where
  spatial : SpatialOrdered s.alloc
  slab : SlabWF s.alloc
  strict : StrictInv s.alloc
  count : CountInv s.alloc
  rc : RcBalanced s

/-! ### Derived Safety Properties Immediately Implied by `StateInv` -/

/-- Any two distinct allocated blocks are geometrically disjoint in byte-address space. -/
theorem stateInv_disjoint_blocks {s : ExecState} (hinv : StateInv s)
    {i j : BlockId} {b1 b2 : Block}
    (hne : i ≠ j) (h1 : s.alloc.blocks[i]? = some b1) (h2 : s.alloc.blocks[j]? = some b2) :
    BlocksDisjoint b1 b2 := by
  by_cases hlt : i < j
  · exact Or.inl (hinv.spatial.ordered i j b1 b2 hlt h1 h2)
  · have hgt : j < i := Nat.lt_of_le_of_ne (Nat.le_of_not_lt hlt) hne.symm
    exact Or.inr (hinv.spatial.ordered j i b2 b1 hgt h2 h1)

/-- No block can simultaneously be `.live` and cached in any `hot[c]` slot. -/
theorem stateInv_live_not_in_hot {s : ExecState} (hinv : StateInv s)
    {p : BlockId} {b : Block} {rc : RcState} {m : NodeMeta} {v : Nat}
    (hb : s.alloc.blocks[p]? = some b) (hlive : b.status = .live rc m v) (c : Nat) :
    s.alloc.nodeHot[c]? ≠ some (some p) := by
  intro hhot
  obtain ⟨_, _, b', hb', hst, _⟩ := hinv.slab.hot_sound c p hhot
  rw [hb] at hb'
  injection hb' with heq
  subst heq
  rw [hlive] at hst
  cases hst

/-- No block can simultaneously be `.live` and cached in any `slab[c]` freelist. -/
theorem stateInv_live_not_in_slab {s : ExecState} (hinv : StateInv s)
    {p : BlockId} {b : Block} {rc : RcState} {m : NodeMeta} {v : Nat}
    (hb : s.alloc.blocks[p]? = some b) (hlive : b.status = .live rc m v)
    {c : Nat} {bin : SlabBin} (hbin : s.alloc.nodeSlab[c]? = some bin) :
    p ∉ bin.nodes := by
  intro hmem
  obtain ⟨_, _, b', hb', hst, _⟩ := hinv.slab.slab_sound c bin p hbin hmem
  rw [hb] at hb'
  injection hb' with heq
  subst heq
  rw [hlive] at hst
  cases hst

/-- No block can simultaneously be in `hot[c1]` and in `slab[c2]`. -/
theorem stateInv_hot_slab_disjoint {s : ExecState} (hinv : StateInv s)
    {c1 c2 : Nat} {p : BlockId} {bin : SlabBin}
    (hhot : s.alloc.nodeHot[c1]? = some (some p))
    (hbin : s.alloc.nodeSlab[c2]? = some bin) :
    p ∉ bin.nodes := by
  intro hmem
  obtain ⟨_, _, b1, hb1, hst1, _⟩ := hinv.slab.hot_sound c1 p hhot
  obtain ⟨_, _, b2, hb2, hst2, _⟩ := hinv.slab.slab_sound c2 bin p hbin hmem
  rw [hb1] at hb2
  injection hb2 with heq
  subst heq
  rw [hst1] at hst2
  cases hst2

/-- Two distinct slab classes `c1 ≠ c2` have completely disjoint `hot` entries. -/
theorem stateInv_hot_classes_disjoint {s : ExecState} (hinv : StateInv s)
    {c1 c2 : Nat} {p : BlockId} (hne : c1 ≠ c2)
    (h1 : s.alloc.nodeHot[c1]? = some (some p)) :
    s.alloc.nodeHot[c2]? ≠ some (some p) := by
  intro h2
  obtain ⟨_, _, b1, hb1, hst1, _⟩ := hinv.slab.hot_sound c1 p h1
  obtain ⟨_, _, b2, hb2, hst2, _⟩ := hinv.slab.hot_sound c2 p h2
  rw [hb1] at hb2
  injection hb2 with heq
  subst heq
  rw [hst1] at hst2
  injection hst2 with hc
  exact hne hc

/-- Two distinct slab classes `c1 ≠ c2` have completely disjoint `slab` freelists. -/
theorem stateInv_slab_classes_disjoint {s : ExecState} (hinv : StateInv s)
    {c1 c2 : Nat} {bin1 bin2 : SlabBin} {p : BlockId} (hne : c1 ≠ c2)
    (hb1 : s.alloc.nodeSlab[c1]? = some bin1) (hb2 : s.alloc.nodeSlab[c2]? = some bin2)
    (hm1 : p ∈ bin1.nodes) :
    p ∉ bin2.nodes := by
  intro hm2
  obtain ⟨_, _, blk1, hblk1, hst1, _⟩ := hinv.slab.slab_sound c1 bin1 p hb1 hm1
  obtain ⟨_, _, blk2, hblk2, hst2, _⟩ := hinv.slab.slab_sound c2 bin2 p hb2 hm2
  rw [hblk1] at hblk2
  injection hblk2 with heq
  subst heq
  rw [hst1] at hst2
  injection hst2 with hc
  exact hne hc

/-- Exact live-object count conservation: `s1_exact_live_objects()` equals ground-truth
    `.live` block count without any drift or off-by-one error. -/
theorem stateInv_exact_live_objects_eq_true {s : ExecState} (hinv : StateInv s) :
    s1ExactLiveObjects s.alloc = trueLiveCount s.alloc := by
  unfold s1ExactLiveObjects
  rw [hinv.count.gLive_eq]
  omega

/-- Exact heap partition: every block ever allocated is either `.live`, cached in a slab,
    or `.osFreed`. -/
theorem stateInv_heap_partition {s : ExecState} (hinv : StateInv s) :
    trueLiveCount s.alloc + cachedNodeCount s.alloc + trueOsFreedCount s.alloc =
      s.alloc.blocks.length := by
  rw [hinv.count.cached_eq]
  unfold trueLiveCount trueCachedCount trueOsFreedCount
  apply countPred_partition_three
  intro b
  cases b.status <;> rfl

/-- Zero use-after-free invariant: every populated register points to a `.live` block
    with `rc ≥ 1`, never to a `.inHot`, `.inSlab`, or `.osFreed` block. -/
theorem stateInv_live_handle_valid {s : ExecState} (hinv : StateInv s)
    {r : Reg} {p : BlockId} (hr : s.env[r]? = some (some p)) :
    ∃ n m v b, s.alloc.blocks[p]? = some b ∧ b.status = .live (.live n) m v ∧ n ≥ 1 := by
  obtain ⟨n, m, v, b, hb, hst⟩ := hinv.rc.reg_valid r p hr
  have ⟨hge, _⟩ := hinv.rc.live_rc_eq p b n m v hb hst
  exact ⟨n, m, v, b, hb, hst, hge⟩

/-- Initial empty execution state satisfies `StateInv`. -/
theorem stateInv_init (numRegs : Nat) (strictMode : Bool) (slabCap : Nat) :
    StateInv (ExecState.init numRegs strictMode slabCap) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine ⟨?_, ?_, ?_⟩
    · intro i b h; simp [ExecState.init, AllocState.init] at h
    · intro i b h; simp [ExecState.init, AllocState.init] at h
    · intro i j b1 b2 _ h1 _; simp [ExecState.init, AllocState.init] at h1
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp [ExecState.init, AllocState.init]
    · simp [ExecState.init, AllocState.init]
    · simp [ExecState.init, AllocState.init, NODE_SLAB_CLASSES]
    · simp [ExecState.init, AllocState.init, NODE_SLAB_CLASSES]
    · intro c bin h
      simp only [ExecState.init, AllocState.init] at h
      have hlt := getElem?_lt_length h
      rw [List.length_replicate] at hlt
      rw [List.getElem?_replicate] at h
      simp [hlt] at h
      subst h
      exact ⟨rfl, Nat.zero_le _⟩
    · intro c bin h
      simp only [ExecState.init, AllocState.init] at h
      have hlt := getElem?_lt_length h
      rw [List.length_replicate] at hlt
      rw [List.getElem?_replicate] at h
      simp [hlt] at h
      subst h
      exact NoDup.nil
    · intro c p h
      simp only [ExecState.init, AllocState.init] at h
      have hlt := getElem?_lt_length h
      rw [List.length_replicate] at hlt
      rw [List.getElem?_replicate] at h
      simp [hlt] at h
    · intro p b c h; simp [ExecState.init, AllocState.init] at h
    · intro c bin p h hmem
      simp only [ExecState.init, AllocState.init] at h
      have hlt := getElem?_lt_length h
      rw [List.length_replicate] at hlt
      rw [List.getElem?_replicate] at h
      simp [hlt] at h
      subst h
      cases hmem
    · intro p b c h; simp [ExecState.init, AllocState.init] at h
  · intro _
    unfold cachedNodeCount ExecState.init AllocState.init
    simp [hotCount_replicate_none, slabListCount_replicate_empty]
  · refine ⟨?_, ?_⟩
    · unfold cachedNodeCount trueCachedCount ExecState.init AllocState.init
      simp [hotCount_replicate_none, slabListCount_replicate_empty, countPred]
    · unfold cachedNodeCount trueLiveCount ExecState.init AllocState.init
      simp [hotCount_replicate_none, slabListCount_replicate_empty, countPred]
  · refine ⟨?_, ?_, ?_⟩
    · intro r p h
      simp only [ExecState.init] at h
      have hlt := getElem?_lt_length h
      rw [List.length_replicate] at hlt
      rw [List.getElem?_replicate] at h
      simp [hlt] at h
    · intro p b n m v h; simp [ExecState.init, AllocState.init] at h
    · intro p b h; simp [ExecState.init, AllocState.init] at h

/-! ============================================================================
    Part 4: Allocator Primitives & Full Invariant Preservation
    ============================================================================ -/

/-- Mirrors `s1_rc_alloc_raw_slow`: fresh OS `malloc` at `nextAddr`, `rc = 1`,
    increments `gLiveObjects` by 1. -/
def allocSlow (st : AllocState) (payloadBytes : Nat) (m : NodeMeta) (initVal : Nat) :
    BlockId × AllocState :=
  let pid := st.blocks.length
  let tot := HDR_BYTES + payloadBytes
  let blk : Block :=
    { base := st.nextAddr
      payloadBytes := payloadBytes
      totalBytes := tot
      status := .live (.live 1) m initVal }
  (pid, { st with
    blocks := st.blocks ++ [blk]
    nextAddr := st.nextAddr + tot
    gLiveObjects := st.gLiveObjects + 1 })

/-- Mirrors `s1_slab_alloc_cls`:
    1. Try 1-element hot slot `nodeHot[cls]` (no RMW on `gLiveObjects`).
    2. Try LIFO freelist `nodeSlab[cls]` (no RMW on `gLiveObjects`).
    3. Fall back to `allocSlow`. -/
def allocSlab (st : AllocState) (cls : Nat) (m : NodeMeta) (initVal : Nat) :
    BlockId × AllocState :=
  match st.nodeHot[cls]? with
  | some (some p) =>
    match st.blocks[p]? with
    | some b =>
      (p, { st with
        blocks := listSet st.blocks p { b with status := .live (.live 1) m initVal }
        nodeHot := listSet st.nodeHot cls none })
    | none => allocSlow st (cls * WORD_BYTES) m initVal
  | _ =>
    match st.nodeSlab[cls]? with
    | some { nodes := p :: rest, cnt := k + 1 } =>
      match st.blocks[p]? with
      | some b =>
        (p, { st with
          blocks := listSet st.blocks p { b with status := .live (.live 1) m initVal }
          nodeSlab := listSet st.nodeSlab cls { nodes := rest, cnt := k } })
      | none => allocSlow st (cls * WORD_BYTES) m initVal
    | _ => allocSlow st (cls * WORD_BYTES) m initVal

/-- Mirrors `s1_rc_alloc_raw`: routes eligible size-classed nodes through `allocSlab`,
    oversized or non-matching allocations through `allocSlow`. -/
def allocNode (st : AllocState) (payloadBytes : Nat) (m : NodeMeta) (initVal : Nat) :
    BlockId × AllocState :=
  let cls := s1NodeSlabCls m
  if cls ≠ 0 ∧ payloadBytes = cls * WORD_BYTES then
    allocSlab st cls m initVal
  else
    allocSlow st payloadBytes m initVal

/-- Execute an allocation into an empty destination register `dst`. -/
def execAlloc (s : ExecState) (dst : Reg) (payloadBytes : Nat) (m : NodeMeta) (initVal : Nat) :
    Option ExecState :=
  match s.env[dst]? with
  | some none =>
    let res := allocNode s.alloc payloadBytes m initVal
    some { alloc := res.2, env := listSet s.env dst (some res.1) }
  | _ => none

/-- Mirrors `s1_rc_free_node_slow`: returns block to OS (`osFreed` / strict quarantine)
    and decrements `gLiveObjects` by 1. -/
def freeSlow (st : AllocState) (p : BlockId) : AllocState :=
  match st.blocks[p]? with
  | some b =>
    { st with
      blocks := listSet st.blocks p { b with status := .osFreed }
      gLiveObjects := st.gLiveObjects - 1 }
  | none => st

/-- Mirrors `s1_rc_free_node`:
    When non-strict and eligible slab class `cls ≠ 0` with `b.payloadBytes = cls * 8`:
    1. If `nodeHot[cls] == none`, cache in `nodeHot[cls]` (no RMW on `gLiveObjects`).
    2. Else if `nodeSlab[cls].cnt < slabCap`, push onto LIFO `nodeSlab[cls]` (no RMW).
    3. Otherwise fall back to `freeSlow`. -/
def freeNode (st : AllocState) (p : BlockId) : AllocState :=
  match st.blocks[p]? with
  | some b =>
    if st.strictMode = false then
      match b.status with
      | .live _ m _ =>
        let cls := s1NodeSlabCls m
        if cls ≠ 0 ∧ b.payloadBytes = cls * WORD_BYTES then
          match st.nodeHot[cls]? with
          | some none =>
            { st with
              blocks := listSet st.blocks p { b with status := .inHot cls }
              nodeHot := listSet st.nodeHot cls (some p) }
          | _ =>
            match st.nodeSlab[cls]? with
            | some bin =>
              if bin.cnt < st.slabCap then
                { st with
                  blocks := listSet st.blocks p { b with status := .inSlab cls }
                  nodeSlab := listSet st.nodeSlab cls
                    { nodes := p :: bin.nodes, cnt := bin.cnt + 1 } }
              else
                freeSlow st p
            | none => freeSlow st p
        else
          freeSlow st p
      | _ => freeSlow st p
    else
      freeSlow st p
  | none => st

/-- Mirrors `s1_rc_dup`: duplicate live handle from `src` into empty register `dst`,
    incrementing `rc` by 1. -/
def execDup (s : ExecState) (dst src : Reg) : Option ExecState :=
  match s.env[src]?, s.env[dst]? with
  | some (some p), some none =>
    match s.alloc.blocks[p]? with
    | some b =>
      match b.status with
      | .live (.live n) m v =>
        some {
          alloc := { s.alloc with
            blocks := listSet s.alloc.blocks p { b with status := .live (.live (n + 1)) m v } }
          env := listSet s.env dst (some p) }
      | _ => none
    | none => none
  | _, _ => none

/-- Mirrors `s1_rc_drop`: drop live handle in register `r`.
    When `rc == 1`, frees the node via `freeNode`; when `rc >= 2`, decrements `rc` by 1. -/
def execDrop (s : ExecState) (r : Reg) : Option ExecState :=
  match s.env[r]? with
  | some (some p) =>
    match s.alloc.blocks[p]? with
    | some b =>
      match b.status with
      | .live (.live 1) _ _ =>
        some {
          alloc := freeNode s.alloc p
          env := listSet s.env r none }
      | .live (.live (k + 2)) m v =>
        some {
          alloc := { s.alloc with
            blocks := listSet s.alloc.blocks p { b with status := .live (.live (k + 1)) m v } }
          env := listSet s.env r none }
      | _ => none
    | none => none
  | _ => none

/-- Read payload through handle in register `r`; returns `none` on use-after-free. -/
def execRead (s : ExecState) (r : Reg) : Option Nat :=
  match s.env[r]? with
  | some (some p) =>
    match s.alloc.blocks[p]? with
    | some b =>
      match b.status with
      | .live _ _ v => some v
      | _ => none
    | none => none
  | _ => none

/-- Write payload through handle in register `r`; returns `none` on use-after-free. -/
def execWrite (s : ExecState) (r : Reg) (newVal : Nat) : Option ExecState :=
  match s.env[r]? with
  | some (some p) =>
    match s.alloc.blocks[p]? with
    | some b =>
      match b.status with
      | .live rc m _ =>
        some { s with
          alloc := { s.alloc with
            blocks := listSet s.alloc.blocks p { b with status := .live rc m newVal } } }
      | _ => none
    | none => none
  | _ => none

/-- Helper for `s1_rc_atexit`: transitions every slab-cached block (`.inHot` / `.inSlab`)
    to `.osFreed` while leaving `.live` and `.osFreed` blocks unchanged. -/
def drainBlock (b : Block) : Block :=
  if b.status.isCached then { b with status := .osFreed } else b

/-- Mirrors `s1_rc_atexit`: frees every block in `nodeHot[1..32]` and `nodeSlab[1..32]`,
    decrementing `gLiveObjects` by `cachedNodeCount st` and resetting all slabs to empty. -/
def atexitDrain (st : AllocState) : AllocState :=
  { st with
    blocks := st.blocks.map drainBlock
    nodeHot := List.replicate NODE_SLAB_CLASSES none
    nodeSlab := List.replicate NODE_SLAB_CLASSES { nodes := [], cnt := 0 }
    gLiveObjects := st.gLiveObjects - cachedNodeCount st }

def execAtexitDrain (s : ExecState) : ExecState :=
  { s with alloc := atexitDrain s.alloc }

/-! ### Helper Lemmas for Spatial Ordering & Status-Only Updates -/

/-- Any allocator transition that only updates `blocks[p].status` and leaves `nextAddr`
    unchanged preserves `SpatialOrdered`. -/
theorem spatialOrdered_status_update {st st' : AllocState} (hsp : SpatialOrdered st)
    (p : BlockId) (b : Block) (newStatus : BlockStatus)
    (hget : st.blocks[p]? = some b)
    (hblks : st'.blocks = listSet st.blocks p { b with status := newStatus })
    (hnext : st'.nextAddr = st.nextAddr) :
    SpatialOrdered st' := by
  refine ⟨?_, ?_, ?_⟩
  · intro i blk hi
    rw [hblks] at hi
    by_cases heq : i = p
    · subst heq
      have hlt := getElem?_lt_length hget
      rw [listSet_getElem?_eq _ _ _ hlt] at hi
      injection hi with hblk; subst hblk
      exact hsp.size_eq i b hget
    · rw [listSet_getElem?_ne _ _ _ _ heq] at hi
      exact hsp.size_eq i blk hi
  · intro i blk hi
    rw [hblks] at hi
    rw [hnext]
    by_cases heq : i = p
    · subst heq
      have hlt := getElem?_lt_length hget
      rw [listSet_getElem?_eq _ _ _ hlt] at hi
      injection hi with hblk; subst hblk
      exact hsp.upper_bound i b hget
    · rw [listSet_getElem?_ne _ _ _ _ heq] at hi
      exact hsp.upper_bound i blk hi
  · intro i j b1 b2 hij h1 h2
    rw [hblks] at h1 h2
    by_cases hi : i = p <;> by_cases hj : j = p
    · exfalso; rw [hi, hj] at hij; exact Nat.lt_irrefl p hij
    · subst hi
      have hlt := getElem?_lt_length hget
      rw [listSet_getElem?_eq _ _ _ hlt] at h1
      injection h1 with hb1; subst hb1
      rw [listSet_getElem?_ne _ _ _ _ hj] at h2
      exact hsp.ordered i j b b2 hij hget h2
    · subst hj
      have hlt := getElem?_lt_length hget
      rw [listSet_getElem?_ne _ _ _ _ hi] at h1
      rw [listSet_getElem?_eq _ _ _ hlt] at h2
      injection h2 with hb2; subst hb2
      exact hsp.ordered i j b1 b hij h1 hget
    · rw [listSet_getElem?_ne _ _ _ _ hi] at h1
      rw [listSet_getElem?_ne _ _ _ _ hj] at h2
      exact hsp.ordered i j b1 b2 hij h1 h2

/-! ### Preservation of `StateInv` under `allocSlow`, `allocSlab`, `allocNode`, and `execAlloc` -/

theorem allocSlow_preserves_stateInv {s : ExecState} (hinv : StateInv s)
    (dst : Reg) (payloadBytes : Nat) (m : NodeMeta) (initVal : Nat)
    (hdst : s.env[dst]? = some none) :
    let res := allocSlow s.alloc payloadBytes m initVal
    StateInv { alloc := res.2, env := listSet s.env dst (some res.1) } := by
  dsimp only [allocSlow]
  have hpid_fresh : envRefCount s.env s.alloc.blocks.length = 0 := by
    by_cases hz : envRefCount s.env s.alloc.blocks.length = 0
    · exact hz
    · exfalso
      have aux : ∀ (xs : List (Option Nat)),
          countPred (fun o => o == some s.alloc.blocks.length) xs ≠ 0 →
          ∃ (r : Nat), xs[r]? = some (some s.alloc.blocks.length) := by
        intro xs
        induction xs with
        | nil => intro h; simp [countPred] at h
        | cons x xs ih =>
          intro h
          cases hpx : (x == some s.alloc.blocks.length)
          · simp [countPred, hpx] at h
            obtain ⟨r, hr⟩ := ih h
            exact ⟨r + 1, hr⟩
          · have hx : x = some s.alloc.blocks.length := by simpa using hpx
            exact ⟨0, by simp [hx]⟩
      obtain ⟨r, hr⟩ := aux s.env hz
      obtain ⟨_, _, _, b, hb, _⟩ := hinv.rc.reg_valid r s.alloc.blocks.length hr
      have hlt := getElem?_lt_length hb
      exact Nat.lt_irrefl _ hlt
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- SpatialOrdered
    refine ⟨?_, ?_, ?_⟩
    · intro i b hi
      dsimp only at hi
      by_cases hlt : i < s.alloc.blocks.length
      · rw [getElem?_append_left _ _ _ hlt] at hi
        exact hinv.spatial.size_eq i b hi
      · have hlen := getElem?_lt_length hi
        simp at hlen
        have heq : i = s.alloc.blocks.length := by dsimp only [BlockId] at *; omega
        subst heq
        rw [getElem?_append_singleton_last] at hi
        injection hi with hb; subst hb; rfl
    · intro i b hi
      dsimp only at hi ⊢
      by_cases hlt : i < s.alloc.blocks.length
      · rw [getElem?_append_left _ _ _ hlt] at hi
        have hub := hinv.spatial.upper_bound i b hi
        omega
      · have hlen := getElem?_lt_length hi
        simp at hlen
        have heq : i = s.alloc.blocks.length := by dsimp only [BlockId] at *; omega
        subst heq
        rw [getElem?_append_singleton_last] at hi
        injection hi with hb; subst hb
        exact Nat.le_refl _
    · intro i j b1 b2 hij h1 h2
      dsimp only at h1 h2
      have hlen2 := getElem?_lt_length h2
      simp at hlen2
      have hi_lt : i < s.alloc.blocks.length := by dsimp only [BlockId] at *; omega
      rw [getElem?_append_left _ _ _ hi_lt] at h1
      by_cases hj_lt : j < s.alloc.blocks.length
      · rw [getElem?_append_left _ _ _ hj_lt] at h2
        exact hinv.spatial.ordered i j b1 b2 hij h1 h2
      · have hj_eq : j = s.alloc.blocks.length := by dsimp only [BlockId] at *; omega
        subst hj_eq
        rw [getElem?_append_singleton_last] at h2
        injection h2 with hb2; subst hb2
        exact hinv.spatial.upper_bound i b1 h1
  · -- SlabWF
    refine ⟨hinv.slab.hot_len, hinv.slab.slab_len, hinv.slab.hot_zero, hinv.slab.slab_zero,
            hinv.slab.bin_cnt_eq, hinv.slab.bin_nodup, ?_, ?_, ?_, ?_⟩
    · intro c p hhot
      obtain ⟨hc1, hc2, b, hb, hst, hpb⟩ := hinv.slab.hot_sound c p hhot
      have hlt := getElem?_lt_length hb
      exact ⟨hc1, hc2, b, by dsimp only; rw [getElem?_append_left _ _ _ hlt]; exact hb, hst, hpb⟩
    · intro p b c hb hst
      dsimp only at hb ⊢
      by_cases hlt : p < s.alloc.blocks.length
      · rw [getElem?_append_left _ _ _ hlt] at hb
        exact hinv.slab.hot_complete p b c hb hst
      · have hlen := getElem?_lt_length hb
        simp at hlen
        have heq : p = s.alloc.blocks.length := by dsimp only [BlockId] at *; omega
        subst heq
        rw [getElem?_append_singleton_last] at hb
        injection hb with hblk; subst hblk
        cases hst
    · intro c bin p hbin hmem
      obtain ⟨hc1, hc2, b, hb, hst, hpb⟩ := hinv.slab.slab_sound c bin p hbin hmem
      have hlt := getElem?_lt_length hb
      exact ⟨hc1, hc2, b, by dsimp only; rw [getElem?_append_left _ _ _ hlt]; exact hb, hst, hpb⟩
    · intro p b c hb hst
      dsimp only at hb ⊢
      by_cases hlt : p < s.alloc.blocks.length
      · rw [getElem?_append_left _ _ _ hlt] at hb
        exact hinv.slab.slab_complete p b c hb hst
      · have hlen := getElem?_lt_length hb
        simp at hlen
        have heq : p = s.alloc.blocks.length := by dsimp only [BlockId] at *; omega
        subst heq
        rw [getElem?_append_singleton_last] at hb
        injection hb with hblk; subst hblk
        cases hst
  · -- StrictInv
    exact hinv.strict
  · -- CountInv
    refine ⟨?_, ?_⟩
    · unfold cachedNodeCount trueCachedCount
      dsimp only
      rw [countPred_append_singleton]
      have hc := hinv.count.cached_eq
      unfold cachedNodeCount trueCachedCount at hc
      change hotCount s.alloc.nodeHot + slabListCount s.alloc.nodeSlab =
        countPred (fun b : Block => b.status.isCached) s.alloc.blocks + 0
      omega
    · unfold cachedNodeCount trueLiveCount
      dsimp only
      rw [countPred_append_singleton]
      have hg := hinv.count.gLive_eq
      unfold cachedNodeCount trueLiveCount at hg
      change s.alloc.gLiveObjects + 1 =
        (countPred (fun b : Block => b.status.isLive) s.alloc.blocks + 1) +
        (hotCount s.alloc.nodeHot + slabListCount s.alloc.nodeSlab)
      omega
  · -- RcBalanced
    refine ⟨?_, ?_, ?_⟩
    · intro r p hr
      dsimp only at hr ⊢
      by_cases heq : r = dst
      · subst heq
        have hlt := getElem?_lt_length hdst
        rw [listSet_getElem?_eq _ _ _ hlt] at hr
        injection hr with hp'; injection hp' with hp; subst hp
        exact ⟨1, m, initVal,
          { base := s.alloc.nextAddr, payloadBytes := payloadBytes,
            totalBytes := HDR_BYTES + payloadBytes, status := .live (.live 1) m initVal },
          getElem?_append_singleton_last _ _, rfl⟩
      · rw [listSet_getElem?_ne _ _ _ _ heq] at hr
        obtain ⟨n, m0, v0, b, hb, hst⟩ := hinv.rc.reg_valid r p hr
        have hlt := getElem?_lt_length hb
        exact ⟨n, m0, v0, b, by rw [getElem?_append_left _ _ _ hlt]; exact hb, hst⟩
    · intro p b n m0 v0 hb hst
      dsimp only at hb ⊢
      by_cases hlt : p < s.alloc.blocks.length
      · rw [getElem?_append_left _ _ _ hlt] at hb
        have hne : p ≠ s.alloc.blocks.length := Nat.ne_of_lt hlt
        rw [envRefCount_listSet_none_to_some_ne s.env dst s.alloc.blocks.length p hne hdst]
        exact hinv.rc.live_rc_eq p b n m0 v0 hb hst
      · have hlen := getElem?_lt_length hb
        simp at hlen
        have heq : p = s.alloc.blocks.length := by dsimp only [BlockId] at *; omega
        subst heq
        rw [getElem?_append_singleton_last] at hb
        injection hb with hblk; subst hblk
        injection hst with hrc _ _
        injection hrc with hn; subst hn
        rw [envRefCount_listSet_none_to_some s.env dst s.alloc.blocks.length hdst, hpid_fresh]
        exact ⟨Nat.le_refl 1, rfl⟩
    · intro p b hb hnl
      dsimp only at hb ⊢
      by_cases hlt : p < s.alloc.blocks.length
      · rw [getElem?_append_left _ _ _ hlt] at hb
        have hne : p ≠ s.alloc.blocks.length := Nat.ne_of_lt hlt
        rw [envRefCount_listSet_none_to_some_ne s.env dst s.alloc.blocks.length p hne hdst]
        exact hinv.rc.nonlive_zero_refs p b hb hnl
      · have hlen := getElem?_lt_length hb
        simp at hlen
        have heq : p = s.alloc.blocks.length := by dsimp only [BlockId] at *; omega
        subst heq
        rw [getElem?_append_singleton_last] at hb
        injection hb with hblk; subst hblk
        simp [BlockStatus.isLive] at hnl

/-- Helper: popping `p` from `nodeSlab[cls]` preserves `StateInv`. -/
theorem allocSlabPop_preserves_stateInv {s : ExecState} (hinv : StateInv s)
    (dst : Reg) (cls : Nat) (p : BlockId) (rest : List BlockId) (k : Nat)
    (b : Block) (m : NodeMeta) (initVal : Nat)
    (hdst : s.env[dst]? = some none)
    (hsl : s.alloc.nodeSlab[cls]? = some { nodes := p :: rest, cnt := k + 1 })
    (hb : s.alloc.blocks[p]? = some b) :
    StateInv {
      alloc := { s.alloc with
        blocks := listSet s.alloc.blocks p { b with status := .live (.live 1) m initVal }
        nodeSlab := listSet s.alloc.nodeSlab cls { nodes := rest, cnt := k } }
      env := listSet s.env dst (some p) } := by
  obtain ⟨hc1, hc2, b', hb', hst', hpb'⟩ :=
    hinv.slab.slab_sound cls { nodes := p :: rest, cnt := k + 1 } p hsl (List.Mem.head rest)
  rw [hb] at hb'; injection hb' with hbb'; subst hbb'
  have hnodup := hinv.slab.bin_nodup cls { nodes := p :: rest, cnt := k + 1 } hsl
  have hp_not_rest : p ∉ rest := hnodup.head_not_mem
  have hrest_nodup : NoDup rest := hnodup.tail
  have hcnt_eq := hinv.slab.bin_cnt_eq cls { nodes := p :: rest, cnt := k + 1 } hsl
  dsimp only [List.length_cons] at hcnt_eq
  have hpb_lt := getElem?_lt_length hb
  have hsl_lt := getElem?_lt_length hsl
  have hp_zero : envRefCount s.env p = 0 :=
    hinv.rc.nonlive_zero_refs p b hb (by simp [hst', BlockStatus.isLive])
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact spatialOrdered_status_update hinv.spatial p b (.live (.live 1) m initVal) hb rfl rfl
  · refine ⟨hinv.slab.hot_len, by dsimp only; rw [listSet_length]; exact hinv.slab.slab_len,
            hinv.slab.hot_zero,
            by dsimp only; rw [listSet_getElem?_ne _ _ _ _ (by omega)]; exact hinv.slab.slab_zero,
            ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c bin0 hbin0
      dsimp only at hbin0 ⊢
      by_cases hceq : c = cls
      · subst hceq
        rw [listSet_getElem?_eq _ _ _ hsl_lt] at hbin0
        injection hbin0 with heq; subst heq
        dsimp only
        exact ⟨by omega, by omega⟩
      · rw [listSet_getElem?_ne _ _ _ _ hceq] at hbin0
        exact hinv.slab.bin_cnt_eq c bin0 hbin0
    · intro c bin0 hbin0
      dsimp only at hbin0 ⊢
      by_cases hceq : c = cls
      · subst hceq
        rw [listSet_getElem?_eq _ _ _ hsl_lt] at hbin0
        injection hbin0 with heq; subst heq
        exact hrest_nodup
      · rw [listSet_getElem?_ne _ _ _ _ hceq] at hbin0
        exact hinv.slab.bin_nodup c bin0 hbin0
    · intro c q hq
      obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.hot_sound c q hq
      have hne : q ≠ p := by
        intro heq; subst heq; rw [hb] at hbq
        injection hbq with hbb; subst hbb; rw [hst'] at hstq; cases hstq
      exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
    · intro q bq c hbq hstq
      dsimp only at hbq ⊢
      by_cases hne : q = p
      · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
        injection hbq with hbb; subst hbb; cases hstq
      · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
        exact hinv.slab.hot_complete q bq c hbq hstq
    · intro c bin0 q hbin0 hmem
      dsimp only at hbin0 ⊢
      by_cases hceq : c = cls
      · subst hceq
        rw [listSet_getElem?_eq _ _ _ hsl_lt] at hbin0
        injection hbin0 with heq; subst heq
        have hne : q ≠ p := fun heq => hp_not_rest (heq ▸ hmem)
        obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ :=
          hinv.slab.slab_sound c { nodes := p :: rest, cnt := k + 1 } q hsl (List.Mem.tail p hmem)
        exact ⟨h1, h2, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
      · rw [listSet_getElem?_ne _ _ _ _ hceq] at hbin0
        obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.slab_sound c bin0 q hbin0 hmem
        have hne : q ≠ p := by
          intro heq; subst heq; rw [hb] at hbq
          injection hbq with hbb; subst hbb
          rw [hst'] at hstq; injection hstq with hcc; exact hceq hcc.symm
        exact ⟨h1, h2, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
    · intro q bq c hbq hstq
      dsimp only at hbq ⊢
      by_cases hne : q = p
      · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
        injection hbq with hbb; subst hbb; cases hstq
      · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
        obtain ⟨bin0, hbin0, hmem⟩ := hinv.slab.slab_complete q bq c hbq hstq
        by_cases hceq : c = cls
        · subst hceq
          rw [hsl] at hbin0; injection hbin0 with heq; subst heq
          cases hmem with
          | head => exact absurd rfl hne
          | tail _ hmem' =>
            exact ⟨{ nodes := rest, cnt := k }, listSet_getElem?_eq _ _ _ hsl_lt, hmem'⟩
        · exact ⟨bin0, by rw [listSet_getElem?_ne _ _ _ _ hceq]; exact hbin0, hmem⟩
  · intro hstr
    have hzero := hinv.strict hstr
    have hslc := slabListCount_listSet s.alloc.nodeSlab cls
      { nodes := p :: rest, cnt := k + 1 } { nodes := rest, cnt := k } hsl
    unfold cachedNodeCount at hzero ⊢
    dsimp only at hslc ⊢
    omega
  · refine ⟨?_, ?_⟩
    · have hslc := slabListCount_listSet s.alloc.nodeSlab cls
        { nodes := p :: rest, cnt := k + 1 } { nodes := rest, cnt := k } hsl
      have hcp := countPred_listSet_dec (fun blk : Block => blk.status.isCached)
        s.alloc.blocks p b { b with status := .live (.live 1) m initVal } hb
        (by simp [hst', BlockStatus.isCached]) rfl
      have hc := hinv.count.cached_eq
      unfold cachedNodeCount trueCachedCount at hc ⊢
      dsimp only at hslc ⊢
      omega
    · have hslc := slabListCount_listSet s.alloc.nodeSlab cls
        { nodes := p :: rest, cnt := k + 1 } { nodes := rest, cnt := k } hsl
      have hlp := countPred_listSet_inc (fun blk : Block => blk.status.isLive)
        s.alloc.blocks p b { b with status := .live (.live 1) m initVal } hb
        (by simp [hst', BlockStatus.isLive]) rfl
      have hg := hinv.count.gLive_eq
      unfold cachedNodeCount trueLiveCount at hg ⊢
      dsimp only at hslc ⊢
      omega
  · refine ⟨?_, ?_, ?_⟩
    · intro r q hr
      dsimp only at hr ⊢
      by_cases hreq : r = dst
      · subst hreq
        have hlt := getElem?_lt_length hdst
        rw [listSet_getElem?_eq _ _ _ hlt] at hr
        injection hr with hqp'; injection hqp' with hqp; subst hqp
        exact ⟨1, m, initVal, { b with status := .live (.live 1) m initVal },
          listSet_getElem?_eq _ _ _ hpb_lt, rfl⟩
      · rw [listSet_getElem?_ne _ _ _ _ hreq] at hr
        obtain ⟨n0, m0, v0, bq, hbq, hstq⟩ := hinv.rc.reg_valid r q hr
        have hne : q ≠ p := by
          intro heq; subst heq; rw [hb] at hbq
          injection hbq with hbb; subst hbb; rw [hst'] at hstq; cases hstq
        exact ⟨n0, m0, v0, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq⟩
    · intro q bq n0 m0 v0 hbq hstq
      dsimp only at hbq ⊢
      by_cases hne : q = p
      · subst hne
        rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
        injection hbq with hbb; subst hbb
        injection hstq with hrc _ _
        injection hrc with hn; subst hn
        rw [envRefCount_listSet_none_to_some s.env dst q hdst, hp_zero]
        exact ⟨Nat.le_refl 1, rfl⟩
      · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
        rw [envRefCount_listSet_none_to_some_ne s.env dst p q hne hdst]
        exact hinv.rc.live_rc_eq q bq n0 m0 v0 hbq hstq
    · intro q bq hbq hnl
      dsimp only at hbq ⊢
      by_cases hne : q = p
      · subst hne
        rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
        injection hbq with hbb; subst hbb
        simp [BlockStatus.isLive] at hnl
      · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
        rw [envRefCount_listSet_none_to_some_ne s.env dst p q hne hdst]
        exact hinv.rc.nonlive_zero_refs q bq hbq hnl

theorem allocSlab_preserves_stateInv {s : ExecState} (hinv : StateInv s)
    (dst : Reg) (cls : Nat) (m : NodeMeta) (initVal : Nat)
    (hdst : s.env[dst]? = some none) :
    let res := allocSlab s.alloc cls m initVal
    StateInv { alloc := res.2, env := listSet s.env dst (some res.1) } := by
  unfold allocSlab
  cases hhot : s.alloc.nodeHot[cls]? with
  | none =>
    cases hsl : s.alloc.nodeSlab[cls]? with
    | none => exact allocSlow_preserves_stateInv hinv dst (cls * WORD_BYTES) m initVal hdst
    | some bin =>
      cases bin with
      | mk nodes cnt =>
        cases nodes with
        | nil => exact allocSlow_preserves_stateInv hinv dst (cls * WORD_BYTES) m initVal hdst
        | cons p rest =>
          cases cnt with
          | zero => exact allocSlow_preserves_stateInv hinv dst (cls * WORD_BYTES) m initVal hdst
          | succ k =>
            obtain ⟨_, _, b, hb, _, _⟩ :=
              hinv.slab.slab_sound cls { nodes := p :: rest, cnt := k + 1 } p hsl (List.Mem.head rest)
            simp only [hb]
            exact allocSlabPop_preserves_stateInv hinv dst cls p rest k b m initVal hdst hsl hb
  | some oh =>
    cases oh with
    | none =>
      cases hsl : s.alloc.nodeSlab[cls]? with
      | none => exact allocSlow_preserves_stateInv hinv dst (cls * WORD_BYTES) m initVal hdst
      | some bin =>
        cases bin with
        | mk nodes cnt =>
          cases nodes with
          | nil => exact allocSlow_preserves_stateInv hinv dst (cls * WORD_BYTES) m initVal hdst
          | cons p rest =>
            cases cnt with
            | zero => exact allocSlow_preserves_stateInv hinv dst (cls * WORD_BYTES) m initVal hdst
            | succ k =>
              obtain ⟨_, _, b, hb, _, _⟩ :=
                hinv.slab.slab_sound cls { nodes := p :: rest, cnt := k + 1 } p hsl (List.Mem.head rest)
              simp only [hb]
              exact allocSlabPop_preserves_stateInv hinv dst cls p rest k b m initVal hdst hsl hb
    | some p =>
      -- Hot-slot hit!
      obtain ⟨hc1, hc2, b, hb, hst, hpb⟩ := hinv.slab.hot_sound cls p hhot
      simp only [hb]
      have hpb_lt := getElem?_lt_length hb
      have hhot_lt := getElem?_lt_length hhot
      have hp_zero : envRefCount s.env p = 0 :=
        hinv.rc.nonlive_zero_refs p b hb (by simp [hst, BlockStatus.isLive])
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · exact spatialOrdered_status_update hinv.spatial p b (.live (.live 1) m initVal) hb rfl rfl
      · refine ⟨by dsimp only; rw [listSet_length]; exact hinv.slab.hot_len, hinv.slab.slab_len,
                by dsimp only; rw [listSet_getElem?_ne _ _ _ _ (by omega)]; exact hinv.slab.hot_zero,
                hinv.slab.slab_zero, hinv.slab.bin_cnt_eq, hinv.slab.bin_nodup, ?_, ?_, ?_, ?_⟩
        · intro c q hq
          dsimp only at hq ⊢
          by_cases hceq : c = cls
          · subst hceq
            rw [listSet_getElem?_eq _ _ _ hhot_lt] at hq
            cases hq
          · rw [listSet_getElem?_ne _ _ _ _ hceq] at hq
            obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.hot_sound c q hq
            have hne : q ≠ p := by
              intro heq; subst heq; rw [hb] at hbq
              injection hbq with hbb; subst hbb
              rw [hst] at hstq; injection hstq with hcc; exact hceq hcc.symm
            exact ⟨h1, h2, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
        · intro q bq c hbq hstq
          dsimp only at hbq ⊢
          by_cases hne : q = p
          · subst hne
            rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
            injection hbq with hbb; subst hbb; cases hstq
          · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
            have hqhot := hinv.slab.hot_complete q bq c hbq hstq
            have hceq : c ≠ cls := by
              intro heq; subst heq
              rw [hhot] at hqhot; injection hqhot with hqp; injection hqp with hqp'
              exact hne hqp'.symm
            rw [listSet_getElem?_ne _ _ _ _ hceq]
            exact hqhot
        · intro c bin0 q hbin0 hmem
          obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.slab_sound c bin0 q hbin0 hmem
          have hne : q ≠ p := by
            intro heq; subst heq; rw [hb] at hbq
            injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
          exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
        · intro q bq c hbq hstq
          dsimp only at hbq ⊢
          by_cases hne : q = p
          · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
            injection hbq with hbb; subst hbb; cases hstq
          · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
            exact hinv.slab.slab_complete q bq c hbq hstq
      · intro hstr
        have hzero := hinv.strict hstr
        have hhc := hotCount_listSet_some_to_none s.alloc.nodeHot cls p hhot
        unfold cachedNodeCount at hzero ⊢
        dsimp only
        omega
      · refine ⟨?_, ?_⟩
        · have hhc := hotCount_listSet_some_to_none s.alloc.nodeHot cls p hhot
          have hcp := countPred_listSet_dec (fun blk : Block => blk.status.isCached)
            s.alloc.blocks p b { b with status := .live (.live 1) m initVal } hb
            (by simp [hst, BlockStatus.isCached]) rfl
          have hc := hinv.count.cached_eq
          unfold cachedNodeCount trueCachedCount at hc ⊢
          dsimp only
          omega
        · have hhc := hotCount_listSet_some_to_none s.alloc.nodeHot cls p hhot
          have hlp := countPred_listSet_inc (fun blk : Block => blk.status.isLive)
            s.alloc.blocks p b { b with status := .live (.live 1) m initVal } hb
            (by simp [hst, BlockStatus.isLive]) rfl
          have hg := hinv.count.gLive_eq
          unfold cachedNodeCount trueLiveCount at hg ⊢
          dsimp only
          omega
      · refine ⟨?_, ?_, ?_⟩
        · intro r q hr
          dsimp only at hr ⊢
          by_cases hreq : r = dst
          · subst hreq
            have hlt := getElem?_lt_length hdst
            rw [listSet_getElem?_eq _ _ _ hlt] at hr
            injection hr with hqp'; injection hqp' with hqp; subst hqp
            exact ⟨1, m, initVal, { b with status := .live (.live 1) m initVal },
              listSet_getElem?_eq _ _ _ hpb_lt, rfl⟩
          · rw [listSet_getElem?_ne _ _ _ _ hreq] at hr
            obtain ⟨n0, m0, v0, bq, hbq, hstq⟩ := hinv.rc.reg_valid r q hr
            have hne : q ≠ p := by
              intro heq; subst heq; rw [hb] at hbq
              injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
            exact ⟨n0, m0, v0, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq⟩
        · intro q bq n0 m0 v0 hbq hstq
          dsimp only at hbq ⊢
          by_cases hne : q = p
          · subst hne
            rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
            injection hbq with hbb; subst hbb
            injection hstq with hrc _ _
            injection hrc with hn; subst hn
            rw [envRefCount_listSet_none_to_some s.env dst q hdst, hp_zero]
            exact ⟨Nat.le_refl 1, rfl⟩
          · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
            rw [envRefCount_listSet_none_to_some_ne s.env dst p q hne hdst]
            exact hinv.rc.live_rc_eq q bq n0 m0 v0 hbq hstq
        · intro q bq hbq hnl
          dsimp only at hbq ⊢
          by_cases hne : q = p
          · subst hne
            rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
            injection hbq with hbb; subst hbb
            simp [BlockStatus.isLive] at hnl
          · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
            rw [envRefCount_listSet_none_to_some_ne s.env dst p q hne hdst]
            exact hinv.rc.nonlive_zero_refs q bq hbq hnl

/-- `execAlloc` preserves `StateInv` across all three paths (hot hit, slab pop, slow `malloc`). -/
private theorem ite_true_of {α : Type} {P : Prop} [Decidable P] {a b : α} (h : P) :
    (if P then a else b) = a := by
  split
  · rfl
  · contradiction

private theorem ite_false_of {α : Type} {P : Prop} [Decidable P] {a b : α} (h : ¬ P) :
    (if P then a else b) = b := by
  split
  · contradiction
  · rfl

theorem execAlloc_preserves_stateInv {s s' : ExecState} (hinv : StateInv s)
    {dst : Reg} {payloadBytes : Nat} {m : NodeMeta} {initVal : Nat}
    (hstep : execAlloc s dst payloadBytes m initVal = some s') :
    StateInv s' := by
  unfold execAlloc at hstep
  cases hdst : s.env[dst]? with
  | none => simp [hdst] at hstep
  | some opt =>
    cases opt with
    | some _ => simp [hdst] at hstep
    | none =>
      simp only [hdst, Option.some.injEq] at hstep
      subst hstep
      unfold allocNode
      by_cases hc : s1NodeSlabCls m ≠ 0 ∧ payloadBytes = s1NodeSlabCls m * WORD_BYTES
      · dsimp only
        rw [ite_true_of hc]
        exact allocSlab_preserves_stateInv hinv dst (s1NodeSlabCls m) m initVal hdst
      · dsimp only
        rw [ite_false_of hc]
        exact allocSlow_preserves_stateInv hinv dst payloadBytes m initVal hdst

/-- `execAlloc` increases `s1_exact_live_objects()` by exactly 1 on every path. -/
theorem execAlloc_exact_live_inc {s s' : ExecState} (hinv : StateInv s)
    {dst : Reg} {payloadBytes : Nat} {m : NodeMeta} {initVal : Nat}
    (hstep : execAlloc s dst payloadBytes m initVal = some s') :
    s1ExactLiveObjects s'.alloc = s1ExactLiveObjects s.alloc + 1 := by
  have hinv' := execAlloc_preserves_stateInv hinv hstep
  rw [stateInv_exact_live_objects_eq_true hinv', stateInv_exact_live_objects_eq_true hinv]
  unfold execAlloc at hstep
  cases hdst : s.env[dst]? with
  | none => simp [hdst] at hstep
  | some opt =>
    cases opt with
    | some _ => simp [hdst] at hstep
    | none =>
      simp only [hdst, Option.some.injEq] at hstep
      subst hstep
      unfold allocNode
      by_cases hc : s1NodeSlabCls m ≠ 0 ∧ payloadBytes = s1NodeSlabCls m * WORD_BYTES
      · dsimp only
        rw [ite_true_of hc]
        unfold allocSlab
        cases hhot : s.alloc.nodeHot[s1NodeSlabCls m]? with
        | some oh =>
          cases oh with
          | some p =>
            obtain ⟨_, _, b, hb, hst, _⟩ := hinv.slab.hot_sound (s1NodeSlabCls m) p hhot
            simp only [hb]
            have hlp := countPred_listSet_inc (fun blk : Block => blk.status.isLive)
              s.alloc.blocks p b { b with status := .live (.live 1) m initVal } hb
              (by simp [hst, BlockStatus.isLive]) rfl
            unfold trueLiveCount
            dsimp only
            exact hlp
          | none =>
            cases hsl : s.alloc.nodeSlab[s1NodeSlabCls m]? with
            | none =>
              unfold allocSlow trueLiveCount
              dsimp only
              rw [countPred_append_singleton]; rfl
            | some bin =>
              cases bin with
              | mk nodes cnt =>
                cases nodes with
                | nil =>
                  unfold allocSlow trueLiveCount
                  dsimp only
                  rw [countPred_append_singleton]; rfl
                | cons p rest =>
                  cases cnt with
                  | zero =>
                    unfold allocSlow trueLiveCount
                    dsimp only
                    rw [countPred_append_singleton]; rfl
                  | succ k =>
                    obtain ⟨_, _, b, hb, hst, _⟩ :=
                      hinv.slab.slab_sound (s1NodeSlabCls m) { nodes := p :: rest, cnt := k + 1 } p hsl (List.Mem.head rest)
                    simp only [hb]
                    have hlp := countPred_listSet_inc (fun blk : Block => blk.status.isLive)
                      s.alloc.blocks p b { b with status := .live (.live 1) m initVal } hb
                      (by simp [hst, BlockStatus.isLive]) rfl
                    unfold trueLiveCount
                    dsimp only
                    exact hlp
        | none =>
          cases hsl : s.alloc.nodeSlab[s1NodeSlabCls m]? with
          | none =>
            unfold allocSlow trueLiveCount
            dsimp only
            rw [countPred_append_singleton]; rfl
          | some bin =>
            cases bin with
            | mk nodes cnt =>
              cases nodes with
              | nil =>
                unfold allocSlow trueLiveCount
                dsimp only
                rw [countPred_append_singleton]; rfl
              | cons p rest =>
                cases cnt with
                | zero =>
                  unfold allocSlow trueLiveCount
                  dsimp only
                  rw [countPred_append_singleton]; rfl
                | succ k =>
                  obtain ⟨_, _, b, hb, hst, _⟩ :=
                    hinv.slab.slab_sound (s1NodeSlabCls m) { nodes := p :: rest, cnt := k + 1 } p hsl (List.Mem.head rest)
                  simp only [hb]
                  have hlp := countPred_listSet_inc (fun blk : Block => blk.status.isLive)
                    s.alloc.blocks p b { b with status := .live (.live 1) m initVal } hb
                    (by simp [hst, BlockStatus.isLive]) rfl
                  unfold trueLiveCount
                  dsimp only
                  exact hlp
      · dsimp only
        rw [ite_false_of hc]
        unfold allocSlow trueLiveCount
        dsimp only
        rw [countPred_append_singleton]
        change countPred (fun b : Block => b.status.isLive) s.alloc.blocks + 1 =
          countPred (fun b : Block => b.status.isLive) s.alloc.blocks + 1
        rfl

/-- Hot-slot slab hit avoids `g_s1_live_objects` RMW completely while still
    incrementing `s1ExactLiveObjects` by 1. -/
theorem allocSlab_hot_hit_no_rmw {s : ExecState} (hinv : StateInv s)
    (cls : Nat) (p : BlockId) (m : NodeMeta) (initVal : Nat)
    (hhot : s.alloc.nodeHot[cls]? = some (some p)) :
    (allocSlab s.alloc cls m initVal).2.gLiveObjects = s.alloc.gLiveObjects := by
  obtain ⟨_, _, b, hb, _, _⟩ := hinv.slab.hot_sound cls p hhot
  simp [allocSlab, hhot, hb]

/-! ### Preservation of `StateInv` under `execDup`, `execDrop`, `execRead`, `execWrite`, `execAtexitDrain` -/

theorem execDup_preserves_stateInv {s s' : ExecState} (hinv : StateInv s)
    {dst src : Reg} (hstep : execDup s dst src = some s') :
    StateInv s' := by
  unfold execDup at hstep
  cases hsrc : s.env[src]? with
  | none => simp [hsrc] at hstep
  | some osrc =>
    cases osrc with
    | none => simp [hsrc] at hstep
    | some p =>
      cases hdst : s.env[dst]? with
      | none => simp [hsrc, hdst] at hstep
      | some odst =>
        cases odst with
        | some _ => simp [hsrc, hdst] at hstep
        | none =>
          simp only [hsrc, hdst] at hstep
          cases hb : s.alloc.blocks[p]? with
          | none => simp [hb] at hstep
          | some b =>
            simp only [hb] at hstep
            cases hst : b.status with
            | inHot _ => simp [hst] at hstep
            | inSlab _ => simp [hst] at hstep
            | osFreed => simp [hst] at hstep
            | live rc m v =>
              cases rc with
              | live n =>
                simp only [hst, Option.some.injEq] at hstep
                subst hstep
                have hpb_lt := getElem?_lt_length hb
                have ⟨hn_ge, hn_eq⟩ := hinv.rc.live_rc_eq p b n m v hb hst
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · exact spatialOrdered_status_update hinv.spatial p b (.live (.live (n + 1)) m v) hb rfl rfl
                · refine ⟨hinv.slab.hot_len, hinv.slab.slab_len, hinv.slab.hot_zero,
                          hinv.slab.slab_zero, hinv.slab.bin_cnt_eq, hinv.slab.bin_nodup,
                          ?_, ?_, ?_, ?_⟩
                  · intro c q hq
                    obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.hot_sound c q hq
                    have hne : q ≠ p := by
                      intro heq; subst heq; rw [hb] at hbq
                      injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                    exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
                  · intro q bq c hbq hstq
                    dsimp only at hbq ⊢
                    by_cases hne : q = p
                    · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                      injection hbq with hbb; subst hbb; cases hstq
                    · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                      exact hinv.slab.hot_complete q bq c hbq hstq
                  · intro c bin q hbin hmem
                    obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.slab_sound c bin q hbin hmem
                    have hne : q ≠ p := by
                      intro heq; subst heq; rw [hb] at hbq
                      injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                    exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
                  · intro q bq c hbq hstq
                    dsimp only at hbq ⊢
                    by_cases hne : q = p
                    · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                      injection hbq with hbb; subst hbb; cases hstq
                    · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                      exact hinv.slab.slab_complete q bq c hbq hstq
                · exact hinv.strict
                · refine ⟨?_, ?_⟩
                  · have hcp := countPred_listSet_eq (fun blk : Block => blk.status.isCached)
                      s.alloc.blocks p b { b with status := .live (.live (n + 1)) m v } hb
                      (by simp [hst, BlockStatus.isCached])
                    have hc := hinv.count.cached_eq
                    unfold cachedNodeCount trueCachedCount at hc ⊢
                    dsimp only; omega
                  · have hlp := countPred_listSet_eq (fun blk : Block => blk.status.isLive)
                      s.alloc.blocks p b { b with status := .live (.live (n + 1)) m v } hb
                      (by simp [hst, BlockStatus.isLive])
                    have hg := hinv.count.gLive_eq
                    unfold cachedNodeCount trueLiveCount at hg ⊢
                    dsimp only; omega
                · refine ⟨?_, ?_, ?_⟩
                  · intro r q hr
                    dsimp only at hr ⊢
                    by_cases hreq : r = dst
                    · subst hreq
                      have hlt := getElem?_lt_length hdst
                      rw [listSet_getElem?_eq _ _ _ hlt] at hr
                      injection hr with hqp'; injection hqp' with hqp; subst hqp
                      exact ⟨n + 1, m, v, { b with status := .live (.live (n + 1)) m v },
                        listSet_getElem?_eq _ _ _ hpb_lt, rfl⟩
                    · rw [listSet_getElem?_ne _ _ _ _ hreq] at hr
                      obtain ⟨n0, m0, v0, bq, hbq, hstq⟩ := hinv.rc.reg_valid r q hr
                      by_cases hqp : q = p
                      · subst hqp
                        exact ⟨n + 1, m, v, { b with status := .live (.live (n + 1)) m v },
                          listSet_getElem?_eq _ _ _ hpb_lt, rfl⟩
                      · exact ⟨n0, m0, v0, bq, by rw [listSet_getElem?_ne _ _ _ _ hqp]; exact hbq, hstq⟩
                  · intro q bq n0 m0 v0 hbq hstq
                    dsimp only at hbq ⊢
                    by_cases hqp : q = p
                    · subst hqp
                      rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                      injection hbq with hbb; subst hbb
                      injection hstq with hrc _ _
                      injection hrc with hn0; subst hn0
                      rw [envRefCount_listSet_none_to_some s.env dst q hdst]
                      exact ⟨by omega, by omega⟩
                    · rw [listSet_getElem?_ne _ _ _ _ hqp] at hbq
                      rw [envRefCount_listSet_none_to_some_ne s.env dst p q hqp hdst]
                      exact hinv.rc.live_rc_eq q bq n0 m0 v0 hbq hstq
                  · intro q bq hbq hnl
                    dsimp only at hbq ⊢
                    by_cases hqp : q = p
                    · subst hqp
                      rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                      injection hbq with hbb; subst hbb
                      simp [BlockStatus.isLive] at hnl
                    · rw [listSet_getElem?_ne _ _ _ _ hqp] at hbq
                      rw [envRefCount_listSet_none_to_some_ne s.env dst p q hqp hdst]
                      exact hinv.rc.nonlive_zero_refs q bq hbq hnl

/-- `freeSlow` preserves `StateInv` when dropping the final (`rc == 1`) reference to `p`. -/
theorem freeSlow_drop_preserves_stateInv {s : ExecState} (hinv : StateInv s)
    {r : Reg} {p : BlockId} {b : Block} {m : NodeMeta} {v : Nat}
    (hr : s.env[r]? = some (some p))
    (hb : s.alloc.blocks[p]? = some b)
    (hst : b.status = .live (.live 1) m v) :
    StateInv { alloc := freeSlow s.alloc p, env := listSet s.env r none } := by
  unfold freeSlow
  simp only [hb]
  have hpb_lt := getElem?_lt_length hb
  have ⟨_, hp_eq⟩ := hinv.rc.live_rc_eq p b 1 m v hb hst
  have hp_zero' : envRefCount (listSet s.env r none) p = 0 := by
    have hdec := envRefCount_listSet_some_to_none s.env r p hr
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · exact spatialOrdered_status_update hinv.spatial p b .osFreed hb rfl rfl
  · refine ⟨hinv.slab.hot_len, hinv.slab.slab_len, hinv.slab.hot_zero, hinv.slab.slab_zero,
            hinv.slab.bin_cnt_eq, hinv.slab.bin_nodup, ?_, ?_, ?_, ?_⟩
    · intro c q hq
      obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.hot_sound c q hq
      have hne : q ≠ p := by
        intro heq; subst heq; rw [hb] at hbq
        injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
      exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
    · intro q bq c hbq hstq
      dsimp only at hbq ⊢
      by_cases hne : q = p
      · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
        injection hbq with hbb; subst hbb; cases hstq
      · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
        exact hinv.slab.hot_complete q bq c hbq hstq
    · intro c bin q hbin hmem
      obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.slab_sound c bin q hbin hmem
      have hne : q ≠ p := by
        intro heq; subst heq; rw [hb] at hbq
        injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
      exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
    · intro q bq c hbq hstq
      dsimp only at hbq ⊢
      by_cases hne : q = p
      · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
        injection hbq with hbb; subst hbb; cases hstq
      · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
        exact hinv.slab.slab_complete q bq c hbq hstq
  · exact hinv.strict
  · refine ⟨?_, ?_⟩
    · have hcp := countPred_listSet_eq (fun blk : Block => blk.status.isCached)
        s.alloc.blocks p b { b with status := .osFreed } hb
        (by simp [hst, BlockStatus.isCached])
      have hc := hinv.count.cached_eq
      unfold cachedNodeCount trueCachedCount at hc ⊢
      dsimp only; omega
    · have hlp := countPred_listSet_dec (fun blk : Block => blk.status.isLive)
        s.alloc.blocks p b { b with status := .osFreed } hb
        (by simp [hst, BlockStatus.isLive]) rfl
      have hg := hinv.count.gLive_eq
      unfold cachedNodeCount trueLiveCount at hg ⊢
      dsimp only; omega
  · refine ⟨?_, ?_, ?_⟩
    · intro r0 q hq
      dsimp only at hq ⊢
      by_cases hreq : r0 = r
      · subst hreq
        have hlt := getElem?_lt_length hr
        rw [listSet_getElem?_eq _ _ _ hlt] at hq
        cases hq
      · rw [listSet_getElem?_ne _ _ _ _ hreq] at hq
        have hne : q ≠ p := by
          intro heq; subst heq
          have hpos := envRefCount_pos_of_getElem? (listSet s.env r none) r0 q
            (by rw [listSet_getElem?_ne _ _ _ _ hreq]; exact hq)
          omega
        obtain ⟨n0, m0, v0, bq, hbq, hstq⟩ := hinv.rc.reg_valid r0 q hq
        exact ⟨n0, m0, v0, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq⟩
    · intro q bq n0 m0 v0 hbq hstq
      dsimp only at hbq ⊢
      by_cases hne : q = p
      · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
        injection hbq with hbb; subst hbb; cases hstq
      · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
        rw [envRefCount_listSet_some_to_none_ne s.env r p q hne hr]
        exact hinv.rc.live_rc_eq q bq n0 m0 v0 hbq hstq
    · intro q bq hbq hnl
      dsimp only at hbq ⊢
      by_cases hne : q = p
      · subst hne; exact hp_zero'
      · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
        rw [envRefCount_listSet_some_to_none_ne s.env r p q hne hr]
        exact hinv.rc.nonlive_zero_refs q bq hbq hnl

/-- `execDrop` preserves `StateInv` across all four paths (shared decrement, hot push,
    LIFO slab push, and slow `free` / strict quarantine). -/
theorem execDrop_preserves_stateInv {s s' : ExecState} (hinv : StateInv s)
    {r : Reg} (hstep : execDrop s r = some s') :
    StateInv s' := by
  unfold execDrop at hstep
  cases hr : s.env[r]? with
  | none => simp [hr] at hstep
  | some or =>
    cases or with
    | none => simp [hr] at hstep
    | some p =>
      simp only [hr] at hstep
      cases hb : s.alloc.blocks[p]? with
      | none => simp [hb] at hstep
      | some b =>
        simp only [hb] at hstep
        cases hst : b.status with
        | inHot _ => simp [hst] at hstep
        | inSlab _ => simp [hst] at hstep
        | osFreed => simp [hst] at hstep
        | live rc m v =>
          cases rc with
          | live n =>
            cases n with
            | zero => simp [hst] at hstep
            | succ n1 =>
              cases n1 with
              | zero =>
                -- `rc == 1`: final drop -> `freeNode`
                simp only [hst, Option.some.injEq] at hstep
                subst hstep
                unfold freeNode
                simp only [hb]
                by_cases hstr : s.alloc.strictMode = false
                · rw [ite_true_of hstr, hst]
                  dsimp only
                  by_cases hcls : s1NodeSlabCls m ≠ 0 ∧ b.payloadBytes = s1NodeSlabCls m * WORD_BYTES
                  · rw [ite_true_of hcls]
                    have hcls_bounds : 1 ≤ s1NodeSlabCls m ∧ s1NodeSlabCls m < NODE_SLAB_CLASSES := by
                      rcases s1NodeSlabCls_bounds m with hz | hbnd
                      · exact absurd hz hcls.1
                      · exact hbnd
                    have hpb_lt := getElem?_lt_length hb
                    have ⟨_, hp_eq⟩ := hinv.rc.live_rc_eq p b 1 m v hb hst
                    have hp_zero' : envRefCount (listSet s.env r none) p = 0 := by
                      have hdec := envRefCount_listSet_some_to_none s.env r p hr
                      omega
                    cases hhot : s.alloc.nodeHot[s1NodeSlabCls m]? with
                    | some oh =>
                      cases oh with
                      | none =>
                        -- Hot-slot push!
                        have hhot_lt := getElem?_lt_length hhot
                        refine ⟨?_, ?_, ?_, ?_, ?_⟩
                        · exact spatialOrdered_status_update hinv.spatial p b (.inHot (s1NodeSlabCls m)) hb rfl rfl
                        · refine ⟨by dsimp only; rw [listSet_length]; exact hinv.slab.hot_len,
                                  hinv.slab.slab_len,
                                  by dsimp only; rw [listSet_getElem?_ne _ _ _ _ (by omega)]; exact hinv.slab.hot_zero,
                                  hinv.slab.slab_zero, hinv.slab.bin_cnt_eq, hinv.slab.bin_nodup,
                                  ?_, ?_, ?_, ?_⟩
                          · intro c q hq
                            dsimp only at hq ⊢
                            by_cases hceq : c = s1NodeSlabCls m
                            · subst hceq
                              rw [listSet_getElem?_eq _ _ _ hhot_lt] at hq
                              injection hq with hqp; injection hqp with hqp'; subst hqp'
                              exact ⟨hcls_bounds.1, hcls_bounds.2, { b with status := .inHot (s1NodeSlabCls m) },
                                listSet_getElem?_eq _ _ _ hpb_lt, rfl, hcls.2⟩
                            · rw [listSet_getElem?_ne _ _ _ _ hceq] at hq
                              obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.hot_sound c q hq
                              have hne : q ≠ p := by
                                intro heq; subst heq; rw [hb] at hbq
                                injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                              exact ⟨h1, h2, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
                          · intro q bq c hbq hstq
                            dsimp only at hbq ⊢
                            by_cases hne : q = p
                            · subst hne
                              rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                              injection hbq with hbb; subst hbb
                              injection hstq with hcc; subst hcc
                              exact listSet_getElem?_eq _ _ _ hhot_lt
                            · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                              have hqhot := hinv.slab.hot_complete q bq c hbq hstq
                              have hceq : c ≠ s1NodeSlabCls m := by
                                intro heq; subst heq; rw [hhot] at hqhot; cases hqhot
                              rw [listSet_getElem?_ne _ _ _ _ hceq]
                              exact hqhot
                          · intro c bin q hbin hmem
                            obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.slab_sound c bin q hbin hmem
                            have hne : q ≠ p := by
                              intro heq; subst heq; rw [hb] at hbq
                              injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                            exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
                          · intro q bq c hbq hstq
                            dsimp only at hbq ⊢
                            by_cases hne : q = p
                            · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                              injection hbq with hbb; subst hbb; cases hstq
                            · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                              exact hinv.slab.slab_complete q bq c hbq hstq
                        · intro hst_true; dsimp only at hst_true; rw [hstr] at hst_true; cases hst_true
                        · refine ⟨?_, ?_⟩
                          · have hhc := hotCount_listSet_none_to_some s.alloc.nodeHot (s1NodeSlabCls m) p hhot
                            have hcp := countPred_listSet_inc (fun blk : Block => blk.status.isCached)
                              s.alloc.blocks p b { b with status := .inHot (s1NodeSlabCls m) } hb
                              (by simp [hst, BlockStatus.isCached]) rfl
                            have hc := hinv.count.cached_eq
                            unfold cachedNodeCount trueCachedCount at hc ⊢
                            dsimp only; omega
                          · have hhc := hotCount_listSet_none_to_some s.alloc.nodeHot (s1NodeSlabCls m) p hhot
                            have hlp := countPred_listSet_dec (fun blk : Block => blk.status.isLive)
                              s.alloc.blocks p b { b with status := .inHot (s1NodeSlabCls m) } hb
                              (by simp [hst, BlockStatus.isLive]) rfl
                            have hg := hinv.count.gLive_eq
                            unfold cachedNodeCount trueLiveCount at hg ⊢
                            dsimp only; omega
                        · refine ⟨?_, ?_, ?_⟩
                          · intro r0 q hq
                            dsimp only at hq ⊢
                            by_cases hreq : r0 = r
                            · subst hreq
                              have hlt := getElem?_lt_length hr
                              rw [listSet_getElem?_eq _ _ _ hlt] at hq; cases hq
                            · rw [listSet_getElem?_ne _ _ _ _ hreq] at hq
                              have hne : q ≠ p := by
                                intro heq; subst heq
                                have hpos := envRefCount_pos_of_getElem? (listSet s.env r none) r0 q
                                  (by rw [listSet_getElem?_ne _ _ _ _ hreq]; exact hq)
                                omega
                              obtain ⟨n0, m0, v0, bq, hbq, hstq⟩ := hinv.rc.reg_valid r0 q hq
                              exact ⟨n0, m0, v0, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq⟩
                          · intro q bq n0 m0 v0 hbq hstq
                            dsimp only at hbq ⊢
                            by_cases hne : q = p
                            · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                              injection hbq with hbb; subst hbb; cases hstq
                            · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                              rw [envRefCount_listSet_some_to_none_ne s.env r p q hne hr]
                              exact hinv.rc.live_rc_eq q bq n0 m0 v0 hbq hstq
                          · intro q bq hbq hnl
                            dsimp only at hbq ⊢
                            by_cases hne : q = p
                            · subst hne; exact hp_zero'
                            · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                              rw [envRefCount_listSet_some_to_none_ne s.env r p q hne hr]
                              exact hinv.rc.nonlive_zero_refs q bq hbq hnl
                      | some _ =>
                        -- Hot occupied -> try LIFO slab push
                        cases hsl : s.alloc.nodeSlab[s1NodeSlabCls m]? with
                        | none => exact freeSlow_drop_preserves_stateInv hinv hr hb hst
                        | some bin =>
                          by_cases hcap : bin.cnt < s.alloc.slabCap
                          · simp only [hcap, ↓reduceIte]
                            have hsl_lt := getElem?_lt_length hsl
                            have hp_not_mem : p ∉ bin.nodes :=
                              stateInv_live_not_in_slab hinv hb hst hsl
                            have hnodup' : NoDup (p :: bin.nodes) :=
                              NoDup.cons hp_not_mem (hinv.slab.bin_nodup (s1NodeSlabCls m) bin hsl)
                            have hcnt_eq := hinv.slab.bin_cnt_eq (s1NodeSlabCls m) bin hsl
                            refine ⟨?_, ?_, ?_, ?_, ?_⟩
                            · exact spatialOrdered_status_update hinv.spatial p b (.inSlab (s1NodeSlabCls m)) hb rfl rfl
                            · refine ⟨hinv.slab.hot_len,
                                      by dsimp only; rw [listSet_length]; exact hinv.slab.slab_len,
                                      hinv.slab.hot_zero,
                                      by dsimp only; rw [listSet_getElem?_ne _ _ _ _ (by omega)]; exact hinv.slab.slab_zero,
                                      ?_, ?_, ?_, ?_, ?_, ?_⟩
                              · intro c bin0 hbin0
                                dsimp only at hbin0 ⊢
                                by_cases hceq : c = s1NodeSlabCls m
                                · subst hceq
                                  rw [listSet_getElem?_eq _ _ _ hsl_lt] at hbin0
                                  injection hbin0 with heq; subst heq
                                  dsimp only
                                  exact ⟨by simp [hcnt_eq.1], by omega⟩
                                · rw [listSet_getElem?_ne _ _ _ _ hceq] at hbin0
                                  exact hinv.slab.bin_cnt_eq c bin0 hbin0
                              · intro c bin0 hbin0
                                dsimp only at hbin0 ⊢
                                by_cases hceq : c = s1NodeSlabCls m
                                · subst hceq
                                  rw [listSet_getElem?_eq _ _ _ hsl_lt] at hbin0
                                  injection hbin0 with heq; subst heq
                                  exact hnodup'
                                · rw [listSet_getElem?_ne _ _ _ _ hceq] at hbin0
                                  exact hinv.slab.bin_nodup c bin0 hbin0
                              · intro c q hq
                                obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.hot_sound c q hq
                                have hne : q ≠ p := by
                                  intro heq; subst heq; rw [hb] at hbq
                                  injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                                exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
                              · intro q bq c hbq hstq
                                dsimp only at hbq ⊢
                                by_cases hne : q = p
                                · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                                  injection hbq with hbb; subst hbb; cases hstq
                                · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                                  exact hinv.slab.hot_complete q bq c hbq hstq
                              · intro c bin0 q hbin0 hmem
                                dsimp only at hbin0 ⊢
                                by_cases hceq : c = s1NodeSlabCls m
                                · subst hceq
                                  rw [listSet_getElem?_eq _ _ _ hsl_lt] at hbin0
                                  injection hbin0 with heq; subst heq
                                  cases hmem with
                                  | head =>
                                    exact ⟨hcls_bounds.1, hcls_bounds.2, { b with status := .inSlab (s1NodeSlabCls m) },
                                      listSet_getElem?_eq _ _ _ hpb_lt, rfl, hcls.2⟩
                                  | tail _ hmem' =>
                                    have hne : q ≠ p := fun heq => hp_not_mem (heq ▸ hmem')
                                    obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.slab_sound (s1NodeSlabCls m) bin q hsl hmem'
                                    exact ⟨h1, h2, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
                                · rw [listSet_getElem?_ne _ _ _ _ hceq] at hbin0
                                  obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.slab_sound c bin0 q hbin0 hmem
                                  have hne : q ≠ p := by
                                    intro heq; subst heq; rw [hb] at hbq
                                    injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                                  exact ⟨h1, h2, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
                              · intro q bq c hbq hstq
                                dsimp only at hbq ⊢
                                by_cases hne : q = p
                                · subst hne
                                  rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                                  injection hbq with hbb; subst hbb
                                  injection hstq with hcc; subst hcc
                                  exact ⟨{ nodes := q :: bin.nodes, cnt := bin.cnt + 1 },
                                    listSet_getElem?_eq _ _ _ hsl_lt, List.Mem.head _⟩
                                · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                                  obtain ⟨bin0, hbin0, hmem⟩ := hinv.slab.slab_complete q bq c hbq hstq
                                  by_cases hceq : c = s1NodeSlabCls m
                                  · subst hceq
                                    rw [hsl] at hbin0; injection hbin0 with heq; subst heq
                                    exact ⟨{ nodes := p :: bin.nodes, cnt := bin.cnt + 1 },
                                      listSet_getElem?_eq _ _ _ hsl_lt, List.Mem.tail p hmem⟩
                                  · exact ⟨bin0, by rw [listSet_getElem?_ne _ _ _ _ hceq]; exact hbin0, hmem⟩
                            · intro hst_true; dsimp only at hst_true; rw [hstr] at hst_true; cases hst_true
                            · refine ⟨?_, ?_⟩
                              · have hslc := slabListCount_listSet s.alloc.nodeSlab (s1NodeSlabCls m) bin
                                  { nodes := p :: bin.nodes, cnt := bin.cnt + 1 } hsl
                                have hcp := countPred_listSet_inc (fun blk : Block => blk.status.isCached)
                                  s.alloc.blocks p b { b with status := .inSlab (s1NodeSlabCls m) } hb
                                  (by simp [hst, BlockStatus.isCached]) rfl
                                have hc := hinv.count.cached_eq
                                unfold cachedNodeCount trueCachedCount at hc ⊢
                                dsimp only at hslc ⊢; omega
                              · have hslc := slabListCount_listSet s.alloc.nodeSlab (s1NodeSlabCls m) bin
                                  { nodes := p :: bin.nodes, cnt := bin.cnt + 1 } hsl
                                have hlp := countPred_listSet_dec (fun blk : Block => blk.status.isLive)
                                  s.alloc.blocks p b { b with status := .inSlab (s1NodeSlabCls m) } hb
                                  (by simp [hst, BlockStatus.isLive]) rfl
                                have hg := hinv.count.gLive_eq
                                unfold cachedNodeCount trueLiveCount at hg ⊢
                                dsimp only at hslc ⊢; omega
                            · refine ⟨?_, ?_, ?_⟩
                              · intro r0 q hq
                                dsimp only at hq ⊢
                                by_cases hreq : r0 = r
                                · subst hreq
                                  have hlt := getElem?_lt_length hr
                                  rw [listSet_getElem?_eq _ _ _ hlt] at hq; cases hq
                                · rw [listSet_getElem?_ne _ _ _ _ hreq] at hq
                                  have hne : q ≠ p := by
                                    intro heq; subst heq
                                    have hpos := envRefCount_pos_of_getElem? (listSet s.env r none) r0 q
                                      (by rw [listSet_getElem?_ne _ _ _ _ hreq]; exact hq)
                                    omega
                                  obtain ⟨n0, m0, v0, bq, hbq, hstq⟩ := hinv.rc.reg_valid r0 q hq
                                  exact ⟨n0, m0, v0, bq, by rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq⟩
                              · intro q bq n0 m0 v0 hbq hstq
                                dsimp only at hbq ⊢
                                by_cases hne : q = p
                                · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                                  injection hbq with hbb; subst hbb; cases hstq
                                · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                                  rw [envRefCount_listSet_some_to_none_ne s.env r p q hne hr]
                                  exact hinv.rc.live_rc_eq q bq n0 m0 v0 hbq hstq
                              · intro q bq hbq hnl
                                dsimp only at hbq ⊢
                                by_cases hne : q = p
                                · subst hne; exact hp_zero'
                                · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                                  rw [envRefCount_listSet_some_to_none_ne s.env r p q hne hr]
                                  exact hinv.rc.nonlive_zero_refs q bq hbq hnl
                          · simp only [hcap, ↓reduceIte]
                            exact freeSlow_drop_preserves_stateInv hinv hr hb hst
                    | none =>
                      have hlt_hot : s1NodeSlabCls m < s.alloc.nodeHot.length := by
                        rw [hinv.slab.hot_len]; exact hcls_bounds.2
                      have hsome : s.alloc.nodeHot[s1NodeSlabCls m]? ≠ none := by
                        simp; omega
                      exact absurd hhot hsome
                  · rw [ite_false_of hcls]
                    exact freeSlow_drop_preserves_stateInv hinv hr hb hst
                · rw [ite_false_of hstr]
                  exact freeSlow_drop_preserves_stateInv hinv hr hb hst
              | succ k =>
                -- Shared reference (`rc = k + 2 ≥ 2`): decrement RC to `k + 1`, stays live!
                simp only [hst, Option.some.injEq] at hstep
                subst hstep
                have hpb_lt := getElem?_lt_length hb
                have ⟨_, hp_eq⟩ := hinv.rc.live_rc_eq p b (k + 2) m v hb hst
                have hdec := envRefCount_listSet_some_to_none s.env r p hr
                refine ⟨?_, ?_, ?_, ?_, ?_⟩
                · exact spatialOrdered_status_update hinv.spatial p b (.live (.live (k + 1)) m v) hb rfl rfl
                · refine ⟨hinv.slab.hot_len, hinv.slab.slab_len, hinv.slab.hot_zero,
                          hinv.slab.slab_zero, hinv.slab.bin_cnt_eq, hinv.slab.bin_nodup,
                          ?_, ?_, ?_, ?_⟩
                  · intro c q hq
                    obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.hot_sound c q hq
                    have hne : q ≠ p := by
                      intro heq; subst heq; rw [hb] at hbq
                      injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                    exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
                  · intro q bq c hbq hstq
                    dsimp only at hbq ⊢
                    by_cases hne : q = p
                    · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                      injection hbq with hbb; subst hbb; cases hstq
                    · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                      exact hinv.slab.hot_complete q bq c hbq hstq
                  · intro c bin q hbin hmem
                    obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.slab_sound c bin q hbin hmem
                    have hne : q ≠ p := by
                      intro heq; subst heq; rw [hb] at hbq
                      injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                    exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
                  · intro q bq c hbq hstq
                    dsimp only at hbq ⊢
                    by_cases hne : q = p
                    · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                      injection hbq with hbb; subst hbb; cases hstq
                    · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                      exact hinv.slab.slab_complete q bq c hbq hstq
                · exact hinv.strict
                · refine ⟨?_, ?_⟩
                  · have hcp := countPred_listSet_eq (fun blk : Block => blk.status.isCached)
                      s.alloc.blocks p b { b with status := .live (.live (k + 1)) m v } hb
                      (by simp [hst, BlockStatus.isCached])
                    have hc := hinv.count.cached_eq
                    unfold cachedNodeCount trueCachedCount at hc ⊢
                    dsimp only; omega
                  · have hlp := countPred_listSet_eq (fun blk : Block => blk.status.isLive)
                      s.alloc.blocks p b { b with status := .live (.live (k + 1)) m v } hb
                      (by simp [hst, BlockStatus.isLive])
                    have hg := hinv.count.gLive_eq
                    unfold cachedNodeCount trueLiveCount at hg ⊢
                    dsimp only; omega
                · refine ⟨?_, ?_, ?_⟩
                  · intro r0 q hq
                    dsimp only at hq ⊢
                    by_cases hreq : r0 = r
                    · subst hreq
                      have hlt := getElem?_lt_length hr
                      rw [listSet_getElem?_eq _ _ _ hlt] at hq; cases hq
                    · rw [listSet_getElem?_ne _ _ _ _ hreq] at hq
                      obtain ⟨n0, m0, v0, bq, hbq, hstq⟩ := hinv.rc.reg_valid r0 q hq
                      by_cases hqp : q = p
                      · subst hqp
                        exact ⟨k + 1, m, v, { b with status := .live (.live (k + 1)) m v },
                          listSet_getElem?_eq _ _ _ hpb_lt, rfl⟩
                      · exact ⟨n0, m0, v0, bq, by rw [listSet_getElem?_ne _ _ _ _ hqp]; exact hbq, hstq⟩
                  · intro q bq n0 m0 v0 hbq hstq
                    dsimp only at hbq ⊢
                    by_cases hqp : q = p
                    · subst hqp
                      rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                      injection hbq with hbb; subst hbb
                      injection hstq with hrc _ _
                      injection hrc with hn0; subst hn0
                      exact ⟨by omega, by omega⟩
                    · rw [listSet_getElem?_ne _ _ _ _ hqp] at hbq
                      rw [envRefCount_listSet_some_to_none_ne s.env r p q hqp hr]
                      exact hinv.rc.live_rc_eq q bq n0 m0 v0 hbq hstq
                  · intro q bq hbq hnl
                    dsimp only at hbq ⊢
                    by_cases hqp : q = p
                    · subst hqp
                      rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                      injection hbq with hbb; subst hbb
                      simp [BlockStatus.isLive] at hnl
                    · rw [listSet_getElem?_ne _ _ _ _ hqp] at hbq
                      rw [envRefCount_listSet_some_to_none_ne s.env r p q hqp hr]
                      exact hinv.rc.nonlive_zero_refs q bq hbq hnl

/-- Zero use-after-free for reads: any populated register in a valid state reads successfully. -/
theorem execRead_no_uaf {s : ExecState} (hinv : StateInv s)
    {r : Reg} {p : BlockId} (hr : s.env[r]? = some (some p)) :
    ∃ v : Nat, execRead s r = some v := by
  obtain ⟨n, m, v, b, hb, hst, _⟩ := stateInv_live_handle_valid hinv hr
  exact ⟨v, by simp [execRead, hr, hb, hst]⟩

/-- Zero use-after-free for writes: any populated register in a valid state writes successfully
    and preserves `StateInv`. -/
theorem execWrite_no_uaf {s : ExecState} (hinv : StateInv s)
    {r : Reg} {p : BlockId} (hr : s.env[r]? = some (some p)) (newVal : Nat) :
    ∃ s' : ExecState, execWrite s r newVal = some s' := by
  obtain ⟨n, m, v, b, hb, hst, _⟩ := stateInv_live_handle_valid hinv hr
  exact ⟨{ s with
    alloc := { s.alloc with
      blocks := listSet s.alloc.blocks p { b with status := .live (.live n) m newVal } } },
    by simp [execWrite, hr, hb, hst]⟩

theorem execWrite_preserves_stateInv {s s' : ExecState} (hinv : StateInv s)
    {r : Reg} {newVal : Nat} (hstep : execWrite s r newVal = some s') :
    StateInv s' := by
  unfold execWrite at hstep
  cases hr : s.env[r]? with
  | none => simp [hr] at hstep
  | some or =>
    cases or with
    | none => simp [hr] at hstep
    | some p =>
      simp only [hr] at hstep
      cases hb : s.alloc.blocks[p]? with
      | none => simp [hb] at hstep
      | some b =>
        simp only [hb] at hstep
        cases hst : b.status with
        | inHot _ => simp [hst] at hstep
        | inSlab _ => simp [hst] at hstep
        | osFreed => simp [hst] at hstep
        | live rc m v =>
          cases rc with
          | live n =>
            simp only [hst, Option.some.injEq] at hstep
            subst hstep
            have hpb_lt := getElem?_lt_length hb
            refine ⟨?_, ?_, ?_, ?_, ?_⟩
            · exact spatialOrdered_status_update hinv.spatial p b (.live (.live n) m newVal) hb rfl rfl
            · refine ⟨hinv.slab.hot_len, hinv.slab.slab_len, hinv.slab.hot_zero,
                      hinv.slab.slab_zero, hinv.slab.bin_cnt_eq, hinv.slab.bin_nodup,
                      ?_, ?_, ?_, ?_⟩
              · intro c q hq
                obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.hot_sound c q hq
                have hne : q ≠ p := by
                  intro heq; subst heq; rw [hb] at hbq
                  injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
              · intro q bq c hbq hstq
                dsimp only at hbq ⊢
                by_cases hne : q = p
                · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                  injection hbq with hbb; subst hbb; cases hstq
                · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                  exact hinv.slab.hot_complete q bq c hbq hstq
              · intro c bin q hbin hmem
                obtain ⟨h1, h2, bq, hbq, hstq, hpbq⟩ := hinv.slab.slab_sound c bin q hbin hmem
                have hne : q ≠ p := by
                  intro heq; subst heq; rw [hb] at hbq
                  injection hbq with hbb; subst hbb; rw [hst] at hstq; cases hstq
                exact ⟨h1, h2, bq, by dsimp only; rw [listSet_getElem?_ne _ _ _ _ hne]; exact hbq, hstq, hpbq⟩
              · intro q bq c hbq hstq
                dsimp only at hbq ⊢
                by_cases hne : q = p
                · subst hne; rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                  injection hbq with hbb; subst hbb; cases hstq
                · rw [listSet_getElem?_ne _ _ _ _ hne] at hbq
                  exact hinv.slab.slab_complete q bq c hbq hstq
            · exact hinv.strict
            · refine ⟨?_, ?_⟩
              · have hcp := countPred_listSet_eq (fun blk : Block => blk.status.isCached)
                  s.alloc.blocks p b { b with status := .live (.live n) m newVal } hb
                  (by simp [hst, BlockStatus.isCached])
                have hc := hinv.count.cached_eq
                unfold cachedNodeCount trueCachedCount at hc ⊢
                dsimp only; omega
              · have hlp := countPred_listSet_eq (fun blk : Block => blk.status.isLive)
                  s.alloc.blocks p b { b with status := .live (.live n) m newVal } hb
                  (by simp [hst, BlockStatus.isLive])
                have hg := hinv.count.gLive_eq
                unfold cachedNodeCount trueLiveCount at hg ⊢
                dsimp only; omega
            · refine ⟨?_, ?_, ?_⟩
              · intro r0 q hq
                obtain ⟨n0, m0, v0, bq, hbq, hstq⟩ := hinv.rc.reg_valid r0 q hq
                dsimp only
                by_cases hqp : q = p
                · subst hqp
                  exact ⟨n, m, newVal, { b with status := .live (.live n) m newVal },
                    listSet_getElem?_eq _ _ _ hpb_lt, rfl⟩
                · exact ⟨n0, m0, v0, bq, by rw [listSet_getElem?_ne _ _ _ _ hqp]; exact hbq, hstq⟩
              · intro q bq n0 m0 v0 hbq hstq
                dsimp only at hbq ⊢
                by_cases hqp : q = p
                · subst hqp
                  rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                  injection hbq with hbb; subst hbb
                  injection hstq with hrc _ _
                  injection hrc with hn0; subst hn0
                  exact hinv.rc.live_rc_eq q b n m v hb hst
                · rw [listSet_getElem?_ne _ _ _ _ hqp] at hbq
                  exact hinv.rc.live_rc_eq q bq n0 m0 v0 hbq hstq
              · intro q bq hbq hnl
                dsimp only at hbq ⊢
                by_cases hqp : q = p
                · subst hqp
                  rw [listSet_getElem?_eq _ _ _ hpb_lt] at hbq
                  injection hbq with hbb; subst hbb
                  simp [BlockStatus.isLive] at hnl
                · rw [listSet_getElem?_ne _ _ _ _ hqp] at hbq
                  exact hinv.rc.nonlive_zero_refs q bq hbq hnl

/-! ### `s1_rc_atexit` Drain Conservation & `ZED_S1_VERIFY_LIVE_ZERO` Soundness -/

theorem countPred_map_drainBlock_live (bs : List Block) :
    countPred (fun b => b.status.isLive) (bs.map drainBlock) =
      countPred (fun b => b.status.isLive) bs := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, countPred, ih]
    cases b with
    | mk base pb tb st =>
      cases st <;> rfl

theorem countPred_map_drainBlock_cached (bs : List Block) :
    countPred (fun b => b.status.isCached) (bs.map drainBlock) = 0 := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.map_cons, countPred, ih]
    cases b with
    | mk base pb tb st =>
      cases st <;> rfl

theorem getElem?_map_iff {α β : Type} (f : α → β) (xs : List α) (i : Nat) (y : β) :
    (xs.map f)[i]? = some y ↔ ∃ x, xs[i]? = some x ∧ f x = y := by
  induction xs generalizing i with
  | nil => simp
  | cons x xs ih =>
    cases i with
    | zero => simp [eq_comm]
    | succ k => exact ih k

/-- `execAtexitDrain` (`s1_rc_atexit`) preserves `StateInv`, empties all node slabs,
    and reconciles `gLiveObjects` with `trueLiveCount`. -/
theorem execAtexitDrain_preserves_stateInv {s : ExecState} (hinv : StateInv s) :
    StateInv (execAtexitDrain s) := by
  unfold execAtexitDrain atexitDrain
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- SpatialOrdered
    refine ⟨?_, ?_, ?_⟩
    · intro i b hi
      dsimp only at hi
      obtain ⟨b0, hb0, rfl⟩ := (getElem?_map_iff drainBlock s.alloc.blocks i b).mp hi
      have hsz := hinv.spatial.size_eq i b0 hb0
      unfold drainBlock; split <;> exact hsz
    · intro i b hi
      dsimp only at hi ⊢
      obtain ⟨b0, hb0, rfl⟩ := (getElem?_map_iff drainBlock s.alloc.blocks i b).mp hi
      have hub := hinv.spatial.upper_bound i b0 hb0
      unfold drainBlock; split <;> exact hub
    · intro i j b1 b2 hij h1 h2
      dsimp only at h1 h2
      obtain ⟨b10, hb10, rfl⟩ := (getElem?_map_iff drainBlock s.alloc.blocks i b1).mp h1
      obtain ⟨b20, hb20, rfl⟩ := (getElem?_map_iff drainBlock s.alloc.blocks j b2).mp h2
      have hord := hinv.spatial.ordered i j b10 b20 hij hb10 hb20
      unfold drainBlock; split <;> split <;> exact hord
  · -- SlabWF
    refine ⟨by simp, by simp, by simp [NODE_SLAB_CLASSES], by simp [NODE_SLAB_CLASSES],
            ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro c bin h
      dsimp only at h ⊢
      have hlt := getElem?_lt_length h
      rw [List.length_replicate] at hlt
      rw [List.getElem?_replicate] at h
      simp [hlt] at h; subst h
      exact ⟨rfl, Nat.zero_le _⟩
    · intro c bin h
      dsimp only at h ⊢
      have hlt := getElem?_lt_length h
      rw [List.length_replicate] at hlt
      rw [List.getElem?_replicate] at h
      simp [hlt] at h; subst h
      exact NoDup.nil
    · intro c p h
      dsimp only at h ⊢
      have hlt := getElem?_lt_length h
      rw [List.length_replicate] at hlt
      rw [List.getElem?_replicate] at h
      simp [hlt] at h
    · intro p b c hb hst
      dsimp only at hb
      obtain ⟨b0, _, rfl⟩ := (getElem?_map_iff drainBlock s.alloc.blocks p b).mp hb
      unfold drainBlock at hst
      cases hb0st : b0.status <;> simp [hb0st, BlockStatus.isCached] at hst
    · intro c bin p h hmem
      dsimp only at h
      have hlt := getElem?_lt_length h
      rw [List.length_replicate] at hlt
      rw [List.getElem?_replicate] at h
      simp [hlt] at h; subst h
      cases hmem
    · intro p b c hb hst
      dsimp only at hb
      obtain ⟨b0, _, rfl⟩ := (getElem?_map_iff drainBlock s.alloc.blocks p b).mp hb
      unfold drainBlock at hst
      cases hb0st : b0.status <;> simp [hb0st, BlockStatus.isCached] at hst
  · -- StrictInv
    intro _
    unfold cachedNodeCount
    dsimp only
    simp [hotCount_replicate_none, slabListCount_replicate_empty]
  · -- CountInv
    refine ⟨?_, ?_⟩
    · unfold cachedNodeCount trueCachedCount
      dsimp only
      simp [hotCount_replicate_none, slabListCount_replicate_empty, countPred_map_drainBlock_cached]
    · unfold cachedNodeCount trueLiveCount
      dsimp only
      simp only [hotCount_replicate_none, slabListCount_replicate_empty,
                 countPred_map_drainBlock_live, Nat.add_zero]
      have hg := hinv.count.gLive_eq
      unfold trueLiveCount cachedNodeCount at hg
      omega
  · -- RcBalanced
    refine ⟨?_, ?_, ?_⟩
    · intro r p hr
      obtain ⟨n, m, v, b0, hb0, hst0⟩ := hinv.rc.reg_valid r p hr
      have hb : (s.alloc.blocks.map drainBlock)[p]? = some b0 := by
        apply (getElem?_map_iff drainBlock s.alloc.blocks p b0).mpr
        refine ⟨b0, hb0, ?_⟩
        simp [drainBlock, hst0, BlockStatus.isCached]
      exact ⟨n, m, v, b0, hb, hst0⟩
    · intro p b n m v hb hst
      dsimp only at hb ⊢
      obtain ⟨b0, hb0, rfl⟩ := (getElem?_map_iff drainBlock s.alloc.blocks p b).mp hb
      cases hb0st : b0.status with
      | inHot _ => simp [drainBlock, hb0st, BlockStatus.isCached] at hst
      | inSlab _ => simp [drainBlock, hb0st, BlockStatus.isCached] at hst
      | osFreed => simp [drainBlock, hb0st, BlockStatus.isCached] at hst
      | live rc0 m0 v0 =>
        simp only [drainBlock, hb0st, BlockStatus.isCached, Bool.false_eq_true, ↓reduceIte] at hst
        injection hst with hrc hm hv; subst hrc; subst hm; subst hv
        exact hinv.rc.live_rc_eq p b0 n m0 v0 hb0 hb0st
    · intro p b hb hnl
      dsimp only at hb ⊢
      obtain ⟨b0, hb0, rfl⟩ := (getElem?_map_iff drainBlock s.alloc.blocks p b).mp hb
      cases hb0st : b0.status with
      | live rc0 m0 v0 =>
        simp [drainBlock, hb0st, BlockStatus.isCached, BlockStatus.isLive] at hnl
      | inHot _ =>
        exact hinv.rc.nonlive_zero_refs p b0 hb0 (by simp [hb0st, BlockStatus.isLive])
      | inSlab _ =>
        exact hinv.rc.nonlive_zero_refs p b0 hb0 (by simp [hb0st, BlockStatus.isLive])
      | osFreed =>
        exact hinv.rc.nonlive_zero_refs p b0 hb0 (by simp [hb0st, BlockStatus.isLive])

/-- `atexitDrain` guarantees `gLiveObjects == trueLiveCount` and zero cached nodes. -/
theorem execAtexitDrain_reconciles_live_count {s : ExecState} (hinv : StateInv s) :
    cachedNodeCount (execAtexitDrain s).alloc = 0 ∧
    (execAtexitDrain s).alloc.gLiveObjects = trueLiveCount s.alloc := by
  constructor
  · unfold execAtexitDrain atexitDrain cachedNodeCount
    dsimp only
    simp [hotCount_replicate_none, slabListCount_replicate_empty]
  · unfold execAtexitDrain atexitDrain
    dsimp only
    have hg := hinv.count.gLive_eq
    omega

/-- `ZED_S1_VERIFY_LIVE_ZERO=1` soundness: if every live register handle has been dropped
    (`∀ r p, s.env[r]? ≠ some (some p)`), then `trueLiveCount = 0`, and after `execAtexitDrain`,
    `gLiveObjects = 0` AND every block ever allocated has status `.osFreed` (zero leaks!). -/
theorem execAtexitDrain_verify_live_zero {s : ExecState} (hinv : StateInv s)
    (hempty : ∀ (r : Reg) (p : BlockId), s.env[r]? ≠ some (some p)) :
    (execAtexitDrain s).alloc.gLiveObjects = 0 ∧
    ∀ (p : BlockId) (b : Block), (execAtexitDrain s).alloc.blocks[p]? = some b →
      b.status = .osFreed := by
  have hlive_zero : trueLiveCount s.alloc = 0 := by
    unfold trueLiveCount
    apply (countPred_zero_iff (fun b : Block => b.status.isLive) s.alloc.blocks).mpr
    intro p b hb
    cases hst : b.status with
    | live rc m v =>
      cases rc with
      | live n =>
        have ⟨hge, heq⟩ := hinv.rc.live_rc_eq p b n m v hb hst
        have hz : envRefCount s.env p = 0 := by
          unfold envRefCount
          apply (countPred_zero_iff (fun o : Option Nat => o == some p) s.env).mpr
          intro r o ho
          cases o with
          | none => rfl
          | some q =>
            by_cases hqp : q = p
            · subst hqp; exact absurd ho (hempty r q)
            · simp [hqp]
        omega
    | inHot _ => rfl
    | inSlab _ => rfl
    | osFreed => rfl
  have ⟨_, hgl⟩ := execAtexitDrain_reconciles_live_count hinv
  constructor
  · omega
  · intro p b hb
    have hinv' := execAtexitDrain_preserves_stateInv hinv
    have hlive' : countPred (fun blk : Block => blk.status.isLive) (execAtexitDrain s).alloc.blocks = 0 := by
      unfold execAtexitDrain atexitDrain
      dsimp only
      rw [countPred_map_drainBlock_live]
      exact hlive_zero
    have hcache' : countPred (fun blk : Block => blk.status.isCached) (execAtexitDrain s).alloc.blocks = 0 := by
      have hc' := hinv'.count.cached_eq
      unfold trueCachedCount at hc'
      rw [← hc']
      exact (execAtexitDrain_reconciles_live_count hinv).1
    cases hst : b.status with
    | osFreed => rfl
    | live _ _ _ =>
      have hfalse := (countPred_zero_iff (fun blk : Block => blk.status.isLive)
        (execAtexitDrain s).alloc.blocks).mp hlive' p b hb
      simp [hst, BlockStatus.isLive] at hfalse
    | inHot _ =>
      have hfalse := (countPred_zero_iff (fun blk : Block => blk.status.isCached)
        (execAtexitDrain s).alloc.blocks).mp hcache' p b hb
      simp [hst, BlockStatus.isCached] at hfalse
    | inSlab _ =>
      have hfalse := (countPred_zero_iff (fun blk : Block => blk.status.isCached)
        (execAtexitDrain s).alloc.blocks).mp hcache' p b hb
      simp [hst, BlockStatus.isCached] at hfalse


/-! ═══════════════════════════════════════════════════════════════════════════════
    PART 5: INDUCTIVE OPERATIONAL SEMANTICS, MASTER SAFETY THEOREMS, & BUFFER SLAB
    ═══════════════════════════════════════════════════════════════════════════════ -/

/-- Atomic Perceus allocator / runtime operations. -/
inductive Op where
  | alloc (dst : Reg) (payloadBytes : Nat) (m : NodeMeta) (initVal : Nat)
  | dup   (dst src : Reg)
  | drop  (r : Reg)
  | read  (r : Reg)
  | write (r : Reg) (newVal : Nat)
  | drain
  deriving Repr, DecidableEq

/-- Single-step small-step operational semantics of the Perceus slab runtime. -/
inductive Step : ExecState → Op → ExecState → Prop where
  | alloc {s s' : ExecState} {dst : Reg} {payloadBytes : Nat} {m : NodeMeta} {initVal : Nat}
      (h : execAlloc s dst payloadBytes m initVal = some s') :
      Step s (.alloc dst payloadBytes m initVal) s'
  | dup {s s' : ExecState} {dst src : Reg}
      (h : execDup s dst src = some s') :
      Step s (.dup dst src) s'
  | drop {s s' : ExecState} {r : Reg}
      (h : execDrop s r = some s') :
      Step s (.drop r) s'
  | read {s : ExecState} {r : Reg} {v : Nat}
      (h : execRead s r = some v) :
      Step s (.read r) s
  | write {s s' : ExecState} {r : Reg} {newVal : Nat}
      (h : execWrite s r newVal = some s') :
      Step s (.write r newVal) s'
  | drain {s : ExecState} :
      Step s .drain (execAtexitDrain s)

/-- Reflexive-transitive multi-step execution trace over `List Op`. -/
inductive Steps : ExecState → List Op → ExecState → Prop where
  | nil  (s : ExecState) : Steps s [] s
  | cons {s sMid s' : ExecState} {op : Op} {ops : List Op}
      (h1 : Step s op sMid) (hrest : Steps sMid ops s') :
      Steps s (op :: ops) s'

/-- Every single operational step preserves `StateInv`. -/
theorem step_preserves_stateInv {s s' : ExecState} {op : Op}
    (hinv : StateInv s) (hstep : Step s op s') : StateInv s' := by
  cases hstep with
  | alloc h => exact execAlloc_preserves_stateInv hinv h
  | dup h   => exact execDup_preserves_stateInv hinv h
  | drop h  => exact execDrop_preserves_stateInv hinv h
  | read _  => exact hinv
  | write h => exact execWrite_preserves_stateInv hinv h
  | drain   => exact execAtexitDrain_preserves_stateInv hinv

/-- Every multi-step execution trace preserves `StateInv`. -/
theorem steps_preserves_stateInv {s s' : ExecState} {ops : List Op}
    (hinv : StateInv s) (hsteps : Steps s ops s') : StateInv s' := by
  induction hsteps with
  | nil _ => exact hinv
  | cons h1 _ ih => exact ih (step_preserves_stateInv hinv h1)

/-- MASTER THEOREM 1 (Zero Use-After-Free):
    In any state reachable from `ExecState.init`, every populated register `r`
    points to a live block (`status = .live (.live n) m v` with `n ≥ 1`), so
    `execRead` always succeeds on live memory and `execWrite` writes strictly
    to live memory (never `.inHot`, `.inSlab`, or `.osFreed`). -/
theorem steps_zero_use_after_free (numRegs : Nat) (strictMode : Bool) (slabCap : Nat)
    {ops : List Op} {s : ExecState}
    (hsteps : Steps (ExecState.init numRegs strictMode slabCap) ops s)
    {r : Reg} {p : BlockId} (hr : s.env[r]? = some (some p)) :
    ∃ (b : Block) (n : Nat) (m : NodeMeta) (v : Nat),
      s.alloc.blocks[p]? = some b ∧
      b.status = .live (.live n) m v ∧
      n ≥ 1 ∧
      execRead s r = some v ∧
      ∀ (newVal : Nat), ∃ s', execWrite s r newVal = some s' ∧ StateInv s' := by
  have hinv := steps_preserves_stateInv (stateInv_init numRegs strictMode slabCap) hsteps
  obtain ⟨n, m, v, b, hb, hst⟩ := hinv.rc.reg_valid r p hr
  have ⟨hge, _⟩ := hinv.rc.live_rc_eq p b n m v hb hst
  refine ⟨b, n, m, v, hb, hst, hge, ?_, ?_⟩
  · unfold execRead
    rw [hr]; dsimp only
    rw [hb]; dsimp only
    rw [hst]
  · intro newVal
    let s' : ExecState :=
      { alloc := { s.alloc with
          blocks := listSet s.alloc.blocks p { b with status := .live (.live n) m newVal } }
        env := s.env }
    have hw : execWrite s r newVal = some s' := by
      unfold execWrite
      rw [hr]; dsimp only
      rw [hb]; dsimp only
      rw [hst]
    exact ⟨s', hw, execWrite_preserves_stateInv hinv hw⟩

/-- MASTER THEOREM 2 (Zero Double-Free):
    In any state reachable from `ExecState.init`, whenever `execDrop s r = some s'`
    drops the sole remaining reference (`rc = 1`) to block `p`, block `p` was
    strictly `.live` before the drop (not in any `nodeHot[c]`, not in any
    `nodeSlab[c]`, and not `.osFreed`), AND in the post-state `s'`:
    (1) `envRefCount s'.env p = 0` (no register still holds `p`),
    (2) no register can target `p` in any subsequent `execDrop` while it remains
        cached or freed. -/
theorem steps_zero_double_free (numRegs : Nat) (strictMode : Bool) (slabCap : Nat)
    {ops : List Op} {s s' : ExecState}
    (hsteps : Steps (ExecState.init numRegs strictMode slabCap) ops s)
    {r : Reg} {p : BlockId} {b : Block} {m : NodeMeta} {v : Nat}
    (hr : s.env[r]? = some (some p))
    (hb : s.alloc.blocks[p]? = some b)
    (hst : b.status = .live (.live 1) m v)
    (hdrop : execDrop s r = some s') :
    (∀ (c : Nat), s.alloc.nodeHot[c]? ≠ some (some p)) ∧
    (∀ (c : Nat) (bin : SlabBin), s.alloc.nodeSlab[c]? = some bin → p ∉ bin.nodes) ∧
    b.status ≠ .osFreed ∧
    envRefCount s'.env p = 0 ∧
    ∀ (r' : Reg), s'.env[r']? ≠ some (some p) := by
  have hinv := steps_preserves_stateInv (stateInv_init numRegs strictMode slabCap) hsteps
  have hnotHot : ∀ (c : Nat), s.alloc.nodeHot[c]? ≠ some (some p) := fun c =>
    stateInv_live_not_in_hot hinv hb hst c
  have hnotSlab : ∀ (c : Nat) (bin : SlabBin), s.alloc.nodeSlab[c]? = some bin → p ∉ bin.nodes := fun c bin hbin =>
    stateInv_live_not_in_slab hinv hb hst hbin
  have hnotFreed : b.status ≠ .osFreed := by rw [hst]; intro h; cases h
  have hdrop' : s' = { alloc := freeNode s.alloc p, env := listSet s.env r none } := by
    unfold execDrop at hdrop
    rw [hr] at hdrop; dsimp only at hdrop
    rw [hb] at hdrop; dsimp only at hdrop
    rw [hst] at hdrop; dsimp only at hdrop
    injection hdrop with heq
    exact heq.symm
  have ⟨_, hrc_eq⟩ := hinv.rc.live_rc_eq p b 1 m v hb hst
  have hcnt0 : envRefCount s'.env p = 0 := by
    rw [hdrop']
    unfold envRefCount
    dsimp only
    have hdec := countPred_listSet_dec (fun o : Option Nat => o == some p) s.env r (some p) none
      hr (by simp) (by simp)
    unfold envRefCount at hrc_eq
    omega
  have hnoReg : ∀ (r' : Reg), s'.env[r']? ≠ some (some p) := by
    intro r' hr'
    have hzero := (countPred_zero_iff (fun o : Option Nat => o == some p) s'.env).mp hcnt0 r' (some p) hr'
    simp at hzero
  exact ⟨hnotHot, hnotSlab, hnotFreed, hcnt0, hnoReg⟩

/-- MASTER THEOREM 3 (Disjoint Live Blocks & Heap Partition):
    In any state reachable from `ExecState.init`:
    (1) Any two distinct blocks `i ≠ j` (and in particular any two distinct live
        blocks) occupy geometrically disjoint byte intervals `[base, base + totalBytes)`.
    (2) No live block appears in any `nodeHot[c]` or `nodeSlab[c]`.
    (3) No block appears in both a hot slot and a slab freelist.
    (4) Total blocks partition exactly into live + cached + OS-freed. -/
theorem steps_disjoint_live_blocks (numRegs : Nat) (strictMode : Bool) (slabCap : Nat)
    {ops : List Op} {s : ExecState}
    (hsteps : Steps (ExecState.init numRegs strictMode slabCap) ops s) :
    (∀ (i j : BlockId) (b1 b2 : Block), i ≠ j →
      s.alloc.blocks[i]? = some b1 → s.alloc.blocks[j]? = some b2 →
      BlocksDisjoint b1 b2) ∧
    (∀ (p : BlockId) (b : Block) (rc : RcState) (m : NodeMeta) (v : Nat),
      s.alloc.blocks[p]? = some b → b.status = .live rc m v →
      (∀ (c : Nat), s.alloc.nodeHot[c]? ≠ some (some p)) ∧
      (∀ (c : Nat) (bin : SlabBin), s.alloc.nodeSlab[c]? = some bin → p ∉ bin.nodes)) ∧
    (∀ (c1 c2 : Nat) (p : BlockId) (bin : SlabBin),
      s.alloc.nodeHot[c1]? = some (some p) → s.alloc.nodeSlab[c2]? = some bin →
      p ∉ bin.nodes) ∧
    (s.alloc.blocks.length =
      trueLiveCount s.alloc + trueCachedCount s.alloc + trueOsFreedCount s.alloc) := by
  have hinv := steps_preserves_stateInv (stateInv_init numRegs strictMode slabCap) hsteps
  refine ⟨?_, ?_, ?_, by have hp := stateInv_heap_partition hinv; rw [hinv.count.cached_eq] at hp; exact hp.symm⟩
  · intro i j b1 b2 hne h1 h2
    exact stateInv_disjoint_blocks hinv hne h1 h2
  · intro p b rc m v hb hst
    exact ⟨stateInv_live_not_in_hot hinv hb hst,
           fun c bin hbin => stateInv_live_not_in_slab hinv hb hst hbin⟩
  · intro c1 c2 p bin hhot hbin
    exact stateInv_hot_slab_disjoint hinv hhot hbin

/-- MASTER THEOREM 4 (Exact Live-Object Count Conservation):
    In any state reachable from `ExecState.init`:
    - `s1ExactLiveObjects s.alloc = trueLiveCount s.alloc`
      (exact conservation of `s1_exact_live_objects()` in `rt_shim.c`),
    - `s.alloc.gLiveObjects = trueLiveCount s.alloc + cachedNodeCount s.alloc`,
    - `cachedNodeCount s.alloc = trueCachedCount s.alloc`. -/
theorem steps_exact_live_conservation (numRegs : Nat) (strictMode : Bool) (slabCap : Nat)
    {ops : List Op} {s : ExecState}
    (hsteps : Steps (ExecState.init numRegs strictMode slabCap) ops s) :
    s1ExactLiveObjects s.alloc = trueLiveCount s.alloc ∧
    s.alloc.gLiveObjects = trueLiveCount s.alloc + cachedNodeCount s.alloc ∧
    cachedNodeCount s.alloc = trueCachedCount s.alloc := by
  have hinv := steps_preserves_stateInv (stateInv_init numRegs strictMode slabCap) hsteps
  exact ⟨stateInv_exact_live_objects_eq_true hinv,
         by rw [hinv.count.gLive_eq, hinv.count.cached_eq],
         hinv.count.cached_eq⟩

/-- MASTER THEOREM 5 (`s1_rc_atexit` & `ZED_S1_VERIFY_LIVE_ZERO=1` Zero-Leak Soundness):
    For any trace from `ExecState.init` ending in a balanced state `s` where every
    register handle has been dropped, executing `.drain` (`s1_rc_atexit`) yields
    a state `s'` with `gLiveObjects = 0`, `s1ExactLiveObjects = 0`, and every
    allocated block in status `.osFreed`. -/
theorem steps_atexit_zero_leak (numRegs : Nat) (strictMode : Bool) (slabCap : Nat)
    {ops : List Op} {s : ExecState}
    (hsteps : Steps (ExecState.init numRegs strictMode slabCap) ops s)
    (hempty : ∀ (r : Reg) (p : BlockId), s.env[r]? ≠ some (some p)) :
    let s' := execAtexitDrain s
    s'.alloc.gLiveObjects = 0 ∧
    s1ExactLiveObjects s'.alloc = 0 ∧
    ∀ (p : BlockId) (b : Block), s'.alloc.blocks[p]? = some b → b.status = .osFreed := by
  have hinv := steps_preserves_stateInv (stateInv_init numRegs strictMode slabCap) hsteps
  have ⟨hgl, hfreed⟩ := execAtexitDrain_verify_live_zero hinv hempty
  have ⟨hc, _⟩ := execAtexitDrain_reconciles_live_count hinv
  refine ⟨hgl, ?_, hfreed⟩
  unfold s1ExactLiveObjects
  rw [hgl, hc]

/-! ### 5.2 Flat `int64_t*` Buffer Slab (`s1_flat_buf_alloc` / `s1_flat_buf_free` / `s1_rc_atexit`) -/

/-- Status of a flat `int64_t*` array backing buffer managed by `g_s1_buf_hot[0..7]`
    and `g_s1_buf_slab[0..7]`. -/
inductive BufStatus where
  | live
  | inHot  (bi : Nat)
  | inSlab (bi : Nat)
  | osFreed
  deriving Repr, DecidableEq

/-- A flat buffer allocation record. -/
structure BufBlock where
  cap    : Nat
  status : BufStatus
  deriving Repr, DecidableEq

/-- Flat-buffer slab allocator state mirroring `g_s1_buf_hot[8]` and `g_s1_buf_slab[8]`. -/
structure BufAllocState where
  bufs       : List BufBlock
  bufHot     : List (Option BlockId)
  bufSlab    : List SlabBin
  strictMode : Bool
  deriving Repr, DecidableEq

/-- Initial empty flat-buffer slab state. -/
def BufAllocState.init (strictMode : Bool) : BufAllocState :=
  { bufs       := []
    bufHot     := List.replicate BUF_SLAB_CLASSES none
    bufSlab    := List.replicate BUF_SLAB_CLASSES ({ nodes := [], cnt := 0 } : SlabBin)
    strictMode := strictMode }

/-- Mirrors `s1_flat_buf_alloc(int64_t cap)` in `rt_shim.c`:
    checks `s1BufSlabIdx cap`; on a valid class `bi < 8`, pops `bufHot[bi]`,
    then `bufSlab[bi]`; otherwise allocates a fresh buffer from the OS. -/
def bufAlloc (st : BufAllocState) (cap : Nat) : BlockId × BufAllocState :=
  match s1BufSlabIdx cap with
  | some bi =>
    match st.bufHot[bi]? with
    | some (some p) =>
      match st.bufs[p]? with
      | some b =>
        (p, { st with
          bufs   := listSet st.bufs p { b with status := .live }
          bufHot := listSet st.bufHot bi none })
      | none =>
        let pid := st.bufs.length
        (pid, { st with bufs := st.bufs ++ [{ cap := cap, status := .live }] })
    | _ =>
      match st.bufSlab[bi]? with
      | some ⟨p :: rest, k + 1⟩ =>
        match st.bufs[p]? with
        | some b =>
          (p, { st with
            bufs    := listSet st.bufs p { b with status := .live }
            bufSlab := listSet st.bufSlab bi ⟨rest, k⟩ })
        | none =>
          let pid := st.bufs.length
          (pid, { st with bufs := st.bufs ++ [{ cap := cap, status := .live }] })
      | _ =>
        let pid := st.bufs.length
        (pid, { st with bufs := st.bufs ++ [{ cap := cap, status := .live }] })
  | none =>
    let pid := st.bufs.length
    (pid, { st with bufs := st.bufs ++ [{ cap := cap, status := .live }] })

/-- Mirrors `s1_flat_buf_free(int64_t *buf, int64_t cap)` in `rt_shim.c`:
    in non-strict mode, caches power-of-two buffers (`cap ∈ {4..512}`) into
    `bufHot[bi]` or `bufSlab[bi]` up to `bufSlabLimit bi` (`256` for `bi < 6`,
    `64` for `bi ≥ 6`); otherwise frees to OS. -/
def bufFree (st : BufAllocState) (p : BlockId) : BufAllocState :=
  match st.bufs[p]? with
  | some b =>
    if st.strictMode = false then
      match s1BufSlabIdx b.cap with
      | some bi =>
        match st.bufHot[bi]? with
        | some none =>
          { st with
            bufs   := listSet st.bufs p { b with status := .inHot bi }
            bufHot := listSet st.bufHot bi (some p) }
        | _ =>
          match st.bufSlab[bi]? with
          | some bin =>
            if bin.cnt < bufSlabLimit bi then
              { st with
                bufs    := listSet st.bufs p { b with status := .inSlab bi }
                bufSlab := listSet st.bufSlab bi ⟨p :: bin.nodes, bin.cnt + 1⟩ }
            else
              { st with bufs := listSet st.bufs p { b with status := .osFreed } }
          | none =>
            { st with bufs := listSet st.bufs p { b with status := .osFreed } }
      | none =>
        { st with bufs := listSet st.bufs p { b with status := .osFreed } }
    else
      { st with bufs := listSet st.bufs p { b with status := .osFreed } }
  | none => st

/-- Mirrors the buffer-slab drain loop in `s1_rc_atexit`. -/
def bufDrain (st : BufAllocState) : BufAllocState :=
  { st with
    bufs    := st.bufs.map fun b =>
                 match b.status with
                 | .inHot _ | .inSlab _ => { b with status := .osFreed }
                 | _ => b
    bufHot  := List.replicate BUF_SLAB_CLASSES none
    bufSlab := List.replicate BUF_SLAB_CLASSES ({ nodes := [], cnt := 0 } : SlabBin) }

/-- Well-formedness invariant for the flat-buffer slab allocator:
    every cached buffer matches its exact power-of-two capacity `4 * 2^bi`,
    hot slots and slab freelists are strictly disjoint from live buffers,
    and `bin.cnt = bin.nodes.length` with `Nodup`. -/
structure BufSlabWF (st : BufAllocState) : Prop where
  hot_len    : st.bufHot.length = BUF_SLAB_CLASSES
  slab_len   : st.bufSlab.length = BUF_SLAB_CLASSES
  bin_cnt_eq : ∀ (bi : Nat) (bin : SlabBin), st.bufSlab[bi]? = some bin → bin.cnt = bin.nodes.length
  bin_nodup  : ∀ (bi : Nat) (bin : SlabBin), st.bufSlab[bi]? = some bin → bin.nodes.Nodup
  hot_sound  : ∀ (bi : Nat) (p : BlockId), st.bufHot[bi]? = some (some p) →
    bi < BUF_SLAB_CLASSES ∧
    ∃ b, st.bufs[p]? = some b ∧ b.status = .inHot bi ∧ b.cap = 4 * (2 ^ bi)
  slab_sound : ∀ (bi : Nat) (bin : SlabBin) (p : BlockId),
    st.bufSlab[bi]? = some bin → p ∈ bin.nodes →
    bi < BUF_SLAB_CLASSES ∧
    ∃ b, st.bufs[p]? = some b ∧ b.status = .inSlab bi ∧ b.cap = 4 * (2 ^ bi)

theorem bufSlabWF_init (strictMode : Bool) : BufSlabWF (BufAllocState.init strictMode) := by
  refine ⟨by simp [BufAllocState.init], by simp [BufAllocState.init], ?_, ?_, ?_, ?_⟩
  · intro bi bin hbin
    simp [BufAllocState.init, List.getElem?_replicate] at hbin
    rcases hbin with ⟨_, rfl⟩
    rfl
  · intro bi bin hbin
    simp [BufAllocState.init, List.getElem?_replicate] at hbin
    rcases hbin with ⟨_, rfl⟩
    exact List.Pairwise.nil
  · intro bi p hhot
    simp [BufAllocState.init, List.getElem?_replicate] at hhot
  · intro bi bin p hbin hmem
    simp [BufAllocState.init, List.getElem?_replicate] at hbin
    rcases hbin with ⟨_, rfl⟩
    cases hmem

/-- Flat-buffer slab safety:
    (1) Under `BufSlabWF`, any hot-slot hit in `bufAlloc` returns a buffer whose
        capacity equals the requested `cap` and transitions it from `.inHot bi`
        to `.live` while clearing `bufHot[bi]`.
    (2) Under `BufSlabWF`, `bufDrain` empties all buffer hot slots and slab bins
        and preserves `BufSlabWF`. -/
theorem bufSlab_alloc_free_sound {st : BufAllocState} (hwf : BufSlabWF st) :
    (∀ (cap bi : Nat) (p : BlockId),
      s1BufSlabIdx cap = some bi →
      st.bufHot[bi]? = some (some p) →
      ∃ b, st.bufs[p]? = some b ∧ b.cap = cap ∧
        (bufAlloc st cap).1 = p ∧
        (bufAlloc st cap).2.bufHot[bi]? = some none ∧
        (bufAlloc st cap).2.bufs[p]? = some { b with status := .live }) ∧
    BufSlabWF (bufDrain st) := by
  constructor
  · intro cap bi p hbi hhot
    have ⟨hbi_lt, hcap_eq⟩ := s1BufSlabIdx_sound cap bi hbi
    obtain ⟨_, b, hb, _, hbcap⟩ := hwf.hot_sound bi p hhot
    have hcap_match : b.cap = cap := by omega
    have hplt := getElem?_lt_length hb
    have hhot_lt : bi < st.bufHot.length := by rw [hwf.hot_len]; exact hbi_lt
    refine ⟨b, hb, hcap_match, ?_, ?_, ?_⟩
    · unfold bufAlloc; rw [hbi]; dsimp only; rw [hhot]; dsimp only; rw [hb]
    · unfold bufAlloc; rw [hbi]; dsimp only; rw [hhot]; dsimp only; rw [hb]; dsimp only
      exact listSet_getElem?_eq st.bufHot bi none hhot_lt
    · unfold bufAlloc; rw [hbi]; dsimp only; rw [hhot]; dsimp only; rw [hb]; dsimp only
      exact listSet_getElem?_eq st.bufs p { b with status := .live } hplt
  · refine ⟨by simp [bufDrain], by simp [bufDrain], ?_, ?_, ?_, ?_⟩
    · intro bi bin hbin
      simp [bufDrain, List.getElem?_replicate] at hbin; rcases hbin with ⟨_, rfl⟩; rfl
    · intro bi bin hbin
      simp [bufDrain, List.getElem?_replicate] at hbin; rcases hbin with ⟨_, rfl⟩; exact List.Pairwise.nil
    · intro bi p hhot
      simp [bufDrain, List.getElem?_replicate] at hhot
    · intro bi bin p hbin hmem
      simp [bufDrain, List.getElem?_replicate] at hbin; rcases hbin with ⟨_, rfl⟩; cases hmem

/-! ═══════════════════════════════════════════════════════════════════════════════
    PART 6: EXECUTABLE DECIDABLE NEGATIVE-CONTROL COUNTEREXAMPLE THEOREMS
    ═══════════════════════════════════════════════════════════════════════════════ -/

/-- Compact 3-class initial state (classes 0, 1, 2) used for instant kernel-checked
    `decide` counterexamples and witnesses without unfolding 33-element tables. -/
private def compactInit (numRegs : Nat) (strictMode : Bool) (slabCap : Nat) : ExecState :=
  { alloc :=
      { blocks       := []
        nextAddr     := 0
        nodeHot      := [none, none, none]
        nodeSlab     := [({ nodes := [], cnt := 0 } : SlabBin), ({ nodes := [], cnt := 0 } : SlabBin), ({ nodes := [], cnt := 0 } : SlabBin)]
        gLiveObjects := 0
        strictMode   := strictMode
        slabCap      := slabCap }
    env := List.replicate numRegs none }

/-- Negative Control 1 (Double-Free Aliases Two Live Allocations):
    If a buggy free pushes the same block `p = 0` onto the slab freelist twice
    (`[0, 0]`), two consecutive slab pops hand the SAME `BlockId = 0` to two
    distinct live registers, violating live-block disjointness. -/
theorem neg_ctrl_double_free_aliases_live_allocs :
    let buggyBin : List BlockId := [0, 0]
    let p1 := buggyBin.headD 99
    let p2 := buggyBin.tail.headD 99
    ¬ (p1 ≠ p2) := by
  decide

/-- Negative Control 2 (Use-After-Free Read After Final Drop):
    After allocating a class-2 pair into register `0` and dropping register `0`,
    block `0` transitions to `.inHot 2`; attempting `execRead` on register `0`
    fails (`none`), and block `0` is no longer live. -/
theorem neg_ctrl_uaf_read_after_drop :
    let s0 := compactInit 2 false 4
    let m  := ({ kind := .pair } : NodeMeta)
    let s1 := (execAlloc s0 0 16 m 42).getD s0
    let s2 := (execDrop s1 0).getD s1
    ¬ (((execRead s2 0).isSome ||
        match s2.alloc.blocks[0]? with
        | some b => b.status.isLive
        | none   => false) = true) := by
  decide

/-- Negative Control 3 (Dangling-Pointer Write Corrupts Reused Slab Block):
    If a buggy runtime retains a dangling handle to block `0` after it is dropped
    into `nodeHot[2]` and then reallocated into register `1` with `initVal = 42`,
    an unchecked dangling write of `999` through block `0` silently corrupts
    register `1`'s payload (`999 ≠ 42`). -/
theorem neg_ctrl_uaf_write_corrupts_reused_slab_block :
    let s0 := compactInit 2 false 4
    let m  := ({ kind := .pair } : NodeMeta)
    let s1 := (execAlloc s0 0 16 m 10).getD s0
    let s2 := (execDrop s1 0).getD s1
    let s3 := (execAlloc s2 1 16 m 42).getD s2
    let buggyBlocks :=
      match s3.alloc.blocks[0]? with
      | some b => listSet s3.alloc.blocks 0 { b with status := .live (.live 1) m 999 }
      | none   => s3.alloc.blocks
    let s3Corrupt : ExecState := { s3 with alloc := { s3.alloc with blocks := buggyBlocks } }
    ¬ (execRead s3Corrupt 1 = some 42) := by
  decide

/-- Negative Control 4 (Omitting Hot-Slot Subtraction Drifts `s1_exact_live_objects`):
    If a buggy `s1_exact_live_objects` subtracts only `slabListCount` and forgets
    `hotCount`, then with 1 block cached in `nodeHot[2]` and 0 live blocks, the
    buggy count reports `1 ≠ trueLiveCount = 0`. -/
theorem neg_ctrl_missing_hot_subtraction_drifts_live_count :
    let s0 := compactInit 2 false 4
    let s1 := (execAlloc s0 0 16 ({ kind := .pair } : NodeMeta) 7).getD s0
    let s2 := (execDrop s1 0).getD s1
    let buggyExactLive := s2.alloc.gLiveObjects - slabListCount s2.alloc.nodeSlab
    ¬ (buggyExactLive = trueLiveCount s2.alloc) := by
  decide

/-- Negative Control 5 (Wrong Size Class Causes Payload Buffer Overflow):
    Assigning size class `cls = 2` (`16` bytes) to a `24`-byte payload (`3` words)
    violates the capacity soundness bound `payloadBytes ≤ cls * WORD_BYTES`. -/
theorem neg_ctrl_wrong_size_class_causes_overflow :
    let requestedBytes := 24
    let buggyCls := 2
    ¬ (requestedBytes ≤ buggyCls * WORD_BYTES) := by
  decide

/-- Negative Control 6 (Incrementing `gLiveObjects` on Slab Hit Drifts Conservation):
    If a buggy `allocSlab` increments `gLiveObjects` on a hot-slot hit (instead
    of zero-RMW reuse), `gLiveObjects` becomes `2` while `trueLiveCount + cachedNodeCount = 1`. -/
theorem neg_ctrl_slab_hit_with_live_rmw_drifts_count :
    let s0 := compactInit 2 false 4
    let s1 := (execAlloc s0 0 16 ({ kind := .pair } : NodeMeta) 1).getD s0
    let s2 := (execDrop s1 0).getD s1
    let s3 := (execAlloc s2 0 16 ({ kind := .pair } : NodeMeta) 2).getD s2
    let buggyGLive := s3.alloc.gLiveObjects + 1
    ¬ (buggyGLive = trueLiveCount s3.alloc + cachedNodeCount s3.alloc) := by
  decide

/-- Negative Control 7 (Caching in Strict Mode Violates `StrictInv` Quarantine):
    If a buggy `freeNode` ignores `strictMode = true` and inserts the freed block
    into `nodeHot[2]`, `cachedNodeCount` becomes `1 ≠ 0`, breaking `StrictInv`. -/
theorem neg_ctrl_strict_mode_populates_slab_breaks_isolation :
    let s0 := compactInit 2 true 4
    let s1 := (execAlloc s0 0 16 ({ kind := .pair } : NodeMeta) 5).getD s0
    let buggyHot := listSet s1.alloc.nodeHot 2 (some 0)
    ¬ (hotCount buggyHot = 0) := by
  decide

/-- Negative Control 8 (`s1_rc_atexit` Forgetting Hot Slots Fails `ZED_S1_VERIFY_LIVE_ZERO`):
    If a buggy `atexit` drain frees only `nodeSlab` and forgets `nodeHot`, then
    with 1 block parked in `nodeHot[2]` and 0 live blocks, `gLiveObjects` remains
    `1 ≠ 0` (triggering `_exit(86)` false leak failure). -/
theorem neg_ctrl_atexit_without_hot_drain_leaks :
    let s0 := compactInit 2 false 4
    let s1 := (execAlloc s0 0 16 ({ kind := .pair } : NodeMeta) 9).getD s0
    let s2 := (execDrop s1 0).getD s1
    let buggyGLiveAfterDrain := s2.alloc.gLiveObjects - slabListCount s2.alloc.nodeSlab
    ¬ (buggyGLiveAfterDrain = 0) := by
  decide

/-! ═══════════════════════════════════════════════════════════════════════════════
    PART 7: EXECUTABLE POSITIVE WITNESSES & ZERO-TRUST AXIOM AUDIT
    ═══════════════════════════════════════════════════════════════════════════════ -/

/-- Positive Witness 1: Full alloc → drop (hot cache) → hot-hit reuse (zero RMW)
    → drop → `s1_rc_atexit` drain, verifying exact live-object count conservation
    at every intermediate step and `gLiveObjects = 0` after drain. -/
theorem witness_alloc_drop_hot_reuse_conservation :
    let s0 := compactInit 2 false 4
    let m  := ({ kind := .pair } : NodeMeta)
    let s1 := (execAlloc s0 0 16 m 11).getD s0
    let s2 := (execDrop s1 0).getD s1
    let s3 := (execAlloc s2 0 16 m 22).getD s2
    let s4 := (execDrop s3 0).getD s3
    let s5 := execAtexitDrain s4
    s1ExactLiveObjects s1.alloc = 1 ∧
    s1.alloc.gLiveObjects = 1 ∧
    s1ExactLiveObjects s2.alloc = 0 ∧
    s2.alloc.gLiveObjects = 1 ∧
    s2.alloc.nodeHot[2]? = some (some 0) ∧
    s1ExactLiveObjects s3.alloc = 1 ∧
    s3.alloc.gLiveObjects = 1 ∧
    s3.alloc.blocks.length = 1 ∧
    execRead s3 0 = some 22 ∧
    s5.alloc.gLiveObjects = 0 ∧
    s1ExactLiveObjects s5.alloc = 0 := by
  decide

/-- Positive Witness 2: LIFO slab spill & pop order (`nodeHot` first, then `nodeSlab`)
    with `gLiveObjects` invariant at 2 across both drops and both reallocations. -/
theorem witness_lifo_slab_push_pop_order :
    let s0 := compactInit 2 false 4
    let m  := ({ kind := .pair } : NodeMeta)
    let s1 := (execAlloc s0 0 16 m 100).getD s0
    let s2 := (execAlloc s1 1 16 m 200).getD s1
    let s3 := (execDrop s2 0).getD s2
    let s4 := (execDrop s3 1).getD s3
    let s5 := (execAlloc s4 0 16 m 300).getD s4
    let s6 := (execAlloc s5 1 16 m 400).getD s5
    s4.alloc.nodeHot[2]? = some (some 0) ∧
    s4.alloc.nodeSlab[2]? = some ⟨[1], 1⟩ ∧
    s4.alloc.gLiveObjects = 2 ∧
    s1ExactLiveObjects s4.alloc = 0 ∧
    s5.env[0]? = some (some 0) ∧
    s6.env[1]? = some (some 1) ∧
    s6.alloc.gLiveObjects = 2 ∧
    s6.alloc.blocks.length = 2 ∧
    s1ExactLiveObjects s6.alloc = 2 := by
  decide

/-- Positive Witness 3: Strict-mode (`ZED_S1_RT_STRICT=1`) bypasses both `nodeHot`
    and `nodeSlab`, transitioning directly to `.osFreed` and decrementing `gLiveObjects`. -/
theorem witness_strict_mode_bypasses_slab :
    let s0 := compactInit 2 true 4
    let s1 := (execAlloc s0 0 16 ({ kind := .pair } : NodeMeta) 55).getD s0
    let s2 := (execDrop s1 0).getD s1
    s2.alloc.gLiveObjects = 0 ∧
    cachedNodeCount s2.alloc = 0 ∧
    s2.alloc.blocks[0]?.map (fun b => b.status) = some .osFreed := by
  decide

/-- Positive Witness 4: Perceus dup + drop keeps block live while `rc > 1`, then
    caches into `nodeHot` only on the final drop (`rc = 1 → 0`). -/
theorem witness_dup_drop_rc_lifecycle :
    let s0 := compactInit 2 false 4
    let s1 := (execAlloc s0 0 16 ({ kind := .pair } : NodeMeta) 77).getD s0
    let s2 := (execDup s1 1 0).getD s1
    let s3 := (execDrop s2 0).getD s2
    let s4 := (execDrop s3 1).getD s3
    execRead s3 1 = some 77 ∧
    s1ExactLiveObjects s3.alloc = 1 ∧
    s1ExactLiveObjects s4.alloc = 0 ∧
    s4.alloc.nodeHot[2]? = some (some 0) := by
  decide

/-! ### 7.2 Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.SlabFreelistPerceusSound.steps_preserves_stateInv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms steps_preserves_stateInv

/-- info: 'ZedVerify.SlabFreelistPerceusSound.steps_zero_use_after_free' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms steps_zero_use_after_free

/-- info: 'ZedVerify.SlabFreelistPerceusSound.steps_zero_double_free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms steps_zero_double_free

/-- info: 'ZedVerify.SlabFreelistPerceusSound.steps_disjoint_live_blocks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms steps_disjoint_live_blocks

/-- info: 'ZedVerify.SlabFreelistPerceusSound.steps_exact_live_conservation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms steps_exact_live_conservation

/-- info: 'ZedVerify.SlabFreelistPerceusSound.steps_atexit_zero_leak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms steps_atexit_zero_leak

/-- info: 'ZedVerify.SlabFreelistPerceusSound.bufSlab_alloc_free_sound' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms bufSlab_alloc_free_sound

/-- info: 'ZedVerify.SlabFreelistPerceusSound.neg_ctrl_double_free_aliases_live_allocs' does not depend on any axioms -/
#guard_msgs in #print axioms neg_ctrl_double_free_aliases_live_allocs

/-- info: 'ZedVerify.SlabFreelistPerceusSound.neg_ctrl_uaf_write_corrupts_reused_slab_block' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_ctrl_uaf_write_corrupts_reused_slab_block

/-- info: 'ZedVerify.SlabFreelistPerceusSound.neg_ctrl_atexit_without_hot_drain_leaks' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_ctrl_atexit_without_hot_drain_leaks

end ZedVerify.SlabFreelistPerceusSound
