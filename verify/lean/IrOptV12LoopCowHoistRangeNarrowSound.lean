/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Soundness of Beyond-Perceus V12 Loop COW Hoist & i64 Range Narrowing
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/IrOptV12LoopCowHoistRangeNarrowSound.lean

  Formalizes and proves the two core soundness invariants of Beyond-Perceus V12:
    1. Loop COW Uniqueness Hoisting:
       Preheader `ensure_unique` establishes `rc == 1` before loop entry, and
       in-place loop updates (`directSet`) inductively preserve `rc == 1`, heap
       well-formedness, zero inner-loop allocations, and external-alias
       non-interference across arbitrary iteration counts, proving exact
       equivalence to per-iteration copy-on-write (`cowSet`).
    2. Static i64 Half-Range Narrowing (`[lo, hi] ⊆ [-2^62, 2^62 - 1]`):
       Every signed 64-bit addition, subtraction, and negation over operands
       statically proven within `[-2^62, 2^62 - 1]` stays strictly within
       `[-2^63, 2^63 - 1]`, guaranteeing zero 64-bit signed overflow and
       bit-exact agreement between raw `BitVec 64` instructions and mathematical
       `Int` semantics.
    3. Combined V12 Loop Kernel Soundness & Sharp Negative Controls:
       Combines preheader COW hoisting with unboxed `BitVec 64` loop updates
       and exhibits counterexamples showing both preconditions are necessary
       and sharp.

  Zero external imports (pure Lean 4 core + Init), fully kernel-checked proofs.
-/

namespace ZedVerify.IrOptV12LoopCowHoistRangeNarrowSound

/-! ============================================================================
    Part 1: Reference-Counted Heap, Preheader `ensure_unique`, & Loop COW Hoist
    ============================================================================ -/

abbrev Addr := Nat

/-- Fixed-length functional integer array buffer. -/
structure IntArr where
  len : Nat
  get : Nat → Int

/-- In-bounds guarded functional element update. -/
def IntArr.set (b : IntArr) (i : Nat) (v : Int) : IntArr :=
  if i < b.len then
    { len := b.len, get := fun j => if j = i then v else b.get j }
  else b

/-- A heap-allocated reference-counted array cell. -/
structure Cell where
  rc  : Nat
  buf : IntArr

/-- Reference-counted heap with a monotonically increasing fresh address cursor. -/
structure Heap where
  nextAddr : Addr
  cells    : Addr → Option Cell

def Heap.rcOf (h : Heap) (a : Addr) : Nat :=
  match h.cells a with
  | some c => c.rc
  | none   => 0

def Heap.bufOf (h : Heap) (a : Addr) : Option IntArr :=
  match h.cells a with
  | some c => some c.buf
  | none   => none

/-- Heap well-formedness: addresses `≥ nextAddr` are free; live cells have `rc > 0`. -/
structure HeapWF (h : Heap) : Prop where
  fresh_none  : ∀ a, h.nextAddr ≤ a → h.cells a = none
  live_rc_pos : ∀ a c, h.cells a = some c → 0 < c.rc

/-- In-place buffer overwrite at `a`, leaving `rc` and all other cells unchanged. -/
def Heap.writeBuf (h : Heap) (a : Addr) (b : IntArr) : Heap :=
  { nextAddr := h.nextAddr
    cells := fun x =>
      if x = a then
        match h.cells a with
        | some c => some { rc := c.rc, buf := b }
        | none   => none
      else h.cells x }

/-- Reference-count update at `a`, leaving buffer and all other cells unchanged. -/
def Heap.setRc (h : Heap) (a : Addr) (r : Nat) : Heap :=
  { nextAddr := h.nextAddr
    cells := fun x =>
      if x = a then
        match h.cells a with
        | some c => some { rc := r, buf := c.buf }
        | none   => none
      else h.cells x }

/-- Allocate a fresh unique (`rc = 1`) array cell at `h.nextAddr`. -/
def Heap.allocUnique (h : Heap) (b : IntArr) : Heap × Addr :=
  let a := h.nextAddr
  ({ nextAddr := a + 1
     cells := fun x => if x = a then some { rc := 1, buf := b } else h.cells x }, a)

/-- Preheader `ensure_unique(a)`: zero-copy when `rc = 1`, clone with `rc = 1` when `rc > 1`. -/
def ensureUnique (h : Heap) (a : Addr) : Heap × Addr :=
  match h.cells a with
  | none => (h, a)
  | some c =>
    if c.rc = 1 then (h, a)
    else (h.setRc a (c.rc - 1)).allocUnique c.buf

/-- Direct in-place element update (zero RC check, zero allocation). -/
def directSet (h : Heap) (a : Addr) (i : Nat) (v : Int) : Heap :=
  match h.bufOf a with
  | none   => h
  | some b => h.writeBuf a (b.set i v)

/-- Unoptimized copy-on-write element update: `ensureUnique` followed by `directSet`. -/
def cowSet (h : Heap) (a : Addr) (i : Nat) (v : Int) : Heap × Addr :=
  let p := ensureUnique h a
  (directSet p.1 p.2 i v, p.2)

/-- Unoptimized `n`-iteration COW loop starting at iteration index `k0`. -/
def cowLoop (idxFn : Nat → IntArr → Nat) (valFn : Nat → IntArr → Int) :
    Nat → Nat → Heap → Addr → Heap × Addr
  | 0, _, h, a => (h, a)
  | n + 1, k, h, a =>
    let v := match h.bufOf a with | some b => valFn k b | none => 0
    let idx := match h.bufOf a with | some b => idxFn k b | none => 0
    let p := cowSet h a idx v
    cowLoop idxFn valFn n (k + 1) p.1 p.2

/-- Inner loop of V12 hoisted COW pass: `n` iterations of `directSet` with zero RC checks. -/
def directLoop (idxFn : Nat → IntArr → Nat) (valFn : Nat → IntArr → Int) :
    Nat → Nat → Heap → Addr → Heap
  | 0, _, h, _ => h
  | n + 1, k, h, a =>
    let v := match h.bufOf a with | some b => valFn k b | none => 0
    let idx := match h.bufOf a with | some b => idxFn k b | none => 0
    directLoop idxFn valFn n (k + 1) (directSet h a idx v) a

/-- Complete V12 hoisted COW loop: one preheader `ensureUnique`, then `directLoop`. -/
def hoistedCowLoop (idxFn : Nat → IntArr → Nat) (valFn : Nat → IntArr → Int)
    (n k0 : Nat) (h : Heap) (a : Addr) : Heap × Addr :=
  let p := ensureUnique h a
  (directLoop idxFn valFn n k0 p.1 p.2, p.2)

private theorem live_lt_next {h : Heap} (hwf : HeapWF h) {a : Addr} {c : Cell}
    (hc : h.cells a = some c) : a < h.nextAddr := by
  cases Nat.lt_or_ge a h.nextAddr with
  | inl hlt => exact hlt
  | inr hge => rw [hwf.fresh_none a hge] at hc; cases hc

private theorem setRc_preserves_wf {h : Heap} (hwf : HeapWF h) {a : Addr} {r : Nat}
    (hr : 0 < r) : HeapWF (h.setRc a r) := by
  constructor
  · intro x hx
    simp only [Heap.setRc] at hx ⊢
    split
    · rename_i heq; subst heq; rw [hwf.fresh_none x hx]
    · exact hwf.fresh_none x hx
  · intro x c hc
    simp only [Heap.setRc] at hc
    split at hc
    · cases hca : h.cells a with
      | none => rw [hca] at hc; cases hc
      | some old =>
        rw [hca] at hc; injection hc with hceq; rw [← hceq]; exact hr
    · exact hwf.live_rc_pos x c hc

private theorem allocUnique_preserves_wf {h : Heap} (hwf : HeapWF h) (b : IntArr) :
    HeapWF (h.allocUnique b).1 := by
  constructor
  · intro x hx
    simp only [Heap.allocUnique] at hx ⊢
    have hne : x ≠ h.nextAddr := Nat.ne_of_gt (Nat.lt_of_succ_le hx)
    simp [hne, hwf.fresh_none x (Nat.le_of_succ_le hx)]
  · intro x c hc
    simp only [Heap.allocUnique] at hc
    split at hc
    · injection hc with hceq; rw [← hceq]; exact Nat.zero_lt_one
    · exact hwf.live_rc_pos x c hc

/-- **Theorem 1 (`ensureUnique_preserves_wf`)**:
    Preheader `ensureUnique` preserves heap well-formedness for every address `a`. -/
theorem ensureUnique_preserves_wf {h : Heap} (hwf : HeapWF h) (a : Addr) :
    HeapWF (ensureUnique h a).1 := by
  unfold ensureUnique
  cases hca : h.cells a with
  | none => exact hwf
  | some c =>
    dsimp only
    split
    · exact hwf
    · rename_i hne1
      have hpos : 0 < c.rc := hwf.live_rc_pos a c hca
      have hsub : 0 < c.rc - 1 := by omega
      exact allocUnique_preserves_wf (setRc_preserves_wf hwf hsub) c.buf

/-- **Theorem 2 (`ensureUnique_unique_rc`)**:
    For any live address `a`, preheader `ensureUnique` establishes `rc == 1`. -/
theorem ensureUnique_unique_rc {h : Heap} {a : Addr} {c : Cell}
    (hca : h.cells a = some c) :
    (ensureUnique h a).1.rcOf (ensureUnique h a).2 = 1 := by
  unfold ensureUnique; rw [hca]; dsimp only
  split
  · rename_i h1; simp [Heap.rcOf, hca, h1]
  · simp [Heap.rcOf, Heap.allocUnique]

/-- **Theorem 3 (`ensureUnique_preserves_buf`)**:
    Preheader `ensureUnique` preserves exact array buffer contents at the returned address. -/
theorem ensureUnique_preserves_buf {h : Heap} {a : Addr} {c : Cell}
    (hca : h.cells a = some c) :
    (ensureUnique h a).1.bufOf (ensureUnique h a).2 = some c.buf := by
  unfold ensureUnique; rw [hca]; dsimp only
  split
  · simp [Heap.bufOf, hca]
  · simp [Heap.bufOf, Heap.allocUnique]

/-- **Theorem 4 (`ensureUnique_zero_copy_when_unique`)**:
    When `rc(a) = 1`, `ensureUnique` is a zero-copy, zero-allocation identity. -/
theorem ensureUnique_zero_copy_when_unique {h : Heap} {a : Addr}
    (hrc : h.rcOf a = 1) :
    ensureUnique h a = (h, a) := by
  unfold ensureUnique Heap.rcOf at *
  cases hca : h.cells a with
  | none => simp [hca] at hrc
  | some c => simp [hca] at hrc; simp [hrc]

/-- **Theorem 5 (`ensureUnique_shared_preserves_old_alias`)**:
    When `a` is shared (`rc(a) > 1`), `ensureUnique` allocates a fresh distinct address,
    leaves the original address `a`'s buffer untouched, and decrements `rc(a)` by 1. -/
theorem ensureUnique_shared_preserves_old_alias {h : Heap} (hwf : HeapWF h)
    {a : Addr} {c : Cell} (hca : h.cells a = some c) (hgt : 1 < c.rc) :
    let p := ensureUnique h a
    p.2 ≠ a ∧ p.1.bufOf a = some c.buf ∧ p.1.rcOf a = c.rc - 1 := by
  have hlt : a < h.nextAddr := live_lt_next hwf hca
  have hne1 : c.rc ≠ 1 := by omega
  have hneAddr : a ≠ h.nextAddr := Nat.ne_of_lt hlt
  have hneSymm : h.nextAddr ≠ a := Nat.ne_of_gt hlt
  simp only [ensureUnique, hca, hne1, ↓reduceIte, Heap.allocUnique, Heap.setRc,
             Heap.bufOf, Heap.rcOf]
  exact ⟨hneSymm, by simp [hneAddr], by simp [hneAddr]⟩

/-- **Theorem 6 (`ensureUnique_other_cells_unchanged`)**:
    Preheader `ensureUnique` leaves every previously live cell `b ≠ a` untouched. -/
theorem ensureUnique_other_cells_unchanged {h : Heap}
    {a b : Addr} (hne : b ≠ a) (hblt : b < h.nextAddr) :
    (ensureUnique h a).1.cells b = h.cells b := by
  unfold ensureUnique
  cases hca : h.cells a with
  | none => rfl
  | some c =>
    dsimp only
    split
    · rfl
    · have hneNext : b ≠ h.nextAddr := Nat.ne_of_lt hblt
      simp [Heap.allocUnique, Heap.setRc, hneNext, hne]

/-- **Theorem 7 (`ensureUnique_idempotent`)**:
    Calling `ensureUnique` twice on a live address is identical to calling it once. -/
theorem ensureUnique_idempotent {h : Heap} {a : Addr} {c : Cell}
    (hca : h.cells a = some c) :
    let p := ensureUnique h a
    ensureUnique p.1 p.2 = p :=
  ensureUnique_zero_copy_when_unique (ensureUnique_unique_rc hca)

/-- **Theorem 8 (`directSet_preserves_wf`)**:
    In-place `directSet` preserves heap well-formedness. -/
theorem directSet_preserves_wf {h : Heap} (hwf : HeapWF h) (a : Addr) (i : Nat) (v : Int) :
    HeapWF (directSet h a i v) := by
  unfold directSet Heap.bufOf
  cases hca : h.cells a with
  | none => exact hwf
  | some c =>
    dsimp only
    constructor
    · intro x hx
      simp only [Heap.writeBuf] at hx ⊢
      split
      · rename_i heq; subst heq; rw [hwf.fresh_none x hx]
      · exact hwf.fresh_none x hx
    · intro x c' hc'
      simp only [Heap.writeBuf] at hc'
      split at hc'
      · rw [hca] at hc'; injection hc' with hceq; rw [← hceq]
        exact hwf.live_rc_pos a c hca
      · exact hwf.live_rc_pos x c' hc'

/-- **Theorem 9 (`directSet_preserves_rc`)**:
    In-place `directSet` preserves `rcOf` at every address `x` (including `rc == 1` at `a`). -/
theorem directSet_preserves_rc (h : Heap) (a x : Addr) (i : Nat) (v : Int) :
    (directSet h a i v).rcOf x = h.rcOf x := by
  unfold directSet Heap.bufOf Heap.rcOf
  cases hca : h.cells a with
  | none => rfl
  | some c =>
    simp only [Heap.writeBuf]
    by_cases hxa : x = a
    · subst hxa; simp [hca]
    · simp [hxa]

/-- **Theorem 10 (`directSet_other_cells_unchanged`)**:
    In-place `directSet` at `a` never modifies any other address `b ≠ a`. -/
theorem directSet_other_cells_unchanged (h : Heap) {a b : Addr} (hne : b ≠ a)
    (i : Nat) (v : Int) :
    (directSet h a i v).cells b = h.cells b := by
  unfold directSet Heap.bufOf
  cases h.cells a with
  | none => rfl
  | some c => simp [Heap.writeBuf, hne]

/-- **Theorem 11 (`cowSet_eq_directSet_when_unique`)**:
    Whenever `h.rcOf a = 1`, `cowSet` reduces identically to `directSet` with no clone. -/
theorem cowSet_eq_directSet_when_unique {h : Heap} {a : Addr} (hrc : h.rcOf a = 1)
    (i : Nat) (v : Int) :
    cowSet h a i v = (directSet h a i v, a) := by
  unfold cowSet; rw [ensureUnique_zero_copy_when_unique hrc]

/-- **Theorem 12 (`directLoop_invariant`)**:
    Loop induction invariant: starting from `HeapWF h` and `h.rcOf a = 1`, after any
    `n` iterations of `directLoop`, `HeapWF` holds, `rc(a) == 1` holds, `nextAddr` is
    unchanged (zero inner-loop allocations), and every `b ≠ a` is untouched. -/
theorem directLoop_invariant (idxFn : Nat → IntArr → Nat) (valFn : Nat → IntArr → Int) :
    ∀ (n k : Nat) (h : Heap) (a : Addr),
      HeapWF h → h.rcOf a = 1 →
      let h' := directLoop idxFn valFn n k h a
      HeapWF h' ∧ h'.rcOf a = 1 ∧ h'.nextAddr = h.nextAddr ∧
      (∀ b, b ≠ a → h'.cells b = h.cells b)
  | 0, _, _, _, hwf, hrc => ⟨hwf, hrc, rfl, fun _ _ => rfl⟩
  | n + 1, k, h, a, hwf, hrc => by
    dsimp only [directLoop]
    let v := match h.bufOf a with | some b => valFn k b | none => 0
    let idx := match h.bufOf a with | some b => idxFn k b | none => 0
    let h1 := directSet h a idx v
    have hwf1 : HeapWF h1 := directSet_preserves_wf hwf a idx v
    have hrc1 : h1.rcOf a = 1 := by rw [directSet_preserves_rc]; exact hrc
    have hnext1 : h1.nextAddr = h.nextAddr := by
      show (directSet h a idx v).nextAddr = h.nextAddr
      unfold directSet Heap.bufOf; cases h.cells a <;> rfl
    have hother1 : ∀ b, b ≠ a → h1.cells b = h.cells b :=
      fun b hne => directSet_other_cells_unchanged h hne idx v
    have ih := directLoop_invariant idxFn valFn n (k + 1) h1 a hwf1 hrc1
    exact ⟨ih.1, ih.2.1, ih.2.2.1.trans hnext1, fun b hne => (ih.2.2.2 b hne).trans (hother1 b hne)⟩

/-- **Theorem 13 (`directLoop_eq_cowLoop_when_unique`)**:
    Once `h.rcOf a = 1`, `n` iterations of `directLoop` yield the exact same heap and
    address as `n` iterations of `cowLoop`. -/
theorem directLoop_eq_cowLoop_when_unique (idxFn : Nat → IntArr → Nat)
    (valFn : Nat → IntArr → Int) :
    ∀ (n k : Nat) (h : Heap) (a : Addr),
      h.rcOf a = 1 →
      (directLoop idxFn valFn n k h a, a) = cowLoop idxFn valFn n k h a
  | 0, _, _, _, _ => rfl
  | n + 1, k, h, a, hrc => by
    dsimp only [directLoop, cowLoop]
    let v := match h.bufOf a with | some b => valFn k b | none => 0
    let idx := match h.bufOf a with | some b => idxFn k b | none => 0
    rw [cowSet_eq_directSet_when_unique hrc idx v]
    have hrc1 : (directSet h a idx v).rcOf a = 1 := by
      rw [directSet_preserves_rc]; exact hrc
    exact directLoop_eq_cowLoop_when_unique idxFn valFn n (k + 1) (directSet h a idx v) a hrc1

/-- **Theorem 14 (`v12_cow_hoist_sound`)**:
    Main V12 Loop COW Hoist Soundness Theorem: for any live address `a` (unique or
    shared) and any non-empty loop (`n + 1` iterations), hoisting `ensureUnique` into the
    preheader followed by `directLoop` produces the exact same `(Heap, Addr)` as
    per-iteration `cowLoop`. -/
theorem v12_cow_hoist_sound (idxFn : Nat → IntArr → Nat) (valFn : Nat → IntArr → Int)
    {h : Heap} {a : Addr} {c : Cell} (hca : h.cells a = some c) (n k0 : Nat) :
    hoistedCowLoop idxFn valFn (n + 1) k0 h a = cowLoop idxFn valFn (n + 1) k0 h a := by
  unfold hoistedCowLoop
  dsimp only [directLoop, cowLoop, cowSet]
  have hbufH : h.bufOf a = some c.buf := by simp [Heap.bufOf, hca]
  have hbufP : (ensureUnique h a).1.bufOf (ensureUnique h a).2 = some c.buf :=
    ensureUnique_preserves_buf hca
  rw [hbufH, hbufP]; dsimp only
  have hrc1 : (directSet (ensureUnique h a).1 (ensureUnique h a).2
                (idxFn k0 c.buf) (valFn k0 c.buf)).rcOf (ensureUnique h a).2 = 1 := by
    rw [directSet_preserves_rc]; exact ensureUnique_unique_rc hca
  exact directLoop_eq_cowLoop_when_unique idxFn valFn n (k0 + 1) _ _ hrc1

/-- **Theorem 15 (`v12_cow_hoist_zero_iter_safe`)**:
    For a zero-iteration loop (`n = 0`), preheader `ensureUnique` preserves the returned
    buffer contents and establishes `rc == 1`. -/
theorem v12_cow_hoist_zero_iter_safe (idxFn : Nat → IntArr → Nat)
    (valFn : Nat → IntArr → Int) {h : Heap} {a : Addr} {c : Cell}
    (hca : h.cells a = some c) (k0 : Nat) :
    let p := hoistedCowLoop idxFn valFn 0 k0 h a
    p.1.bufOf p.2 = some c.buf ∧ p.1.rcOf p.2 = 1 :=
  ⟨ensureUnique_preserves_buf hca, ensureUnique_unique_rc hca⟩

/-- **Theorem 16 (`v12_cow_hoist_external_alias_noninterference`)**:
    If `a` was shared (`rc > 1`) before the loop, after `n` iterations of `hoistedCowLoop`,
    the original address `a` retains its untouched original buffer and positive `rc - 1`. -/
theorem v12_cow_hoist_external_alias_noninterference (idxFn : Nat → IntArr → Nat)
    (valFn : Nat → IntArr → Int) {h : Heap} (hwf : HeapWF h) {a : Addr} {c : Cell}
    (hca : h.cells a = some c) (hgt : 1 < c.rc) (n k0 : Nat) :
    let res := hoistedCowLoop idxFn valFn n k0 h a
    res.1.bufOf a = some c.buf ∧ res.1.rcOf a = c.rc - 1 := by
  unfold hoistedCowLoop
  have halias := ensureUnique_shared_preserves_old_alias hwf hca hgt
  have hinv := directLoop_invariant idxFn valFn n k0 (ensureUnique h a).1 (ensureUnique h a).2
                 (ensureUnique_preserves_wf hwf a) (ensureUnique_unique_rc hca)
  have hcellA : (directLoop idxFn valFn n k0 (ensureUnique h a).1 (ensureUnique h a).2).cells a =
      (ensureUnique h a).1.cells a := hinv.2.2.2 a halias.1.symm
  exact ⟨by unfold Heap.bufOf; rw [hcellA]; exact halias.2.1,
         by unfold Heap.rcOf; rw [hcellA]; exact halias.2.2⟩

/-- **Theorem 17 (`v12_cow_hoist_zero_inner_allocs`)**:
    After preheader `ensureUnique`, `directLoop` performs zero heap allocations across all
    `n` iterations and maintains `rc == 1` at exit. -/
theorem v12_cow_hoist_zero_inner_allocs (idxFn : Nat → IntArr → Nat)
    (valFn : Nat → IntArr → Int) {h : Heap} (hwf : HeapWF h) {a : Addr} {c : Cell}
    (hca : h.cells a = some c) (n k0 : Nat) :
    let p := ensureUnique h a
    let res := hoistedCowLoop idxFn valFn n k0 h a
    res.1.nextAddr = p.1.nextAddr ∧ res.1.rcOf res.2 = 1 := by
  unfold hoistedCowLoop
  have hinv := directLoop_invariant idxFn valFn n k0 (ensureUnique h a).1 (ensureUnique h a).2
                 (ensureUnique_preserves_wf hwf a) (ensureUnique_unique_rc hca)
  exact ⟨hinv.2.2.1, hinv.2.1⟩

/-! ============================================================================
    Part 2: Signed 64-Bit Range Narrowing (`[lo, hi] ⊆ [-2^62, 2^62 - 1]`)
    ============================================================================ -/

/-- Raw 64-bit two's-complement machine register word. -/
abbrev Word64 := BitVec 64

/-- Signed 64-bit minimum (`-2^63`) and maximum (`2^63 - 1`). -/
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807

/-- Half-range minimum (`-2^62`) and maximum (`2^62 - 1`). -/
def HALF_I64_MIN : Int := -4611686018427387904
def HALF_I64_MAX : Int := 4611686018427387903

/-- Quarter-range bound (`2^31 - 1`) for multiplication closure into `[-2^62, 2^62 - 1]`. -/
def MUL_SAFE_MAX : Int := 2147483647

/-- Signed 64-bit representability (`-2^63 ≤ x ≤ 2^63 - 1`). -/
def inI64 (x : Int) : Prop := I64_MIN ≤ x ∧ x ≤ I64_MAX

def ofInt64 (x : Int) : Word64 := BitVec.ofInt 64 x
def toInt64 (w : Word64) : Int := w.toInt

/-- Closed integer interval `[lo, hi]`. -/
structure Range where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def Range.contains (r : Range) (x : Int) : Prop := r.lo ≤ x ∧ x ≤ r.hi
def Range.sub (r1 r2 : Range) : Prop := r2.lo ≤ r1.lo ∧ r1.hi ≤ r2.hi
def Range.inHalfI64 (r : Range) : Prop := HALF_I64_MIN ≤ r.lo ∧ r.hi ≤ HALF_I64_MAX
def Range.inI64 (r : Range) : Prop := I64_MIN ≤ r.lo ∧ r.hi ≤ I64_MAX
def Range.add (r1 r2 : Range) : Range := { lo := r1.lo + r2.lo, hi := r1.hi + r2.hi }
def Range.subOp (r1 r2 : Range) : Range := { lo := r1.lo - r2.hi, hi := r1.hi - r2.lo }
def Range.neg (r : Range) : Range := { lo := -r.hi, hi := -r.lo }
def Range.join (r1 r2 : Range) : Range := { lo := min r1.lo r2.lo, hi := max r1.hi r2.hi }

private theorem bmod_2p64_eq_self {x : Int} (hx : inI64 x) :
    x.bmod (2 ^ 64) = x := by
  unfold inI64 I64_MIN I64_MAX at hx
  change x.bmod 18446744073709551616 = x
  unfold Int.bmod; dsimp only; omega

/-- **Theorem 18 (`toInt64_ofInt64`)**:
    Exact roundtrip: encoding any `x ∈ [-2^63, 2^63 - 1]` into `BitVec 64` and decoding
    back recovers `x` with zero truncation. -/
theorem toInt64_ofInt64 {x : Int} (hx : inI64 x) :
    toInt64 (ofInt64 x) = x := by
  unfold toInt64 ofInt64; rw [BitVec.toInt_ofInt]; exact bmod_2p64_eq_self hx

/-- **Theorem 19 (`ofInt64_add_exact`)**:
    Raw 64-bit machine addition matches mathematical `Int` addition whenever `x + y ∈ i64`. -/
theorem ofInt64_add_exact {x y : Int} (hsum : inI64 (x + y)) :
    ofInt64 x + ofInt64 y = ofInt64 (x + y) ∧
    toInt64 (ofInt64 x + ofInt64 y) = x + y := by
  have heq : ofInt64 x + ofInt64 y = ofInt64 (x + y) := (BitVec.ofInt_add x y).symm
  exact ⟨heq, by rw [heq]; exact toInt64_ofInt64 hsum⟩

/-- **Theorem 20 (`ofInt64_sub_exact`)**:
    Raw 64-bit machine subtraction matches mathematical `Int` subtraction whenever `x - y ∈ i64`. -/
theorem ofInt64_sub_exact {x y : Int} (hdiff : inI64 (x - y)) :
    ofInt64 x - ofInt64 y = ofInt64 (x - y) ∧
    toInt64 (ofInt64 x - ofInt64 y) = x - y := by
  have heq : ofInt64 x - ofInt64 y = ofInt64 (x - y) := by
    unfold ofInt64
    rw [BitVec.sub_eq_add_neg, ← BitVec.ofInt_neg, ← BitVec.ofInt_add]
    rfl
  exact ⟨heq, by rw [heq]; exact toInt64_ofInt64 hdiff⟩

/-- **Theorem 21 (`ofInt64_neg_exact`)**:
    Raw 64-bit machine negation matches mathematical `Int` negation whenever `-x ∈ i64`. -/
theorem ofInt64_neg_exact {x : Int} (hneg : inI64 (-x)) :
    -ofInt64 x = ofInt64 (-x) ∧ toInt64 (-ofInt64 x) = -x := by
  have heq : -ofInt64 x = ofInt64 (-x) := (BitVec.ofInt_neg).symm
  exact ⟨heq, by rw [heq]; exact toInt64_ofInt64 hneg⟩

/-- **Theorem 22 (`ofInt64_mul_exact`)**:
    Raw 64-bit machine multiplication matches mathematical `Int` multiplication whenever
    `x * y ∈ i64`. -/
theorem ofInt64_mul_exact {x y : Int} (hprod : inI64 (x * y)) :
    ofInt64 x * ofInt64 y = ofInt64 (x * y) ∧
    toInt64 (ofInt64 x * ofInt64 y) = x * y := by
  have heq : ofInt64 x * ofInt64 y = ofInt64 (x * y) := (BitVec.ofInt_mul x y).symm
  exact ⟨heq, by rw [heq]; exact toInt64_ofInt64 hprod⟩

/-- **Theorem 23 (`halfI64_implies_inI64`)**:
    Any integer inside `[lo, hi] ⊆ [-2^62, 2^62 - 1]` is representable in signed `i64`. -/
theorem halfI64_implies_inI64 {r : Range} {x : Int}
    (hr : r.inHalfI64) (hx : r.contains x) : inI64 x := by
  unfold Range.inHalfI64 Range.contains inI64 HALF_I64_MIN HALF_I64_MAX I64_MIN I64_MAX at *
  omega

/-- **Theorem 24 (`halfI64_add_no_overflow`)**:
    Core V12 Range Narrowing Addition Theorem: if `x ∈ r1 ⊆ [-2^62, 2^62 - 1]` and
    `y ∈ r2 ⊆ [-2^62, 2^62 - 1]`, then `x + y ∈ [-2^63, 2^63 - 1]` (zero 64-bit signed
    overflow) and `BitVec 64` addition is bit-exact. -/
theorem halfI64_add_no_overflow {r1 r2 : Range} {x y : Int}
    (hr1 : r1.inHalfI64) (hr2 : r2.inHalfI64)
    (hx : r1.contains x) (hy : r2.contains y) :
    inI64 (x + y) ∧ toInt64 (ofInt64 x + ofInt64 y) = x + y := by
  have hsum : inI64 (x + y) := by
    unfold Range.inHalfI64 Range.contains inI64 HALF_I64_MIN HALF_I64_MAX I64_MIN I64_MAX at *
    omega
  exact ⟨hsum, (ofInt64_add_exact hsum).2⟩

/-- **Theorem 25 (`halfI64_sub_no_overflow`)**:
    Core V12 Range Narrowing Subtraction Theorem: if `x ∈ r1 ⊆ [-2^62, 2^62 - 1]` and
    `y ∈ r2 ⊆ [-2^62, 2^62 - 1]`, then `x - y ∈ [-2^63, 2^63 - 1]` (zero 64-bit signed
    overflow) and `BitVec 64` subtraction is bit-exact. -/
theorem halfI64_sub_no_overflow {r1 r2 : Range} {x y : Int}
    (hr1 : r1.inHalfI64) (hr2 : r2.inHalfI64)
    (hx : r1.contains x) (hy : r2.contains y) :
    inI64 (x - y) ∧ toInt64 (ofInt64 x - ofInt64 y) = x - y := by
  have hdiff : inI64 (x - y) := by
    unfold Range.inHalfI64 Range.contains inI64 HALF_I64_MIN HALF_I64_MAX I64_MIN I64_MAX at *
    omega
  exact ⟨hdiff, (ofInt64_sub_exact hdiff).2⟩

/-- **Theorem 26 (`halfI64_neg_no_overflow`)**:
    Core V12 Range Narrowing Negation Theorem: if `x ∈ r ⊆ [-2^62, 2^62 - 1]`, then
    `-x ∈ [-2^63, 2^63 - 1]` (never hits `I64_MIN` negation overflow) and `BitVec 64`
    negation is bit-exact. -/
theorem halfI64_neg_no_overflow {r : Range} {x : Int}
    (hr : r.inHalfI64) (hx : r.contains x) :
    inI64 (-x) ∧ toInt64 (-ofInt64 x) = -x := by
  have hneg : inI64 (-x) := by
    unfold Range.inHalfI64 Range.contains inI64 HALF_I64_MIN HALF_I64_MAX I64_MIN I64_MAX at *
    omega
  exact ⟨hneg, (ofInt64_neg_exact hneg).2⟩

/-- **Theorem 27 (`halfI64_add_interval_sound`)**:
    Abstract interval addition `r1.add r2` is sound and stays inside `i64` whenever both
    operands satisfy `inHalfI64`. -/
theorem halfI64_add_interval_sound {r1 r2 : Range} {x y : Int}
    (hr1 : r1.inHalfI64) (hr2 : r2.inHalfI64)
    (hx : r1.contains x) (hy : r2.contains y) :
    (r1.add r2).contains (x + y) ∧ (r1.add r2).inI64 := by
  simp only [Range.add, Range.contains, Range.inHalfI64, Range.inI64,
             HALF_I64_MIN, HALF_I64_MAX, I64_MIN, I64_MAX] at *
  omega

/-- **Theorem 28 (`halfI64_sub_interval_sound`)**:
    Abstract interval subtraction `r1.subOp r2` is sound and stays inside `i64` whenever
    both operands satisfy `inHalfI64`. -/
theorem halfI64_sub_interval_sound {r1 r2 : Range} {x y : Int}
    (hr1 : r1.inHalfI64) (hr2 : r2.inHalfI64)
    (hx : r1.contains x) (hy : r2.contains y) :
    (r1.subOp r2).contains (x - y) ∧ (r1.subOp r2).inI64 := by
  simp only [Range.subOp, Range.contains, Range.inHalfI64, Range.inI64,
             HALF_I64_MIN, HALF_I64_MAX, I64_MIN, I64_MAX] at *
  omega

/-- **Theorem 29 (`halfI64_join_preserves_halfI64`)**:
    CFG / loop-phi lattice join of two `inHalfI64` ranges remains `inHalfI64` and contains
    every member of either branch. -/
theorem halfI64_join_preserves_halfI64 {r1 r2 : Range}
    (hr1 : r1.inHalfI64) (hr2 : r2.inHalfI64) :
    (r1.join r2).inHalfI64 ∧
    (∀ x, r1.contains x → (r1.join r2).contains x) ∧
    (∀ y, r2.contains y → (r1.join r2).contains y) := by
  simp only [Range.join, Range.inHalfI64, Range.contains] at *
  refine ⟨⟨by omega, by omega⟩, fun x hx => by omega, fun y hy => by omega⟩

/-- **Theorem 30 (`halfI64_sub_mono`)**:
    Interval narrowing (`r1 ⊆ r2`) is monotone with respect to `inHalfI64`. -/
theorem halfI64_sub_mono {r1 r2 : Range} (hsub : r1.sub r2) (hr2 : r2.inHalfI64) :
    r1.inHalfI64 := by
  unfold Range.sub Range.inHalfI64 at *; omega

/-- **Theorem 31 (`loop_induction_var_range_sound`)**:
    Bounded affine loop induction variable `iv(k) = init + k * step` (`0 ≤ k ≤ n`):
    if endpoints `init` and `init + n * step` lie in `r ⊆ [-2^62, 2^62 - 1]` and
    `step ∈ rStep ⊆ [-2^62, 2^62 - 1]`, then every iteration `k ≤ n` stays in `r` and
    the `BitVec 64` step increment is guaranteed zero-overflow. -/
theorem loop_induction_var_range_sound {r rStep : Range} {init step : Int} {n k : Nat}
    (hr : r.inHalfI64) (hstepR : rStep.inHalfI64)
    (hinit : r.contains init) (hend : r.contains (init + (n : Int) * step))
    (hstep : rStep.contains step) (hk : k ≤ n) :
    r.contains (init + (k : Int) * step) ∧
    toInt64 (ofInt64 (init + (k : Int) * step) + ofInt64 step) =
      init + ((k + 1 : Nat) : Int) * step := by
  have hcur : r.contains (init + (k : Int) * step) := by
    unfold Range.contains at hinit hend ⊢
    have hkn : (k : Int) ≤ (n : Int) := Int.ofNat_le.mpr hk
    have hk0 : (0 : Int) ≤ (k : Int) := Int.natCast_nonneg k
    cases Int.le_total 0 step with
    | inl hpos =>
      have h1 : (0 : Int) ≤ (k : Int) * step := Int.mul_nonneg hk0 hpos
      have h2 : (k : Int) * step ≤ (n : Int) * step := Int.mul_le_mul_of_nonneg_right hkn hpos
      omega
    | inr hneg =>
      have h1 : (k : Int) * step ≤ 0 := Int.mul_nonpos_of_nonneg_of_nonpos hk0 hneg
      have h2 : (n : Int) * step ≤ (k : Int) * step := Int.mul_le_mul_of_nonpos_right hkn hneg
      omega
  have hadd := halfI64_add_no_overflow hr hstepR hcur hstep
  have hcast : init + (k : Int) * step + step = init + ((k + 1 : Nat) : Int) * step := by
    have h1 : ((k + 1 : Nat) : Int) = (k : Int) + 1 := Int.natCast_add k 1
    rw [h1, Int.add_mul, Int.one_mul]; omega
  exact ⟨hcur, hadd.2.trans hcast⟩

/-- **Theorem 32 (`mul_safe_lands_in_halfI64`)**:
    Products of integers in `[-(2^31 - 1), 2^31 - 1]` land strictly inside
    `[-2^62, 2^62 - 1]`, enabling zero-overflow multiplication chained into V12
    half-range additions and subtractions. -/
theorem mul_safe_lands_in_halfI64 {x y : Int}
    (hx : -MUL_SAFE_MAX ≤ x ∧ x ≤ MUL_SAFE_MAX)
    (hy : -MUL_SAFE_MAX ≤ y ∧ y ≤ MUL_SAFE_MAX) :
    HALF_I64_MIN ≤ x * y ∧ x * y ≤ HALF_I64_MAX ∧
    toInt64 (ofInt64 x * ofInt64 y) = x * y := by
  have habs_x : x.natAbs ≤ 2147483647 := by unfold MUL_SAFE_MAX at hx; omega
  have habs_y : y.natAbs ≤ 2147483647 := by unfold MUL_SAFE_MAX at hy; omega
  have hprod_abs : (x * y).natAbs ≤ 4611686014132420609 := by
    rw [Int.natAbs_mul]; exact Nat.mul_le_mul habs_x habs_y
  have hlo : HALF_I64_MIN ≤ x * y := by unfold HALF_I64_MIN; omega
  have hhi : x * y ≤ HALF_I64_MAX := by unfold HALF_I64_MAX; omega
  have hin : inI64 (x * y) := by
    unfold inI64 I64_MIN I64_MAX HALF_I64_MIN HALF_I64_MAX at *; omega
  exact ⟨hlo, hhi, (ofInt64_mul_exact hin).2⟩

/-! ============================================================================
    Part 3: Combined Beyond-Perceus V12 Loop Kernel Soundness & Negative Controls
    ============================================================================ -/

inductive V12Op where
  | add
  | sub
  deriving DecidableEq, Repr

def V12Op.evalInt : V12Op → Int → Int → Int
  | .add, x, y => x + y
  | .sub, x, y => x - y

def V12Op.evalWord64 : V12Op → Word64 → Word64 → Word64
  | .add, x, y => x + y
  | .sub, x, y => x - y

/-- A V12 loop kernel updating `acc[idx(k)] := op(acc[idx(k)], delta(k))`. -/
structure V12Kernel where
  op    : V12Op
  idxFn : Nat → IntArr → Nat
  delFn : Nat → IntArr → Int

def V12Kernel.refVal (K : V12Kernel) (k : Nat) (b : IntArr) : Int :=
  K.op.evalInt (b.get (K.idxFn k b)) (K.delFn k b)

def V12Kernel.optVal (K : V12Kernel) (k : Nat) (b : IntArr) : Int :=
  toInt64 (K.op.evalWord64 (ofInt64 (b.get (K.idxFn k b))) (ofInt64 (K.delFn k b)))

/-- Range invariant for a `V12Kernel`: elements and deltas stay in half-`i64` intervals. -/
structure V12RangeInv (K : V12Kernel) (rElem rDel : Range) : Prop where
  elem_half : rElem.inHalfI64
  del_half  : rDel.inHalfI64
  del_in    : ∀ k b, rDel.contains (K.delFn k b)
  step_in   : ∀ k b, (∀ j, rElem.contains (b.get j)) → rElem.contains (K.refVal k b)

/-- **Theorem 33 (`v12_combined_step_exact`)**:
    Under `V12RangeInv`, raw `BitVec 64` arithmetic in `K.optVal` is bit-exact with
    mathematical `Int` arithmetic in `K.refVal` (zero signed 64-bit overflow). -/
theorem v12_combined_step_exact {K : V12Kernel} {rElem rDel : Range}
    (hinv : V12RangeInv K rElem rDel) {k : Nat} {b : IntArr}
    (hb : ∀ j, rElem.contains (b.get j)) :
    K.optVal k b = K.refVal k b := by
  unfold V12Kernel.optVal V12Kernel.refVal
  cases hop : K.op with
  | add =>
    exact (halfI64_add_no_overflow hinv.elem_half hinv.del_half
             (hb (K.idxFn k b)) (hinv.del_in k b)).2
  | sub =>
    exact (halfI64_sub_no_overflow hinv.elem_half hinv.del_half
             (hb (K.idxFn k b)) (hinv.del_in k b)).2

private theorem directLoop_opt_eq_ref (K : V12Kernel) {rElem rDel : Range}
    (hinv : V12RangeInv K rElem rDel) :
    ∀ (n k : Nat) (h : Heap) (a : Addr) (b : IntArr),
      h.bufOf a = some b →
      (∀ j, rElem.contains (b.get j)) →
      directLoop K.idxFn K.optVal n k h a = directLoop K.idxFn K.refVal n k h a
  | 0, _, _, _, _, _, _ => rfl
  | n + 1, k, h, a, b, hbuf, hb => by
    dsimp only [directLoop]
    rw [hbuf]; dsimp only
    rw [v12_combined_step_exact hinv hb]
    let idx := K.idxFn k b
    let v := K.refVal k b
    let b' := b.set idx v
    have hbuf' : (directSet h a idx v).bufOf a = some b' := by
      unfold directSet; unfold Heap.bufOf at hbuf ⊢
      cases hca : h.cells a with
      | none => rw [hca] at hbuf; cases hbuf
      | some c =>
        rw [hca] at hbuf; injection hbuf with hbeq; subst hbeq
        simp [Heap.writeBuf, hca, b']
    have hb' : ∀ j, rElem.contains (b'.get j) := by
      intro j; unfold b' IntArr.set
      split
      · dsimp only; split
        · exact hinv.step_in k b hb
        · exact hb j
      · exact hb j
    exact directLoop_opt_eq_ref K hinv n (k + 1) (directSet h a idx v) a b' hbuf' hb'

/-- **Theorem 34 (`v12_combined_loop_sound`)**:
    End-to-End Beyond-Perceus V12 Soundness Theorem:
    For any live array `a` whose elements lie in `rElem ⊆ [-2^62, 2^62 - 1]`, any
    `V12RangeInv` kernel, and any non-empty loop (`n + 1` iterations), executing
    preheader `ensureUnique` + unboxed `BitVec 64` in-place `directLoop` produces the
    exact same `(Heap, Addr)` as the unoptimized checked-`Int` `cowLoop`, while
    maintaining `rc == 1`, heap well-formedness, and zero inner-loop allocations. -/
theorem v12_combined_loop_sound (K : V12Kernel) {rElem rDel : Range}
    (hinv : V12RangeInv K rElem rDel) {h : Heap} (hwf : HeapWF h)
    {a : Addr} {c : Cell} (hca : h.cells a = some c)
    (hb : ∀ j, rElem.contains (c.buf.get j)) (n k0 : Nat) :
    let opt := hoistedCowLoop K.idxFn K.optVal (n + 1) k0 h a
    let ref := cowLoop K.idxFn K.refVal (n + 1) k0 h a
    opt = ref ∧ HeapWF opt.1 ∧ opt.1.rcOf opt.2 = 1 := by
  have hopt_ref : hoistedCowLoop K.idxFn K.optVal (n + 1) k0 h a =
                  hoistedCowLoop K.idxFn K.refVal (n + 1) k0 h a := by
    unfold hoistedCowLoop; dsimp only
    have hdl := directLoop_opt_eq_ref K hinv (n + 1) k0
                  (ensureUnique h a).1 (ensureUnique h a).2 c.buf
                  (ensureUnique_preserves_buf hca) hb
    rw [hdl]
  have hcow := v12_cow_hoist_sound K.idxFn K.refVal hca n k0
  have hloop := directLoop_invariant K.idxFn K.optVal (n + 1) k0
                  (ensureUnique h a).1 (ensureUnique h a).2
                  (ensureUnique_preserves_wf hwf a) (ensureUnique_unique_rc hca)
  exact ⟨hopt_ref.trans hcow, hloop.1, hloop.2.1⟩

/-- **Theorem 35 (`neg_ctrl_missing_preheader_corrupts_alias`)**:
    Negative Control 1: Omitting preheader `ensureUnique` on a shared cell (`rc = 2`)
    causes `directSet` to overwrite the shared buffer visible to external aliases,
    whereas `cowSet` preserves the original address's value. -/
theorem neg_ctrl_missing_preheader_corrupts_alias :
    let b0 : IntArr := { len := 1, get := fun _ => 10 }
    let h0 : Heap := { nextAddr := 1, cells := fun x => if x = 0 then some { rc := 2, buf := b0 } else none }
    let bad := directSet h0 0 0 99
    let good := (cowSet h0 0 0 99).1
    (bad.bufOf 0).map (fun b => b.get 0) = some 99 ∧
    (good.bufOf 0).map (fun b => b.get 0) = some 10 := by
  decide

/-- **Theorem 36 (`neg_ctrl_outside_halfI64_overflows_add`)**:
    Negative Control 2 (Sharpness of `[-2^62, 2^62 - 1]` for addition):
    Just 1 above `HALF_I64_MAX`, `x = 2^62` and `y = 2^62` wrap in `BitVec 64` to
    `-2^63 ≠ x + y`, proving `[-2^62, 2^62 - 1]` cannot be widened even by 1. -/
theorem neg_ctrl_outside_halfI64_overflows_add :
    let x : Int := HALF_I64_MAX + 1
    let y : Int := HALF_I64_MAX + 1
    inI64 x ∧ inI64 y ∧ toInt64 (ofInt64 x + ofInt64 y) ≠ x + y := by
  dsimp only; unfold inI64 I64_MIN I64_MAX HALF_I64_MAX toInt64 ofInt64; decide

/-- **Theorem 37 (`neg_ctrl_outside_halfI64_overflows_sub`)**:
    Negative Control 3 (Sharpness of `[-2^62, 2^62 - 1]` for subtraction):
    Just 1 below `HALF_I64_MIN`, `x = -2^62 - 1` and `y = 2^62` underflow in `BitVec 64`
    to `2^63 - 1 ≠ x - y`. -/
theorem neg_ctrl_outside_halfI64_overflows_sub :
    let x : Int := HALF_I64_MIN - 1
    let y : Int := HALF_I64_MAX + 1
    inI64 x ∧ inI64 y ∧ toInt64 (ofInt64 x - ofInt64 y) ≠ x - y := by
  dsimp only; unfold inI64 I64_MIN I64_MAX HALF_I64_MIN HALF_I64_MAX toInt64 ofInt64; decide

end ZedVerify.IrOptV12LoopCowHoistRangeNarrowSound
