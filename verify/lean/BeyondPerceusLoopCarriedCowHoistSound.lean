/-
  Beyond-Perceus — Loop-Carried COW Uniqueness Preheader Hoisting Soundness
  Repository: ZedPL/zedc
  Module: verify/lean/BeyondPerceusLoopCarriedCowHoistSound.lean

  Formalizes loop-invariant uniqueness hoisting for reference-counted
  copy-on-write (COW) generation loops:
      initial acc = xs;
      for k in 0 .. n:
          acc = acc.set(idx(k, acc), val(k, acc))
  where `acc` has zero external aliases after a preheader `ensure_unique(xs)`.

  Proves by loop induction that `rc(acc) = 1` and `ext(acc) = 0` hold at every
  iteration, licensing complete removal of inner-loop RC checks and COW
  branches while preserving exact buffer semantics, heap equivalence,
  external-alias non-interference, termination, and memory safety.
-/

namespace ZedVerify.BeyondPerceusLoopCarriedCowHoistSound

/-! ## Section 1: Array Buffers, Reference-Counted Heap, and Well-Formedness -/

abbrev Addr := Nat
abbrev Val  := Nat

/-- Fixed-length functional array buffer. -/
structure ArrBuf where
  len : Nat
  get : Nat → Val

/-- Functional element update `b.set i v`, in-bounds guarded. -/
def ArrBuf.set (b : ArrBuf) (i : Nat) (v : Val) : ArrBuf :=
  if i < b.len then
    { len := b.len, get := fun j => if j = i then v else b.get j }
  else b

theorem ArrBuf.set_len (b : ArrBuf) (i : Nat) (v : Val) :
    (b.set i v).len = b.len := by
  unfold ArrBuf.set; split <;> rfl

theorem ArrBuf.set_get_self (b : ArrBuf) {i : Nat} (hi : i < b.len) (v : Val) :
    (b.set i v).get i = v := by
  unfold ArrBuf.set; simp [hi]

theorem ArrBuf.set_get_ne (b : ArrBuf) {i j : Nat} (hne : j ≠ i) (v : Val) :
    (b.set i v).get j = b.get j := by
  unfold ArrBuf.set; split
  · simp [hne]
  · rfl

/-- A heap-allocated reference-counted array cell. -/
structure Cell where
  rc  : Nat
  buf : ArrBuf

/-- Reference-counted heap with monotonically increasing fresh address counter. -/
structure Heap where
  nextAddr : Addr
  cells    : Addr → Option Cell

def Heap.rcOf (h : Heap) (a : Addr) : Nat :=
  match h.cells a with
  | some c => c.rc
  | none   => 0

def Heap.bufOf (h : Heap) (a : Addr) : Option ArrBuf :=
  match h.cells a with
  | some c => some c.buf
  | none   => none

/-- Heap well-formedness: addresses `≥ nextAddr` are unallocated and live cells have `rc > 0`. -/
structure HeapWF (h : Heap) : Prop where
  fresh_none  : ∀ a, h.nextAddr ≤ a → h.cells a = none
  live_rc_pos : ∀ a c, h.cells a = some c → 0 < c.rc

theorem HeapWF.live_lt_next {h : Heap} (hwf : HeapWF h) {a : Addr}
    (hlive : h.cells a ≠ none) : a < h.nextAddr :=
  match Nat.lt_or_ge a h.nextAddr with
  | .inl hlt => hlt
  | .inr hge => absurd (hwf.fresh_none a hge) hlive

/-- In-place buffer overwrite at `a`, leaving `rc` and all other cells untouched. -/
def Heap.writeBuf (h : Heap) (a : Addr) (b : ArrBuf) : Heap :=
  { nextAddr := h.nextAddr
    cells := fun x =>
      if x = a then
        match h.cells a with
        | some c => some { rc := c.rc, buf := b }
        | none   => none
      else h.cells x }

/-- Reference-count update at `a`, leaving buffer and all other cells untouched. -/
def Heap.setRc (h : Heap) (a : Addr) (r : Nat) : Heap :=
  { nextAddr := h.nextAddr
    cells := fun x =>
      if x = a then
        match h.cells a with
        | some c => some { rc := r, buf := c.buf }
        | none   => none
      else h.cells x }

/-- Allocate a fresh unique (`rc = 1`) buffer cell at `h.nextAddr`. -/
def Heap.allocUnique (h : Heap) (b : ArrBuf) : Heap × Addr :=
  let a := h.nextAddr
  ({ nextAddr := a + 1
     cells := fun x => if x = a then some { rc := 1, buf := b } else h.cells x }, a)

theorem Heap.allocUnique_preserves_wf (h : Heap) (b : ArrBuf) (hwf : HeapWF h) :
    HeapWF (h.allocUnique b).1 ∧
    (h.allocUnique b).1.rcOf (h.allocUnique b).2 = 1 ∧
    (h.allocUnique b).1.bufOf (h.allocUnique b).2 = some b := by
  refine ⟨?_, ?_, ?_⟩
  · constructor
    · intro a ha
      simp only [Heap.allocUnique] at ha ⊢
      have hne : a ≠ h.nextAddr := Nat.ne_of_gt (Nat.lt_of_succ_le ha)
      simp [hne, hwf.fresh_none a (Nat.le_of_succ_le ha)]
    · intro a c hc
      simp only [Heap.allocUnique] at hc
      split at hc
      · cases hc; exact Nat.zero_lt_one
      · exact hwf.live_rc_pos a c hc
  · simp [Heap.allocUnique, Heap.rcOf]
  · simp [Heap.allocUnique, Heap.bufOf]

theorem Heap.allocUnique_preserves_old (h : Heap) (b : ArrBuf) (hwf : HeapWF h)
    {x : Addr} (hx : h.cells x ≠ none) :
    (h.allocUnique b).1.cells x = h.cells x := by
  have hne : x ≠ h.nextAddr := Nat.ne_of_lt (hwf.live_lt_next hx)
  simp [Heap.allocUnique, hne]

/-! ## Section 2: External Alias Accounting, Telemetry, and Step Results -/

/-- External reference multiplicity outside the loop-carried accumulator `acc`. -/
abbrev ExtRoots := Addr → Nat

/-- Reference-count consistency between heap `h`, accumulator `acc`, and external roots `ext`. -/
structure RefCountConsistent (h : Heap) (acc : Addr) (ext : ExtRoots) : Prop where
  acc_live    : h.cells acc ≠ none
  acc_rc_eq   : h.rcOf acc = 1 + ext acc
  other_rc_eq : ∀ a, a ≠ acc → h.rcOf a = ext a
  ext_bounded : ∀ a, h.nextAddr ≤ a → ext a = 0

theorem rc_one_iff_zero_ext {h : Heap} {acc : Addr} {ext : ExtRoots}
    (hrc : RefCountConsistent h acc ext) :
    h.rcOf acc = 1 ↔ ext acc = 0 := by
  have h1 := hrc.acc_rc_eq; omega

/-- Execution telemetry tracking RC checks, COW clones, and in-place writes. -/
structure ExecStats where
  rcChecks      : Nat := 0
  cowClones     : Nat := 0
  inPlaceWrites : Nat := 0

def ExecStats.add (s1 s2 : ExecStats) : ExecStats :=
  { rcChecks      := s1.rcChecks + s2.rcChecks
    cowClones     := s1.cowClones + s2.cowClones
    inPlaceWrites := s1.inPlaceWrites + s2.inPlaceWrites }

structure StepRes where
  heap  : Heap
  acc   : Addr
  stats : ExecStats

/-! ## Section 3: Preheader `ensure_unique(xs)` Semantics and Invariants -/

/-- Preheader uniqueness check: if `rc(xs) = 1`, reuse `xs` with zero clones;
    if `rc(xs) > 1`, decrement `xs`'s RC and allocate a fresh unique clone. -/
def ensureUnique (h : Heap) (xs : Addr) : StepRes :=
  match h.cells xs with
  | some c =>
      if c.rc = 1 then
        { heap := h, acc := xs, stats := { rcChecks := 1 } }
      else
        let alloc := (h.setRc xs (c.rc - 1)).allocUnique c.buf
        { heap := alloc.1, acc := alloc.2, stats := { rcChecks := 1, cowClones := 1 } }
  | none =>
      { heap := h, acc := xs, stats := { rcChecks := 1 } }

theorem ensureUnique_preserves_wf (h : Heap) (xs : Addr) (hwf : HeapWF h) :
    HeapWF (ensureUnique h xs).heap := by
  unfold ensureUnique
  cases hxs : h.cells xs with
  | none => exact hwf
  | some c =>
      simp only []; split
      · exact hwf
      · rename_i hne1
        have hpos := hwf.live_rc_pos xs c hxs
        have hdec_wf : HeapWF (h.setRc xs (c.rc - 1)) := by
          constructor
          · intro a ha
            simp only [Heap.setRc]; split
            · rename_i heq; subst heq
              have := hwf.fresh_none a ha; rw [this] at hxs; cases hxs
            · exact hwf.fresh_none a ha
          · intro a c' hc'
            simp only [Heap.setRc] at hc'; split at hc'
            · rename_i heq; subst heq; rw [hxs] at hc'; cases hc'; simp only []; omega
            · exact hwf.live_rc_pos a c' hc'
        exact (Heap.allocUnique_preserves_wf (h.setRc xs (c.rc - 1)) c.buf hdec_wf).1

theorem ensureUnique_establishes_rc_one (h : Heap) (xs : Addr)
    (hlive : h.cells xs ≠ none) :
    (ensureUnique h xs).heap.rcOf (ensureUnique h xs).acc = 1 := by
  unfold ensureUnique
  cases hxs : h.cells xs with
  | none => exact absurd hxs hlive
  | some c =>
      simp only []; split
      · rename_i h1; simp [Heap.rcOf, hxs, h1]
      · simp [Heap.allocUnique, Heap.rcOf]

theorem ensureUnique_establishes_zero_ext_aliases (h : Heap) (xs : Addr) (ext : ExtRoots)
    (hrc : RefCountConsistent h xs ext) :
    ext (ensureUnique h xs).acc = 0 ∧
    RefCountConsistent (ensureUnique h xs).heap (ensureUnique h xs).acc ext := by
  unfold ensureUnique
  cases hxs : h.cells xs with
  | none => exact absurd hxs hrc.acc_live
  | some c =>
      simp only []; split
      · rename_i h1
        have hrc_xs : h.rcOf xs = 1 := by simp [Heap.rcOf, hxs, h1]
        exact ⟨(rc_one_iff_zero_ext hrc).mp hrc_xs, hrc⟩
      · rename_i hne1
        have hext_fresh : ext h.nextAddr = 0 := hrc.ext_bounded h.nextAddr (Nat.le_refl _)
        have hrc_eq : c.rc = 1 + ext xs := by
          have := hrc.acc_rc_eq; simp [Heap.rcOf, hxs] at this; exact this
        refine ⟨hext_fresh, ?_⟩
        constructor
        · simp [Heap.allocUnique, Heap.setRc]
        · simp [Heap.allocUnique, Heap.setRc, Heap.rcOf, hext_fresh]
        · intro a ha
          simp only [Heap.allocUnique, Heap.setRc, Heap.rcOf] at ha ⊢
          simp only [ha, ite_false]
          by_cases hax : a = xs
          · subst hax; simp only [ite_true, hxs]; omega
          · simp only [hax, ite_false]; exact hrc.other_rc_eq a hax
        · intro a ha
          simp only [Heap.allocUnique, Heap.setRc] at ha
          exact hrc.ext_bounded a (Nat.le_of_succ_le ha)

theorem ensureUnique_preserves_buf (h : Heap) (xs : Addr)
    (hlive : h.cells xs ≠ none) :
    (ensureUnique h xs).heap.bufOf (ensureUnique h xs).acc = h.bufOf xs := by
  unfold ensureUnique
  cases hxs : h.cells xs with
  | none => exact absurd hxs hlive
  | some c =>
      simp only []; split
      · rfl
      · simp [Heap.allocUnique, Heap.bufOf, hxs]

theorem ensureUnique_non_interference (h : Heap) (xs : Addr) (hwf : HeapWF h)
    {a : Addr} (halive : h.cells a ≠ none) :
    (ensureUnique h xs).heap.bufOf a = h.bufOf a := by
  unfold ensureUnique
  cases hxs : h.cells xs with
  | none => rfl
  | some c =>
      simp only []; split
      · rfl
      · have hne : a ≠ h.nextAddr := Nat.ne_of_lt (hwf.live_lt_next halive)
        simp only [Heap.allocUnique, Heap.setRc, Heap.bufOf, hne, ite_false]
        by_cases hax : a = xs
        · subst hax; simp [hxs]
        · simp [hax]

theorem ensureUnique_idempotent_when_unique (h : Heap) (xs : Addr)
    (h1 : h.rcOf xs = 1) :
    (ensureUnique h xs).heap = h ∧
    (ensureUnique h xs).acc = xs ∧
    (ensureUnique h xs).stats.cowClones = 0 := by
  unfold ensureUnique
  cases hxs : h.cells xs with
  | none => simp [Heap.rcOf, hxs] at h1
  | some c =>
      have hc1 : c.rc = 1 := by simp [Heap.rcOf, hxs] at h1; exact h1
      simp [hc1]

/-! ## Section 4: Generation Loop Body, Baseline COW, and Hoisted In-Place Semantics -/

/-- Pure generation loop specification: iteration `k` computes `(i, v)` purely from `(k, accBuf)`. -/
structure GenLoopSpec where
  idxFn : Nat → ArrBuf → Nat
  valFn : Nat → ArrBuf → Val

/-- Pure functional reference semantics for `n` iterations starting at `k0`. -/
def pureLoop (spec : GenLoopSpec) : Nat → Nat → ArrBuf → ArrBuf
  | 0,     _,  b => b
  | n + 1, k0, b => pureLoop spec n (k0 + 1) (b.set (spec.idxFn k0 b) (spec.valFn k0 b))

/-- Baseline single iteration with per-iteration RC check and COW fallback branch. -/
def cowStep (spec : GenLoopSpec) (k : Nat) (h : Heap) (acc : Addr) : StepRes :=
  match h.cells acc with
  | some c =>
      let b' := c.buf.set (spec.idxFn k c.buf) (spec.valFn k c.buf)
      if c.rc = 1 then
        { heap := h.writeBuf acc b', acc := acc,
          stats := { rcChecks := 1, cowClones := 0, inPlaceWrites := 1 } }
      else
        let alloc := (h.setRc acc (c.rc - 1)).allocUnique b'
        { heap := alloc.1, acc := alloc.2,
          stats := { rcChecks := 1, cowClones := 1, inPlaceWrites := 1 } }
  | none =>
      { heap := h, acc := acc, stats := { rcChecks := 1 } }

/-- Hoisted single iteration: ZERO RC checks, ZERO COW branches, unchecked in-place write. -/
def inplaceStep (spec : GenLoopSpec) (k : Nat) (h : Heap) (acc : Addr) : StepRes :=
  match h.cells acc with
  | some c =>
      let b' := c.buf.set (spec.idxFn k c.buf) (spec.valFn k c.buf)
      { heap := h.writeBuf acc b', acc := acc, stats := { inPlaceWrites := 1 } }
  | none =>
      { heap := h, acc := acc, stats := {} }

def runCowBody (spec : GenLoopSpec) : Nat → Nat → Heap → Addr → StepRes
  | 0,     _,  h, acc => { heap := h, acc := acc, stats := {} }
  | n + 1, k0, h, acc =>
      let r1 := cowStep spec k0 h acc
      let r2 := runCowBody spec n (k0 + 1) r1.heap r1.acc
      { heap := r2.heap, acc := r2.acc, stats := r1.stats.add r2.stats }

def runInplaceBody (spec : GenLoopSpec) : Nat → Nat → Heap → Addr → StepRes
  | 0,     _,  h, acc => { heap := h, acc := acc, stats := {} }
  | n + 1, k0, h, acc =>
      let r1 := inplaceStep spec k0 h acc
      let r2 := runInplaceBody spec n (k0 + 1) r1.heap r1.acc
      { heap := r2.heap, acc := r2.acc, stats := r1.stats.add r2.stats }

def runBaselineLoop (spec : GenLoopSpec) (n : Nat) (h : Heap) (xs : Addr) : StepRes :=
  runCowBody spec n 0 h xs

def runHoistedLoop (spec : GenLoopSpec) (n : Nat) (h : Heap) (xs : Addr) : StepRes :=
  let r0 := ensureUnique h xs
  let r1 := runInplaceBody spec n 0 r0.heap r0.acc
  { heap := r1.heap, acc := r1.acc, stats := r0.stats.add r1.stats }

def runGuardedHoistedLoop (spec : GenLoopSpec) (n : Nat) (h : Heap) (xs : Addr) : StepRes :=
  if n = 0 then { heap := h, acc := xs, stats := {} } else runHoistedLoop spec n h xs

/-! ## Section 5: Single-Step Preservation, Non-Interference, and Licensing -/

theorem inplaceStep_preserves_wf (spec : GenLoopSpec) (k : Nat)
    (h : Heap) (acc : Addr) (hwf : HeapWF h) :
    HeapWF (inplaceStep spec k h acc).heap := by
  unfold inplaceStep
  cases hacc : h.cells acc with
  | none => exact hwf
  | some c =>
      simp only []
      constructor
      · intro a ha
        simp only [Heap.writeBuf]; split
        · rename_i heq; subst heq
          have := hwf.fresh_none a ha; rw [this] at hacc; cases hacc
        · exact hwf.fresh_none a ha
      · intro a c' hc'
        simp only [Heap.writeBuf] at hc'; split at hc'
        · rename_i heq; subst heq; rw [hacc] at hc'; cases hc'
          exact hwf.live_rc_pos a c hacc
        · exact hwf.live_rc_pos a c' hc'

theorem inplaceStep_preserves_rc_one (spec : GenLoopSpec) (k : Nat)
    (h : Heap) (acc : Addr) (h1 : h.rcOf acc = 1) :
    (inplaceStep spec k h acc).acc = acc ∧
    (inplaceStep spec k h acc).heap.rcOf acc = 1 ∧
    (inplaceStep spec k h acc).heap.cells acc ≠ none := by
  unfold inplaceStep
  cases hacc : h.cells acc with
  | none => simp [Heap.rcOf, hacc] at h1
  | some c =>
      have hc1 : c.rc = 1 := by simp [Heap.rcOf, hacc] at h1; exact h1
      simp [Heap.writeBuf, Heap.rcOf, hacc, hc1]

theorem inplaceStep_preserves_refcount_consistent (spec : GenLoopSpec) (k : Nat)
    (h : Heap) (acc : Addr) (ext : ExtRoots)
    (hrc : RefCountConsistent h acc ext) :
    RefCountConsistent (inplaceStep spec k h acc).heap (inplaceStep spec k h acc).acc ext := by
  unfold inplaceStep
  cases hacc : h.cells acc with
  | none => exact absurd hacc hrc.acc_live
  | some c =>
      simp only []
      constructor
      · simp [Heap.writeBuf, hacc]
      · have := hrc.acc_rc_eq; simp [Heap.writeBuf, Heap.rcOf, hacc] at this ⊢; exact this
      · intro a ha; simp [Heap.writeBuf, Heap.rcOf, ha]; exact hrc.other_rc_eq a ha
      · intro a ha; exact hrc.ext_bounded a ha

theorem inplaceStep_non_interference (spec : GenLoopSpec) (k : Nat)
    (h : Heap) (acc : Addr) {a : Addr} (hne : a ≠ acc) :
    (inplaceStep spec k h acc).heap.cells a = h.cells a := by
  unfold inplaceStep
  cases hacc : h.cells acc with
  | none => rfl
  | some c => simp [Heap.writeBuf, hne]

/-- Core Licensing Theorem: whenever `rc(acc) = 1`, `cowStep` produces the
    exact same heap and accumulator address as `inplaceStep`. -/
theorem cowStep_eq_inplaceStep_when_unique (spec : GenLoopSpec) (k : Nat)
    (h : Heap) (acc : Addr) (h1 : h.rcOf acc = 1) :
    (cowStep spec k h acc).heap = (inplaceStep spec k h acc).heap ∧
    (cowStep spec k h acc).acc = (inplaceStep spec k h acc).acc := by
  unfold cowStep inplaceStep
  cases hacc : h.cells acc with
  | none => simp [Heap.rcOf, hacc] at h1
  | some c =>
      have hc1 : c.rc = 1 := by simp [Heap.rcOf, hacc] at h1; exact h1
      simp [hc1]

/-- First-iteration factoring: `cowStep` on any live cell produces the exact
    same heap and address as `ensureUnique` followed by `inplaceStep`. -/
theorem cowStep_eq_ensureUnique_then_inplaceStep (spec : GenLoopSpec) (k : Nat)
    (h : Heap) (acc : Addr) (hlive : h.cells acc ≠ none) :
    (cowStep spec k h acc).heap =
      (inplaceStep spec k (ensureUnique h acc).heap (ensureUnique h acc).acc).heap ∧
    (cowStep spec k h acc).acc =
      (inplaceStep spec k (ensureUnique h acc).heap (ensureUnique h acc).acc).acc := by
  unfold ensureUnique cowStep inplaceStep
  cases hacc : h.cells acc with
  | none => exact absurd hacc hlive
  | some c =>
      simp only []; split
      · simp [hacc]
      · simp only [Heap.allocUnique, Heap.setRc, Heap.writeBuf, ite_true]
        refine ⟨?_, trivial⟩
        congr 1
        funext x
        by_cases hx : x = h.nextAddr
        · subst hx; simp
        · simp [hx]

theorem cowStep_establishes_unique (spec : GenLoopSpec) (k : Nat)
    (h : Heap) (acc : Addr) (ext : ExtRoots)
    (hwf : HeapWF h) (hrc : RefCountConsistent h acc ext) :
    let res := cowStep spec k h acc
    HeapWF res.heap ∧ res.heap.rcOf res.acc = 1 ∧ ext res.acc = 0 ∧
    RefCountConsistent res.heap res.acc ext := by
  have ⟨hh, ha⟩ := cowStep_eq_ensureUnique_then_inplaceStep spec k h acc hrc.acc_live
  have hwf0 := ensureUnique_preserves_wf h acc hwf
  have hrc1 := ensureUnique_establishes_rc_one h acc hrc.acc_live
  have ⟨hext0, hrc0⟩ := ensureUnique_establishes_zero_ext_aliases h acc ext hrc
  have hwf1 := inplaceStep_preserves_wf spec k (ensureUnique h acc).heap (ensureUnique h acc).acc hwf0
  have ⟨ha1, hrc1', _⟩ :=
    inplaceStep_preserves_rc_one spec k (ensureUnique h acc).heap (ensureUnique h acc).acc hrc1
  have hcons1 :=
    inplaceStep_preserves_refcount_consistent spec k (ensureUnique h acc).heap (ensureUnique h acc).acc ext hrc0
  simp only []; rw [hh, ha]
  refine ⟨hwf1, ?_, ?_, hcons1⟩
  · rw [ha1]; exact hrc1'
  · rw [ha1]; exact hext0

/-! ## Section 6: Loop Induction — Preservation, Progress, Termination, and Spec Match -/

/-- Loop Induction Theorem: starting from any unique (`rc = 1`) state, every
    prefix of `k` iterations of `runInplaceBody` preserves `HeapWF`, `acc`,
    `rc(acc) = 1`, `ext(acc) = 0`, and `RefCountConsistent`. -/
theorem hoistedBody_inductive_invariant (spec : GenLoopSpec) :
    ∀ (k k0 : Nat) (h : Heap) (acc : Addr) (ext : ExtRoots),
      HeapWF h → RefCountConsistent h acc ext → h.rcOf acc = 1 →
      let res := runInplaceBody spec k k0 h acc
      HeapWF res.heap ∧ res.acc = acc ∧ res.heap.rcOf res.acc = 1 ∧
      ext res.acc = 0 ∧ RefCountConsistent res.heap res.acc ext := by
  intro k
  induction k with
  | zero =>
      intro _ h acc ext hwf hrc h1
      exact ⟨hwf, rfl, h1, (rc_one_iff_zero_ext hrc).mp h1, hrc⟩
  | succ k ih =>
      intro k0 h acc ext hwf hrc h1
      have hwf1 := inplaceStep_preserves_wf spec k0 h acc hwf
      have ⟨ha1, hrc1, _⟩ := inplaceStep_preserves_rc_one spec k0 h acc h1
      have hcons1 := inplaceStep_preserves_refcount_consistent spec k0 h acc ext hrc
      have hrc1' : (inplaceStep spec k0 h acc).heap.rcOf (inplaceStep spec k0 h acc).acc = 1 := by
        rw [ha1]; exact hrc1
      have ⟨hwf2, ha2, hrc2, hext2, hcons2⟩ :=
        ih (k0 + 1) (inplaceStep spec k0 h acc).heap (inplaceStep spec k0 h acc).acc ext hwf1 hcons1 hrc1'
      simp only [runInplaceBody]
      exact ⟨hwf2, ha2.trans ha1, hrc2, hext2, hcons2⟩

/-- Main Loop-Carried Uniqueness Theorem: after preheader `ensureUnique(xs)`,
    `rc(acc) = 1` and `ext(acc) = 0` hold at EVERY loop iteration `k`. -/
theorem hoistedLoop_rc_one_every_iter (spec : GenLoopSpec) (k : Nat)
    (h : Heap) (xs : Addr) (ext : ExtRoots)
    (hwf : HeapWF h) (hrc : RefCountConsistent h xs ext) :
    let pre := ensureUnique h xs
    let res := runInplaceBody spec k 0 pre.heap pre.acc
    HeapWF res.heap ∧ res.acc = pre.acc ∧ res.heap.rcOf res.acc = 1 ∧
    ext res.acc = 0 ∧ RefCountConsistent res.heap res.acc ext := by
  have hwf0 := ensureUnique_preserves_wf h xs hwf
  have h1 := ensureUnique_establishes_rc_one h xs hrc.acc_live
  have ⟨_, hcons0⟩ := ensureUnique_establishes_zero_ext_aliases h xs ext hrc
  exact hoistedBody_inductive_invariant spec k 0 (ensureUnique h xs).heap (ensureUnique h xs).acc ext hwf0 hcons0 h1

/-- Multi-step non-interference: `runInplaceBody` never modifies any cell `a ≠ acc`. -/
theorem hoistedBody_non_interference (spec : GenLoopSpec) :
    ∀ (k k0 : Nat) (h : Heap) (acc a : Addr),
      h.rcOf acc = 1 → a ≠ acc →
      (runInplaceBody spec k k0 h acc).heap.cells a = h.cells a := by
  intro k
  induction k with
  | zero => intro _ _ _ _ _ _; rfl
  | succ k ih =>
      intro k0 h acc a h1 hne
      have ⟨ha1, hrc1, _⟩ := inplaceStep_preserves_rc_one spec k0 h acc h1
      have hrc1' : (inplaceStep spec k0 h acc).heap.rcOf (inplaceStep spec k0 h acc).acc = 1 := by
        rw [ha1]; exact hrc1
      have hne1 : a ≠ (inplaceStep spec k0 h acc).acc := by rw [ha1]; exact hne
      simp only [runInplaceBody]
      rw [ih (k0 + 1) (inplaceStep spec k0 h acc).heap (inplaceStep spec k0 h acc).acc a hrc1' hne1]
      exact inplaceStep_non_interference spec k0 h acc hne

/-- Functional correctness: `runInplaceBody` computes the exact `pureLoop` buffer. -/
theorem hoistedBody_matches_pure_spec (spec : GenLoopSpec) :
    ∀ (n k0 : Nat) (h : Heap) (acc : Addr) (b : ArrBuf),
      h.rcOf acc = 1 → h.bufOf acc = some b →
      (runInplaceBody spec n k0 h acc).heap.bufOf (runInplaceBody spec n k0 h acc).acc =
        some (pureLoop spec n k0 b) := by
  intro n
  induction n with
  | zero => intro _ _ _ _ _ hb; exact hb
  | succ n ih =>
      intro k0 h acc b h1 hb
      cases hacc : h.cells acc with
      | none => simp [Heap.rcOf, hacc] at h1
      | some c =>
          have hcb : c.buf = b := by simp [Heap.bufOf, hacc] at hb; exact hb
          have hc1 : c.rc = 1 := by simp [Heap.rcOf, hacc] at h1; exact h1
          have hstep_rc : (inplaceStep spec k0 h acc).heap.rcOf (inplaceStep spec k0 h acc).acc = 1 := by
            simp [inplaceStep, Heap.writeBuf, Heap.rcOf, hacc, hc1]
          have hstep_buf :
              (inplaceStep spec k0 h acc).heap.bufOf (inplaceStep spec k0 h acc).acc =
                some (b.set (spec.idxFn k0 b) (spec.valFn k0 b)) := by
            simp [inplaceStep, Heap.writeBuf, Heap.bufOf, hacc, hcb]
          simp only [runInplaceBody, pureLoop]
          exact ih (k0 + 1) (inplaceStep spec k0 h acc).heap (inplaceStep spec k0 h acc).acc
            (b.set (spec.idxFn k0 b) (spec.valFn k0 b)) hstep_rc hstep_buf

/-- Progress and structural termination: an `n`-iteration hoisted loop terminates
    with a live accumulator buffer of the exact same length as input `xs`. -/
theorem hoistedLoop_progress_and_termination (spec : GenLoopSpec) (n : Nat)
    (h : Heap) (xs : Addr) (b : ArrBuf) (hb : h.bufOf xs = some b) :
    ∃ bOut,
      (runHoistedLoop spec n h xs).heap.bufOf (runHoistedLoop spec n h xs).acc = some bOut ∧
      bOut = pureLoop spec n 0 b ∧ bOut.len = b.len := by
  have hlive : h.cells xs ≠ none := by intro hnone; simp [Heap.bufOf, hnone] at hb
  have h1 := ensureUnique_establishes_rc_one h xs hlive
  have hb0 : (ensureUnique h xs).heap.bufOf (ensureUnique h xs).acc = some b := by
    rw [ensureUnique_preserves_buf h xs hlive, hb]
  have hpure :=
    hoistedBody_matches_pure_spec spec n 0 (ensureUnique h xs).heap (ensureUnique h xs).acc b h1 hb0
  have hlen : ∀ m k0 buf, (pureLoop spec m k0 buf).len = buf.len := by
    intro m; induction m with
    | zero => intro _ _; rfl
    | succ m ih => intro k0 buf; simp only [pureLoop]; rw [ih (k0 + 1) _, ArrBuf.set_len]
  refine ⟨pureLoop spec n 0 b, ?_, rfl, hlen n 0 b⟩
  simpa [runHoistedLoop] using hpure

/-- Equivalence of `runCowBody` and `runInplaceBody` from any unique (`rc = 1`) state. -/
theorem baselineBody_eq_hoistedBody_from_unique (spec : GenLoopSpec) :
    ∀ (n k0 : Nat) (h : Heap) (acc : Addr),
      h.rcOf acc = 1 →
      (runCowBody spec n k0 h acc).heap = (runInplaceBody spec n k0 h acc).heap ∧
      (runCowBody spec n k0 h acc).acc = (runInplaceBody spec n k0 h acc).acc := by
  intro n
  induction n with
  | zero => intro _ _ _ _; exact ⟨rfl, rfl⟩
  | succ n ih =>
      intro k0 h acc h1
      have ⟨hh1, ha1⟩ := cowStep_eq_inplaceStep_when_unique spec k0 h acc h1
      have ⟨ha1', hrc1, _⟩ := inplaceStep_preserves_rc_one spec k0 h acc h1
      have hrc1' : (inplaceStep spec k0 h acc).heap.rcOf (inplaceStep spec k0 h acc).acc = 1 := by
        rw [ha1']; exact hrc1
      simp only [runCowBody, runInplaceBody]; rw [hh1, ha1]
      exact ih (k0 + 1) (inplaceStep spec k0 h acc).heap (inplaceStep spec k0 h acc).acc hrc1'

/-- Baseline loop matches the pure functional specification for every `n`. -/
theorem baselineLoop_matches_pure_spec (spec : GenLoopSpec) (n : Nat)
    (h : Heap) (xs : Addr) (b : ArrBuf) (hb : h.bufOf xs = some b) :
    (runBaselineLoop spec n h xs).heap.bufOf (runBaselineLoop spec n h xs).acc =
      some (pureLoop spec n 0 b) := by
  cases n with
  | zero => simpa [runBaselineLoop, runCowBody, pureLoop] using hb
  | succ m =>
      have hlive : h.cells xs ≠ none := by intro hnone; simp [Heap.bufOf, hnone] at hb
      have ⟨hh1, ha1⟩ := cowStep_eq_ensureUnique_then_inplaceStep spec 0 h xs hlive
      have h1 := ensureUnique_establishes_rc_one h xs hlive
      have hb0 : (ensureUnique h xs).heap.bufOf (ensureUnique h xs).acc = some b := by
        rw [ensureUnique_preserves_buf h xs hlive, hb]
      have ⟨ha1', hrc1, _⟩ :=
        inplaceStep_preserves_rc_one spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc h1
      have hrc1' :
          (inplaceStep spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).heap.rcOf
          (inplaceStep spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).acc = 1 := by
        rw [ha1']; exact hrc1
      have ⟨hhRest, haRest⟩ :=
        baselineBody_eq_hoistedBody_from_unique spec m 1
          (inplaceStep spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).heap
          (inplaceStep spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).acc hrc1'
      have hpure :=
        hoistedBody_matches_pure_spec spec (m + 1) 0 (ensureUnique h xs).heap (ensureUnique h xs).acc b h1 hb0
      simp only [runBaselineLoop, runCowBody]
      rw [hh1, ha1, hhRest, haRest]
      simpa [runInplaceBody] using hpure

/-! ## Section 7: End-to-End Equivalence, Soundness, Non-Interference, and Safety -/

/-- Value Equivalence for ALL `n`: hoisted loop produces the exact same final
    buffer as the baseline COW loop for every `n : Nat` (including `n = 0`). -/
theorem hoisted_eq_baseline_buf_all_n (spec : GenLoopSpec) (n : Nat)
    (h : Heap) (xs : Addr) (hlive : h.cells xs ≠ none) :
    (runHoistedLoop spec n h xs).heap.bufOf (runHoistedLoop spec n h xs).acc =
    (runBaselineLoop spec n h xs).heap.bufOf (runBaselineLoop spec n h xs).acc := by
  cases hxs : h.cells xs with
  | none => exact absurd hxs hlive
  | some c =>
      have hb : h.bufOf xs = some c.buf := by simp [Heap.bufOf, hxs]
      have ⟨bOut, hH, hPure, _⟩ := hoistedLoop_progress_and_termination spec n h xs c.buf hb
      have hB := baselineLoop_matches_pure_spec spec n h xs c.buf hb
      rw [hH, hPure, hB]

/-- Exact Heap & Address Equivalence for `n ≥ 1`: for every non-empty loop
    (`n = m + 1`), the hoisted loop produces the exact same final `Heap` and `Addr`. -/
theorem hoisted_eq_baseline_heap_pos (spec : GenLoopSpec) (m : Nat)
    (h : Heap) (xs : Addr) (hlive : h.cells xs ≠ none) :
    (runHoistedLoop spec (m + 1) h xs).heap = (runBaselineLoop spec (m + 1) h xs).heap ∧
    (runHoistedLoop spec (m + 1) h xs).acc = (runBaselineLoop spec (m + 1) h xs).acc := by
  have ⟨hh1, ha1⟩ := cowStep_eq_ensureUnique_then_inplaceStep spec 0 h xs hlive
  have h1 := ensureUnique_establishes_rc_one h xs hlive
  have ⟨ha1', hrc1, _⟩ :=
    inplaceStep_preserves_rc_one spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc h1
  have hrc1' :
      (inplaceStep spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).heap.rcOf
      (inplaceStep spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).acc = 1 := by
    rw [ha1']; exact hrc1
  have ⟨hhRest, haRest⟩ :=
    baselineBody_eq_hoistedBody_from_unique spec m 1
      (inplaceStep spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).heap
      (inplaceStep spec 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).acc hrc1'
  simp only [runHoistedLoop, runBaselineLoop, runInplaceBody, runCowBody]
  rw [hh1, ha1, hhRest, haRest]
  exact ⟨rfl, rfl⟩

/-- Guarded Preheader Exact Equivalence for ALL `n`: with a zero-trip guard,
    hoisted execution matches baseline on exact `Heap` and `Addr` for all `n`. -/
theorem guarded_hoisted_eq_baseline_heap_all_n (spec : GenLoopSpec) (n : Nat)
    (h : Heap) (xs : Addr) (hlive : h.cells xs ≠ none) :
    (runGuardedHoistedLoop spec n h xs).heap = (runBaselineLoop spec n h xs).heap ∧
    (runGuardedHoistedLoop spec n h xs).acc = (runBaselineLoop spec n h xs).acc := by
  cases n with
  | zero => simp [runGuardedHoistedLoop, runBaselineLoop, runCowBody]
  | succ m => simpa [runGuardedHoistedLoop] using hoisted_eq_baseline_heap_pos spec m h xs hlive

/-- External Alias Non-Interference: every address `a` with `ext a > 0`
    retains its exact initial buffer across all `n` iterations. -/
theorem hoisted_external_non_interference (spec : GenLoopSpec) (n : Nat)
    (h : Heap) (xs : Addr) (ext : ExtRoots)
    (hwf : HeapWF h) (hrc : RefCountConsistent h xs ext)
    {a : Addr} (hext_pos : 0 < ext a) :
    (runHoistedLoop spec n h xs).heap.bufOf a = h.bufOf a := by
  have hlive_a : h.cells a ≠ none := by
    intro hnone
    have hrc_a0 : h.rcOf a = 0 := by simp [Heap.rcOf, hnone]
    by_cases hax : a = xs
    · subst hax; exact hrc.acc_live hnone
    · have := hrc.other_rc_eq a hax; omega
  have ⟨hext0, _⟩ := ensureUnique_establishes_zero_ext_aliases h xs ext hrc
  have h1 := ensureUnique_establishes_rc_one h xs hrc.acc_live
  have hne : a ≠ (ensureUnique h xs).acc := by intro heq; rw [heq] at hext_pos; omega
  have hbody := hoistedBody_non_interference spec n 0 (ensureUnique h xs).heap (ensureUnique h xs).acc a h1 hne
  have hpre := ensureUnique_non_interference h xs hwf hlive_a
  simp only [runHoistedLoop, Heap.bufOf] at hpre ⊢
  rw [hbody]; exact hpre

/-- Memory Safety (No Dangling Pointers or RC Underflow): preserves `HeapWF`,
    keeps the final accumulator unique (`rc = 1`), and keeps all external roots live. -/
theorem hoisted_memory_safety_no_dangling (spec : GenLoopSpec) (n : Nat)
    (h : Heap) (xs : Addr) (ext : ExtRoots)
    (hwf : HeapWF h) (hrc : RefCountConsistent h xs ext) :
    let res := runHoistedLoop spec n h xs
    HeapWF res.heap ∧ res.heap.rcOf res.acc = 1 ∧ (∀ a, 0 < ext a → 0 < res.heap.rcOf a) := by
  have ⟨hwf', _, hrc1', hext0', hcons'⟩ := hoistedLoop_rc_one_every_iter spec n h xs ext hwf hrc
  refine ⟨hwf', hrc1', ?_⟩
  intro a ha
  change 0 < (runInplaceBody spec n 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).heap.rcOf a
  by_cases hax : a = (runInplaceBody spec n 0 (ensureUnique h xs).heap (ensureUnique h xs).acc).acc
  · rw [hax] at ha; omega
  · have := hcons'.other_rc_eq a hax; omega

/-! ## Section 8: Cost / Telemetry Theorems (Zero Inner-Loop RC Checks & Clones) -/

theorem runInplaceBody_stats_exact (spec : GenLoopSpec) :
    ∀ (n k0 : Nat) (h : Heap) (acc : Addr),
      h.rcOf acc = 1 →
      (runInplaceBody spec n k0 h acc).stats.rcChecks = 0 ∧
      (runInplaceBody spec n k0 h acc).stats.cowClones = 0 ∧
      (runInplaceBody spec n k0 h acc).stats.inPlaceWrites = n := by
  intro n
  induction n with
  | zero => intro _ _ _ _; exact ⟨rfl, rfl, rfl⟩
  | succ n ih =>
      intro k0 h acc h1
      cases hacc : h.cells acc with
      | none => simp [Heap.rcOf, hacc] at h1
      | some c =>
          have hc1 : c.rc = 1 := by simp [Heap.rcOf, hacc] at h1; exact h1
          have hstep_rc : (inplaceStep spec k0 h acc).heap.rcOf (inplaceStep spec k0 h acc).acc = 1 := by
            simp [inplaceStep, Heap.writeBuf, Heap.rcOf, hacc, hc1]
          have ⟨hr, hc, hw⟩ :=
            ih (k0 + 1) (inplaceStep spec k0 h acc).heap (inplaceStep spec k0 h acc).acc hstep_rc
          have hstep_stats :
              (inplaceStep spec k0 h acc).stats = { rcChecks := 0, cowClones := 0, inPlaceWrites := 1 } := by
            simp [inplaceStep, hacc]
          simp only [runInplaceBody, ExecStats.add, hstep_stats]; omega

theorem runCowBody_rcChecks_exact (spec : GenLoopSpec) :
    ∀ (n k0 : Nat) (h : Heap) (acc : Addr),
      (runCowBody spec n k0 h acc).stats.rcChecks = n := by
  intro n
  induction n with
  | zero => intro _ _ _; rfl
  | succ n ih =>
      intro k0 h acc
      simp only [runCowBody, ExecStats.add]
      have hstep : (cowStep spec k0 h acc).stats.rcChecks = 1 := by
        unfold cowStep; cases h.cells acc with
        | none => rfl
        | some c => simp only []; split <;> rfl
      rw [hstep, ih (k0 + 1) _ _]; omega

/-- Exact Telemetry Theorem: hoisted loop performs `1` RC check total (`0` inside
    the loop), `≤ 1` COW clone (`0` inside the loop), and `n` in-place writes,
    versus `n` RC checks in the baseline loop. -/
theorem hoisted_telemetry_exact (spec : GenLoopSpec) (n : Nat)
    (h : Heap) (xs : Addr) (hlive : h.cells xs ≠ none) :
    (runHoistedLoop spec n h xs).stats.rcChecks = 1 ∧
    (runHoistedLoop spec n h xs).stats.cowClones ≤ 1 ∧
    (runHoistedLoop spec n h xs).stats.inPlaceWrites = n ∧
    (runBaselineLoop spec n h xs).stats.rcChecks = n := by
  have h1 := ensureUnique_establishes_rc_one h xs hlive
  have ⟨hr, hc, hw⟩ :=
    runInplaceBody_stats_exact spec n 0 (ensureUnique h xs).heap (ensureUnique h xs).acc h1
  have hpre_rc : (ensureUnique h xs).stats.rcChecks = 1 := by
    unfold ensureUnique; cases h.cells xs with
    | none => rfl
    | some c => simp only []; split <;> rfl
  have hpre_cow : (ensureUnique h xs).stats.cowClones ≤ 1 := by
    unfold ensureUnique; cases h.cells xs with
    | none => exact Nat.zero_le 1
    | some c => simp only []; split <;> simp
  have hpre_wr : (ensureUnique h xs).stats.inPlaceWrites = 0 := by
    unfold ensureUnique; cases h.cells xs with
    | none => rfl
    | some c => simp only []; split <;> rfl
  simp only [runHoistedLoop, runBaselineLoop, ExecStats.add]
  refine ⟨by omega, by omega, by omega, runCowBody_rcChecks_exact spec n 0 h xs⟩

/-- When `xs` is already unique (`rc(xs) = 1`), the hoisted loop performs zero COW clones. -/
theorem hoisted_zero_clones_when_input_unique (spec : GenLoopSpec) (n : Nat)
    (h : Heap) (xs : Addr) (h1 : h.rcOf xs = 1) :
    (runHoistedLoop spec n h xs).stats.cowClones = 0 := by
  have ⟨hh, ha, hcow0⟩ := ensureUnique_idempotent_when_unique h xs h1
  have h1' : (ensureUnique h xs).heap.rcOf (ensureUnique h xs).acc = 1 := by
    rw [hh, ha]; exact h1
  have ⟨_, hc, _⟩ :=
    runInplaceBody_stats_exact spec n 0 (ensureUnique h xs).heap (ensureUnique h xs).acc h1'
  simp only [runHoistedLoop, ExecStats.add]; omega

/-! ## Section 9: Negative Controls (Necessity of Preheader & No-Alias Hypotheses) -/

def sharedInitBuf : ArrBuf :=
  { len := 2, get := fun i => if i = 0 then 10 else 20 }

def sharedInitHeap : Heap :=
  { nextAddr := 1
    cells := fun a => if a = 0 then some { rc := 2, buf := sharedInitBuf } else none }

def overwriteZeroSpec : GenLoopSpec :=
  { idxFn := fun _ _ => 0, valFn := fun _ _ => 99 }

/-- Negative Control 1: Omitting preheader `ensureUnique` when `rc(xs) = 2`
    corrupts the external alias at address `0` (`10 -> 99`), whereas
    `runHoistedLoop` preserves `10`. -/
theorem neg_omit_preheader_corrupts_shared_alias :
    (match (runInplaceBody overwriteZeroSpec 1 0 sharedInitHeap 0).heap.bufOf 0 with
     | some b => b.get 0 | none => 0) = 99 ∧
    (match (runHoistedLoop overwriteZeroSpec 1 sharedInitHeap 0).heap.bufOf 0 with
     | some b => b.get 0 | none => 0) = 10 := by
  decide

/-- Negative Control 2: Leaking an external alias inside the loop (`rc: 1 -> 2`)
    breaks uniqueness and causes unchecked `inplaceStep` to corrupt the alias. -/
def leakAlias (h : Heap) (a : Addr) : Heap :=
  h.setRc a (h.rcOf a + 1)

def uniqueInitHeap : Heap :=
  { nextAddr := 1
    cells := fun a => if a = 0 then some { rc := 1, buf := sharedInitBuf } else none }

theorem neg_inner_loop_alias_breaks_uniqueness :
    let hLeaked := leakAlias uniqueInitHeap 0
    hLeaked.rcOf 0 = 2 ∧
    (match (inplaceStep overwriteZeroSpec 0 hLeaked 0).heap.bufOf 0 with
     | some b => b.get 0 | none => 0) = 99 ∧
    (match (cowStep overwriteZeroSpec 0 hLeaked 0).heap.bufOf 0 with
     | some b => b.get 0 | none => 0) = 10 := by
  decide

/-- Negative Control 3: Rebinding `acc` to a shared external buffer (`rc = 2`)
    violates `rc(acc) = 1` and corrupts that buffer under unchecked writes. -/
def twoCellHeap : Heap :=
  { nextAddr := 2
    cells := fun a =>
      if a = 0 then some { rc := 1, buf := sharedInitBuf }
      else if a = 1 then some { rc := 2, buf := sharedInitBuf }
      else none }

theorem neg_rebind_acc_to_shared_breaks_invariant :
    twoCellHeap.rcOf 0 = 1 ∧ twoCellHeap.rcOf 1 = 2 ∧
    (match (inplaceStep overwriteZeroSpec 0 twoCellHeap 1).heap.bufOf 1 with
     | some b => b.get 0 | none => 0) = 99 ∧
    (match (cowStep overwriteZeroSpec 0 twoCellHeap 1).heap.bufOf 1 with
     | some b => b.get 0 | none => 0) = 10 := by
  decide

end ZedVerify.BeyondPerceusLoopCarriedCowHoistSound
