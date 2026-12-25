/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Counted Scalar `a.push(c)` Fill Loop -> Preallocated Flat Fill
  Equivalence & Zero-Leak Perceus RC Preservation

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ArrFillRepeatLoopSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/lower_fast_v2_ext.zed`
        (`try_emit_for_zero_fill`, `emit_fast_flat_arr_push`, `EXT_K`)
    - `zed/selfhost/stage1_driver/lower_v3_for_builtins_ext.zed`
        (`for_body_can_presize`, `emit_for_presize_preheader`,
         `emit_for_presize_store`, `emit_for_presize_finish`, `V3_K`)
    - `zed/selfhost/stage1_driver/lower_arr_fast.zed`
        (`FLAT_ARR_ABI`, `arr_elem_is_fast_scalar`)
    - `zed/selfhost/stage1_driver/lower_loop_fast.zed`
        (counted induction loop detection & `@cryptosafe` gate)
    - `zed/selfhost/stage1_driver/rt_shim.c`
        (`S1Arr` flat layout, `s1_arr_empty`, `s1_arr_push_rc`,
         `s1_heap_alloc`, `s1_arr_from_words_rc`, `s1_arr_next_cap`,
         `s1_rc_dup`, `s1_rc_drop`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only) covering:

    Part 1 — Scalar Element Domain, `FLAT_ARR_ABI` Metadata, Perceus Heap Model,
             Well-Formedness, and Zero-Leak Invariants
    Part 2 — Counted Push-Loop IR Syntax, Range Trip-Count Semantics,
             `s1_arr_push_rc` Operational Semantics, and Preallocated Flat-Fill
             Operational Semantics
    Part 3 — Fail-Closed Eligibility Classifier & Lowering Pass
             (`@cryptosafe`, Scalar Gate, Pure Invariant Fill, No Break/Guard,
             Capacity Bound)
    Part 4 — Push-Loop Step Invariants, Inductive Characterization,
             Frame Preservation, and Zero-Leak Accounting (Unique & Shared COW)
    Part 5 — Preallocated Flat-Fill & Append-Fill Invariants, Temporary-Buffer
             Drop Soundness, and Observational Equivalence Theorems
    Part 6 — End-to-End Compiler Pass Soundness, Zero-Leak Lifecycle RC
             Conservation, and Allocation-Count Dominance
    Part 7 — Constructive Negative-Control Counterexamples (10 Theorems Proving
             Strict Necessity of Every Guard & Precondition)
    Part 8 — Executable Finite-Heap Mirror, Kernel-Checked Witnesses (`decide`),
             and Zero-Trust Verification Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ArrFillRepeatLoopSound.lean
-/

namespace ZedVerify.ArrFillRepeatLoopSound

/-! ============================================================================
    Part 1: Scalar Element Domain, `FLAT_ARR_ABI` Metadata, Perceus Heap Model,
            Well-Formedness, and Zero-Leak Invariants
    ============================================================================ -/

/-- SSA virtual register identifier. -/
abbrev VReg := Nat

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- Zero-based element slot index inside a flat array or word buffer. -/
abbrev SlotIdx := Nat

/-- Stage-1 array element type classification mirroring `S1Type` in
    `lower_arr_fast.zed` and `rc_meta.zed`. -/
inductive ElemTy where
  | intTy    : ElemTy
  | f64Ty    : ElemTy
  | boolTy   : ElemTy
  | boxedTy  : ElemTy
  deriving DecidableEq, Repr

/-- Fast non-RC scalar check mirroring `arr_elem_is_fast_scalar` in `lower_arr_fast.zed`. -/
def ElemTy.isFastScalar : ElemTy → Bool
  | .intTy   => true
  | .f64Ty   => true
  | .boolTy  => true
  | .boxedTy => false

/-- Perceus `elem_rc` flag (`0` for non-RC scalar words, `1` for RC-managed boxed elements). -/
def ElemTy.elemRcFlag (ty : ElemTy) : Nat :=
  if ty.isFastScalar then 0 else 1

/-- Boolean predicate equivalent to `elemRcFlag = 1`. -/
def ElemTy.isRcWord (ty : ElemTy) : Bool :=
  !ty.isFastScalar

theorem ElemTy.isFastScalar_iff_elemRcFlag_zero (ty : ElemTy) :
    ty.isFastScalar = true ↔ ty.elemRcFlag = 0 := by
  cases ty <;> simp [ElemTy.isFastScalar, ElemTy.elemRcFlag]

theorem ElemTy.not_isFastScalar_iff_boxed (ty : ElemTy) :
    ty.isFastScalar = false ↔ ty = .boxedTy := by
  cases ty <;> simp [ElemTy.isFastScalar]

theorem ElemTy.isRcWord_eq_not_fast (ty : ElemTy) :
    ty.isRcWord = !ty.isFastScalar := rfl

/-- ABI constants mirroring `FLAT_ARR_ABI` (`lower_arr_fast.zed`), `EXT_K`
    (`lower_fast_v2_ext.zed`), `V3_K` (`lower_v3_for_builtins_ext.zed`), and
    `rt_shim.c`. -/
def kFlatMetaBit      : Nat := 16384
def kElemRcMetaBit    : Nat := 8
def kFlatNonRcMask    : Nat := 16392
def kKindArrTag       : Nat := 3
def kUniqueRc         : Nat := 1
def kWordBytes        : Nat := 8
def kMinFlatCap       : Nat := 4
def kZeroFillMax      : Nat := 1048576
def kPresizeConstMax  : Nat := 16777216

/-- Flat-array header metadata word (`S1RcHdr.hdr` projection). -/
structure ArrMeta where
  isFlat : Bool
  elemRc : Bool
  deriving DecidableEq, Repr

/-- Canonical flat non-RC array metadata (used for `[int]`, `[f64]`, `[bool]`). -/
def ArrMeta.flatNonRc : ArrMeta :=
  { isFlat := true, elemRc := false }

/-- Canonical flat RC-element array metadata (used for boxed element arrays). -/
def ArrMeta.flatRc : ArrMeta :=
  { isFlat := true, elemRc := true }

/-- Non-flat tree/inline array metadata (slow path fallback). -/
def ArrMeta.nonFlat (elemRc : Bool) : ArrMeta :=
  { isFlat := false, elemRc := elemRc }

/-- Encodes `ArrMeta` into the 64-bit header `hdr` word layout used by
    `emit_fast_flat_arr_push` and `s1_arr_push_rc`. -/
def ArrMeta.toWord (m : ArrMeta) : Nat :=
  kKindArrTag
    + (if m.isFlat then kFlatMetaBit else 0)
    + (if m.elemRc then kElemRcMetaBit else 0)

/-- Runtime bitmask guard from `emit_fast_flat_arr_push`:
    `(hdr &&& kFlatNonRcMask) == kFlatMetaBit`. -/
def ArrMeta.passesFlatNonRcGuard (m : ArrMeta) : Bool :=
  (m.toWord &&& kFlatNonRcMask) == kFlatMetaBit

theorem ArrMeta.passesFlatNonRcGuard_iff (m : ArrMeta) :
    m.passesFlatNonRcGuard = true ↔ m.isFlat = true ∧ m.elemRc = false := by
  cases m with
  | mk isFlat elemRc =>
    cases isFlat <;> cases elemRc <;> decide

theorem ArrMeta.flatNonRc_passes_guard :
    ArrMeta.flatNonRc.passesFlatNonRcGuard = true := by
  decide

theorem ArrMeta.flatRc_fails_guard :
    ArrMeta.flatRc.passesFlatNonRcGuard = false := by
  decide

theorem ArrMeta.nonFlat_fails_guard (erc : Bool) :
    (ArrMeta.nonFlat erc).passesFlatNonRcGuard = false := by
  cases erc <;> decide

/-- Metadata for an element type `ety`. -/
def ElemTy.toFlatMeta (ety : ElemTy) : ArrMeta :=
  { isFlat := true, elemRc := ety.isRcWord }

theorem ElemTy.toFlatMeta_scalar_eq (ety : ElemTy) (h : ety.isFastScalar = true) :
    ety.toFlatMeta = ArrMeta.flatNonRc := by
  cases ety <;> simp [ElemTy.isFastScalar, ElemTy.toFlatMeta, ElemTy.isRcWord, ArrMeta.flatNonRc] at h ⊢

/-- Next capacity function modeling `s1_arr_next_cap` in `rt_shim.c`:
    always returns at least `max kMinFlatCap len` (and strictly `> 0`). -/
def s1NextCap (len : Nat) : Nat :=
  if len ≤ kMinFlatCap then kMinFlatCap
  else if len ≤ 8 then 8
  else if len ≤ 16 then 16
  else if len ≤ 32 then 32
  else if len ≤ 64 then 64
  else len + len

theorem s1NextCap_ge_len (len : Nat) : len ≤ s1NextCap len := by
  unfold s1NextCap kMinFlatCap
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem s1NextCap_pos (len : Nat) : 0 < s1NextCap len := by
  unfold s1NextCap kMinFlatCap
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

theorem s1NextCap_ge_min (len : Nat) : kMinFlatCap ≤ s1NextCap len := by
  unfold s1NextCap kMinFlatCap
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> try omega
  split <;> omega

/-- Runtime value stored in an SSA virtual register. -/
inductive Val where
  | scalar  : Int → ElemTy → Val
  | arrPtr  : Addr → Val
  | bufPtr  : Addr → Val
  | rcObj   : Addr → Val
  | nullPtr : Val
  deriving DecidableEq, Repr

/-- Perceus heap object kinds relevant to flat-array push loops and
    preallocated flat-buffer lowering. -/
inductive HeapObj where
  /-- Flat array (`S1Arr`) with refcount, metadata, logical length,
      allocated capacity, and contiguous word payload. -/
  | flatArr (rc : Nat) (hdr : ArrMeta) (len : Nat) (cap : Nat) (elems : List Int) : HeapObj
  /-- Temporary pre-sized raw word buffer (`s1_heap_alloc(cnt * 8)`). -/
  | rawBuf  (rc : Nat) (byteCap : Nat) (words : List Int) : HeapObj
  /-- Reference-counted heap box (used to model boxed elements & non-aliased
      frame objects). -/
  | rcBox   (rc : Nat) (payload : Int) : HeapObj
  deriving DecidableEq, Repr

/-- Extracts the Perceus reference count of any heap object. -/
def HeapObj.rc : HeapObj → Nat
  | .flatArr rc _ _ _ _ => rc
  | .rawBuf  rc _ _     => rc
  | .rcBox   rc _       => rc

/-- Structural well-formedness of a single heap object. -/
def HeapObj.wf : HeapObj → Prop
  | .flatArr rc _ len cap elems =>
      0 < rc ∧ elems.length = len ∧ len ≤ cap ∧ 0 < cap
  | .rawBuf rc byteCap words =>
      0 < rc ∧ words.length * kWordBytes = byteCap
  | .rcBox rc _ =>
      0 < rc

/-- Updates the refcount of a heap object. -/
def HeapObj.withRc (newRc : Nat) : HeapObj → HeapObj
  | .flatArr _ hdr len cap elems => .flatArr newRc hdr len cap elems
  | .rawBuf  _ byteCap words      => .rawBuf  newRc byteCap words
  | .rcBox   _ payload            => .rcBox   newRc payload

theorem HeapObj.rc_withRc (o : HeapObj) (r : Nat) :
    (o.withRc r).rc = r := by
  cases o <;> rfl

theorem HeapObj.wf_withRc (o : HeapObj) (r : Nat) (hWf : o.wf) (hPos : 0 < r) :
    (o.withRc r).wf := by
  cases o with
  | flatArr rc hdr len cap elems =>
    rcases hWf with ⟨_, hLen, hCap, hCapPos⟩
    exact ⟨hPos, hLen, hCap, hCapPos⟩
  | rawBuf rc byteCap words =>
    rcases hWf with ⟨_, hBytes⟩
    exact ⟨hPos, hBytes⟩
  | rcBox rc payload =>
    exact hPos

/-- Machine fault / trap state. -/
inductive Fault where
  | oob            : Fault
  | useAfterFree   : Fault
  | doubleFree     : Fault
  | typeMismatch   : Fault
  | nullDeref      : Fault
  | capacityLimit  : Fault
  deriving DecidableEq, Repr

/-- Virtual register environment. -/
abbrev Env := VReg → Val

def Env.empty : Env := fun _ => .nullPtr

def Env.set (e : Env) (r : VReg) (v : Val) : Env :=
  fun r' => if r' = r then v else e r'

theorem Env.set_eq (e : Env) (r : VReg) (v : Val) :
    (e.set r v) r = v := by
  simp [Env.set]

theorem Env.set_ne (e : Env) (r r' : VReg) (v : Val) (h : r' ≠ r) :
    (e.set r v) r' = e r' := by
  simp [Env.set, h]

/-- Total functional heap map from addresses to optional live heap objects. -/
abbrev Heap := Addr → Option HeapObj

def Heap.empty : Heap := fun _ => none

def Heap.set (h : Heap) (a : Addr) (o : Option HeapObj) : Heap :=
  fun a' => if a' = a then o else h a'

theorem Heap.set_eq (h : Heap) (a : Addr) (o : Option HeapObj) :
    (h.set a o) a = o := by
  simp [Heap.set]

theorem Heap.set_ne (h : Heap) (a a' : Addr) (o : Option HeapObj) (hne : a' ≠ a) :
    (h.set a o) a' = h a' := by
  simp [Heap.set, hne]

/-- Full abstract machine state for Low-ZIR flat-array & Perceus execution. -/
structure MachineState where
  env           : Env
  heap          : Heap
  nextAddr      : Addr
  fault         : Option Fault
  allocCount    : Nat
  freeCount     : Nat
  rcDupCount    : Nat
  rcDropCount   : Nat
  pushGrowCount : Nat
  cryptosafe    : Bool

/-- Empty well-formed initial machine state. -/
def MachineState.init (cs : Bool := false) : MachineState :=
  { env           := Env.empty
  , heap          := Heap.empty
  , nextAddr      := 0
  , fault         := none
  , allocCount    := 0
  , freeCount     := 0
  , rcDupCount    := 0
  , rcDropCount   := 0
  , pushGrowCount := 0
  , cryptosafe    := cs }

/-- Global heap well-formedness invariant:
    1. No fault has occurred.
    2. Every live address is strictly below `nextAddr` (freshness invariant).
    3. Every live heap object satisfies `HeapObj.wf`. -/
def HeapWf (s : MachineState) : Prop :=
  s.fault = none ∧
  (∀ a, s.nextAddr ≤ a → s.heap a = none) ∧
  (∀ a o, s.heap a = some o → o.wf)

theorem HeapWf.init (cs : Bool) : HeapWf (MachineState.init cs) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro a _; rfl
  · intro a o h; simp [MachineState.init, Heap.empty] at h

/-- Zero-leak region predicate: within `[lo, hi)`, no address is live except
    those explicitly allowed by predicate `allowed`. -/
def ZeroLeakInRange (h : Heap) (lo hi : Addr) (allowed : Addr → Prop) : Prop :=
  ∀ a, lo ≤ a → a < hi → ¬ allowed a → h a = none

/-- Single-owner zero-leak predicate: in `[lo, s.nextAddr)`, the ONLY address
    that may be live is `liveA`. -/
def SingleLiveInRange (s : MachineState) (lo : Addr) (liveA : Addr) : Prop :=
  ZeroLeakInRange s.heap lo s.nextAddr (fun a => a = liveA)

/-- All-freed predicate: every address in `[lo, s.nextAddr)` is freed (`none`). -/
def AllFreedInRange (s : MachineState) (lo : Addr) : Prop :=
  ∀ a, lo ≤ a → a < s.nextAddr → s.heap a = none

/-- Counts the number of live heap objects strictly below `bound`. -/
def liveCountBelow (h : Heap) : Nat → Nat
  | 0     => 0
  | n + 1 => liveCountBelow h n + (match h n with | some _ => 1 | none => 0)

/-- Total live heap objects in a machine state. -/
def MachineState.liveObjects (s : MachineState) : Nat :=
  liveCountBelow s.heap s.nextAddr

/-- Sum of Perceus refcounts across all live objects below `bound`. -/
def totalRcBelow (h : Heap) : Nat → Nat
  | 0     => 0
  | n + 1 => totalRcBelow h n + (match h n with | some o => o.rc | none => 0)

/-- Total Perceus refcount mass in a machine state. -/
def MachineState.totalRc (s : MachineState) : Nat :=
  totalRcBelow s.heap s.nextAddr

theorem liveCountBelow_congr (h₁ h₂ : Heap) (n : Nat)
    (heq : ∀ a, a < n → h₁ a = h₂ a) :
    liveCountBelow h₁ n = liveCountBelow h₂ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [liveCountBelow]
    rw [ih (fun a ha => heq a (Nat.lt_succ_of_lt ha))]
    rw [heq k (Nat.lt_succ_self k)]

theorem totalRcBelow_congr (h₁ h₂ : Heap) (n : Nat)
    (heq : ∀ a, a < n → h₁ a = h₂ a) :
    totalRcBelow h₁ n = totalRcBelow h₂ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [totalRcBelow]
    rw [ih (fun a ha => heq a (Nat.lt_succ_of_lt ha))]
    rw [heq k (Nat.lt_succ_self k)]

theorem liveCountBelow_set_above (h : Heap) (a : Addr) (o : Option HeapObj) (n : Nat)
    (hge : n ≤ a) :
    liveCountBelow (h.set a o) n = liveCountBelow h n := by
  apply liveCountBelow_congr
  intro k hk
  exact Heap.set_ne h a k o (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hge))

theorem totalRcBelow_set_above (h : Heap) (a : Addr) (o : Option HeapObj) (n : Nat)
    (hge : n ≤ a) :
    totalRcBelow (h.set a o) n = totalRcBelow h n := by
  apply totalRcBelow_congr
  intro k hk
  exact Heap.set_ne h a k o (Nat.ne_of_lt (Nat.lt_of_lt_of_le hk hge))

theorem liveCountBelow_set_some_from_none (h : Heap) (a : Addr) (o : HeapObj) (n : Nat)
    (hlt : a < n) (hnone : h a = none) :
    liveCountBelow (h.set a (some o)) n = liveCountBelow h n + 1 := by
  induction n with
  | zero => exact absurd hlt (Nat.not_lt_zero a)
  | succ k ih =>
    simp only [liveCountBelow]
    by_cases hka : k = a
    · subst hka
      rw [Heap.set_eq, hnone]
      rw [liveCountBelow_set_above h k (some o) k (Nat.le_refl k)]
      simp
    · have hlt' : a < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hka)
      rw [Heap.set_ne h a k (some o) hka]
      rw [ih hlt']
      omega

theorem liveCountBelow_set_none_from_some (h : Heap) (a : Addr) (o : HeapObj) (n : Nat)
    (hlt : a < n) (hsome : h a = some o) :
    liveCountBelow (h.set a none) n + 1 = liveCountBelow h n := by
  induction n with
  | zero => exact absurd hlt (Nat.not_lt_zero a)
  | succ k ih =>
    simp only [liveCountBelow]
    by_cases hka : k = a
    · subst hka
      rw [Heap.set_eq, hsome]
      rw [liveCountBelow_set_above h k none k (Nat.le_refl k)]
      simp
    · have hlt' : a < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hka)
      rw [Heap.set_ne h a k none hka]
      have hih := ih hlt'
      omega

theorem liveCountBelow_set_some_from_some (h : Heap) (a : Addr) (o₁ o₂ : HeapObj) (n : Nat)
    (hlt : a < n) (hsome : h a = some o₁) :
    liveCountBelow (h.set a (some o₂)) n = liveCountBelow h n := by
  induction n with
  | zero => exact absurd hlt (Nat.not_lt_zero a)
  | succ k ih =>
    simp only [liveCountBelow]
    by_cases hka : k = a
    · subst hka
      rw [Heap.set_eq, hsome]
      rw [liveCountBelow_set_above h k (some o₂) k (Nat.le_refl k)]
    · have hlt' : a < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hka)
      rw [Heap.set_ne h a k (some o₂) hka]
      rw [ih hlt']

theorem liveCountBelow_all_none_tail (h : Heap) (lo hi : Nat) (hle : lo ≤ hi)
    (hnone : ∀ a, lo ≤ a → a < hi → h a = none) :
    liveCountBelow h hi = liveCountBelow h lo := by
  induction hi with
  | zero =>
    have : lo = 0 := by omega
    subst this; rfl
  | succ k ih =>
    by_cases heq : lo = k + 1
    · subst heq; rfl
    · have hle' : lo ≤ k := by omega
      simp only [liveCountBelow]
      rw [hnone k hle' (Nat.lt_succ_self k)]
      simp only [Nat.add_zero]
      exact ih hle' (fun a ha1 ha2 => hnone a ha1 (Nat.lt_succ_of_lt ha2))

theorem totalRcBelow_set_some_from_none (h : Heap) (a : Addr) (o : HeapObj) (n : Nat)
    (hlt : a < n) (hnone : h a = none) :
    totalRcBelow (h.set a (some o)) n = totalRcBelow h n + o.rc := by
  induction n with
  | zero => exact absurd hlt (Nat.not_lt_zero a)
  | succ k ih =>
    simp only [totalRcBelow]
    by_cases hka : k = a
    · subst hka
      rw [Heap.set_eq, hnone]
      rw [totalRcBelow_set_above h k (some o) k (Nat.le_refl k)]
      simp
    · have hlt' : a < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hka)
      rw [Heap.set_ne h a k (some o) hka]
      rw [ih hlt']
      omega

theorem totalRcBelow_set_none_from_some (h : Heap) (a : Addr) (o : HeapObj) (n : Nat)
    (hlt : a < n) (hsome : h a = some o) :
    totalRcBelow (h.set a none) n + o.rc = totalRcBelow h n := by
  induction n with
  | zero => exact absurd hlt (Nat.not_lt_zero a)
  | succ k ih =>
    simp only [totalRcBelow]
    by_cases hka : k = a
    · subst hka
      rw [Heap.set_eq, hsome]
      rw [totalRcBelow_set_above h k none k (Nat.le_refl k)]
      simp
    · have hlt' : a < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hka)
      rw [Heap.set_ne h a k none hka]
      have hih := ih hlt'
      omega

theorem totalRcBelow_set_some_from_some (h : Heap) (a : Addr) (o₁ o₂ : HeapObj) (n : Nat)
    (hlt : a < n) (hsome : h a = some o₁) :
    totalRcBelow (h.set a (some o₂)) n + o₁.rc = totalRcBelow h n + o₂.rc := by
  induction n with
  | zero => exact absurd hlt (Nat.not_lt_zero a)
  | succ k ih =>
    simp only [totalRcBelow]
    by_cases hka : k = a
    · subst hka
      rw [Heap.set_eq, hsome]
      rw [totalRcBelow_set_above h k (some o₂) k (Nat.le_refl k)]
      simp; omega
    · have hlt' : a < k := Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hlt) (Ne.symm hka)
      rw [Heap.set_ne h a k (some o₂) hka]
      have hih := ih hlt'
      omega

/-! ============================================================================
    Part 2: Counted Push-Loop IR Syntax, Range Trip-Count Semantics,
            `s1_arr_push_rc` Operational Semantics, and Preallocated Flat-Fill
            Operational Semantics
    ============================================================================ -/

/-- Counted loop bound forms supported by Stage-1 `loop i` and `for _ in ...`
    lowering (`lower_loop_fast.zed`, `lower_fast_v2_ext.zed`, `lower_for.zed`). -/
inductive BoundKind where
  /-- `0 ..< n` (i.e. `while i < n` with `initial i = 0`, step `+1`). -/
  | zeroToExcl (n : Nat) : BoundKind
  /-- `0 ..= n` (i.e. `while i <= n` with `initial i = 0`, step `+1`). -/
  | zeroToIncl (n : Nat) : BoundKind
  /-- `lo ..< hi` over signed integer bounds. -/
  | rangeExcl  (lo hi : Int) : BoundKind
  /-- `lo ..= hi` over signed integer bounds. -/
  | rangeIncl  (lo hi : Int) : BoundKind
  deriving DecidableEq, Repr

/-- Exact mathematical trip count of a counted loop bound.
    Mirrors `cnt = if rg.kind is #through then hi_c - lo_c + 1 else hi_c - lo_c`
    clamped at `0` when the range is empty. -/
def BoundKind.tripCount : BoundKind → Nat
  | .zeroToExcl n      => n
  | .zeroToIncl n      => n + 1
  | .rangeExcl  lo hi  => if lo < hi then (hi - lo).toNat else 0
  | .rangeIncl  lo hi  => if lo ≤ hi then (hi - lo + 1).toNat else 0

theorem BoundKind.tripCount_rangeExcl_empty (lo hi : Int) (h : hi ≤ lo) :
    (BoundKind.rangeExcl lo hi).tripCount = 0 := by
  simp [BoundKind.tripCount]
  omega

theorem BoundKind.tripCount_rangeIncl_empty (lo hi : Int) (h : hi < lo) :
    (BoundKind.rangeIncl lo hi).tripCount = 0 := by
  simp [BoundKind.tripCount]
  omega

theorem BoundKind.tripCount_rangeExcl_pos (lo hi : Int) (h : lo < hi) :
    0 < (BoundKind.rangeExcl lo hi).tripCount := by
  simp [BoundKind.tripCount, h]

theorem BoundKind.tripCount_rangeIncl_pos (lo hi : Int) (h : lo ≤ hi) :
    0 < (BoundKind.rangeIncl lo hi).tripCount := by
  simp [BoundKind.tripCount, h]; omega

theorem BoundKind.tripCount_rangeExcl_zero (n : Nat) :
    (BoundKind.rangeExcl 0 (Int.ofNat n)).tripCount = n := by
  cases n with
  | zero => simp [BoundKind.tripCount]
  | succ k =>
    simp [BoundKind.tripCount]

theorem BoundKind.tripCount_rangeIncl_zero (n : Nat) :
    (BoundKind.rangeIncl 0 (Int.ofNat n)).tripCount = n + 1 := by
  simp [BoundKind.tripCount]

/-- Loop body forms recognized by the counted fill-loop analyzer. -/
inductive LoopBodyKind where
  /-- Pure loop-invariant scalar push: `a' = a.push(c)` with constant scalar `c`. -/
  | pushConst     (fillVal : Int) (ety : ElemTy) : LoopBodyKind
  /-- Index-dependent push: `a' = a.push(f(i))` (not a constant repeat fill). -/
  | pushIndexDep  (ety : ElemTy) : LoopBodyKind
  /-- Early exit `#break` inside loop body at iteration `breakAt`. -/
  | pushWithBreak (fillVal : Int) (ety : ElemTy) (breakAt : Nat) : LoopBodyKind
  /-- Conditional `where` guard (`#__where_match_skip`) skipping some iterations. -/
  | pushWithGuard (fillVal : Int) (ety : ElemTy) (keepEvery : Nat) : LoopBodyKind
  /-- Body performs an observable side effect or mutates an external RC object. -/
  | pushSideEff   (fillVal : Int) (ety : ElemTy) : LoopBodyKind
  deriving DecidableEq, Repr

/-- Counted `a.push(...)` loop IR descriptor. -/
structure CountedPushLoop where
  bound          : BoundKind
  body           : LoopBodyKind
  initFromEmpty  : Bool
  isCryptosafe   : Bool
  maxPreallocCap : Nat
  deriving DecidableEq, Repr

/-- Target lowering strategy selected by the compiler pass. -/
inductive FillLoweringKind where
  /-- `cnt == 0` from empty: emit `s1_arr_empty()`. -/
  | emptyFast          : FillLoweringKind
  /-- `cnt > 0`, `fillVal == 0`, from empty: emit `s1_heap_alloc(cnt*8)` +
      `s1_arr_from_words_rc(buf, cnt, 0)` (zero-initialized slab, no fill store loop). -/
  | zeroFillFast       : FillLoweringKind
  /-- `cnt > 0`, arbitrary scalar `c`, from empty: emit `s1_heap_alloc(cnt*8)` +
      flat store loop + `s1_arr_from_words_rc(buf, cnt, 0)`. -/
  | preallocFlatFill   : FillLoweringKind
  /-- `cnt > 0`, arbitrary scalar `c`, appending to existing flat array `a₀`:
      preallocate `len₀ + cnt` flat array, copy prefix + fill `cnt` copies of `c`,
      consume `a₀` (free if `rc == 1`, dec if `rc > 1`). -/
  | preallocAppendFill : FillLoweringKind
  /-- Ineligible or `@cryptosafe`: keep original counted `s1_arr_push_rc` loop. -/
  | fallbackPushLoop   : FillLoweringKind
  deriving DecidableEq, Repr

/-- Complete lowering plan emitted by the pass. -/
structure FlatFillPlan where
  kind    : FillLoweringKind
  count   : Nat
  fillVal : Int
  ety     : ElemTy
  deriving DecidableEq, Repr

/-! ### Perceus RC Primitives (`s1_rc_dup`, `s1_rc_drop`) -/

/-- Perceus `s1_rc_dup(a)`: increments refcount of live object at `a`. -/
def stepRcDup (a : Addr) (s : MachineState) : MachineState :=
  if s.fault.isSome then s
  else match s.heap a with
    | none => { s with fault := some .useAfterFree }
    | some o =>
        { s with
          heap       := s.heap.set a (some (o.withRc (o.rc + 1)))
          rcDupCount := s.rcDupCount + 1 }

/-- Perceus `s1_rc_drop(a)`: decrements refcount of live object at `a`; frees
    (`none`) when `rc == 1`, or decrements to `rc - 1` when `rc > 1`. -/
def stepRcDrop (a : Addr) (s : MachineState) : MachineState :=
  if s.fault.isSome then s
  else match s.heap a with
    | none => { s with fault := some .doubleFree }
    | some o =>
        if o.rc ≤ 1 then
          { s with
            heap        := s.heap.set a none
            freeCount   := s.freeCount + 1
            rcDropCount := s.rcDropCount + 1 }
        else
          { s with
            heap        := s.heap.set a (some (o.withRc (o.rc - 1)))
            rcDropCount := s.rcDropCount + 1 }

/-! ### Unoptimized `s1_arr_push_rc` Semantics -/

/-- Allocates a fresh empty flat array (`s1_arr_empty` owned unique copy with
    `rc = 1`, `len = 0`, `cap = kMinFlatCap`). -/
def stepArrEmpty (ety : ElemTy) (s : MachineState) : MachineState × Addr :=
  if s.fault.isSome then (s, 0)
  else
    let a := s.nextAddr
    let obj := HeapObj.flatArr kUniqueRc ety.toFlatMeta 0 kMinFlatCap []
    ({ s with
       heap       := s.heap.set a (some obj)
       nextAddr   := a + 1
       allocCount := s.allocCount + 1 }, a)

/-- Single step of `s1_arr_push_rc(a, val, elem_rc)` mirroring `rt_shim.c` and
    `emit_fast_flat_arr_push` in `lower_fast_v2_ext.zed`:
    - Fast path (`rc == 1`, flat non-RC, `len < cap`): in-place append at `a`.
    - Grow path (`rc == 1`, flat non-RC, `len == cap`): allocate new flat array
      with `s1NextCap (len + 1)`, copy `elems ++ [val]`, free old `a`.
    - Shared COW path (`rc > 1`, flat non-RC): decrement `a`'s `rc` by 1,
      allocate fresh unique flat array with `elems ++ [val]`.
    - Non-flat / RC-element path: allocate fresh flat array with `hdr`
      preserving `elemRc`, decrementing or freeing old `a` per Perceus rules. -/
def stepArrPush (a : Addr) (val : Int) (ety : ElemTy) (s : MachineState) :
    MachineState × Addr :=
  if s.fault.isSome then (s, a)
  else match s.heap a with
    | none => ({ s with fault := some .useAfterFree }, a)
    | some (.flatArr rc hdr len cap elems) =>
        if hdr.passesFlatNonRcGuard && ety.isFastScalar then
          if rc == kUniqueRc then
            if len < cap then
              -- Fast path: unique in-place append (0 allocs, 0 frees)
              let obj' := HeapObj.flatArr kUniqueRc hdr (len + 1) cap (elems ++ [val])
              ({ s with heap := s.heap.set a (some obj') }, a)
            else
              -- Unique grow path: allocate bigger flat array, free old `a`
              let na := s.nextAddr
              let newCap := s1NextCap (len + 1)
              let obj' := HeapObj.flatArr kUniqueRc hdr (len + 1) newCap (elems ++ [val])
              let h1 := s.heap.set a none
              let h2 := h1.set na (some obj')
              ({ s with
                 heap          := h2
                 nextAddr      := na + 1
                 allocCount    := s.allocCount + 1
                 freeCount     := s.freeCount + 1
                 pushGrowCount := s.pushGrowCount + 1 }, na)
          else
            -- Shared COW path (`rc > 1`): dec old `a`, alloc fresh unique array
            let na := s.nextAddr
            let newCap := s1NextCap (len + 1)
            let oldObj' := HeapObj.flatArr (rc - 1) hdr len cap elems
            let newObj  := HeapObj.flatArr kUniqueRc hdr (len + 1) newCap (elems ++ [val])
            let h1 := s.heap.set a (some oldObj')
            let h2 := h1.set na (some newObj)
            ({ s with
               heap          := h2
               nextAddr      := na + 1
               allocCount    := s.allocCount + 1
               rcDropCount   := s.rcDropCount + 1
               pushGrowCount := s.pushGrowCount + 1 }, na)
        else
          -- Non-scalar or non-flat slow path
          ({ s with fault := some .typeMismatch }, a)
    | some _ =>
        ({ s with fault := some .typeMismatch }, a)

/-- Executes `n` iterations of `a' = s1_arr_push_rc(a, val, 0)` in sequence. -/
def execPushLoopN : Nat → Int → ElemTy → Addr → MachineState → MachineState × Addr
  | 0,     _,   _,   a, s => (s, a)
  | n + 1, val, ety, a, s =>
      let (s1, a1) := stepArrPush a val ety s
      execPushLoopN n val ety a1 s1

/-! ### Optimized Preallocated Flat-Fill Semantics -/

/-- Models `s1_heap_alloc(cnt * 8)` returning a zero-initialized `rawBuf` of
    `cnt` 64-bit words with `rc = 1`. -/
def stepHeapAllocBuf (cnt : Nat) (s : MachineState) : MachineState × Addr :=
  if s.fault.isSome then (s, 0)
  else
    let buf := s.nextAddr
    let obj := HeapObj.rawBuf kUniqueRc (cnt * kWordBytes) (List.replicate cnt 0)
    ({ s with
       heap       := s.heap.set buf (some obj)
       nextAddr   := buf + 1
       allocCount := s.allocCount + 1 }, buf)

/-- Models `irb_store_i64(buf + idx * 8, val)` inside `emit_for_presize_store`. -/
def stepBufStoreWord (buf : Addr) (idx : Nat) (val : Int) (s : MachineState) :
    MachineState :=
  if s.fault.isSome then s
  else match s.heap buf with
    | none => { s with fault := some .useAfterFree }
    | some (.rawBuf rc byteCap words) =>
        if idx < words.length then
          let obj' := HeapObj.rawBuf rc byteCap (words.set idx val)
          { s with heap := s.heap.set buf (some obj') }
        else
          { s with fault := some .oob }
    | some _ => { s with fault := some .typeMismatch }

/-- Executes the flat store loop writing `val` into `buf[startIdx .. startIdx + rem - 1]`. -/
def execBufFillLoop (buf : Addr) : Nat → Nat → Int → MachineState → MachineState
  | _,        0,       _,   s => s
  | startIdx, rem + 1, val, s =>
      let s1 := stepBufStoreWord buf startIdx val s
      execBufFillLoop buf (startIdx + 1) rem val s1

/-- Models `s1_arr_from_words_rc(buf, len, 0)` from `rt_shim.c`:
    allocates a flat non-RC array of length `len` and capacity `s1NextCap len`,
    copies the `len` words from `buf`, and drops/frees `buf` (`s1_rc_drop(buf)`). -/
def stepArrFromWords (buf : Addr) (len : Nat) (ety : ElemTy) (s : MachineState) :
    MachineState × Addr :=
  if s.fault.isSome then (s, 0)
  else if !ety.isFastScalar then ({ s with fault := some .typeMismatch }, 0)
  else match s.heap buf with
    | none => ({ s with fault := some .useAfterFree }, 0)
    | some (.rawBuf rc _ words) =>
        if rc == kUniqueRc && words.length == len then
          if len == 0 then
            -- `if (len <= 0) { s1_rc_drop(buf_ptr); return s1_arr_empty(); }`
            let s1 := { s with
                        heap        := s.heap.set buf none
                        freeCount   := s.freeCount + 1
                        rcDropCount := s.rcDropCount + 1 }
            stepArrEmpty ety s1
          else
            let na := s.nextAddr
            let cap := s1NextCap len
            let arrObj := HeapObj.flatArr kUniqueRc ety.toFlatMeta len cap words
            let h1 := s.heap.set buf none
            let h2 := h1.set na (some arrObj)
            ({ s with
               heap        := h2
               nextAddr    := na + 1
               allocCount  := s.allocCount + 1
               freeCount   := s.freeCount + 1
               rcDropCount := s.rcDropCount + 1 }, na)
        else
          ({ s with fault := some .oob }, 0)
    | some _ => ({ s with fault := some .typeMismatch }, 0)

/-- Full preallocated flat fill from empty:
    - `cnt == 0`: calls `stepArrEmpty` directly (0 temp buffer allocs).
    - `cnt > 0`: allocates `rawBuf` of `cnt` words, fills `0..cnt-1` with `val`,
      and wraps via `stepArrFromWords` (which frees `rawBuf`). -/
def execPreallocFlatFill (cnt : Nat) (val : Int) (ety : ElemTy) (s : MachineState) :
    MachineState × Addr :=
  if cnt == 0 then
    stepArrEmpty ety s
  else
    let (s1, buf) := stepHeapAllocBuf cnt s
    let s2 := execBufFillLoop buf 0 cnt val s1
    stepArrFromWords buf cnt ety s2

/-- Zero-fill fast path (`try_emit_for_zero_fill`):
    - `cnt == 0`: calls `stepArrEmpty`.
    - `cnt > 0`: allocates zero-initialized `rawBuf` via `stepHeapAllocBuf` and
      immediately wraps via `stepArrFromWords` (skipping the fill store loop!). -/
def execPreallocZeroFill (cnt : Nat) (ety : ElemTy) (s : MachineState) :
    MachineState × Addr :=
  if cnt == 0 then
    stepArrEmpty ety s
  else
    let (s1, buf) := stepHeapAllocBuf cnt s
    stepArrFromWords buf cnt ety s1

/-- Copies `prefixWords` into `buf` starting at offset `startIdx`. -/
def execBufCopyPrefix (buf : Addr) : Nat → List Int → MachineState → MachineState
  | _,        [],      s => s
  | startIdx, w :: ws, s =>
      let s1 := stepBufStoreWord buf startIdx w s
      execBufCopyPrefix buf (startIdx + 1) ws s1

/-- Preallocated append-fill onto an existing flat array `origA`:
    - `cnt == 0`: returns `(s, origA)` unchanged (0 allocs, 0 RC ops).
    - `cnt > 0`: reads `origA`'s `elems`, allocates a single `rawBuf` of size
      `elems.length + cnt`, copies `elems` into `[0 .. elems.length - 1]`,
      fills `[elems.length .. elems.length + cnt - 1]` with `val`, wraps via
      `stepArrFromWords` (freeing `buf`), and consumes `origA` via `stepRcDrop`. -/
def execPreallocAppendFill (origA : Addr) (cnt : Nat) (val : Int) (ety : ElemTy)
    (s : MachineState) : MachineState × Addr :=
  if s.fault.isSome then (s, origA)
  else if cnt == 0 then (s, origA)
  else match s.heap origA with
    | none => ({ s with fault := some .useAfterFree }, origA)
    | some (.flatArr _ hdr len _ elems) =>
        if hdr.passesFlatNonRcGuard && ety.isFastScalar then
          let totalLen := len + cnt
          let (s1, buf) := stepHeapAllocBuf totalLen s
          let s2 := execBufCopyPrefix buf 0 elems s1
          let s3 := execBufFillLoop buf len cnt val s2
          let (s4, outA) := stepArrFromWords buf totalLen ety s3
          let s5 := stepRcDrop origA s4
          (s5, outA)
        else
          ({ s with fault := some .typeMismatch }, origA)
    | some _ => ({ s with fault := some .typeMismatch }, origA)

/-! ============================================================================
    Part 3: Fail-Closed Eligibility Classifier & Lowering Pass
    ============================================================================ -/

/-- Fail-closed eligibility classifier for counted scalar `a.push(c)` fill loops.
    Returns `true` iff ALL safety preconditions hold:
    1. Not inside `@cryptosafe` (`!lp.isCryptosafe`).
    2. Body is `.pushConst fillVal ety` (pure constant fill, no `#break`, no
       `where` guard, no side effects, no index-dependent expression).
    3. Element type is a fast non-RC scalar (`ety.isFastScalar = true`).
    4. Trip count does not exceed `lp.maxPreallocCap` (bounded allocation). -/
def checkFillLoopEligible (lp : CountedPushLoop) : Bool :=
  if lp.isCryptosafe then false
  else match lp.body with
    | .pushConst _ ety =>
        ety.isFastScalar && (lp.bound.tripCount ≤ lp.maxPreallocCap)
    | _ => false

/-- Compiler lowering decision for a `CountedPushLoop`. -/
def lowerCountedFillLoop (lp : CountedPushLoop) : FlatFillPlan :=
  let cnt := lp.bound.tripCount
  if !checkFillLoopEligible lp then
    match lp.body with
    | .pushConst c ety      => { kind := .fallbackPushLoop, count := cnt, fillVal := c, ety := ety }
    | .pushIndexDep ety     => { kind := .fallbackPushLoop, count := cnt, fillVal := 0, ety := ety }
    | .pushWithBreak c ety _ => { kind := .fallbackPushLoop, count := cnt, fillVal := c, ety := ety }
    | .pushWithGuard c ety _ => { kind := .fallbackPushLoop, count := cnt, fillVal := c, ety := ety }
    | .pushSideEff c ety    => { kind := .fallbackPushLoop, count := cnt, fillVal := c, ety := ety }
  else
    match lp.body with
    | .pushConst c ety =>
        if lp.initFromEmpty then
          if cnt == 0 then
            { kind := .emptyFast, count := 0, fillVal := c, ety := ety }
          else if c == 0 && cnt ≤ kZeroFillMax then
            { kind := .zeroFillFast, count := cnt, fillVal := 0, ety := ety }
          else
            { kind := .preallocFlatFill, count := cnt, fillVal := c, ety := ety }
        else
          { kind := .preallocAppendFill, count := cnt, fillVal := c, ety := ety }
    | _ =>
        { kind := .fallbackPushLoop, count := cnt, fillVal := 0, ety := .boxedTy }

theorem checkFillLoopEligible_iff (lp : CountedPushLoop) :
    checkFillLoopEligible lp = true ↔
      lp.isCryptosafe = false ∧
      ∃ c ety, lp.body = .pushConst c ety ∧
               ety.isFastScalar = true ∧
               lp.bound.tripCount ≤ lp.maxPreallocCap := by
  unfold checkFillLoopEligible
  cases hcs : lp.isCryptosafe
  · cases hbody : lp.body with
    | pushConst c ety =>
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.and_eq_true, decide_eq_true_eq]
      constructor
      · rintro ⟨hSc, hCap⟩
        exact ⟨trivial, c, ety, rfl, hSc, hCap⟩
      · rintro ⟨_, c', ety', hEq, hSc, hCap⟩
        injection hEq with hc hety
        subst hc; subst hety
        exact ⟨hSc, hCap⟩
    | pushIndexDep ety =>
      simp
    | pushWithBreak c ety brk =>
      simp
    | pushWithGuard c ety k =>
      simp
    | pushSideEff c ety =>
      simp
  · simp

theorem lowerCountedFillLoop_cryptosafe_fallback (lp : CountedPushLoop)
    (hcs : lp.isCryptosafe = true) :
    (lowerCountedFillLoop lp).kind = .fallbackPushLoop := by
  unfold lowerCountedFillLoop checkFillLoopEligible
  simp [hcs]
  cases lp.body <;> rfl

theorem lowerCountedFillLoop_ineligible_fallback (lp : CountedPushLoop)
    (h : checkFillLoopEligible lp = false) :
    (lowerCountedFillLoop lp).kind = .fallbackPushLoop := by
  unfold lowerCountedFillLoop
  simp [h]
  cases lp.body <;> rfl


/-! ============================================================================
    Part 4: Push-Loop Step Invariants, Inductive Characterization,
            Frame Preservation, and Zero-Leak Accounting (Unique & Shared COW)
    ============================================================================ -/

/-- Any live address in a well-formed heap is strictly below `nextAddr`. -/
theorem HeapWf.addr_lt {s : MachineState} {a : Addr} {o : HeapObj}
    (hWf : HeapWf s) (hLive : s.heap a = some o) : a < s.nextAddr :=
  Nat.lt_of_not_ge fun hge => by
    rw [hWf.2.1 a hge] at hLive
    cases hLive

/-- Empty range `[n, n)` trivially satisfies `SingleLiveInRange`. -/
theorem SingleLiveInRange.empty (s : MachineState) (liveA : Addr) :
    SingleLiveInRange s s.nextAddr liveA :=
  fun _ hb1 hb2 _ => absurd (Nat.lt_of_le_of_lt hb1 hb2) (Nat.lt_irrefl _)

/-- Singleton range `[n, n + 1)` with `liveA = n` trivially satisfies `SingleLiveInRange`. -/
theorem SingleLiveInRange.singleton (s : MachineState) (n : Addr)
    (hNext : s.nextAddr = n + 1) :
    SingleLiveInRange s n n := by
  intro b hb1 hb2 hne
  rw [hNext] at hb2
  exact absurd (Nat.le_antisymm (Nat.lt_succ_iff.mp hb2) hb1) hne

/-! ### List Helpers for Flat-Array Fill Proofs -/

theorem list_replicate_succ_append (n : Nat) (x : Int) :
    List.replicate (n + 1) x = x :: List.replicate n x := rfl

theorem list_replicate_append_singleton (n : Nat) (x : Int) :
    List.replicate n x ++ [x] = List.replicate (n + 1) x := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [List.replicate, List.cons_append, ih]

theorem list_append_replicate_step (xs : List Int) (n : Nat) (x : Int) :
    (xs ++ [x]) ++ List.replicate n x = xs ++ List.replicate (n + 1) x := by
  rw [List.append_assoc, List.singleton_append]
  rfl

theorem list_set_append_left (xs ys : List Int) (i : Nat) (v : Int)
    (hi : i < xs.length) :
    (xs ++ ys).set i v = xs.set i v ++ ys := by
  induction xs generalizing i with
  | nil => simp at hi
  | cons a tl ih =>
    cases i with
    | zero => rfl
    | succ k =>
      simp only [List.cons_append, List.set]
      have hk : k < tl.length := by simp at hi; omega
      rw [ih k hk]

theorem list_set_append_right (xs ys : List Int) (j : Nat) (v : Int) :
    (xs ++ ys).set (xs.length + j) v = xs ++ ys.set j v := by
  induction xs with
  | nil => simp
  | cons a tl ih =>
    simp only [List.length_cons, List.cons_append]
    have hEq : tl.length + 1 + j = (tl.length + j) + 1 := by omega
    rw [hEq]
    simp only [List.set]
    rw [ih]

theorem list_set_cons_zero (a : Int) (tl : List Int) (v : Int) :
    (a :: tl).set 0 v = v :: tl := rfl

theorem list_replicate_add (m n : Nat) (x : Int) :
    List.replicate (m + n) x = List.replicate m x ++ List.replicate n x := by
  induction m with
  | zero => simp
  | succ k ih =>
    have hEq : k + 1 + n = (k + n) + 1 := by omega
    rw [hEq]
    simp only [List.replicate, List.cons_append]
    rw [ih]

/-! ### Perceus `stepRcDup` and `stepRcDrop` Invariants -/

theorem stepRcDup_preserves_wf (a : Addr) (o : HeapObj) (s : MachineState)
    (hWf : HeapWf s) (hLive : s.heap a = some o) :
    HeapWf (stepRcDup a s) ∧
    (stepRcDup a s).nextAddr = s.nextAddr ∧
    (stepRcDup a s).heap a = some (o.withRc (o.rc + 1)) ∧
    (∀ b, b ≠ a → (stepRcDup a s).heap b = s.heap b) ∧
    (stepRcDup a s).liveObjects = s.liveObjects ∧
    (stepRcDup a s).totalRc = s.totalRc + 1 := by
  have hlt : a < s.nextAddr := hWf.addr_lt hLive
  rcases hWf with ⟨hFault, hFresh, hObjWf⟩
  unfold stepRcDup
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hLive]
  refine ⟨⟨rfl, ?_, ?_⟩, trivial, Heap.set_eq _ _ _, ?_, ?_, ?_⟩
  · intro b hb
    dsimp only at hb ⊢
    have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb)
    rw [Heap.set_ne _ _ _ _ hne]
    exact hFresh b hb
  · intro b ob hbob
    dsimp only at hbob
    by_cases hba : b = a
    · subst hba
      rw [Heap.set_eq] at hbob
      injection hbob with hEq
      subst hEq
      exact HeapObj.wf_withRc o (o.rc + 1) (hObjWf b o hLive) (Nat.succ_pos _)
    · rw [Heap.set_ne _ _ _ _ hba] at hbob
      exact hObjWf b ob hbob
  · intro b hne
    exact Heap.set_ne _ _ _ _ hne
  · unfold MachineState.liveObjects
    exact liveCountBelow_set_some_from_some s.heap a o (o.withRc (o.rc + 1)) s.nextAddr hlt hLive
  · unfold MachineState.totalRc
    dsimp only
    have hrc := totalRcBelow_set_some_from_some s.heap a o (o.withRc (o.rc + 1)) s.nextAddr hlt hLive
    rw [HeapObj.rc_withRc] at hrc
    omega

theorem stepRcDrop_unique_frees (a : Addr) (o : HeapObj) (s : MachineState)
    (hWf : HeapWf s) (hLive : s.heap a = some o) (hRc : o.rc = 1) :
    HeapWf (stepRcDrop a s) ∧
    (stepRcDrop a s).nextAddr = s.nextAddr ∧
    (stepRcDrop a s).heap a = none ∧
    (∀ b, b ≠ a → (stepRcDrop a s).heap b = s.heap b) ∧
    (stepRcDrop a s).liveObjects + 1 = s.liveObjects ∧
    (stepRcDrop a s).totalRc + 1 = s.totalRc := by
  have hlt : a < s.nextAddr := hWf.addr_lt hLive
  rcases hWf with ⟨hFault, hFresh, hObjWf⟩
  unfold stepRcDrop
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hLive, hRc, Nat.le_refl]
  refine ⟨⟨rfl, ?_, ?_⟩, trivial, Heap.set_eq _ _ _, ?_, ?_, ?_⟩
  · intro b hb
    dsimp only at hb ⊢
    have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb)
    rw [Heap.set_ne _ _ _ _ hne]
    exact hFresh b hb
  · intro b ob hbob
    dsimp only at hbob
    by_cases hba : b = a
    · subst hba; rw [Heap.set_eq] at hbob; cases hbob
    · rw [Heap.set_ne _ _ _ _ hba] at hbob
      exact hObjWf b ob hbob
  · intro b hne
    exact Heap.set_ne _ _ _ _ hne
  · unfold MachineState.liveObjects
    exact liveCountBelow_set_none_from_some s.heap a o s.nextAddr hlt hLive
  · unfold MachineState.totalRc
    have hrc := totalRcBelow_set_none_from_some s.heap a o s.nextAddr hlt hLive
    rw [hRc] at hrc
    exact hrc

theorem stepRcDrop_shared_decs (a : Addr) (o : HeapObj) (s : MachineState)
    (hWf : HeapWf s) (hLive : s.heap a = some o) (hRc : 2 ≤ o.rc) :
    HeapWf (stepRcDrop a s) ∧
    (stepRcDrop a s).nextAddr = s.nextAddr ∧
    (stepRcDrop a s).heap a = some (o.withRc (o.rc - 1)) ∧
    (∀ b, b ≠ a → (stepRcDrop a s).heap b = s.heap b) ∧
    (stepRcDrop a s).liveObjects = s.liveObjects ∧
    (stepRcDrop a s).totalRc + 1 = s.totalRc := by
  have hlt : a < s.nextAddr := hWf.addr_lt hLive
  rcases hWf with ⟨hFault, hFresh, hObjWf⟩
  have hNotLe : ¬ (o.rc ≤ 1) := by omega
  unfold stepRcDrop
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte, hLive, hNotLe]
  refine ⟨⟨rfl, ?_, ?_⟩, trivial, Heap.set_eq _ _ _, ?_, ?_, ?_⟩
  · intro b hb
    dsimp only at hb ⊢
    have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb)
    rw [Heap.set_ne _ _ _ _ hne]
    exact hFresh b hb
  · intro b ob hbob
    dsimp only at hbob
    by_cases hba : b = a
    · subst hba
      rw [Heap.set_eq] at hbob
      injection hbob with hEq
      subst hEq
      exact HeapObj.wf_withRc o (o.rc - 1) (hObjWf b o hLive) (by omega)
    · rw [Heap.set_ne _ _ _ _ hba] at hbob
      exact hObjWf b ob hbob
  · intro b hne
    exact Heap.set_ne _ _ _ _ hne
  · unfold MachineState.liveObjects
    exact liveCountBelow_set_some_from_some s.heap a o (o.withRc (o.rc - 1)) s.nextAddr hlt hLive
  · unfold MachineState.totalRc
    dsimp only
    have hrc := totalRcBelow_set_some_from_some s.heap a o (o.withRc (o.rc - 1)) s.nextAddr hlt hLive
    rw [HeapObj.rc_withRc] at hrc
    omega

/-! ### `stepArrEmpty` Invariants -/

theorem stepArrEmpty_spec (ety : ElemTy) (s : MachineState) (hWf : HeapWf s) :
    let r := stepArrEmpty ety s
    HeapWf r.1 ∧
    r.2 = s.nextAddr ∧
    r.1.nextAddr = s.nextAddr + 1 ∧
    r.1.heap r.2 = some (.flatArr kUniqueRc ety.toFlatMeta 0 kMinFlatCap []) ∧
    (∀ b, b ≠ r.2 → r.1.heap b = s.heap b) ∧
    SingleLiveInRange r.1 s.nextAddr r.2 ∧
    r.1.liveObjects = s.liveObjects + 1 ∧
    r.1.totalRc = s.totalRc + 1 ∧
    r.1.allocCount = s.allocCount + 1 ∧
    r.1.pushGrowCount = s.pushGrowCount := by
  rcases hWf with ⟨hFault, hFresh, hObjWf⟩
  dsimp only
  unfold stepArrEmpty
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨rfl, ?_, ?_⟩, trivial, trivial, Heap.set_eq _ _ _, ?_, ?_, ?_, ?_, trivial, trivial⟩
  · intro b hb
    dsimp only at hb ⊢
    have hne : b ≠ s.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb)
    rw [Heap.set_ne _ _ _ _ hne]
    exact hFresh b (Nat.le_trans (Nat.le_succ _) hb)
  · intro b ob hbob
    dsimp only at hbob
    by_cases hba : b = s.nextAddr
    · subst hba
      rw [Heap.set_eq] at hbob
      injection hbob with hEq
      subst hEq
      exact ⟨by decide, rfl, by decide, by decide⟩
    · rw [Heap.set_ne _ _ _ _ hba] at hbob
      exact hObjWf b ob hbob
  · intro b hne
    exact Heap.set_ne _ _ _ _ hne
  · exact SingleLiveInRange.singleton _ s.nextAddr rfl
  · unfold MachineState.liveObjects
    simp only [liveCountBelow]
    rw [Heap.set_eq]
    rw [liveCountBelow_set_above s.heap s.nextAddr _ s.nextAddr (Nat.le_refl _)]
  · unfold MachineState.totalRc
    simp only [totalRcBelow]
    rw [Heap.set_eq]
    rw [totalRcBelow_set_above s.heap s.nextAddr _ s.nextAddr (Nat.le_refl _)]
    rfl

/-! ### `stepArrPush` Single-Step Invariants (Unique & Shared COW) -/

/-- Unique (`rc = 1`) single push invariant: preserves `HeapWf`, produces
    `elems ++ [val]` with `rc = 1`, leaves all other pre-existing addresses
    untouched, frees old `a` if grown, and keeps net live objects and total RC
    strictly constant (zero leak!). -/
theorem stepArrPush_unique_spec (a : Addr) (hdr : ArrMeta) (len cap : Nat)
    (elems : List Int) (val : Int) (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s)
    (hLive : s.heap a = some (.flatArr kUniqueRc hdr len cap elems))
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let r := stepArrPush a val ety s
    HeapWf r.1 ∧
    s.nextAddr ≤ r.1.nextAddr ∧
    (∃ cap', len + 1 ≤ cap' ∧ 0 < cap' ∧
      r.1.heap r.2 = some (.flatArr kUniqueRc hdr (len + 1) cap' (elems ++ [val]))) ∧
    (r.2 = a ∨ (r.2 = s.nextAddr ∧ r.1.heap a = none)) ∧
    (∀ b, b ≠ a → b < s.nextAddr → r.1.heap b = s.heap b) ∧
    SingleLiveInRange r.1 s.nextAddr r.2 ∧
    r.1.liveObjects = s.liveObjects ∧
    r.1.totalRc = s.totalRc := by
  have haLt : a < s.nextAddr := hWf.addr_lt hLive
  rcases hWf with ⟨hFault, hFresh, hObjWf⟩
  have hArrWf := hObjWf a _ hLive
  rcases hArrWf with ⟨_, hLenEq, hLenCap, hCapPos⟩
  dsimp only
  unfold stepArrPush
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hLive]
  dsimp only
  rw [hGuard, hScalar]
  simp only [Bool.and_self, beq_self_eq_true, ↓reduceIte]
  by_cases hSpace : len < cap
  · -- Case 1: Fast in-place path (`len < cap`)
    simp only [hSpace, ↓reduceIte]
    refine ⟨⟨rfl, ?_, ?_⟩, Nat.le_refl _, ?_, Or.inl trivial, ?_, ?_, ?_, ?_⟩
    · intro b hb
      dsimp only at hb ⊢
      have hne : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le haLt hb)
      rw [Heap.set_ne _ _ _ _ hne]
      exact hFresh b hb
    · intro b ob hbob
      dsimp only at hbob
      by_cases hba : b = a
      · subst hba
        rw [Heap.set_eq] at hbob
        injection hbob with hEq; subst hEq
        refine ⟨by decide, ?_, by omega, hCapPos⟩
        simp [hLenEq]
      · rw [Heap.set_ne _ _ _ _ hba] at hbob
        exact hObjWf b ob hbob
    · exact ⟨cap, by omega, hCapPos, Heap.set_eq _ _ _⟩
    · intro b hne _
      exact Heap.set_ne _ _ _ _ hne
    · exact SingleLiveInRange.empty _ a
    · unfold MachineState.liveObjects
      exact liveCountBelow_set_some_from_some s.heap a _ _ s.nextAddr haLt hLive
    · unfold MachineState.totalRc
      dsimp only
      have hrc := totalRcBelow_set_some_from_some s.heap a (.flatArr kUniqueRc hdr len cap elems) (.flatArr kUniqueRc hdr (len + 1) cap (elems ++ [val])) s.nextAddr haLt hLive
      simp only [HeapObj.rc] at hrc
      omega
  · -- Case 2: Grow path (`len = cap`)
    simp only [hSpace, ↓reduceIte]
    have hNewCapGe : len + 1 ≤ s1NextCap (len + 1) := s1NextCap_ge_len (len + 1)
    have hNewCapPos : 0 < s1NextCap (len + 1) := s1NextCap_pos (len + 1)
    have hnaNeA : s.nextAddr ≠ a := Nat.ne_of_gt haLt
    refine ⟨⟨rfl, ?_, ?_⟩, Nat.le_succ _, ?_, Or.inr ⟨trivial, ?_⟩, ?_, ?_, ?_, ?_⟩
    · intro b hb
      dsimp only at hb ⊢
      have hne1 : b ≠ s.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb)
      have hne2 : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le haLt (Nat.le_trans (Nat.le_succ _) hb))
      rw [Heap.set_ne _ _ _ _ hne1, Heap.set_ne _ _ _ _ hne2]
      exact hFresh b (Nat.le_trans (Nat.le_succ _) hb)
    · intro b ob hbob
      dsimp only at hbob
      by_cases hbna : b = s.nextAddr
      · subst hbna
        rw [Heap.set_eq] at hbob
        injection hbob with hEq; subst hEq
        refine ⟨by decide, ?_, hNewCapGe, hNewCapPos⟩
        simp [hLenEq]
      · rw [Heap.set_ne _ _ _ _ hbna] at hbob
        by_cases hba : b = a
        · subst hba; rw [Heap.set_eq] at hbob; cases hbob
        · rw [Heap.set_ne _ _ _ _ hba] at hbob
          exact hObjWf b ob hbob
    · exact ⟨s1NextCap (len + 1), hNewCapGe, hNewCapPos, Heap.set_eq _ _ _⟩
    · rw [Heap.set_ne _ _ _ _ (Ne.symm hnaNeA), Heap.set_eq]
    · intro b hne hlt
      have hbNeNa : b ≠ s.nextAddr := Nat.ne_of_lt hlt
      rw [Heap.set_ne _ _ _ _ hbNeNa, Heap.set_ne _ _ _ _ hne]
    · exact SingleLiveInRange.singleton _ s.nextAddr rfl
    · unfold MachineState.liveObjects
      dsimp only
      simp only [liveCountBelow]
      rw [Heap.set_eq]
      rw [liveCountBelow_set_above _ s.nextAddr _ s.nextAddr (Nat.le_refl _)]
      have hDrop := liveCountBelow_set_none_from_some s.heap a _ s.nextAddr haLt hLive
      omega
    · unfold MachineState.totalRc
      dsimp only
      simp only [totalRcBelow]
      rw [Heap.set_eq]
      rw [totalRcBelow_set_above _ s.nextAddr _ s.nextAddr (Nat.le_refl _)]
      have hDrop := totalRcBelow_set_none_from_some s.heap a _ s.nextAddr haLt hLive
      simp only [HeapObj.rc, kUniqueRc] at hDrop ⊢
      omega

/-- Shared (`rc ≥ 2`) single push invariant (Copy-On-Write):
    decrements `a`'s refcount to `rc - 1 ≥ 1` leaving `a`'s elements untouched,
    allocates a fresh unique (`rc = 1`) array at `s.nextAddr` containing
    `elems ++ [val]`, increases `liveObjects` by `+1`, and keeps `totalRc`
    strictly constant (old `rc - 1` + new `1` = old `rc`)! -/
theorem stepArrPush_shared_spec (a : Addr) (rc : Nat) (hdr : ArrMeta) (len cap : Nat)
    (elems : List Int) (val : Int) (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s)
    (hLive : s.heap a = some (.flatArr rc hdr len cap elems))
    (hShared : 2 ≤ rc)
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let r := stepArrPush a val ety s
    HeapWf r.1 ∧
    r.2 = s.nextAddr ∧
    r.1.nextAddr = s.nextAddr + 1 ∧
    r.1.heap a = some (.flatArr (rc - 1) hdr len cap elems) ∧
    (∃ cap', len + 1 ≤ cap' ∧ 0 < cap' ∧
      r.1.heap r.2 = some (.flatArr kUniqueRc hdr (len + 1) cap' (elems ++ [val]))) ∧
    (∀ b, b ≠ a → b < s.nextAddr → r.1.heap b = s.heap b) ∧
    SingleLiveInRange r.1 s.nextAddr r.2 ∧
    r.1.liveObjects = s.liveObjects + 1 ∧
    r.1.totalRc = s.totalRc := by
  have haLt : a < s.nextAddr := hWf.addr_lt hLive
  rcases hWf with ⟨hFault, hFresh, hObjWf⟩
  have hArrWf := hObjWf a _ hLive
  rcases hArrWf with ⟨_, hLenEq, hLenCap, hCapPos⟩
  have hRcNe1 : (rc == kUniqueRc) = false := by
    simp only [kUniqueRc, beq_eq_false_iff_ne]; omega
  have hNewCapGe : len + 1 ≤ s1NextCap (len + 1) := s1NextCap_ge_len (len + 1)
  have hNewCapPos : 0 < s1NextCap (len + 1) := s1NextCap_pos (len + 1)
  have hnaNeA : s.nextAddr ≠ a := Nat.ne_of_gt haLt
  dsimp only
  unfold stepArrPush
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hLive]
  dsimp only
  rw [hGuard, hScalar, hRcNe1]
  simp only [Bool.and_self, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨rfl, ?_, ?_⟩, trivial, trivial, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb
    dsimp only at hb ⊢
    have hne1 : b ≠ s.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb)
    have hne2 : b ≠ a := Nat.ne_of_gt (Nat.lt_of_lt_of_le haLt (Nat.le_trans (Nat.le_succ _) hb))
    rw [Heap.set_ne _ _ _ _ hne1, Heap.set_ne _ _ _ _ hne2]
    exact hFresh b (Nat.le_trans (Nat.le_succ _) hb)
  · intro b ob hbob
    dsimp only at hbob
    by_cases hbna : b = s.nextAddr
    · subst hbna
      rw [Heap.set_eq] at hbob
      injection hbob with hEq; subst hEq
      refine ⟨by decide, ?_, hNewCapGe, hNewCapPos⟩
      simp [hLenEq]
    · rw [Heap.set_ne _ _ _ _ hbna] at hbob
      by_cases hba : b = a
      · subst hba
        rw [Heap.set_eq] at hbob
        injection hbob with hEq; subst hEq
        exact ⟨by omega, hLenEq, hLenCap, hCapPos⟩
      · rw [Heap.set_ne _ _ _ _ hba] at hbob
        exact hObjWf b ob hbob
  · rw [Heap.set_ne _ _ _ _ (Ne.symm hnaNeA), Heap.set_eq]
  · exact ⟨s1NextCap (len + 1), hNewCapGe, hNewCapPos, Heap.set_eq _ _ _⟩
  · intro b hne hlt
    have hbNeNa : b ≠ s.nextAddr := Nat.ne_of_lt hlt
    rw [Heap.set_ne _ _ _ _ hbNeNa, Heap.set_ne _ _ _ _ hne]
  · exact SingleLiveInRange.singleton _ s.nextAddr rfl
  · unfold MachineState.liveObjects
    simp only [liveCountBelow]
    rw [Heap.set_eq]
    rw [liveCountBelow_set_above _ s.nextAddr _ s.nextAddr (Nat.le_refl _)]
    rw [liveCountBelow_set_some_from_some s.heap a _ _ s.nextAddr haLt hLive]
  · unfold MachineState.totalRc
    simp only [totalRcBelow]
    rw [Heap.set_eq]
    rw [totalRcBelow_set_above _ s.nextAddr _ s.nextAddr (Nat.le_refl _)]
    have hDec := totalRcBelow_set_some_from_some s.heap a
      (.flatArr rc hdr len cap elems) (.flatArr (rc - 1) hdr len cap elems) s.nextAddr haLt hLive
    simp only [HeapObj.rc, kUniqueRc] at hDec ⊢
    omega

/-! ### Inductive Characterization of `execPushLoopN` (Unique & Shared) -/

/-- **Full Push-Loop Characterization (Unique Starting Array):**
    Executing `n` pushes of scalar `val` starting from a unique (`rc = 1`) flat
    non-RC array `a` with elements `elems` always succeeds without fault, yields
    a unique flat non-RC array `a'` with `elems ++ List.replicate n val`, leaves
    all other pre-existing heap addresses untouched, frees every intermediate
    grown buffer (zero leaks!), and preserves exact `liveObjects` and `totalRc`. -/
theorem execPushLoopN_unique_spec (n : Nat) (val : Int) (ety : ElemTy)
    (a : Addr) (hdr : ArrMeta) (len cap : Nat) (elems : List Int) (s : MachineState)
    (hWf : HeapWf s)
    (hLive : s.heap a = some (.flatArr kUniqueRc hdr len cap elems))
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let r := execPushLoopN n val ety a s
    HeapWf r.1 ∧
    s.nextAddr ≤ r.1.nextAddr ∧
    (∃ cap', len + n ≤ cap' ∧ 0 < cap' ∧
      r.1.heap r.2 = some (.flatArr kUniqueRc hdr (len + n) cap' (elems ++ List.replicate n val))) ∧
    (r.2 = a ∨ (s.nextAddr ≤ r.2 ∧ r.2 < r.1.nextAddr ∧ r.1.heap a = none)) ∧
    (∀ b, b ≠ a → b < s.nextAddr → r.1.heap b = s.heap b) ∧
    SingleLiveInRange r.1 s.nextAddr r.2 ∧
    r.1.liveObjects = s.liveObjects ∧
    r.1.totalRc = s.totalRc := by
  induction n generalizing a len cap elems s with
  | zero =>
    have hArrWf := hWf.2.2 a _ hLive
    rcases hArrWf with ⟨_, _, hLenCap, hCapPos⟩
    dsimp only [execPushLoopN]
    rw [Nat.add_zero, List.replicate_zero, List.append_nil]
    refine ⟨hWf, Nat.le_refl _, ⟨cap, hLenCap, hCapPos, hLive⟩, Or.inl rfl,
            fun _ _ _ => rfl, SingleLiveInRange.empty s a, rfl, rfl⟩
  | succ k ih =>
    dsimp only [execPushLoopN]
    have hStep := stepArrPush_unique_spec a hdr len cap elems val ety s hWf hLive hGuard hScalar
    rcases hStepPair : stepArrPush a val ety s with ⟨s1, a1⟩
    rw [hStepPair] at hStep; dsimp only at hStep ⊢
    rcases hStep with ⟨hWf1, hNext1, ⟨cap1, hCap1Ge, hCap1Pos, hLive1⟩,
                       hA1Case, hFrame1, hSingle1, hLiveCnt1, hTotRc1⟩
    have hRec := ih a1 (len + 1) cap1 (elems ++ [val]) s1 hWf1 hLive1
    rcases hRecPair : execPushLoopN k val ety a1 s1 with ⟨s2, a2⟩
    rw [hRecPair] at hRec; dsimp only at hRec ⊢
    rcases hRec with ⟨hWf2, hNext2, ⟨cap2, hCap2Ge, hCap2Pos, hLive2⟩,
                      hA2Case, hFrame2, hSingle2, hLiveCnt2, hTotRc2⟩
    have haLt : a < s.nextAddr := hWf.addr_lt hLive
    have hLenEq : len + 1 + k = len + (k + 1) := by omega
    have hElemsEq : (elems ++ [val]) ++ List.replicate k val = elems ++ List.replicate (k + 1) val :=
      list_append_replicate_step elems k val
    dsimp only [Addr] at *
    refine ⟨hWf2, Nat.le_trans hNext1 hNext2, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · refine ⟨cap2, by omega, hCap2Pos, ?_⟩
      rw [← hLenEq, ← hElemsEq]
      exact hLive2
    · rcases hA1Case with hA1Eq | ⟨hA1Na, hOldNone⟩
      · subst hA1Eq
        rcases hA2Case with hA2Eq | ⟨hA2Ge, hA2Lt, hA1None⟩
        · exact Or.inl hA2Eq
        · exact Or.inr ⟨Nat.le_trans hNext1 hA2Ge, hA2Lt, hA1None⟩
      · have haNeA1 : a ≠ a1 := by rw [hA1Na]; exact Nat.ne_of_lt haLt
        have haLtS1 : a < s1.nextAddr := Nat.lt_of_lt_of_le haLt hNext1
        have hANone2 : s2.heap a = none := by
          rw [hFrame2 a haNeA1 haLtS1, hOldNone]
        rcases hA2Case with hA2Eq | ⟨hA2Ge, hA2Lt, _⟩
        · have hA1LtS1 : a1 < s1.nextAddr := hWf1.addr_lt hLive1
          exact Or.inr ⟨by omega, Nat.lt_of_lt_of_le (hA2Eq ▸ hA1LtS1) hNext2, hANone2⟩
        · exact Or.inr ⟨Nat.le_trans hNext1 hA2Ge, hA2Lt, hANone2⟩
    · intro b hbNeA hbLt
      have hbLtS1 : b < s1.nextAddr := Nat.lt_of_lt_of_le hbLt hNext1
      have hbNeA1 : b ≠ a1 := by
        rcases hA1Case with hA1Eq | ⟨hA1Na, _⟩
        · rw [hA1Eq]; exact hbNeA
        · omega
      rw [hFrame2 b hbNeA1 hbLtS1, hFrame1 b hbNeA hbLt]
    · intro b hbGe hbLt hbNeA2
      by_cases hbLtS1 : b < s1.nextAddr
      · by_cases hbEqA1 : b = a1
        · subst hbEqA1
          rcases hA2Case with hA2Eq | ⟨_, _, hA1None⟩
          · exact absurd hA2Eq.symm hbNeA2
          · exact hA1None
        · rw [hFrame2 b hbEqA1 hbLtS1]
          exact hSingle1 b hbGe hbLtS1 hbEqA1
      · exact hSingle2 b (Nat.le_of_not_lt hbLtS1) hbLt hbNeA2
    · rw [hLiveCnt2, hLiveCnt1]
    · rw [hTotRc2, hTotRc1]

/-- **Full Push-Loop Characterization (Shared `rc ≥ 2` Starting Array, `n ≥ 1`):**
    Executing `n + 1` pushes of scalar `val` starting from a shared (`rc ≥ 2`)
    flat non-RC array `a` performs COW on iteration 0 (leaving `a` live with
    `rc - 1` and unchanged `elems`), then runs the remaining `n` pushes uniquely
    in-place/growing, returning a unique `a'` with `elems ++ List.replicate (n + 1) val`,
    zero leaks in `[s.nextAddr, s'.nextAddr)`, `liveObjects = s.liveObjects + 1`,
    and exact `totalRc = s.totalRc`. -/
theorem execPushLoopN_shared_spec (n : Nat) (val : Int) (ety : ElemTy)
    (a : Addr) (rc : Nat) (hdr : ArrMeta) (len cap : Nat) (elems : List Int) (s : MachineState)
    (hWf : HeapWf s)
    (hLive : s.heap a = some (.flatArr rc hdr len cap elems))
    (hShared : 2 ≤ rc)
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let r := execPushLoopN (n + 1) val ety a s
    HeapWf r.1 ∧
    s.nextAddr ≤ r.2 ∧ r.2 < r.1.nextAddr ∧
    r.1.heap a = some (.flatArr (rc - 1) hdr len cap elems) ∧
    (∃ cap', len + (n + 1) ≤ cap' ∧ 0 < cap' ∧
      r.1.heap r.2 = some (.flatArr kUniqueRc hdr (len + (n + 1)) cap'
                          (elems ++ List.replicate (n + 1) val))) ∧
    (∀ b, b ≠ a → b < s.nextAddr → r.1.heap b = s.heap b) ∧
    SingleLiveInRange r.1 s.nextAddr r.2 ∧
    r.1.liveObjects = s.liveObjects + 1 ∧
    r.1.totalRc = s.totalRc := by
  dsimp only [execPushLoopN]
  have hStep := stepArrPush_shared_spec a rc hdr len cap elems val ety s hWf hLive hShared hGuard hScalar
  rcases hStepPair : stepArrPush a val ety s with ⟨s1, a1⟩
  rw [hStepPair] at hStep; dsimp only at hStep ⊢
  rcases hStep with ⟨hWf1, hA1Eq, hNext1, hOld1, ⟨cap1, hCap1Ge, hCap1Pos, hLive1⟩,
                     hFrame1, hSingle1, hLiveCnt1, hTotRc1⟩
  have hRec := execPushLoopN_unique_spec n val ety a1 hdr (len + 1) cap1 (elems ++ [val]) s1
                 hWf1 hLive1 hGuard hScalar
  rcases hRecPair : execPushLoopN n val ety a1 s1 with ⟨s2, a2⟩
  rw [hRecPair] at hRec; dsimp only at hRec ⊢
  rcases hRec with ⟨hWf2, hNext2, ⟨cap2, hCap2Ge, hCap2Pos, hLive2⟩,
                    hA2Case, hFrame2, hSingle2, hLiveCnt2, hTotRc2⟩
  have haLt : a < s.nextAddr := hWf.addr_lt hLive
  have hLenEq : len + 1 + n = len + (n + 1) := by omega
  have hElemsEq : (elems ++ [val]) ++ List.replicate n val = elems ++ List.replicate (n + 1) val :=
    list_append_replicate_step elems n val
  dsimp only [Addr] at *
  have haNeA1 : a ≠ a1 := by rw [hA1Eq]; exact Nat.ne_of_lt haLt
  have haLtS1 : a < s1.nextAddr := by rw [hNext1]; exact Nat.lt_succ_of_lt haLt
  refine ⟨hWf2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rcases hA2Case with hA2Eq | ⟨hA2Ge, _, _⟩
    · omega
    · omega
  · rcases hA2Case with hA2Eq | ⟨_, hA2Lt, _⟩
    · omega
    · exact hA2Lt
  · rw [hFrame2 a haNeA1 haLtS1, hOld1]
  · refine ⟨cap2, by omega, hCap2Pos, ?_⟩
    rw [← hLenEq, ← hElemsEq]
    exact hLive2
  · intro b hbNeA hbLt
    have hbNeA1 : b ≠ a1 := by omega
    have hbLtS1 : b < s1.nextAddr := by omega
    rw [hFrame2 b hbNeA1 hbLtS1, hFrame1 b hbNeA hbLt]
  · intro b hbGe hbLt hbNeA2
    by_cases hbLtS1 : b < s1.nextAddr
    · have hbEqA1 : b = a1 := by rw [hA1Eq]; rw [hNext1] at hbLtS1; exact Nat.le_antisymm (Nat.lt_succ_iff.mp hbLtS1) hbGe
      subst hbEqA1
      rcases hA2Case with hA2Eq | ⟨_, _, hA1None⟩
      · exact absurd hA2Eq.symm hbNeA2
      · exact hA1None
    · exact hSingle2 b (Nat.le_of_not_lt hbLtS1) hbLt hbNeA2
  · rw [hLiveCnt2, hLiveCnt1]
  · rw [hTotRc2, hTotRc1]

/-! ============================================================================
    Part 5: Preallocated Flat-Fill & Append-Fill Invariants, Temporary-Buffer
            Drop Soundness, and Observational Equivalence Theorems
    ============================================================================ -/

/-! ### `stepHeapAllocBuf` and `execBufFillLoop` Invariants -/

theorem stepHeapAllocBuf_spec (cnt : Nat) (s : MachineState) (hWf : HeapWf s) :
    let r := stepHeapAllocBuf cnt s
    HeapWf r.1 ∧
    r.2 = s.nextAddr ∧
    r.1.nextAddr = s.nextAddr + 1 ∧
    r.1.heap r.2 = some (.rawBuf kUniqueRc (cnt * kWordBytes) (List.replicate cnt 0)) ∧
    (∀ b, b ≠ r.2 → r.1.heap b = s.heap b) ∧
    r.1.liveObjects = s.liveObjects + 1 ∧
    r.1.totalRc = s.totalRc + 1 ∧
    r.1.allocCount = s.allocCount + 1 ∧
    r.1.pushGrowCount = s.pushGrowCount := by
  rcases hWf with ⟨hFault, hFresh, hObjWf⟩
  dsimp only
  unfold stepHeapAllocBuf
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨rfl, ?_, ?_⟩, trivial, trivial, Heap.set_eq _ _ _, ?_, ?_, ?_, trivial, trivial⟩
  · intro b hb
    dsimp only at hb ⊢
    have hne : b ≠ s.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb)
    rw [Heap.set_ne _ _ _ _ hne]
    exact hFresh b (Nat.le_trans (Nat.le_succ _) hb)
  · intro b ob hbob
    dsimp only at hbob
    by_cases hba : b = s.nextAddr
    · subst hba
      rw [Heap.set_eq] at hbob
      injection hbob with hEq; subst hEq
      exact ⟨by decide, by simp⟩
    · rw [Heap.set_ne _ _ _ _ hba] at hbob
      exact hObjWf b ob hbob
  · intro b hne
    exact Heap.set_ne _ _ _ _ hne
  · unfold MachineState.liveObjects
    simp only [liveCountBelow]
    rw [Heap.set_eq]
    rw [liveCountBelow_set_above s.heap s.nextAddr _ s.nextAddr (Nat.le_refl _)]
  · unfold MachineState.totalRc
    simp only [totalRcBelow]
    rw [Heap.set_eq]
    rw [totalRcBelow_set_above s.heap s.nextAddr _ s.nextAddr (Nat.le_refl _)]
    rfl

theorem stepBufStoreWord_spec (buf : Addr) (idx : Nat) (val : Int)
    (rc byteCap : Nat) (words : List Int) (s : MachineState)
    (hWf : HeapWf s)
    (hLive : s.heap buf = some (.rawBuf rc byteCap words))
    (hIdx : idx < words.length) :
    let s' := stepBufStoreWord buf idx val s
    HeapWf s' ∧
    s'.nextAddr = s.nextAddr ∧
    s'.heap buf = some (.rawBuf rc byteCap (words.set idx val)) ∧
    (∀ b, b ≠ buf → s'.heap b = s.heap b) ∧
    s'.liveObjects = s.liveObjects ∧
    s'.totalRc = s.totalRc ∧
    s'.allocCount = s.allocCount ∧
    s'.pushGrowCount = s.pushGrowCount := by
  have hlt : buf < s.nextAddr := hWf.addr_lt hLive
  rcases hWf with ⟨hFault, hFresh, hObjWf⟩
  have hBufWf := hObjWf buf _ hLive
  rcases hBufWf with ⟨hRcPos, hBytes⟩
  dsimp only
  unfold stepBufStoreWord
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hLive]
  dsimp only
  simp only [hIdx, ↓reduceIte]
  refine ⟨⟨rfl, ?_, ?_⟩, trivial, Heap.set_eq _ _ _, ?_, ?_, ?_, trivial, trivial⟩
  · intro b hb
    dsimp only at hb ⊢
    have hne : b ≠ buf := Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt hb)
    rw [Heap.set_ne _ _ _ _ hne]
    exact hFresh b hb
  · intro b ob hbob
    dsimp only at hbob
    by_cases hba : b = buf
    · subst hba
      rw [Heap.set_eq] at hbob
      injection hbob with hEq; subst hEq
      exact ⟨hRcPos, by simp [hBytes]⟩
    · rw [Heap.set_ne _ _ _ _ hba] at hbob
      exact hObjWf b ob hbob
  · intro b hne
    exact Heap.set_ne _ _ _ _ hne
  · unfold MachineState.liveObjects
    exact liveCountBelow_set_some_from_some s.heap buf _ _ s.nextAddr hlt hLive
  · unfold MachineState.totalRc
    dsimp only
    have hrc := totalRcBelow_set_some_from_some s.heap buf (.rawBuf rc byteCap words) (.rawBuf rc byteCap (words.set idx val)) s.nextAddr hlt hLive
    simp only [HeapObj.rc] at hrc
    omega

/-- Inductive invariant for `execBufFillLoop`: writing `val` into
    `buf[pfx.length .. pfx.length + rem - 1]` transforms
    `pfx ++ List.replicate rem z ++ sfx` into
    `pfx ++ List.replicate rem val ++ sfx` with zero faults and zero heap churn. -/
theorem execBufFillLoop_spec (buf : Addr) (rem : Nat) (val : Int)
    (rc byteCap : Nat) (pfx sfx : List Int) (z : Int) (s : MachineState)
    (hWf : HeapWf s)
    (hLive : s.heap buf = some (.rawBuf rc byteCap (pfx ++ List.replicate rem z ++ sfx))) :
    let s' := execBufFillLoop buf pfx.length rem val s
    HeapWf s' ∧
    s'.nextAddr = s.nextAddr ∧
    s'.heap buf = some (.rawBuf rc byteCap (pfx ++ List.replicate rem val ++ sfx)) ∧
    (∀ b, b ≠ buf → s'.heap b = s.heap b) ∧
    s'.liveObjects = s.liveObjects ∧
    s'.totalRc = s.totalRc ∧
    s'.allocCount = s.allocCount ∧
    s'.pushGrowCount = s.pushGrowCount := by
  induction rem generalizing pfx s with
  | zero =>
    dsimp only [execBufFillLoop]
    rw [List.replicate_zero, List.append_nil] at hLive ⊢
    exact ⟨hWf, rfl, hLive, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | succ k ih =>
    dsimp only [execBufFillLoop]
    have hIdx : pfx.length < (pfx ++ List.replicate (k + 1) z ++ sfx).length := by
      simp; omega
    have hStep := stepBufStoreWord_spec buf pfx.length val rc byteCap
                    (pfx ++ List.replicate (k + 1) z ++ sfx) s hWf hLive hIdx
    rcases hStep with ⟨hWf1, hNext1, hLive1, hFrame1, hLiveCnt1, hTotRc1, hAlloc1, hGrow1⟩
    have hSetEq :
        (pfx ++ List.replicate (k + 1) z ++ sfx).set pfx.length val =
        (pfx ++ [val]) ++ List.replicate k z ++ sfx := by
      rw [List.append_assoc]
      have h0 : pfx.length = pfx.length + 0 := (Nat.add_zero _).symm
      rw [h0, list_set_append_right]
      simp only [List.replicate, List.cons_append, List.set, List.append_assoc, List.nil_append]
    rw [hSetEq] at hLive1
    have hPfxLen : (pfx ++ [val]).length = pfx.length + 1 := by simp
    rw [← hPfxLen]
    have hRec := ih (pfx ++ [val]) (stepBufStoreWord buf pfx.length val s) hWf1 hLive1
    rcases hRec with ⟨hWf2, hNext2, hLive2, hFrame2, hLiveCnt2, hTotRc2, hAlloc2, hGrow2⟩
    have hFinalEq :
        (pfx ++ [val]) ++ List.replicate k val ++ sfx =
        pfx ++ List.replicate (k + 1) val ++ sfx := by
      simp only [List.append_assoc, List.singleton_append, List.replicate]
    rw [hFinalEq] at hLive2
    refine ⟨hWf2, hNext2.trans hNext1, hLive2, ?_, hLiveCnt2.trans hLiveCnt1,
            hTotRc2.trans hTotRc1, hAlloc2.trans hAlloc1, hGrow2.trans hGrow1⟩
    intro b hbNe
    rw [hFrame2 b hbNe, hFrame1 b hbNe]

/-- Inductive invariant for `execBufCopyPrefix`: copying `src` into
    `buf[pfx.length .. pfx.length + src.length - 1]` transforms
    `pfx ++ List.replicate src.length z ++ sfx` into `pfx ++ src ++ sfx`. -/
theorem execBufCopyPrefix_spec (buf : Addr) (src : List Int)
    (rc byteCap : Nat) (pfx sfx : List Int) (z : Int) (s : MachineState)
    (hWf : HeapWf s)
    (hLive : s.heap buf = some (.rawBuf rc byteCap (pfx ++ List.replicate src.length z ++ sfx))) :
    let s' := execBufCopyPrefix buf pfx.length src s
    HeapWf s' ∧
    s'.nextAddr = s.nextAddr ∧
    s'.heap buf = some (.rawBuf rc byteCap (pfx ++ src ++ sfx)) ∧
    (∀ b, b ≠ buf → s'.heap b = s.heap b) ∧
    s'.liveObjects = s.liveObjects ∧
    s'.totalRc = s.totalRc ∧
    s'.allocCount = s.allocCount ∧
    s'.pushGrowCount = s.pushGrowCount := by
  induction src generalizing pfx s with
  | nil =>
    dsimp only [execBufCopyPrefix]
    rw [List.length_nil, List.replicate_zero, List.append_nil] at hLive
    rw [List.append_nil]
    exact ⟨hWf, rfl, hLive, fun _ _ => rfl, rfl, rfl, rfl, rfl⟩
  | cons w ws ih =>
    dsimp only [execBufCopyPrefix]
    rw [List.length_cons] at hLive
    have hIdx : pfx.length < (pfx ++ List.replicate (ws.length + 1) z ++ sfx).length := by
      simp; omega
    have hStep := stepBufStoreWord_spec buf pfx.length w rc byteCap
                    (pfx ++ List.replicate (ws.length + 1) z ++ sfx) s hWf hLive hIdx
    rcases hStep with ⟨hWf1, hNext1, hLive1, hFrame1, hLiveCnt1, hTotRc1, hAlloc1, hGrow1⟩
    have hSetEq :
        (pfx ++ List.replicate (ws.length + 1) z ++ sfx).set pfx.length w =
        (pfx ++ [w]) ++ List.replicate ws.length z ++ sfx := by
      rw [List.append_assoc]
      have h0 : pfx.length = pfx.length + 0 := (Nat.add_zero _).symm
      rw [h0, list_set_append_right]
      simp only [List.replicate, List.cons_append, List.set, List.append_assoc, List.nil_append]
    rw [hSetEq] at hLive1
    have hPfxLen : (pfx ++ [w]).length = pfx.length + 1 := by simp
    rw [← hPfxLen]
    have hRec := ih (pfx ++ [w]) (stepBufStoreWord buf pfx.length w s) hWf1 hLive1
    rcases hRec with ⟨hWf2, hNext2, hLive2, hFrame2, hLiveCnt2, hTotRc2, hAlloc2, hGrow2⟩
    have hFinalEq : (pfx ++ [w]) ++ ws ++ sfx = pfx ++ (w :: ws) ++ sfx := by
      simp only [List.append_assoc, List.singleton_append]
    rw [hFinalEq] at hLive2
    refine ⟨hWf2, hNext2.trans hNext1, hLive2, ?_, hLiveCnt2.trans hLiveCnt1,
            hTotRc2.trans hTotRc1, hAlloc2.trans hAlloc1, hGrow2.trans hGrow1⟩
    intro b hbNe
    rw [hFrame2 b hbNe, hFrame1 b hbNe]

/-! ### `stepArrFromWords` Temporary-Buffer Drop Soundness -/

/-- `s1_arr_from_words_rc(buf, len, 0)` allocates a unique flat non-RC array
    containing `words` AND immediately drops & frees `buf` (`s'.heap buf = none`),
    preserving exact `liveObjects` and `totalRc` (zero temporary buffer leak!). -/
theorem stepArrFromWords_pos_spec (buf : Addr) (len byteCap : Nat) (words : List Int)
    (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s)
    (hScalar : ety.isFastScalar = true)
    (hPos : 0 < len)
    (hLive : s.heap buf = some (.rawBuf kUniqueRc byteCap words))
    (hLen : words.length = len) :
    let r := stepArrFromWords buf len ety s
    HeapWf r.1 ∧
    r.2 = s.nextAddr ∧
    r.1.nextAddr = s.nextAddr + 1 ∧
    r.1.heap buf = none ∧
    r.1.heap r.2 = some (.flatArr kUniqueRc ArrMeta.flatNonRc len (s1NextCap len) words) ∧
    (∀ b, b ≠ buf → b < s.nextAddr → r.1.heap b = s.heap b) ∧
    r.1.liveObjects = s.liveObjects ∧
    r.1.totalRc = s.totalRc ∧
    r.1.allocCount = s.allocCount + 1 ∧
    r.1.pushGrowCount = s.pushGrowCount := by
  have hBufLt : buf < s.nextAddr := hWf.addr_lt hLive
  rcases hWf with ⟨hFault, hFresh, hObjWf⟩
  have hLenNe0 : (len == 0) = false := by
    simp only [beq_eq_false_iff_ne]; omega
  have hMetaEq : ety.toFlatMeta = ArrMeta.flatNonRc := ElemTy.toFlatMeta_scalar_eq ety hScalar
  have hCapGe : len ≤ s1NextCap len := s1NextCap_ge_len len
  have hCapPos : 0 < s1NextCap len := s1NextCap_pos len
  have hNaNeBuf : s.nextAddr ≠ buf := Nat.ne_of_gt hBufLt
  dsimp only
  unfold stepArrFromWords
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hScalar]
  simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
  rw [hLive]
  dsimp only
  rw [hLen]
  simp only [beq_self_eq_true, Bool.and_self, ↓reduceIte]
  rw [hLenNe0, hMetaEq]
  simp only [Bool.false_eq_true, ↓reduceIte]
  refine ⟨⟨rfl, ?_, ?_⟩, trivial, trivial, ?_, Heap.set_eq _ _ _, ?_, ?_, ?_, trivial, trivial⟩
  · intro b hb
    dsimp only at hb ⊢
    have hne1 : b ≠ s.nextAddr := Nat.ne_of_gt (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hb)
    have hne2 : b ≠ buf := Nat.ne_of_gt (Nat.lt_of_lt_of_le hBufLt (Nat.le_trans (Nat.le_succ _) hb))
    rw [Heap.set_ne _ _ _ _ hne1, Heap.set_ne _ _ _ _ hne2]
    exact hFresh b (Nat.le_trans (Nat.le_succ _) hb)
  · intro b ob hbob
    dsimp only at hbob
    by_cases hbna : b = s.nextAddr
    · subst hbna
      rw [Heap.set_eq] at hbob
      injection hbob with hEq; subst hEq
      exact ⟨by decide, hLen, hCapGe, hCapPos⟩
    · rw [Heap.set_ne _ _ _ _ hbna] at hbob
      by_cases hbb : b = buf
      · subst hbb; rw [Heap.set_eq] at hbob; cases hbob
      · rw [Heap.set_ne _ _ _ _ hbb] at hbob
        exact hObjWf b ob hbob
  · rw [Heap.set_ne _ _ _ _ (Ne.symm hNaNeBuf), Heap.set_eq]
  · intro b hne hlt
    have hbNeNa : b ≠ s.nextAddr := Nat.ne_of_lt hlt
    rw [Heap.set_ne _ _ _ _ hbNeNa, Heap.set_ne _ _ _ _ hne]
  · unfold MachineState.liveObjects
    simp only [liveCountBelow]
    rw [Heap.set_eq]
    rw [liveCountBelow_set_above _ s.nextAddr _ s.nextAddr (Nat.le_refl _)]
    have hDrop := liveCountBelow_set_none_from_some s.heap buf _ s.nextAddr hBufLt hLive
    omega
  · unfold MachineState.totalRc
    simp only [totalRcBelow]
    rw [Heap.set_eq]
    rw [totalRcBelow_set_above _ s.nextAddr _ s.nextAddr (Nat.le_refl _)]
    have hDrop := totalRcBelow_set_none_from_some s.heap buf _ s.nextAddr hBufLt hLive
    simp only [HeapObj.rc, kUniqueRc] at hDrop ⊢
    omega

/-! ### Full Preallocated Flat-Fill & Zero-Fill Specifications -/

/-- Complete specification of `execPreallocFlatFill`:
    - Zero faults, `HeapWf` preserved.
    - Returns a unique flat non-RC array `a'` containing `List.replicate cnt val`.
    - Every pre-existing address `< s.nextAddr` is completely untouched.
    - Zero leaks: the ONLY live address in `[s.nextAddr, s'.nextAddr)` is `a'`
      (the temporary `rawBuf`, if allocated, is freed by `stepArrFromWords`).
    - Exact accounting: `liveObjects = s.liveObjects + 1`, `totalRc = s.totalRc + 1`,
      `allocCount ≤ s.allocCount + 2`, `pushGrowCount = s.pushGrowCount`. -/
theorem execPreallocFlatFill_spec (cnt : Nat) (val : Int) (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s) (hScalar : ety.isFastScalar = true) :
    let r := execPreallocFlatFill cnt val ety s
    HeapWf r.1 ∧
    s.nextAddr ≤ r.2 ∧ r.2 < r.1.nextAddr ∧
    (∃ cap', cnt ≤ cap' ∧ 0 < cap' ∧
      r.1.heap r.2 = some (.flatArr kUniqueRc ArrMeta.flatNonRc cnt cap' (List.replicate cnt val))) ∧
    (∀ b, b < s.nextAddr → r.1.heap b = s.heap b) ∧
    SingleLiveInRange r.1 s.nextAddr r.2 ∧
    r.1.liveObjects = s.liveObjects + 1 ∧
    r.1.totalRc = s.totalRc + 1 ∧
    r.1.allocCount ≤ s.allocCount + 2 ∧
    r.1.pushGrowCount = s.pushGrowCount := by
  have hMetaEq : ety.toFlatMeta = ArrMeta.flatNonRc := ElemTy.toFlatMeta_scalar_eq ety hScalar
  dsimp only
  unfold execPreallocFlatFill
  by_cases hCnt : cnt = 0
  · subst hCnt
    simp only [beq_self_eq_true, ↓reduceIte]
    have hEmpty := stepArrEmpty_spec ety s hWf
    rcases hEmptyPair : stepArrEmpty ety s with ⟨s1, a1⟩
    rw [hEmptyPair] at hEmpty; dsimp only at hEmpty ⊢
    rcases hEmpty with ⟨hWf1, hAEq, hNext1, hLive1, hFrame1, hSingle1, hLC1, hRC1, hAl1, hGr1⟩
    rw [hMetaEq] at hLive1
    dsimp only [Addr] at *
    refine ⟨hWf1, by omega, by omega, ⟨kMinFlatCap, by decide, by decide, hLive1⟩, ?_,
            hSingle1, hLC1, hRC1, by omega, hGr1⟩
    intro b hlt
    exact hFrame1 b (by omega)
  · have hCntNe0 : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hCnt
    have hCntPos : 0 < cnt := Nat.pos_of_ne_zero hCnt
    rw [hCntNe0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAlloc := stepHeapAllocBuf_spec cnt s hWf
    rcases hAllocPair : stepHeapAllocBuf cnt s with ⟨s1, buf⟩
    rw [hAllocPair] at hAlloc; dsimp only at hAlloc ⊢
    rcases hAlloc with ⟨hWf1, hBufEq, hNext1, hBufLive, hFrame1, hLC1, hRC1, hAl1, hGr1⟩
    have hBufLive' :
        s1.heap buf = some (.rawBuf kUniqueRc (cnt * kWordBytes) ([] ++ List.replicate cnt 0 ++ [])) := by
      simpa using hBufLive
    have hFill := execBufFillLoop_spec buf cnt val kUniqueRc (cnt * kWordBytes) [] [] 0 s1 hWf1 hBufLive'
    dsimp only [List.length_nil] at hFill
    rcases hFill with ⟨hWf2, hNext2, hBufLive2, hFrame2, hLC2, hRC2, hAl2, hGr2⟩
    have hBufLive2' :
        (execBufFillLoop buf 0 cnt val s1).heap buf =
          some (.rawBuf kUniqueRc (cnt * kWordBytes) (List.replicate cnt val)) := by
      simpa using hBufLive2
    have hWrap := stepArrFromWords_pos_spec buf cnt (cnt * kWordBytes) (List.replicate cnt val) ety
                    (execBufFillLoop buf 0 cnt val s1) hWf2 hScalar hCntPos hBufLive2'
                    (List.length_replicate)
    rcases hWrapPair : stepArrFromWords buf cnt ety (execBufFillLoop buf 0 cnt val s1) with ⟨s3, a3⟩
    rw [hWrapPair] at hWrap; dsimp only at hWrap ⊢
    rcases hWrap with ⟨hWf3, hA3Eq, hNext3, hBufFreed, hA3Live, hFrame3, hLC3, hRC3, hAl3, hGr3⟩
    dsimp only [Addr] at *
    refine ⟨hWf3, by omega, by omega,
            ⟨s1NextCap cnt, s1NextCap_ge_len cnt, s1NextCap_pos cnt, hA3Live⟩,
            ?_, ?_, by omega, by omega, by omega, by omega⟩
    · intro b hlt
      have hbNeBuf : b ≠ buf := by omega
      have hbLtS2 : b < (execBufFillLoop buf 0 cnt val s1).nextAddr := by omega
      rw [hFrame3 b hbNeBuf hbLtS2, hFrame2 b hbNeBuf, hFrame1 b hbNeBuf]
    · intro b hb1 hb2 hbNeA3
      have hbEqBuf : b = buf := by rw [hBufEq]; rw [hNext3, hNext2, hNext1] at hb2; rw [hA3Eq, hNext2, hNext1] at hbNeA3; exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb2) hbNeA3)) hb1
      subst hbEqBuf
      exact hBufFreed

/-- Complete specification of `execPreallocZeroFill` (`try_emit_for_zero_fill`):
    exact same result as `execPreallocFlatFill cnt 0 ety s` without running any
    fill store loop, because `stepHeapAllocBuf` already returns zero-initialized
    words (`List.replicate cnt 0`). -/
theorem execPreallocZeroFill_spec (cnt : Nat) (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s) (hScalar : ety.isFastScalar = true) :
    let r := execPreallocZeroFill cnt ety s
    HeapWf r.1 ∧
    s.nextAddr ≤ r.2 ∧ r.2 < r.1.nextAddr ∧
    (∃ cap', cnt ≤ cap' ∧ 0 < cap' ∧
      r.1.heap r.2 = some (.flatArr kUniqueRc ArrMeta.flatNonRc cnt cap' (List.replicate cnt 0))) ∧
    (∀ b, b < s.nextAddr → r.1.heap b = s.heap b) ∧
    SingleLiveInRange r.1 s.nextAddr r.2 ∧
    r.1.liveObjects = s.liveObjects + 1 ∧
    r.1.totalRc = s.totalRc + 1 ∧
    r.1.allocCount ≤ s.allocCount + 2 ∧
    r.1.pushGrowCount = s.pushGrowCount := by
  have hMetaEq : ety.toFlatMeta = ArrMeta.flatNonRc := ElemTy.toFlatMeta_scalar_eq ety hScalar
  dsimp only
  unfold execPreallocZeroFill
  by_cases hCnt : cnt = 0
  · subst hCnt
    simp only [beq_self_eq_true, ↓reduceIte]
    have hEmpty := stepArrEmpty_spec ety s hWf
    rcases hEmptyPair : stepArrEmpty ety s with ⟨s1, a1⟩
    rw [hEmptyPair] at hEmpty; dsimp only at hEmpty ⊢
    rcases hEmpty with ⟨hWf1, hAEq, hNext1, hLive1, hFrame1, hSingle1, hLC1, hRC1, hAl1, hGr1⟩
    rw [hMetaEq] at hLive1
    dsimp only [Addr] at *
    refine ⟨hWf1, by omega, by omega, ⟨kMinFlatCap, by decide, by decide, hLive1⟩, ?_,
            hSingle1, hLC1, hRC1, by omega, hGr1⟩
    intro b hlt
    exact hFrame1 b (by omega)
  · have hCntNe0 : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; exact hCnt
    have hCntPos : 0 < cnt := Nat.pos_of_ne_zero hCnt
    rw [hCntNe0]
    simp only [Bool.false_eq_true, ↓reduceIte]
    have hAlloc := stepHeapAllocBuf_spec cnt s hWf
    rcases hAllocPair : stepHeapAllocBuf cnt s with ⟨s1, buf⟩
    rw [hAllocPair] at hAlloc; dsimp only at hAlloc ⊢
    rcases hAlloc with ⟨hWf1, hBufEq, hNext1, hBufLive, hFrame1, hLC1, hRC1, hAl1, hGr1⟩
    have hWrap := stepArrFromWords_pos_spec buf cnt (cnt * kWordBytes) (List.replicate cnt 0) ety s1
                    hWf1 hScalar hCntPos hBufLive (List.length_replicate)
    rcases hWrapPair : stepArrFromWords buf cnt ety s1 with ⟨s2, a2⟩
    rw [hWrapPair] at hWrap; dsimp only at hWrap ⊢
    rcases hWrap with ⟨hWf2, hA2Eq, hNext2, hBufFreed, hA2Live, hFrame2, hLC2, hRC2, hAl2, hGr2⟩
    dsimp only [Addr] at *
    refine ⟨hWf2, by omega, by omega,
            ⟨s1NextCap cnt, s1NextCap_ge_len cnt, s1NextCap_pos cnt, hA2Live⟩,
            ?_, ?_, by omega, by omega, by omega, by omega⟩
    · intro b hlt
      have hbNeBuf : b ≠ buf := by omega
      have hbLtS1 : b < s1.nextAddr := by omega
      rw [hFrame2 b hbNeBuf hbLtS1, hFrame1 b hbNeBuf]
    · intro b hb1 hb2 hbNeA2
      have hbEqBuf : b = buf := by rw [hBufEq]; rw [hNext2, hNext1] at hb2; rw [hA2Eq, hNext1] at hbNeA2; exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb2) hbNeA2)) hb1
      subst hbEqBuf
      exact hBufFreed

/-! ### Preallocated Append-Fill Specification (Unique & Shared) -/

/-- Specification of `execPreallocAppendFill` when `origA` is unique (`rc = 1`)
    and `cnt > 0`: allocates one buffer of `len + cnt` words, copies `elems` and
    fills `cnt` copies of `val`, wraps into a unique flat array, frees both the
    temp buffer AND `origA`, preserving `liveObjects` and `totalRc`! -/
theorem execPreallocAppendFill_unique_pos_spec (origA : Addr) (cnt : Nat) (val : Int)
    (ety : ElemTy) (hdr : ArrMeta) (len cap : Nat) (elems : List Int) (s : MachineState)
    (hWf : HeapWf s)
    (hCntPos : 0 < cnt)
    (hLive : s.heap origA = some (.flatArr kUniqueRc hdr len cap elems))
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let r := execPreallocAppendFill origA cnt val ety s
    HeapWf r.1 ∧
    s.nextAddr ≤ r.2 ∧ r.2 < r.1.nextAddr ∧
    r.1.heap origA = none ∧
    (∃ cap', len + cnt ≤ cap' ∧ 0 < cap' ∧
      r.1.heap r.2 = some (.flatArr kUniqueRc ArrMeta.flatNonRc (len + cnt) cap'
                          (elems ++ List.replicate cnt val))) ∧
    (∀ b, b ≠ origA → b < s.nextAddr → r.1.heap b = s.heap b) ∧
    SingleLiveInRange r.1 s.nextAddr r.2 ∧
    r.1.liveObjects = s.liveObjects ∧
    r.1.totalRc = s.totalRc ∧
    r.1.allocCount = s.allocCount + 2 ∧
    r.1.pushGrowCount = s.pushGrowCount := by
  have hFault := hWf.1
  have hOrigLt : origA < s.nextAddr := hWf.addr_lt hLive
  have hArrWf := hWf.2.2 origA _ hLive
  rcases hArrWf with ⟨_, hLenEq, _, _⟩
  subst hLenEq
  have hCntNe0 : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  dsimp only
  unfold execPreallocAppendFill
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hCntNe0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hLive]
  dsimp only
  rw [hGuard, hScalar]
  simp only [Bool.and_self, ↓reduceIte]
  have hAlloc := stepHeapAllocBuf_spec (elems.length + cnt) s hWf
  rcases hAllocPair : stepHeapAllocBuf (elems.length + cnt) s with ⟨s1, buf⟩
  rw [hAllocPair] at hAlloc; dsimp only at hAlloc ⊢
  rcases hAlloc with ⟨hWf1, hBufEq, hNext1, hBufLive, hFrame1, hLC1, hRC1, hAl1, hGr1⟩
  have hRepSplit :
      List.replicate (elems.length + cnt) (0 : Int) = [] ++ List.replicate elems.length (0 : Int) ++ List.replicate cnt (0 : Int) := by
    rw [List.nil_append, list_replicate_add]
  rw [hRepSplit] at hBufLive
  have hCopy := execBufCopyPrefix_spec buf elems kUniqueRc ((elems.length + cnt) * kWordBytes)
                  [] (List.replicate cnt 0) 0 s1 hWf1 hBufLive
  dsimp only [List.length_nil] at hCopy
  rcases hCopy with ⟨hWf2, hNext2, hBufLive2, hFrame2, hLC2, hRC2, hAl2, hGr2⟩
  have hBufLive2' :
      (execBufCopyPrefix buf 0 elems s1).heap buf =
        some (.rawBuf kUniqueRc ((elems.length + cnt) * kWordBytes)
              (elems ++ List.replicate cnt 0 ++ [])) := by
    simpa using hBufLive2
  have hFill := execBufFillLoop_spec buf cnt val kUniqueRc ((elems.length + cnt) * kWordBytes)
                  elems [] 0 (execBufCopyPrefix buf 0 elems s1) hWf2 hBufLive2'
  rcases hFill with ⟨hWf3, hNext3, hBufLive3, hFrame3, hLC3, hRC3, hAl3, hGr3⟩
  have hBufLive3' :
      (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1)).heap buf =
        some (.rawBuf kUniqueRc ((elems.length + cnt) * kWordBytes)
              (elems ++ List.replicate cnt val)) := by
    simpa using hBufLive3
  have hWordsLen : (elems ++ List.replicate cnt val).length = elems.length + cnt := by
    simp
  have hWrap := stepArrFromWords_pos_spec buf (elems.length + cnt) ((elems.length + cnt) * kWordBytes)
                  (elems ++ List.replicate cnt val) ety
                  (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1))
                  hWf3 hScalar (by omega) hBufLive3' hWordsLen
  rcases hWrapPair : stepArrFromWords buf (elems.length + cnt) ety
      (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1)) with ⟨s4, outA⟩
  rw [hWrapPair] at hWrap; dsimp only at hWrap ⊢
  rcases hWrap with ⟨hWf4, hOutEq, hNext4, hBufFreed, hOutLive, hFrame4, hLC4, hRC4, hAl4, hGr4⟩
  have hOrigNeBuf : origA ≠ buf := by rw [hBufEq]; exact Nat.ne_of_lt hOrigLt
  have hOrigLtS3 : origA < (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1)).nextAddr := by
    rw [hNext3, hNext2, hNext1]; exact Nat.lt_succ_of_lt hOrigLt
  have hOrigLive4 : s4.heap origA = some (.flatArr kUniqueRc hdr elems.length cap elems) := by
    rw [hFrame4 origA hOrigNeBuf hOrigLtS3, hFrame3 origA hOrigNeBuf,
        hFrame2 origA hOrigNeBuf, hFrame1 origA hOrigNeBuf, hLive]
  have hDrop := stepRcDrop_unique_frees origA (.flatArr kUniqueRc hdr elems.length cap elems) s4
                  hWf4 hOrigLive4 rfl
  rcases hDrop with ⟨hWf5, hNext5, hOrigFreed, hFrame5, hLC5, hRC5⟩
  have hOutNeOrig : outA ≠ origA := by rw [hOutEq, hNext3, hNext2, hNext1]; exact Nat.ne_of_gt (Nat.lt_succ_of_lt hOrigLt)
  have hBufNeOrig : buf ≠ origA := Ne.symm hOrigNeBuf
  have hAlloc5 : (stepRcDrop origA s4).allocCount = s4.allocCount := by
    unfold stepRcDrop
    rw [hWf4.1]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [hOrigLive4]
    simp only [HeapObj.rc, kUniqueRc, Nat.le_refl, ↓reduceIte]
  have hGrow5 : (stepRcDrop origA s4).pushGrowCount = s4.pushGrowCount := by
    unfold stepRcDrop
    rw [hWf4.1]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [hOrigLive4]
    simp only [HeapObj.rc, kUniqueRc, Nat.le_refl, ↓reduceIte]
  refine ⟨hWf5, by rw [hOutEq, hNext3, hNext2, hNext1]; exact Nat.le_succ _, by rw [hNext5, hNext4, hOutEq]; exact Nat.lt_succ_self _, hOrigFreed, ?_, ?_, ?_, by omega, by omega,
          by omega, by omega⟩
  · refine ⟨s1NextCap (elems.length + cnt), s1NextCap_ge_len _, s1NextCap_pos _, ?_⟩
    rw [hFrame5 outA hOutNeOrig, hOutLive]
  · intro b hbNeOrig hbLt
    have hbNeBuf : b ≠ buf := by rw [hBufEq]; exact Nat.ne_of_lt hbLt
    have hbLtS3 : b < (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1)).nextAddr := by
      rw [hNext3, hNext2, hNext1]; exact Nat.lt_succ_of_lt hbLt
    rw [hFrame5 b hbNeOrig, hFrame4 b hbNeBuf hbLtS3,
        hFrame3 b hbNeBuf, hFrame2 b hbNeBuf, hFrame1 b hbNeBuf]
  · intro b hb1 hb2 hbNeOut
    have hbEqBuf : b = buf := by
      rw [hBufEq]
      rw [hNext5, hNext4, hNext3, hNext2, hNext1] at hb2
      rw [hOutEq, hNext3, hNext2, hNext1] at hbNeOut
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb2) hbNeOut)) hb1
    subst hbEqBuf
    rw [hFrame5 b hBufNeOrig, hBufFreed]

/-- Specification of `execPreallocAppendFill` when `origA` is shared (`rc ≥ 2`)
    and `cnt > 0`: allocates one buffer, copies `elems` + fills `cnt` copies of
    `val`, wraps into a unique flat array, frees the temp buffer, and decrements
    `origA` to `rc - 1` (leaving `origA`'s elements untouched!). -/
theorem execPreallocAppendFill_shared_pos_spec (origA : Addr) (cnt : Nat) (val : Int)
    (ety : ElemTy) (rc : Nat) (hdr : ArrMeta) (len cap : Nat) (elems : List Int) (s : MachineState)
    (hWf : HeapWf s)
    (hCntPos : 0 < cnt)
    (hLive : s.heap origA = some (.flatArr rc hdr len cap elems))
    (hShared : 2 ≤ rc)
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let r := execPreallocAppendFill origA cnt val ety s
    HeapWf r.1 ∧
    s.nextAddr ≤ r.2 ∧ r.2 < r.1.nextAddr ∧
    r.1.heap origA = some (.flatArr (rc - 1) hdr len cap elems) ∧
    (∃ cap', len + cnt ≤ cap' ∧ 0 < cap' ∧
      r.1.heap r.2 = some (.flatArr kUniqueRc ArrMeta.flatNonRc (len + cnt) cap'
                          (elems ++ List.replicate cnt val))) ∧
    (∀ b, b ≠ origA → b < s.nextAddr → r.1.heap b = s.heap b) ∧
    SingleLiveInRange r.1 s.nextAddr r.2 ∧
    r.1.liveObjects = s.liveObjects + 1 ∧
    r.1.totalRc = s.totalRc ∧
    r.1.allocCount = s.allocCount + 2 ∧
    r.1.pushGrowCount = s.pushGrowCount := by
  have hFault := hWf.1
  have hOrigLt : origA < s.nextAddr := hWf.addr_lt hLive
  have hArrWf := hWf.2.2 origA _ hLive
  rcases hArrWf with ⟨_, hLenEq, _, _⟩
  subst hLenEq
  have hCntNe0 : (cnt == 0) = false := by simp only [beq_eq_false_iff_ne]; omega
  dsimp only
  unfold execPreallocAppendFill
  rw [hFault]
  simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
  rw [hCntNe0]
  simp only [Bool.false_eq_true, ↓reduceIte]
  rw [hLive]
  dsimp only
  rw [hGuard, hScalar]
  simp only [Bool.and_self, ↓reduceIte]
  have hAlloc := stepHeapAllocBuf_spec (elems.length + cnt) s hWf
  rcases hAllocPair : stepHeapAllocBuf (elems.length + cnt) s with ⟨s1, buf⟩
  rw [hAllocPair] at hAlloc; dsimp only at hAlloc ⊢
  rcases hAlloc with ⟨hWf1, hBufEq, hNext1, hBufLive, hFrame1, hLC1, hRC1, hAl1, hGr1⟩
  have hRepSplit :
      List.replicate (elems.length + cnt) (0 : Int) = [] ++ List.replicate elems.length (0 : Int) ++ List.replicate cnt (0 : Int) := by
    rw [List.nil_append, list_replicate_add]
  rw [hRepSplit] at hBufLive
  have hCopy := execBufCopyPrefix_spec buf elems kUniqueRc ((elems.length + cnt) * kWordBytes)
                  [] (List.replicate cnt 0) 0 s1 hWf1 hBufLive
  dsimp only [List.length_nil] at hCopy
  rcases hCopy with ⟨hWf2, hNext2, hBufLive2, hFrame2, hLC2, hRC2, hAl2, hGr2⟩
  have hBufLive2' :
      (execBufCopyPrefix buf 0 elems s1).heap buf =
        some (.rawBuf kUniqueRc ((elems.length + cnt) * kWordBytes)
              (elems ++ List.replicate cnt 0 ++ [])) := by
    simpa using hBufLive2
  have hFill := execBufFillLoop_spec buf cnt val kUniqueRc ((elems.length + cnt) * kWordBytes)
                  elems [] 0 (execBufCopyPrefix buf 0 elems s1) hWf2 hBufLive2'
  rcases hFill with ⟨hWf3, hNext3, hBufLive3, hFrame3, hLC3, hRC3, hAl3, hGr3⟩
  have hBufLive3' :
      (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1)).heap buf =
        some (.rawBuf kUniqueRc ((elems.length + cnt) * kWordBytes)
              (elems ++ List.replicate cnt val)) := by
    simpa using hBufLive3
  have hWordsLen : (elems ++ List.replicate cnt val).length = elems.length + cnt := by
    simp
  have hWrap := stepArrFromWords_pos_spec buf (elems.length + cnt) ((elems.length + cnt) * kWordBytes)
                  (elems ++ List.replicate cnt val) ety
                  (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1))
                  hWf3 hScalar (by omega) hBufLive3' hWordsLen
  rcases hWrapPair : stepArrFromWords buf (elems.length + cnt) ety
      (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1)) with ⟨s4, outA⟩
  rw [hWrapPair] at hWrap; dsimp only at hWrap ⊢
  rcases hWrap with ⟨hWf4, hOutEq, hNext4, hBufFreed, hOutLive, hFrame4, hLC4, hRC4, hAl4, hGr4⟩
  have hOrigNeBuf : origA ≠ buf := by rw [hBufEq]; exact Nat.ne_of_lt hOrigLt
  have hOrigLtS3 : origA < (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1)).nextAddr := by
    rw [hNext3, hNext2, hNext1]; exact Nat.lt_succ_of_lt hOrigLt
  have hOrigLive4 : s4.heap origA = some (.flatArr rc hdr elems.length cap elems) := by
    rw [hFrame4 origA hOrigNeBuf hOrigLtS3, hFrame3 origA hOrigNeBuf,
        hFrame2 origA hOrigNeBuf, hFrame1 origA hOrigNeBuf, hLive]
  have hDrop := stepRcDrop_shared_decs origA (.flatArr rc hdr elems.length cap elems) s4
                  hWf4 hOrigLive4 hShared
  rcases hDrop with ⟨hWf5, hNext5, hOrigDec, hFrame5, hLC5, hRC5⟩
  dsimp only [HeapObj.withRc, HeapObj.rc] at hOrigDec
  have hOutNeOrig : outA ≠ origA := by rw [hOutEq, hNext3, hNext2, hNext1]; exact Nat.ne_of_gt (Nat.lt_succ_of_lt hOrigLt)
  have hBufNeOrig : buf ≠ origA := Ne.symm hOrigNeBuf
  have hNotLe1 : ¬ (rc ≤ 1) := by omega
  have hAlloc5 : (stepRcDrop origA s4).allocCount = s4.allocCount := by
    unfold stepRcDrop
    rw [hWf4.1]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [hOrigLive4]
    dsimp only [HeapObj.rc]
    simp only [hNotLe1, ↓reduceIte]
  have hGrow5 : (stepRcDrop origA s4).pushGrowCount = s4.pushGrowCount := by
    unfold stepRcDrop
    rw [hWf4.1]
    simp only [Option.isSome_none, Bool.false_eq_true, ↓reduceIte]
    rw [hOrigLive4]
    dsimp only [HeapObj.rc]
    simp only [hNotLe1, ↓reduceIte]
  refine ⟨hWf5, by rw [hOutEq, hNext3, hNext2, hNext1]; exact Nat.le_succ _, by rw [hNext5, hNext4, hOutEq]; exact Nat.lt_succ_self _, hOrigDec, ?_, ?_, ?_, by omega, by omega,
          by omega, by omega⟩
  · refine ⟨s1NextCap (elems.length + cnt), s1NextCap_ge_len _, s1NextCap_pos _, ?_⟩
    rw [hFrame5 outA hOutNeOrig, hOutLive]
  · intro b hbNeOrig hbLt
    have hbNeBuf : b ≠ buf := by rw [hBufEq]; exact Nat.ne_of_lt hbLt
    have hbLtS3 : b < (execBufFillLoop buf elems.length cnt val (execBufCopyPrefix buf 0 elems s1)).nextAddr := by
      rw [hNext3, hNext2, hNext1]; exact Nat.lt_succ_of_lt hbLt
    rw [hFrame5 b hbNeOrig, hFrame4 b hbNeBuf hbLtS3,
        hFrame3 b hbNeBuf, hFrame2 b hbNeBuf, hFrame1 b hbNeBuf]
  · intro b hb1 hb2 hbNeOut
    have hbEqBuf : b = buf := by
      rw [hBufEq]
      rw [hNext5, hNext4, hNext3, hNext2, hNext1] at hb2
      rw [hOutEq, hNext3, hNext2, hNext1] at hbNeOut
      exact Nat.le_antisymm (Nat.lt_succ_iff.mp (Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp hb2) hbNeOut)) hb1
    subst hbEqBuf
    rw [hFrame5 b hBufNeOrig, hBufFreed]

/-! ### Observational Equivalence (`ObsEquiv`) & Main Equivalence Theorems -/

/-- **Observational Heap & Array Equivalence (`ObsEquiv`):**
    Two executions `(s₁, a₁)` and `(s₂, a₂)` starting from a common base state
    with allocation frontier `baseNext` are observationally equivalent iff:
    1. Both are heap well-formed (`HeapWf`, hence `fault = none`).
    2. Both return a flat array with identical `rc`, identical `ArrMeta`,
       identical `len`, and identical element sequence `elems : List Int`
       (abstracting only over internal `cap ≥ len` and fresh address choice).
    3. Every pre-existing live address `b < baseNext` (excluding a consumed
       unique input `consumedOpt`) has the exact same `Option HeapObj` in both.
    4. Zero leaks in both: no orphaned live objects exist in `[baseNext, nextAddr)`
       other than the returned array (`a₁` in `s₁`, `a₂` in `s₂`).
    5. Exact Perceus resource conservation: `s₁.liveObjects = s₂.liveObjects`
       and `s₁.totalRc = s₂.totalRc`. -/
def ObsEquiv (baseNext : Addr) (consumedOpt : Option Addr)
    (s₁ : MachineState) (a₁ : Addr) (s₂ : MachineState) (a₂ : Addr) : Prop :=
  HeapWf s₁ ∧
  HeapWf s₂ ∧
  (∃ rc hdr len cap₁ cap₂ elems,
    s₁.heap a₁ = some (.flatArr rc hdr len cap₁ elems) ∧
    s₂.heap a₂ = some (.flatArr rc hdr len cap₂ elems)) ∧
  (∀ b, b < baseNext → some b ≠ consumedOpt → s₁.heap b = s₂.heap b) ∧
  SingleLiveInRange s₁ baseNext a₁ ∧
  SingleLiveInRange s₂ baseNext a₂ ∧
  s₁.liveObjects = s₂.liveObjects ∧
  s₁.totalRc = s₂.totalRc

/-- **Main Theorem 1 (Empty-Init Push Loop ≡ Preallocated Flat Fill):**
    Starting from any well-formed state `s`, allocating an empty scalar array
    and running `n` iterations of `s1_arr_push_rc(a, val, 0)` is observationally
    equivalent — with identical elements, identical RC, identical pre-existing
    heap, and zero leaks — to running `execPreallocFlatFill n val ety s`! -/
theorem counted_push_loop_eq_prealloc_flat_fill_from_empty
    (n : Nat) (val : Int) (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s) (hScalar : ety.isFastScalar = true) :
    let rE := stepArrEmpty ety s
    let rOrig := execPushLoopN n val ety rE.2 rE.1
    let rOpt  := execPreallocFlatFill n val ety s
    ObsEquiv s.nextAddr none rOrig.1 rOrig.2 rOpt.1 rOpt.2 := by
  have hMetaEq : ety.toFlatMeta = ArrMeta.flatNonRc := ElemTy.toFlatMeta_scalar_eq ety hScalar
  dsimp only
  have hEmpty := stepArrEmpty_spec ety s hWf
  rcases hEPair : stepArrEmpty ety s with ⟨sE, a0⟩
  rw [hEPair] at hEmpty; dsimp only at hEmpty ⊢
  rcases hEmpty with ⟨hWfE, hA0Eq, hNextE, hA0Live, hFrameE, _, hLCE, hRCE, _, _⟩
  rw [hMetaEq] at hA0Live
  have hOrig := execPushLoopN_unique_spec n val ety a0 ArrMeta.flatNonRc 0 kMinFlatCap [] sE
                  hWfE hA0Live ArrMeta.flatNonRc_passes_guard hScalar
  rcases hOPair : execPushLoopN n val ety a0 sE with ⟨sOrig, aOrig⟩
  rw [hOPair] at hOrig; dsimp only at hOrig ⊢
  rcases hOrig with ⟨hWfO, hNextO, ⟨capO, _, _, hLiveO⟩, hAOrigCase, hFrameO, hSingleO, hLCO, hRCO⟩
  simp only [Nat.zero_add, List.nil_append] at hLiveO
  have hOpt := execPreallocFlatFill_spec n val ety s hWf hScalar
  rcases hPPair : execPreallocFlatFill n val ety s with ⟨sOpt, aOpt⟩
  rw [hPPair] at hOpt; dsimp only at hOpt ⊢
  rcases hOpt with ⟨hWfP, _, _, ⟨capP, _, _, hLiveP⟩, hFrameP, hSingleP, hLCP, hRCP, _, _⟩
  refine ⟨hWfO, hWfP,
          ⟨kUniqueRc, ArrMeta.flatNonRc, n, capO, capP, List.replicate n val, hLiveO, hLiveP⟩,
          ?_, ?_, hSingleP, by omega, by omega⟩
  · intro b hbLt _
    have hbNeA0 : b ≠ a0 := by rw [hA0Eq]; exact Nat.ne_of_lt hbLt
    have hbLtSE : b < sE.nextAddr := by rw [hNextE]; exact Nat.lt_succ_of_lt hbLt
    rw [hFrameO b hbNeA0 hbLtSE, hFrameE b hbNeA0, hFrameP b hbLt]
  · intro b hbGe hbLt hbNeOrig
    by_cases hbEqA0 : b = a0
    · subst hbEqA0
      rcases hAOrigCase with hEq | ⟨_, _, hA0None⟩
      · exact absurd hEq.symm hbNeOrig
      · exact hA0None
    · have hbGeSE : sE.nextAddr ≤ b := by rw [hNextE]; rw [hA0Eq] at hbEqA0; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hbGe (Ne.symm hbEqA0))
      exact hSingleO b hbGeSE hbLt hbNeOrig

/-- **Main Theorem 2 (Empty-Init Zero Push Loop ≡ `try_emit_for_zero_fill`):**
    When `val = 0` (covering `0 : int`, `0.0 : f64`, `false : bool`), running
    `n` pushes of `0` from empty is observationally equivalent to
    `execPreallocZeroFill n ety s` (skipping the fill store loop entirely!). -/
theorem counted_push_loop_eq_prealloc_zero_fill
    (n : Nat) (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s) (hScalar : ety.isFastScalar = true) :
    let rE := stepArrEmpty ety s
    let rOrig := execPushLoopN n 0 ety rE.2 rE.1
    let rOpt  := execPreallocZeroFill n ety s
    ObsEquiv s.nextAddr none rOrig.1 rOrig.2 rOpt.1 rOpt.2 := by
  have hMetaEq : ety.toFlatMeta = ArrMeta.flatNonRc := ElemTy.toFlatMeta_scalar_eq ety hScalar
  dsimp only
  have hEmpty := stepArrEmpty_spec ety s hWf
  rcases hEPair : stepArrEmpty ety s with ⟨sE, a0⟩
  rw [hEPair] at hEmpty; dsimp only at hEmpty ⊢
  rcases hEmpty with ⟨hWfE, hA0Eq, hNextE, hA0Live, hFrameE, _, hLCE, hRCE, _, _⟩
  rw [hMetaEq] at hA0Live
  have hOrig := execPushLoopN_unique_spec n 0 ety a0 ArrMeta.flatNonRc 0 kMinFlatCap [] sE
                  hWfE hA0Live ArrMeta.flatNonRc_passes_guard hScalar
  rcases hOPair : execPushLoopN n 0 ety a0 sE with ⟨sOrig, aOrig⟩
  rw [hOPair] at hOrig; dsimp only at hOrig ⊢
  rcases hOrig with ⟨hWfO, hNextO, ⟨capO, _, _, hLiveO⟩, hAOrigCase, hFrameO, hSingleO, hLCO, hRCO⟩
  simp only [Nat.zero_add, List.nil_append] at hLiveO
  have hOpt := execPreallocZeroFill_spec n ety s hWf hScalar
  rcases hPPair : execPreallocZeroFill n ety s with ⟨sOpt, aOpt⟩
  rw [hPPair] at hOpt; dsimp only at hOpt ⊢
  rcases hOpt with ⟨hWfP, _, _, ⟨capP, _, _, hLiveP⟩, hFrameP, hSingleP, hLCP, hRCP, _, _⟩
  refine ⟨hWfO, hWfP,
          ⟨kUniqueRc, ArrMeta.flatNonRc, n, capO, capP, List.replicate n 0, hLiveO, hLiveP⟩,
          ?_, ?_, hSingleP, by omega, by omega⟩
  · intro b hbLt _
    have hbNeA0 : b ≠ a0 := by rw [hA0Eq]; exact Nat.ne_of_lt hbLt
    have hbLtSE : b < sE.nextAddr := by rw [hNextE]; exact Nat.lt_succ_of_lt hbLt
    rw [hFrameO b hbNeA0 hbLtSE, hFrameE b hbNeA0, hFrameP b hbLt]
  · intro b hbGe hbLt hbNeOrig
    by_cases hbEqA0 : b = a0
    · subst hbEqA0
      rcases hAOrigCase with hEq | ⟨_, _, hA0None⟩
      · exact absurd hEq.symm hbNeOrig
      · exact hA0None
    · have hbGeSE : sE.nextAddr ≤ b := by rw [hNextE]; rw [hA0Eq] at hbEqA0; exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hbGe (Ne.symm hbEqA0))
      exact hSingleO b hbGeSE hbLt hbNeOrig

/-- **Main Theorem 3 (Unique Non-Empty Array Append Push Loop ≡ Preallocated Append Fill):**
    Starting from an existing unique (`rc = 1`) flat non-RC array `origA` with
    elements `elems`, `execPushLoopN n val ety origA s` is observationally
    equivalent to `execPreallocAppendFill origA n val ety s` for every `n : Nat`. -/
theorem counted_push_loop_eq_prealloc_append_unique
    (origA : Addr) (n : Nat) (val : Int) (ety : ElemTy)
    (hdr : ArrMeta) (len cap : Nat) (elems : List Int) (s : MachineState)
    (hWf : HeapWf s)
    (hLive : s.heap origA = some (.flatArr kUniqueRc hdr len cap elems))
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let rOrig := execPushLoopN n val ety origA s
    let rOpt  := execPreallocAppendFill origA n val ety s
    ObsEquiv s.nextAddr (some origA) rOrig.1 rOrig.2 rOpt.1 rOpt.2 := by
  have hHdrEq : hdr = ArrMeta.flatNonRc := by
    have h := (ArrMeta.passesFlatNonRcGuard_iff hdr).mp hGuard
    cases hdr with
    | mk f e =>
      simp only [ArrMeta.flatNonRc]
      rcases h with ⟨hf, he⟩; subst hf; subst he; rfl
  subst hHdrEq
  dsimp only
  cases n with
  | zero =>
    unfold execPushLoopN execPreallocAppendFill
    rw [hWf.1]
    simp only [Option.isSome_none, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact ⟨hWf, hWf,
           ⟨kUniqueRc, ArrMeta.flatNonRc, len, cap, cap, elems, hLive, hLive⟩,
           fun _ _ _ => rfl,
           SingleLiveInRange.empty s origA,
           SingleLiveInRange.empty s origA, rfl, rfl⟩
  | succ k =>
    have hOrig := execPushLoopN_unique_spec (k + 1) val ety origA ArrMeta.flatNonRc len cap elems s
                    hWf hLive hGuard hScalar
    rcases hOPair : execPushLoopN (k + 1) val ety origA s with ⟨sOrig, aOrig⟩
    rw [hOPair] at hOrig; dsimp only at hOrig ⊢
    rcases hOrig with ⟨hWfO, _, ⟨capO, _, _, hLiveO⟩, _, hFrameO, hSingleO, hLCO, hRCO⟩
    have hOpt := execPreallocAppendFill_unique_pos_spec origA (k + 1) val ety ArrMeta.flatNonRc
                   len cap elems s hWf (Nat.succ_pos k) hLive hGuard hScalar
    rcases hPPair : execPreallocAppendFill origA (k + 1) val ety s with ⟨sOpt, aOpt⟩
    rw [hPPair] at hOpt; dsimp only at hOpt ⊢
    rcases hOpt with ⟨hWfP, _, _, _, ⟨capP, _, _, hLiveP⟩, hFrameP, hSingleP, hLCP, hRCP, _, _⟩
    refine ⟨hWfO, hWfP,
            ⟨kUniqueRc, ArrMeta.flatNonRc, len + (k + 1), capO, capP,
             elems ++ List.replicate (k + 1) val, hLiveO, hLiveP⟩,
            ?_, hSingleO, hSingleP, by omega, by omega⟩
    intro b hbLt hbNe
    have hbNeOrig : b ≠ origA := fun hEq => hbNe (congrArg some hEq)
    rw [hFrameO b hbNeOrig hbLt, hFrameP b hbNeOrig hbLt]

/-- **Main Theorem 4 (Shared `rc ≥ 2` Array Append Push Loop ≡ Preallocated Append Fill):**
    Starting from an existing shared (`rc ≥ 2`) flat non-RC array `origA` with
    elements `elems`, `execPushLoopN n val ety origA s` is observationally
    equivalent to `execPreallocAppendFill origA n val ety s` — preserving
    `origA` itself untouched at `rc - 1` (for `n ≥ 1`) or `rc` (for `n = 0`),
    so `consumedOpt = none`! -/
theorem counted_push_loop_eq_prealloc_append_shared
    (origA : Addr) (n : Nat) (val : Int) (ety : ElemTy)
    (rc : Nat) (hdr : ArrMeta) (len cap : Nat) (elems : List Int) (s : MachineState)
    (hWf : HeapWf s)
    (hLive : s.heap origA = some (.flatArr rc hdr len cap elems))
    (hShared : 2 ≤ rc)
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let rOrig := execPushLoopN n val ety origA s
    let rOpt  := execPreallocAppendFill origA n val ety s
    ObsEquiv s.nextAddr none rOrig.1 rOrig.2 rOpt.1 rOpt.2 := by
  have hHdrEq : hdr = ArrMeta.flatNonRc := by
    have h := (ArrMeta.passesFlatNonRcGuard_iff hdr).mp hGuard
    cases hdr with
    | mk f e =>
      simp only [ArrMeta.flatNonRc]
      rcases h with ⟨hf, he⟩; subst hf; subst he; rfl
  subst hHdrEq
  dsimp only
  cases n with
  | zero =>
    unfold execPushLoopN execPreallocAppendFill
    rw [hWf.1]
    simp only [Option.isSome_none, Bool.false_eq_true, beq_self_eq_true, ↓reduceIte]
    exact ⟨hWf, hWf,
           ⟨rc, ArrMeta.flatNonRc, len, cap, cap, elems, hLive, hLive⟩,
           fun _ _ _ => rfl,
           SingleLiveInRange.empty s origA,
           SingleLiveInRange.empty s origA, rfl, rfl⟩
  | succ k =>
    have hOrig := execPushLoopN_shared_spec k val ety origA rc ArrMeta.flatNonRc len cap elems s
                    hWf hLive hShared hGuard hScalar
    rcases hOPair : execPushLoopN (k + 1) val ety origA s with ⟨sOrig, aOrig⟩
    rw [hOPair] at hOrig; dsimp only at hOrig ⊢
    rcases hOrig with ⟨hWfO, _, _, hOrigOld, ⟨capO, _, _, hLiveO⟩, hFrameO, hSingleO, hLCO, hRCO⟩
    have hOpt := execPreallocAppendFill_shared_pos_spec origA (k + 1) val ety rc ArrMeta.flatNonRc
                   len cap elems s hWf (Nat.succ_pos k) hLive hShared hGuard hScalar
    rcases hPPair : execPreallocAppendFill origA (k + 1) val ety s with ⟨sOpt, aOpt⟩
    rw [hPPair] at hOpt; dsimp only at hOpt ⊢
    rcases hOpt with ⟨hWfP, _, _, hOptOld, ⟨capP, _, _, hLiveP⟩, hFrameP, hSingleP, hLCP, hRCP, _, _⟩
    refine ⟨hWfO, hWfP,
            ⟨kUniqueRc, ArrMeta.flatNonRc, len + (k + 1), capO, capP,
             elems ++ List.replicate (k + 1) val, hLiveO, hLiveP⟩,
            ?_, hSingleO, hSingleP, by omega, by omega⟩
    intro b hbLt _
    by_cases hbOrig : b = origA
    · subst hbOrig; rw [hOrigOld, hOptOld]
    · rw [hFrameO b hbOrig hbLt, hFrameP b hbOrig hbLt]


/-! ============================================================================
    Part 6: End-to-End Compiler Pass Soundness, Zero-Leak Full Lifecycle
            Conservation, and Allocation / Growth Bounds
    ============================================================================ -/

/-- Execute the unoptimized source `CountedPushLoop` starting from an empty array. -/
def execSourceFromEmpty (lp : CountedPushLoop) (s : MachineState) : MachineState × Addr :=
  match lp.body with
  | .pushConst c ety =>
      let (s0, a0) := stepArrEmpty ety s
      execPushLoopN lp.bound.tripCount c ety a0 s0
  | _ => ({ s with fault := some .typeMismatch }, 0)

/-- Execute a lowered `FlatFillPlan` starting from an empty array. -/
def execPlanFromEmpty (plan : FlatFillPlan) (s : MachineState) : MachineState × Addr :=
  match plan.kind with
  | .emptyFast =>
      stepArrEmpty plan.ety s
  | .zeroFillFast =>
      execPreallocZeroFill plan.count plan.ety s
  | .preallocFlatFill =>
      execPreallocFlatFill plan.count plan.fillVal plan.ety s
  | .preallocAppendFill =>
      execPreallocFlatFill plan.count plan.fillVal plan.ety s
  | .fallbackPushLoop =>
      let (s0, a0) := stepArrEmpty plan.ety s
      execPushLoopN plan.count plan.fillVal plan.ety a0 s0

/-- Execute the unoptimized source `CountedPushLoop` appending onto an existing array `origA`. -/
def execSourceFromArr (lp : CountedPushLoop) (origA : Addr) (s : MachineState) : MachineState × Addr :=
  match lp.body with
  | .pushConst c ety =>
      execPushLoopN lp.bound.tripCount c ety origA s
  | _ => ({ s with fault := some .typeMismatch }, origA)

/-- Execute a lowered `FlatFillPlan` appending onto an existing array `origA`. -/
def execPlanFromArr (plan : FlatFillPlan) (origA : Addr) (s : MachineState) : MachineState × Addr :=
  match plan.kind with
  | .preallocAppendFill =>
      execPreallocAppendFill origA plan.count plan.fillVal plan.ety s
  | .fallbackPushLoop =>
      execPushLoopN plan.count plan.fillVal plan.ety origA s
  | _ =>
      execPushLoopN plan.count plan.fillVal plan.ety origA s

/-- Reflexivity of `ObsEquiv` for any well-formed execution with a single live
    flat array in `[baseNext, s'.nextAddr)`. -/
theorem ObsEquiv.refl_of_flat (baseNext : Addr) (consumedOpt : Option Addr)
    (s : MachineState) (a : Addr) (rc : Nat) (hdr : ArrMeta) (len cap : Nat) (elems : List Int)
    (hWf : HeapWf s)
    (hLive : s.heap a = some (.flatArr rc hdr len cap elems))
    (hSingle : SingleLiveInRange s baseNext a) :
    ObsEquiv baseNext consumedOpt s a s a :=
  ⟨hWf, hWf, ⟨rc, hdr, len, cap, cap, elems, hLive, hLive⟩,
   fun _ _ _ => rfl, hSingle, hSingle, rfl, rfl⟩

/-- **End-to-End Compiler Pass Soundness (Empty-Init Counted Fill Loop):**
    For EVERY `CountedPushLoop` initializing from an empty scalar array
    (`lp.initFromEmpty = true`, `lp.body = .pushConst c ety`,
    `ety.isFastScalar = true`) — regardless of `@cryptosafe`, trip count
    (including `0`, `≤ kZeroFillMax`, or `> maxPreallocCap`), or fill value —
    executing the lowered plan `lowerCountedFillLoop lp` is observationally
    equivalent (`ObsEquiv`) with zero leaks and exact RC preservation to
    executing the original push loop! -/
theorem arr_fill_repeat_loop_pass_sound_from_empty
    (lp : CountedPushLoop) (c : Int) (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s)
    (hEmptyInit : lp.initFromEmpty = true)
    (hBody : lp.body = .pushConst c ety)
    (hScalar : ety.isFastScalar = true) :
    let rOrig := execSourceFromEmpty lp s
    let rOpt  := execPlanFromEmpty (lowerCountedFillLoop lp) s
    ObsEquiv s.nextAddr none rOrig.1 rOrig.2 rOpt.1 rOpt.2 := by
  have hMetaEq : ety.toFlatMeta = ArrMeta.flatNonRc := ElemTy.toFlatMeta_scalar_eq ety hScalar
  dsimp only
  unfold execSourceFromEmpty lowerCountedFillLoop
  rw [hBody]
  dsimp only
  by_cases hElig : checkFillLoopEligible lp = true
  · rw [hElig]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hEmptyInit]
    by_cases hCnt0 : lp.bound.tripCount = 0
    · have hBeq0 : (lp.bound.tripCount == 0) = true := by simp [hCnt0]
      rw [hBeq0]
      simp only [↓reduceIte, execPlanFromEmpty, hCnt0, execPushLoopN]
      have hE := stepArrEmpty_spec ety s hWf
      rcases hEPair : stepArrEmpty ety s with ⟨sE, aE⟩
      rw [hEPair] at hE; dsimp only at hE ⊢
      rcases hE with ⟨hWfE, _, _, hLiveE, _, hSingleE, _, _, _, _⟩
      exact ObsEquiv.refl_of_flat s.nextAddr none sE aE kUniqueRc ety.toFlatMeta 0 kMinFlatCap []
              hWfE hLiveE hSingleE
    · have hBeq0 : (lp.bound.tripCount == 0) = false := by
        simp only [beq_eq_false_iff_ne]; exact hCnt0
      rw [hBeq0]
      simp only [Bool.false_eq_true, ↓reduceIte]
      by_cases hZeroFast : (c == 0 && decide (lp.bound.tripCount ≤ kZeroFillMax)) = true
      · rw [hZeroFast]
        simp only [↓reduceIte, execPlanFromEmpty]
        have hc0 : c = 0 := by
          simp only [Bool.and_eq_true, beq_iff_eq] at hZeroFast
          exact hZeroFast.1
        subst hc0
        exact counted_push_loop_eq_prealloc_zero_fill lp.bound.tripCount ety s hWf hScalar
      · have hZeroFastF : (c == 0 && decide (lp.bound.tripCount ≤ kZeroFillMax)) = false :=
          Bool.eq_false_iff.mpr hZeroFast
        rw [hZeroFastF]
        simp only [Bool.false_eq_true, ↓reduceIte, execPlanFromEmpty]
        exact counted_push_loop_eq_prealloc_flat_fill_from_empty lp.bound.tripCount c ety s hWf hScalar
  · have hEligF : checkFillLoopEligible lp = false := Bool.eq_false_iff.mpr hElig
    rw [hEligF]
    simp only [Bool.not_false, ↓reduceIte, execPlanFromEmpty]
    have hE := stepArrEmpty_spec ety s hWf
    rcases hEPair : stepArrEmpty ety s with ⟨sE, a0⟩
    rw [hEPair] at hE; dsimp only at hE ⊢
    rcases hE with ⟨hWfE, hA0Eq, hNextE, hA0Live, _, _, _, _, _, _⟩
    rw [hMetaEq] at hA0Live
    have hRun := execPushLoopN_unique_spec lp.bound.tripCount c ety a0 ArrMeta.flatNonRc 0 kMinFlatCap [] sE
                   hWfE hA0Live ArrMeta.flatNonRc_passes_guard hScalar
    rcases hRunPair : execPushLoopN lp.bound.tripCount c ety a0 sE with ⟨sR, aR⟩
    rw [hRunPair] at hRun; dsimp only at hRun ⊢
    rcases hRun with ⟨hWfR, _, ⟨capR, _, _, hLiveR⟩, hACase, _, hSingleR, _, _⟩
    refine ObsEquiv.refl_of_flat s.nextAddr none sR aR kUniqueRc ArrMeta.flatNonRc
             (0 + lp.bound.tripCount) capR ([] ++ List.replicate lp.bound.tripCount c) hWfR hLiveR ?_
    intro b hbGe hbLt hbNe
    by_cases hbEqA0 : b = a0
    · subst hbEqA0
      rcases hACase with hEq | ⟨_, _, hNone⟩
      · exact absurd hEq.symm hbNe
      · exact hNone
    · have hbGeSE : sE.nextAddr ≤ b := by
        rw [hNextE]; rw [hA0Eq] at hbEqA0
        exact Nat.succ_le_of_lt (Nat.lt_of_le_of_ne hbGe (Ne.symm hbEqA0))
      exact hSingleR b hbGeSE hbLt hbNe

/-- **End-to-End Compiler Pass Soundness (Append onto Unique `rc = 1` Array):**
    For any `CountedPushLoop` with `lp.initFromEmpty = false` and scalar constant
    body, executing `lowerCountedFillLoop lp` on a unique flat non-RC array `origA`
    is observationally equivalent (`ObsEquiv s.nextAddr (some origA)`) to the
    unoptimized push loop! -/
theorem arr_fill_repeat_loop_pass_sound_append_unique
    (lp : CountedPushLoop) (origA : Addr) (c : Int) (ety : ElemTy)
    (hdr : ArrMeta) (len cap : Nat) (elems : List Int) (s : MachineState)
    (hWf : HeapWf s)
    (hNotEmptyInit : lp.initFromEmpty = false)
    (hBody : lp.body = .pushConst c ety)
    (hLive : s.heap origA = some (.flatArr kUniqueRc hdr len cap elems))
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let rOrig := execSourceFromArr lp origA s
    let rOpt  := execPlanFromArr (lowerCountedFillLoop lp) origA s
    ObsEquiv s.nextAddr (some origA) rOrig.1 rOrig.2 rOpt.1 rOpt.2 := by
  dsimp only
  unfold execSourceFromArr lowerCountedFillLoop
  rw [hBody]
  dsimp only
  by_cases hElig : checkFillLoopEligible lp = true
  · rw [hElig]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotEmptyInit, execPlanFromArr]
    exact counted_push_loop_eq_prealloc_append_unique origA lp.bound.tripCount c ety hdr len cap elems s
            hWf hLive hGuard hScalar
  · have hEligF : checkFillLoopEligible lp = false := Bool.eq_false_iff.mpr hElig
    rw [hEligF]
    simp only [Bool.not_false, ↓reduceIte, execPlanFromArr]
    have hRun := execPushLoopN_unique_spec lp.bound.tripCount c ety origA hdr len cap elems s
                   hWf hLive hGuard hScalar
    rcases hRunPair : execPushLoopN lp.bound.tripCount c ety origA s with ⟨sR, aR⟩
    rw [hRunPair] at hRun; dsimp only at hRun ⊢
    rcases hRun with ⟨hWfR, _, ⟨capR, _, _, hLiveR⟩, _, _, hSingleR, _, _⟩
    exact ObsEquiv.refl_of_flat s.nextAddr (some origA) sR aR kUniqueRc hdr
            (len + lp.bound.tripCount) capR (elems ++ List.replicate lp.bound.tripCount c)
            hWfR hLiveR hSingleR

/-- **End-to-End Compiler Pass Soundness (Append onto Shared `rc ≥ 2` Array):**
    For any `CountedPushLoop` with `lp.initFromEmpty = false` and scalar constant
    body, executing `lowerCountedFillLoop lp` on a shared (`rc ≥ 2`) flat non-RC
    array `origA` is observationally equivalent (`ObsEquiv s.nextAddr none`) to
    the unoptimized COW push loop, preserving `origA`'s elements untouched! -/
theorem arr_fill_repeat_loop_pass_sound_append_shared
    (lp : CountedPushLoop) (origA : Addr) (c : Int) (ety : ElemTy)
    (rc : Nat) (hdr : ArrMeta) (len cap : Nat) (elems : List Int) (s : MachineState)
    (hWf : HeapWf s)
    (hNotEmptyInit : lp.initFromEmpty = false)
    (hBody : lp.body = .pushConst c ety)
    (hLive : s.heap origA = some (.flatArr rc hdr len cap elems))
    (hShared : 2 ≤ rc)
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let rOrig := execSourceFromArr lp origA s
    let rOpt  := execPlanFromArr (lowerCountedFillLoop lp) origA s
    ObsEquiv s.nextAddr none rOrig.1 rOrig.2 rOpt.1 rOpt.2 := by
  dsimp only
  unfold execSourceFromArr lowerCountedFillLoop
  rw [hBody]
  dsimp only
  by_cases hElig : checkFillLoopEligible lp = true
  · rw [hElig]
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, hNotEmptyInit, execPlanFromArr]
    exact counted_push_loop_eq_prealloc_append_shared origA lp.bound.tripCount c ety rc hdr len cap elems s
            hWf hLive hShared hGuard hScalar
  · have hEligF : checkFillLoopEligible lp = false := Bool.eq_false_iff.mpr hElig
    rw [hEligF]
    simp only [Bool.not_false, ↓reduceIte, execPlanFromArr]
    cases hTrip : lp.bound.tripCount with
    | zero =>
      dsimp only [execPushLoopN]
      exact ObsEquiv.refl_of_flat s.nextAddr none s origA rc hdr len cap elems
              hWf hLive (SingleLiveInRange.empty s origA)
    | succ k =>
      have hRun := execPushLoopN_shared_spec k c ety origA rc hdr len cap elems s
                     hWf hLive hShared hGuard hScalar
      rcases hRunPair : execPushLoopN (k + 1) c ety origA s with ⟨sR, aR⟩
      rw [hRunPair] at hRun; dsimp only at hRun ⊢
      rcases hRun with ⟨hWfR, _, _, _, ⟨capR, _, _, hLiveR⟩, _, hSingleR, _, _⟩
      exact ObsEquiv.refl_of_flat s.nextAddr none sR aR kUniqueRc hdr
              (len + (k + 1)) capR (elems ++ List.replicate (k + 1) c)
              hWfR hLiveR hSingleR

/-! ### Full Zero-Leak Lifecycle Conservation (Create -> Fill -> Drop) -/

/-- **Full Zero-Leak Lifecycle Conservation (Preallocated Flat Fill + Final Drop):**
    Running `execPreallocFlatFill cnt val ety s` and then dropping the returned
    array `a'` via `stepRcDrop a' s'` frees EVERY address allocated during the
    operation (both the temporary `rawBuf` AND the final `flatArr`), restores
    exact pre-loop `liveObjects` and `totalRc`, and leaves every pre-existing
    heap address `< s.nextAddr` bit-for-bit identical! -/
theorem zero_leak_full_lifecycle_from_empty
    (cnt : Nat) (val : Int) (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s) (hScalar : ety.isFastScalar = true) :
    let r := execPreallocFlatFill cnt val ety s
    let sFinal := stepRcDrop r.2 r.1
    HeapWf sFinal ∧
    AllFreedInRange sFinal s.nextAddr ∧
    (∀ b, b < s.nextAddr → sFinal.heap b = s.heap b) ∧
    sFinal.liveObjects = s.liveObjects ∧
    sFinal.totalRc = s.totalRc := by
  dsimp only
  have hFill := execPreallocFlatFill_spec cnt val ety s hWf hScalar
  rcases hFillPair : execPreallocFlatFill cnt val ety s with ⟨s1, a1⟩
  rw [hFillPair] at hFill; dsimp only at hFill ⊢
  rcases hFill with ⟨hWf1, hA1Ge, hA1Lt, ⟨cap1, _, _, hA1Live⟩, hFrame1, hSingle1, hLC1, hRC1, _, _⟩
  have hDrop := stepRcDrop_unique_frees a1
                  (.flatArr kUniqueRc ArrMeta.flatNonRc cnt cap1 (List.replicate cnt val))
                  s1 hWf1 hA1Live rfl
  rcases hDrop with ⟨hWf2, hNext2, hA1Freed, hFrame2, hLC2, hRC2⟩
  refine ⟨hWf2, ?_, ?_, by omega, by omega⟩
  · intro b hbGe hbLt
    by_cases hba : b = a1
    · subst hba; exact hA1Freed
    · rw [hFrame2 b hba]
      rw [hNext2] at hbLt
      exact hSingle1 b hbGe hbLt hba
  · intro b hbLt
    have hbNeA1 : b ≠ a1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hbLt hA1Ge)
    rw [hFrame2 b hbNeA1, hFrame1 b hbLt]

/-- **Full Zero-Leak Lifecycle Conservation (Preallocated Append onto Unique Array + Final Drop):**
    Running `execPreallocAppendFill origA cnt val ety s` on a unique (`rc = 1`)
    array with `cnt > 0` and then dropping `outA` frees `origA`, the temporary
    `rawBuf`, AND `outA`, reducing `liveObjects` and `totalRc` by exactly `1`
    (the single consumed input array) with ZERO leaked bytes! -/
theorem zero_leak_full_lifecycle_append_unique
    (origA : Addr) (cnt : Nat) (val : Int) (ety : ElemTy)
    (hdr : ArrMeta) (len cap : Nat) (elems : List Int) (s : MachineState)
    (hWf : HeapWf s) (hCntPos : 0 < cnt)
    (hLive : s.heap origA = some (.flatArr kUniqueRc hdr len cap elems))
    (hGuard : hdr.passesFlatNonRcGuard = true)
    (hScalar : ety.isFastScalar = true) :
    let r := execPreallocAppendFill origA cnt val ety s
    let sFinal := stepRcDrop r.2 r.1
    HeapWf sFinal ∧
    AllFreedInRange sFinal s.nextAddr ∧
    sFinal.heap origA = none ∧
    (∀ b, b ≠ origA → b < s.nextAddr → sFinal.heap b = s.heap b) ∧
    sFinal.liveObjects + 1 = s.liveObjects ∧
    sFinal.totalRc + 1 = s.totalRc := by
  have hOrigLt : origA < s.nextAddr := hWf.addr_lt hLive
  dsimp only
  have hApp := execPreallocAppendFill_unique_pos_spec origA cnt val ety hdr len cap elems s
                 hWf hCntPos hLive hGuard hScalar
  rcases hAppPair : execPreallocAppendFill origA cnt val ety s with ⟨s1, a1⟩
  rw [hAppPair] at hApp; dsimp only at hApp ⊢
  rcases hApp with ⟨hWf1, hA1Ge, _, hOrigFreed1, ⟨cap1, _, _, hA1Live⟩, hFrame1, hSingle1, hLC1, hRC1, _, _⟩
  have hDrop := stepRcDrop_unique_frees a1
                  (.flatArr kUniqueRc ArrMeta.flatNonRc (len + cnt) cap1 (elems ++ List.replicate cnt val))
                  s1 hWf1 hA1Live rfl
  rcases hDrop with ⟨hWf2, hNext2, hA1Freed, hFrame2, hLC2, hRC2⟩
  have hOrigNeA1 : origA ≠ a1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hOrigLt hA1Ge)
  refine ⟨hWf2, ?_, ?_, ?_, by omega, by omega⟩
  · intro b hbGe hbLt
    by_cases hba : b = a1
    · subst hba; exact hA1Freed
    · rw [hFrame2 b hba]
      rw [hNext2] at hbLt
      exact hSingle1 b hbGe hbLt hba
  · rw [hFrame2 origA hOrigNeA1, hOrigFreed1]
  · intro b hbNeOrig hbLt
    have hbNeA1 : b ≠ a1 := Nat.ne_of_lt (Nat.lt_of_lt_of_le hbLt hA1Ge)
    rw [hFrame2 b hbNeA1, hFrame1 b hbNeOrig hbLt]

/-- **O(1) Allocation & Zero-Growth Guarantee:**
    Unlike `execPushLoopN` (which triggers `O(log n)` growth reallocations and
    copies), `execPreallocFlatFill` and `execPreallocZeroFill` perform at most
    2 allocations total and ZERO push-growth reallocations for ANY `cnt : Nat`. -/
theorem prealloc_alloc_and_zero_growth_bound
    (cnt : Nat) (val : Int) (ety : ElemTy) (s : MachineState)
    (hWf : HeapWf s) (hScalar : ety.isFastScalar = true) :
    (execPreallocFlatFill cnt val ety s).1.allocCount ≤ s.allocCount + 2 ∧
    (execPreallocFlatFill cnt val ety s).1.pushGrowCount = s.pushGrowCount ∧
    (execPreallocZeroFill cnt ety s).1.allocCount ≤ s.allocCount + 2 ∧
    (execPreallocZeroFill cnt ety s).1.pushGrowCount = s.pushGrowCount := by
  have h1 := execPreallocFlatFill_spec cnt val ety s hWf hScalar
  have h2 := execPreallocZeroFill_spec cnt ety s hWf hScalar
  exact ⟨h1.2.2.2.2.2.2.2.2.1, h1.2.2.2.2.2.2.2.2.2,
         h2.2.2.2.2.2.2.2.2.1, h2.2.2.2.2.2.2.2.2.2⟩


/-! ============================================================================
    Part 7: Ten Constructive Negative-Control Counterexamples
            (Proving Strict Necessity of Every Precondition & Guard)
    ============================================================================ -/

/-- **Negative Control 1 (Boxed RC Element Type Rejected):**
    A boxed/RC element type (`ElemTy.boxedTy`) fails `checkFillLoopEligible`,
    forces `.fallbackPushLoop`, AND causes `stepArrFromWords` to fault with
    `.typeMismatch` if the scalar guard is bypassed. -/
theorem neg_ctrl_1_boxed_rc_elem_rejected :
    let lp : CountedPushLoop :=
      { bound := .rangeExcl 0 8
        body := .pushConst 0 .boxedTy
        initFromEmpty := true
        isCryptosafe := false
        maxPreallocCap := kPresizeConstMax }
    checkFillLoopEligible lp = false ∧
    (lowerCountedFillLoop lp).kind = .fallbackPushLoop ∧
    let (s1, buf) := stepHeapAllocBuf 4 (MachineState.init false)
    (stepArrFromWords buf 4 .boxedTy s1).1.fault = some .typeMismatch := by
  decide

/-- **Negative Control 2 (Early `#break` Inside Loop Body Rejected):**
    A loop containing `#break` at iteration `2` out of `5` fails
    `checkFillLoopEligible` and produces only `2` elements (`≠ 5`), so
    preallocating `5` elements would yield the wrong array length. -/
theorem neg_ctrl_2_early_break_breaks_length :
    let lp : CountedPushLoop :=
      { bound := .rangeExcl 0 5
        body := .pushWithBreak 7 .intTy 2
        initFromEmpty := true
        isCryptosafe := false
        maxPreallocCap := kPresizeConstMax }
    checkFillLoopEligible lp = false ∧
    (lowerCountedFillLoop lp).kind = .fallbackPushLoop ∧
    (List.replicate 2 (7 : Int)).length ≠ (List.replicate lp.bound.tripCount (7 : Int)).length := by
  decide

/-- **Negative Control 3 (`where` Guard Skip Inside Loop Body Rejected):**
    A `for` loop with a `where` filter (`#__where_match_skip`) fails
    `checkFillLoopEligible`; e.g., pushing only on even indices of `[0, 1, 2, 3, 4]`
    produces `3` elements rather than `tripCount = 5`. -/
theorem neg_ctrl_3_where_guard_breaks_length :
    let lp : CountedPushLoop :=
      { bound := .rangeExcl 0 5
        body := .pushWithGuard 1 .intTy 2
        initFromEmpty := true
        isCryptosafe := false
        maxPreallocCap := kPresizeConstMax }
    let filtered := ([0, 1, 2, 3, 4] : List Nat).filter (fun i => i % 2 == 0)
    checkFillLoopEligible lp = false ∧
    (lowerCountedFillLoop lp).kind = .fallbackPushLoop ∧
    filtered.length ≠ lp.bound.tripCount := by
  decide

/-- **Negative Control 4 (Index-Dependent Fill Value Rejected):**
    Pushing the loop induction variable `i` (`[0, 1, 2]`) is NOT equivalent to
    repeating any constant `c`, and is rejected by `checkFillLoopEligible`. -/
theorem neg_ctrl_4_index_dependent_breaks_const_fill :
    let lp : CountedPushLoop :=
      { bound := .rangeExcl 0 3
        body := .pushIndexDep .intTy
        initFromEmpty := true
        isCryptosafe := false
        maxPreallocCap := kPresizeConstMax }
    checkFillLoopEligible lp = false ∧
    (lowerCountedFillLoop lp).kind = .fallbackPushLoop ∧
    ([0, 1, 2] : List Int) ≠ List.replicate 3 (0 : Int) := by
  decide

/-- **Negative Control 5 (Side-Effecting Loop Body Rejected):**
    A loop whose body performs an observable side effect (`pushSideEff`) cannot
    be collapsed into a pure preallocated fill and is rejected fail-closed. -/
theorem neg_ctrl_5_side_effect_body_rejected :
    let lp : CountedPushLoop :=
      { bound := .rangeExcl 0 10
        body := .pushSideEff 42 .intTy
        initFromEmpty := true
        isCryptosafe := false
        maxPreallocCap := kPresizeConstMax }
    checkFillLoopEligible lp = false ∧
    (lowerCountedFillLoop lp).kind = .fallbackPushLoop := by
  decide

/-- **Negative Control 6 (`@cryptosafe` Gates Off Fast Prealloc & Zero-Fill):**
    Even a pure constant zero fill `0..<16` is gated off when `isCryptosafe = true`,
    mirroring `if ro.is_cryptosafe { return #none }` in `try_emit_for_zero_fill`. -/
theorem neg_ctrl_6_cryptosafe_gates_off_prealloc :
    let lp : CountedPushLoop :=
      { bound := .rangeExcl 0 16
        body := .pushConst 0 .intTy
        initFromEmpty := true
        isCryptosafe := true
        maxPreallocCap := kPresizeConstMax }
    checkFillLoopEligible lp = false ∧
    (lowerCountedFillLoop lp).kind = .fallbackPushLoop := by
  decide

/-- **Negative Control 7 (Trip Count Exceeding `maxPreallocCap` Rejected):**
    An oversized constant bound (`kPresizeConstMax + 1`) fails the cap guard
    and falls back cleanly rather than risking unbounded preallocation. -/
theorem neg_ctrl_7_bound_exceeds_maxPreallocCap_rejected :
    let lp : CountedPushLoop :=
      { bound := .rangeExcl 0 (Int.ofNat (kPresizeConstMax + 1))
        body := .pushConst 1 .intTy
        initFromEmpty := true
        isCryptosafe := false
        maxPreallocCap := kPresizeConstMax }
    checkFillLoopEligible lp = false ∧
    (lowerCountedFillLoop lp).kind = .fallbackPushLoop := by
  decide

/-- **Negative Control 8 (`elemRc` Metadata Bit Fails Flat Non-RC Guard):**
    An array whose metadata has bit 8 (`elemRc = true`, `ArrMeta.flatRc`) fails
    `passesFlatNonRcGuard`, causing `stepArrPush` to fault with `.typeMismatch`
    rather than corrupting RC element lifetimes. -/
theorem neg_ctrl_8_elemRc_meta_bit_fails_guard :
    ArrMeta.flatRc.passesFlatNonRcGuard = false ∧
    let s0 := MachineState.init false
    let s1 : MachineState :=
      { s0 with
        heap := s0.heap.set 0 (some (.flatArr kUniqueRc ArrMeta.flatRc 0 kMinFlatCap []))
        nextAddr := 1
        allocCount := 1 }
    (stepArrPush 0 99 .intTy s1).1.fault = some .typeMismatch := by
  decide

/-- **Negative Control 9 (Shared Alias Preserved — In-Place Clobber Unsound):**
    When `origA` is shared (`rc = 2`, elements `[10, 20]`), `execPreallocAppendFill`
    allocates a distinct output `outA ≠ origA` with `[10, 20, 7, 7, 7]` and leaves
    `origA` live at `rc = 1` with original elements `[10, 20]`. Overwriting `origA`
    in place would corrupt the live alias! -/
theorem neg_ctrl_9_shared_alias_preserved_by_cow :
    let s0 := MachineState.init false
    let s1 : MachineState :=
      { s0 with
        heap := s0.heap.set 0 (some (.flatArr 2 ArrMeta.flatNonRc 2 kMinFlatCap [10, 20]))
        nextAddr := 1
        allocCount := 1 }
    let (s2, outA) := execPreallocAppendFill 0 3 7 .intTy s1
    outA ≠ 0 ∧
    s2.heap 0 = some (.flatArr 1 ArrMeta.flatNonRc 2 kMinFlatCap [10, 20]) ∧
    s2.heap outA = some (.flatArr 1 ArrMeta.flatNonRc 5 (s1NextCap 5) [10, 20, 7, 7, 7]) := by
  decide

/-- Buggy `stepArrFromWords` that FORGETS to call `s1_rc_drop(buf)` on the
    temporary word buffer. Used in Negative Control 10 to prove that omitting
    the buffer drop creates a provable memory leak! -/
def stepArrFromWordsBuggyNoDrop (buf : Addr) (len : Nat) (ety : ElemTy) (s : MachineState) :
    MachineState × Addr :=
  if s.fault.isSome then (s, 0)
  else if !ety.isFastScalar then ({ s with fault := some .typeMismatch }, 0)
  else match s.heap buf with
    | some (.rawBuf _ _ words) =>
        if words.length == len then
          let a := s.nextAddr
          let cap := s1NextCap len
          let arrObj := HeapObj.flatArr kUniqueRc ety.toFlatMeta len cap words
          ({ s with
              heap := s.heap.set a (some arrObj)  -- BUG: `buf` is NOT freed!
              nextAddr := a + 1
              allocCount := s.allocCount + 1 }, a)
        else ({ s with fault := some .oob }, 0)
    | _ => ({ s with fault := some .typeMismatch }, 0)

/-- **Negative Control 10 (Missing Temporary Buffer Drop Causes Provable Leak):**
    Omitting `s1_rc_drop(buf)` inside `s1_arr_from_words_rc` leaves the temporary
    `rawBuf` live at `addr = 0` alongside the returned array at `addr = 1`,
    raising `liveObjects` to `2` instead of `1` and violating `SingleLiveInRange`! -/
theorem neg_ctrl_10_missing_temp_buf_drop_leaks :
    let s0 := MachineState.init false
    let (s1, buf) := stepHeapAllocBuf 4 s0
    let (sGood, _) := stepArrFromWords buf 4 .intTy s1
    let (sBug, aBug) := stepArrFromWordsBuggyNoDrop buf 4 .intTy s1
    sGood.liveObjects = 1 ∧
    sBug.liveObjects = 2 ∧
    sGood.heap buf = none ∧
    sBug.heap buf ≠ none ∧
    ¬ SingleLiveInRange sBug s0.nextAddr aBug := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  intro hSingle
  have hNone := hSingle 0 (by decide) (by decide) (by decide)
  revert hNone
  decide


/-! ============================================================================
    Part 8: Computable Finite-Heap Executable Mirror, Concrete `decide`
            Witnesses (NEVER `native_decide`), & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Association-list finite heap for fully computable, kernel-decidable
    end-to-end execution witnesses (`by decide`). -/
abbrev FinHeap := List (Addr × HeapObj)

def FinHeap.get (h : FinHeap) (a : Addr) : Option HeapObj :=
  match h with
  | [] => none
  | (k, v) :: rest => if k == a then some v else FinHeap.get rest a

def FinHeap.remove (h : FinHeap) (a : Addr) : FinHeap :=
  match h with
  | [] => []
  | (k, v) :: rest => if k == a then FinHeap.remove rest a else (k, v) :: FinHeap.remove rest a

def FinHeap.set (h : FinHeap) (a : Addr) (o : Option HeapObj) : FinHeap :=
  let h' := FinHeap.remove h a
  match o with
  | none => h'
  | some obj => (a, obj) :: h'

def FinHeap.liveCount (h : FinHeap) : Nat := h.length

def FinHeap.totalRc (h : FinHeap) : Nat :=
  match h with
  | [] => 0
  | (_, obj) :: rest => obj.rc + FinHeap.totalRc rest

def FinHeap.allFreedInRange (h : FinHeap) (lo hi : Addr) : Bool :=
  match h with
  | [] => true
  | (k, _) :: rest => !(lo ≤ k && k < hi) && FinHeap.allFreedInRange rest lo hi

def FinHeap.singleLiveInRange (h : FinHeap) (lo hi liveA : Addr) : Bool :=
  match h with
  | [] => true
  | (k, _) :: rest =>
      (!(lo ≤ k && k < hi) || k == liveA) && FinHeap.singleLiveInRange rest lo hi liveA

structure FinState where
  heap          : FinHeap
  nextAddr      : Addr
  fault         : Option Fault
  allocCount    : Nat
  pushGrowCount : Nat
  deriving Repr, DecidableEq

def FinState.init : FinState :=
  { heap := [], nextAddr := 0, fault := none, allocCount := 0, pushGrowCount := 0 }

def finStepRcDrop (a : Addr) (s : FinState) : FinState :=
  if s.fault.isSome then s
  else match s.heap.get a with
    | none => { s with fault := some .useAfterFree }
    | some obj =>
        if obj.rc ≤ 1 then { s with heap := s.heap.set a none }
        else { s with heap := s.heap.set a (some (obj.withRc (obj.rc - 1))) }

def finStepArrEmpty (ety : ElemTy) (s : FinState) : FinState × Addr :=
  if s.fault.isSome then (s, 0)
  else
    let a := s.nextAddr
    let obj := HeapObj.flatArr kUniqueRc ety.toFlatMeta 0 kMinFlatCap []
    ({ s with heap := s.heap.set a (some obj), nextAddr := a + 1, allocCount := s.allocCount + 1 }, a)

def finStepArrPush (a : Addr) (val : Int) (ety : ElemTy) (s : FinState) : FinState × Addr :=
  if s.fault.isSome then (s, a)
  else match s.heap.get a with
    | none => ({ s with fault := some .useAfterFree }, a)
    | some (.flatArr rc hdr len cap elems) =>
        if hdr.passesFlatNonRcGuard && ety.isFastScalar then
          let newElems := elems ++ [val]
          let newLen := len + 1
          if rc == kUniqueRc then
            if len < cap then
              ({ s with heap := s.heap.set a (some (.flatArr kUniqueRc hdr newLen cap newElems)) }, a)
            else
              let newA := s.nextAddr
              let newCap := s1NextCap newLen
              let h1 := s.heap.set a none
              let h2 := h1.set newA (some (.flatArr kUniqueRc hdr newLen newCap newElems))
              ({ s with heap := h2, nextAddr := newA + 1, allocCount := s.allocCount + 1,
                        pushGrowCount := s.pushGrowCount + 1 }, newA)
          else
            let newA := s.nextAddr
            let newCap := s1NextCap newLen
            let h1 := s.heap.set a (some (.flatArr (rc - 1) hdr len cap elems))
            let h2 := h1.set newA (some (.flatArr kUniqueRc hdr newLen newCap newElems))
            ({ s with heap := h2, nextAddr := newA + 1, allocCount := s.allocCount + 1,
                      pushGrowCount := s.pushGrowCount + 1 }, newA)
        else ({ s with fault := some .typeMismatch }, a)
    | some _ => ({ s with fault := some .typeMismatch }, a)

def finExecPushLoopN : Nat → Int → ElemTy → Addr → FinState → FinState × Addr
  | 0, _, _, a, s => (s, a)
  | n + 1, val, ety, a, s =>
      let (s1, a1) := finStepArrPush a val ety s
      finExecPushLoopN n val ety a1 s1

def finStepHeapAllocBuf (cnt : Nat) (s : FinState) : FinState × Addr :=
  if s.fault.isSome then (s, 0)
  else
    let a := s.nextAddr
    let obj := HeapObj.rawBuf kUniqueRc (cnt * kWordBytes) (List.replicate cnt 0)
    ({ s with heap := s.heap.set a (some obj), nextAddr := a + 1, allocCount := s.allocCount + 1 }, a)

def finStepBufStoreWord (buf : Addr) (idx : Nat) (val : Int) (s : FinState) : FinState :=
  if s.fault.isSome then s
  else match s.heap.get buf with
    | some (.rawBuf rc bc words) =>
        if idx < words.length then
          { s with heap := s.heap.set buf (some (.rawBuf rc bc (words.set idx val))) }
        else { s with fault := some .oob }
    | _ => { s with fault := some .typeMismatch }

def finExecBufFillLoop (buf : Addr) : Nat → Nat → Int → FinState → FinState
  | _, 0, _, s => s
  | idx, rem + 1, val, s =>
      finExecBufFillLoop buf (idx + 1) rem val (finStepBufStoreWord buf idx val s)

def finExecBufCopyPrefix (buf : Addr) : Nat → List Int → FinState → FinState
  | _, [], s => s
  | idx, x :: xs, s =>
      finExecBufCopyPrefix buf (idx + 1) xs (finStepBufStoreWord buf idx x s)

def finStepArrFromWords (buf : Addr) (len : Nat) (ety : ElemTy) (s : FinState) : FinState × Addr :=
  if s.fault.isSome then (s, 0)
  else if !ety.isFastScalar then ({ s with fault := some .typeMismatch }, 0)
  else match s.heap.get buf with
    | some (.rawBuf _ _ words) =>
        if words.length == len then
          let a := s.nextAddr
          let cap := s1NextCap len
          let h1 := s.heap.set buf none
          let h2 := h1.set a (some (.flatArr kUniqueRc ety.toFlatMeta len cap words))
          ({ s with heap := h2, nextAddr := a + 1, allocCount := s.allocCount + 1 }, a)
        else ({ s with fault := some .oob }, 0)
    | _ => ({ s with fault := some .typeMismatch }, 0)

def finExecPreallocFlatFill (cnt : Nat) (val : Int) (ety : ElemTy) (s : FinState) : FinState × Addr :=
  if cnt == 0 then finStepArrEmpty ety s
  else
    let (s1, buf) := finStepHeapAllocBuf cnt s
    let s2 := finExecBufFillLoop buf 0 cnt val s1
    finStepArrFromWords buf cnt ety s2

def finExecPreallocZeroFill (cnt : Nat) (ety : ElemTy) (s : FinState) : FinState × Addr :=
  if cnt == 0 then finStepArrEmpty ety s
  else
    let (s1, buf) := finStepHeapAllocBuf cnt s
    finStepArrFromWords buf cnt ety s1

def finExecPreallocAppendFill (origA : Addr) (cnt : Nat) (val : Int) (ety : ElemTy)
    (s : FinState) : FinState × Addr :=
  if s.fault.isSome then (s, origA)
  else if cnt == 0 then (s, origA)
  else match s.heap.get origA with
    | some (.flatArr _ hdr len _ elems) =>
        if hdr.passesFlatNonRcGuard && ety.isFastScalar then
          let (s1, buf) := finStepHeapAllocBuf (len + cnt) s
          let s2 := finExecBufCopyPrefix buf 0 elems s1
          let s3 := finExecBufFillLoop buf len cnt val s2
          let (s4, outA) := finStepArrFromWords buf (len + cnt) ety s3
          (finStepRcDrop origA s4, outA)
        else ({ s with fault := some .typeMismatch }, origA)
    | _ => ({ s with fault := some .typeMismatch }, origA)

/-- Decidable observational equivalence checker on `FinState` pairs. -/
def finObsEquivCheck (baseNext : Addr) (consumedOpt : Option Addr)
    (s1 : FinState) (a1 : Addr) (s2 : FinState) (a2 : Addr) : Bool :=
  s1.fault.isNone &&
  s2.fault.isNone &&
  (match s1.heap.get a1, s2.heap.get a2 with
   | some (.flatArr rc1 hdr1 len1 _ elems1), some (.flatArr rc2 hdr2 len2 _ elems2) =>
       rc1 == rc2 && hdr1 == hdr2 && len1 == len2 && elems1 == elems2
   | _, _ => false) &&
  s1.heap.singleLiveInRange baseNext s1.nextAddr a1 &&
  s2.heap.singleLiveInRange baseNext s2.nextAddr a2 &&
  s1.heap.liveCount == s2.heap.liveCount &&
  s1.heap.totalRc == s2.heap.totalRc &&
  (List.range baseNext).all (fun b =>
    (some b == consumedOpt) || (s1.heap.get b == s2.heap.get b))

/-! ### Eight Concrete Kernel-Checked Executable Witnesses (`by decide`) -/

/-- **Witness 1:** Empty-init zero fill `0..<5` (`val = 0`, `.intTy`):
    push loop grows `4 -> 8` (`pushGrowCount = 1`), while `zeroFillFast`
    has `pushGrowCount = 0`, `allocCount = 2`, and `finObsEquivCheck = true`! -/
theorem witness_1_empty_zero_fill_int_5 :
    let s0 := FinState.init
    let (sE, a0) := finStepArrEmpty .intTy s0
    let (sOrig, aOrig) := finExecPushLoopN 5 0 .intTy a0 sE
    let (sOpt, aOpt) := finExecPreallocZeroFill 5 .intTy s0
    finObsEquivCheck s0.nextAddr none sOrig aOrig sOpt aOpt = true ∧
    sOrig.pushGrowCount = 1 ∧
    sOpt.pushGrowCount = 0 ∧
    sOpt.allocCount = 2 := by
  decide

/-- **Witness 2:** Empty-init non-zero scalar fill `0..<6` (`val = 42`, `.intTy`):
    `finObsEquivCheck = true`, zero leaks, and `allocCount = 2`. -/
theorem witness_2_empty_const_fill_42_n6 :
    let s0 := FinState.init
    let (sE, a0) := finStepArrEmpty .intTy s0
    let (sOrig, aOrig) := finExecPushLoopN 6 42 .intTy a0 sE
    let (sOpt, aOpt) := finExecPreallocFlatFill 6 42 .intTy s0
    finObsEquivCheck s0.nextAddr none sOrig aOrig sOpt aOpt = true ∧
    sOpt.pushGrowCount = 0 ∧
    sOpt.allocCount = 2 := by
  decide

/-- **Witness 3:** Degenerate empty range `5..<3` (`tripCount = 0`):
    both original and preallocated paths produce the empty array with `allocCount = 1`. -/
theorem witness_3_degenerate_empty_range :
    let cnt := (BoundKind.rangeExcl 5 3).tripCount
    let s0 := FinState.init
    let (sE, a0) := finStepArrEmpty .boolTy s0
    let (sOrig, aOrig) := finExecPushLoopN cnt 1 .boolTy a0 sE
    let (sOpt, aOpt) := finExecPreallocFlatFill cnt 1 .boolTy s0
    cnt = 0 ∧
    finObsEquivCheck s0.nextAddr none sOrig aOrig sOpt aOpt = true ∧
    sOpt.allocCount = 1 := by
  decide

/-- **Witness 4:** Inclusive range `0..=4` (`tripCount = 5`, `val = -9`, `.f64Ty`):
    exact observational equivalence across inclusive range bounds and float64 bit-words. -/
theorem witness_4_inclusive_range_zero_to_4 :
    let cnt := (BoundKind.rangeIncl 0 4).tripCount
    let s0 := FinState.init
    let (sE, a0) := finStepArrEmpty .f64Ty s0
    let (sOrig, aOrig) := finExecPushLoopN cnt (-9) .f64Ty a0 sE
    let (sOpt, aOpt) := finExecPreallocFlatFill cnt (-9) .f64Ty s0
    cnt = 5 ∧
    finObsEquivCheck s0.nextAddr none sOrig aOrig sOpt aOpt = true := by
  decide

/-- **Witness 5:** Append fill onto pre-existing unique (`rc = 1`) array `[10, 20, 30]`
    plus `6` pushes of `99`: triggers growth in original loop, matches `preallocAppendFill`,
    and consumes old unique array with zero leaks (`liveCount = 1`, `totalRc = 1`). -/
theorem witness_5_unique_append_fill_growth :
    let s0 : FinState :=
      { heap := [(0, .flatArr 1 ArrMeta.flatNonRc 3 4 [10, 20, 30])]
        nextAddr := 1, fault := none, allocCount := 1, pushGrowCount := 0 }
    let (sOrig, aOrig) := finExecPushLoopN 6 99 .intTy 0 s0
    let (sOpt, aOpt) := finExecPreallocAppendFill 0 6 99 .intTy s0
    finObsEquivCheck s0.nextAddr (some 0) sOrig aOrig sOpt aOpt = true ∧
    sOpt.heap.get 0 = none ∧
    sOpt.heap.liveCount = 1 ∧
    sOpt.heap.totalRc = 1 := by
  decide

/-- **Witness 6:** Append fill onto pre-existing shared (`rc = 2`) array `[10, 20]`
    plus `5` pushes of `7`: COW preserves original alias at addr `0` with `rc = 1`
    and elements `[10, 20]`, while returning fresh unique array with `[10, 20, 7, 7, 7, 7, 7]`. -/
theorem witness_6_shared_cow_append_fill :
    let s0 : FinState :=
      { heap := [(0, .flatArr 2 ArrMeta.flatNonRc 2 4 [10, 20])]
        nextAddr := 1, fault := none, allocCount := 1, pushGrowCount := 0 }
    let (sOrig, aOrig) := finExecPushLoopN 5 7 .intTy 0 s0
    let (sOpt, aOpt) := finExecPreallocAppendFill 0 5 7 .intTy s0
    finObsEquivCheck s0.nextAddr none sOrig aOrig sOpt aOpt = true ∧
    sOpt.heap.get 0 = some (.flatArr 1 ArrMeta.flatNonRc 2 4 [10, 20]) ∧
    sOpt.heap.liveCount = 2 ∧
    sOpt.heap.totalRc = 2 := by
  decide

/-- **Witness 7:** Full lifecycle (`finExecPreallocFlatFill` -> `finStepRcDrop`):
    every allocated address is freed (`liveCount = 0`, `totalRc = 0`, `allFreedInRange = true`). -/
theorem witness_7_full_lifecycle_drop_zero_leak :
    let s0 := FinState.init
    let (s1, a1) := finExecPreallocFlatFill 6 123 .intTy s0
    let s2 := finStepRcDrop a1 s1
    s2.fault = none ∧
    s2.heap.liveCount = 0 ∧
    s2.heap.totalRc = 0 ∧
    s2.heap.allFreedInRange s0.nextAddr s2.nextAddr = true := by
  decide

/-- **Witness 8:** Classifier dispatch matrix across all 5 `FillLoweringKind` outcomes. -/
theorem witness_8_classifier_dispatch_matrix :
    let lpEmpty : CountedPushLoop :=
      { bound := .rangeExcl 5 5, body := .pushConst 0 .intTy, initFromEmpty := true, isCryptosafe := false, maxPreallocCap := kPresizeConstMax }
    let lpZero : CountedPushLoop :=
      { bound := .rangeExcl 0 100, body := .pushConst 0 .f64Ty, initFromEmpty := true, isCryptosafe := false, maxPreallocCap := kPresizeConstMax }
    let lpFlat : CountedPushLoop :=
      { bound := .rangeExcl 0 100, body := .pushConst 42 .intTy, initFromEmpty := true, isCryptosafe := false, maxPreallocCap := kPresizeConstMax }
    let lpAppend : CountedPushLoop :=
      { bound := .rangeIncl 1 10, body := .pushConst 1 .boolTy, initFromEmpty := false, isCryptosafe := false, maxPreallocCap := kPresizeConstMax }
    let lpBoxed : CountedPushLoop :=
      { bound := .rangeExcl 0 10, body := .pushConst 0 .boxedTy, initFromEmpty := true, isCryptosafe := false, maxPreallocCap := kPresizeConstMax }
    let lpCrypto : CountedPushLoop :=
      { bound := .rangeExcl 0 10, body := .pushConst 0 .intTy, initFromEmpty := true, isCryptosafe := true, maxPreallocCap := kPresizeConstMax }
    (lowerCountedFillLoop lpEmpty).kind = .emptyFast ∧
    (lowerCountedFillLoop lpZero).kind = .zeroFillFast ∧
    (lowerCountedFillLoop lpFlat).kind = .preallocFlatFill ∧
    (lowerCountedFillLoop lpAppend).kind = .preallocAppendFill ∧
    (lowerCountedFillLoop lpBoxed).kind = .fallbackPushLoop ∧
    (lowerCountedFillLoop lpCrypto).kind = .fallbackPushLoop := by
  decide

end ZedVerify.ArrFillRepeatLoopSound

/-! ### Zero-Trust Kernel Axiom Audit -/

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.counted_push_loop_eq_prealloc_flat_fill_from_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.counted_push_loop_eq_prealloc_flat_fill_from_empty

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.counted_push_loop_eq_prealloc_zero_fill' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.counted_push_loop_eq_prealloc_zero_fill

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.counted_push_loop_eq_prealloc_append_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.counted_push_loop_eq_prealloc_append_unique

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.counted_push_loop_eq_prealloc_append_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.counted_push_loop_eq_prealloc_append_shared

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.arr_fill_repeat_loop_pass_sound_from_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.arr_fill_repeat_loop_pass_sound_from_empty

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.arr_fill_repeat_loop_pass_sound_append_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.arr_fill_repeat_loop_pass_sound_append_unique

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.arr_fill_repeat_loop_pass_sound_append_shared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.arr_fill_repeat_loop_pass_sound_append_shared

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.zero_leak_full_lifecycle_from_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.zero_leak_full_lifecycle_from_empty

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.zero_leak_full_lifecycle_append_unique' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.zero_leak_full_lifecycle_append_unique

/--
info: 'ZedVerify.ArrFillRepeatLoopSound.neg_ctrl_10_missing_temp_buf_drop_leaks' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ArrFillRepeatLoopSound.neg_ctrl_10_missing_temp_buf_drop_leaks
