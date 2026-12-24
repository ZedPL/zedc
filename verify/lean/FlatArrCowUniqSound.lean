/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Perceus rc==1 Flat-Array Copy-on-Write (.set / .push) Refinement,
  Zero Aliasing, Zero UAF, and Exact Live-Object Count Conservation

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/FlatArrCowUniqSound.lean

  Complete zero-trust, zero-import formal proofs covering Perceus flat-array
  copy-on-write uniqueness semantics plus explicit fail-closed negative-control
  counterexample theorems:

    Part 1 — Concrete Perceus Flat-Array Heap, RC & Live-Object Invariants
      - Positive:
          * `emptyState_wellFormed`
          * `wellFormed_no_uaf`
          * `wellFormed_no_leaks`
          * `wellFormed_all_dropped_zero_live`
          * `wellFormed_rc1_unique_owner`

    Part 2 — Preservation of `WellFormed` Across All Flat-Array CoW Operations
      - Positive:
          * `opDrop_preserves_wellFormed`
          * `opAlloc_preserves_wellFormed`
          * `opDup_preserves_wellFormed`
          * `cowUpdate_preserves_wellFormed`
          * `opSet_preserves_wellFormed`
          * `opPush_preserves_wellFormed`
          * `step_preserves_wellFormed`
          * `exec_preserves_wellFormed`

    Part 3 — Refinement of Pure Persistent Immutable Array Semantics
      - Positive:
          * `read_refines_pure`
          * `absEnv_opDrop`
          * `absEnv_opAlloc`
          * `absEnv_opDup`
          * `absEnv_cowUpdate`
          * `absEnv_opSet`
          * `absEnv_opPush`
          * `step_refines_pure`
          * `exec_refines_pure`

    Part 4 — Zero-Aliasing Isolation, In-Place Fast Paths & Live-Object Conservation
      - Positive:
          * `cow_set_preserves_other_slot`
          * `cow_push_preserves_other_slot`
          * `rc1_set_inplace_zero_alloc`
          * `rc1_push_inplace_zero_new_obj`
          * `rc1_push_spare_cap_preserves_cap`
          * `rc_gt1_set_deep_copies`
          * `rc_gt1_push_deep_copies`
          * `dropAll_conserves_zero_live`

    Part 5 — Fail-Closed Negative Controls
      - Negative Controls:
          * `neg_unsafe_set_rc2_corrupts_alias`
          * `neg_unsafe_push_rc2_corrupts_alias`
          * `neg_unsafe_free_rc2_causes_uaf`
          * `neg_cow_without_rc_dec_leaks_live_count`

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/FlatArrCowUniqSound.lean
-/

namespace ZedVerify.FlatArrCowUniqSound

/-! ============================================================================
    Part 1: Concrete Perceus Flat-Array Heap, RC & Live-Object Invariants
    ============================================================================ -/

/-- A heap-allocated flat array object with Perceus reference count `rc`,
    allocated element capacity `cap`, and contiguous element buffer `elems`. -/
structure FlatArrObj where
  rc : Nat
  cap : Nat
  elems : List Int
  deriving DecidableEq, Repr

/-- Total map from heap address to optional live flat-array object. -/
abbrev Heap := Nat → Option FlatArrObj

/-- Finite root environment mapping variable slots to optional heap pointers. -/
abbrev Env := List (Option Nat)

/-- Pure persistent reference environment mapping variable slots to immutable arrays. -/
abbrev PureEnv := List (Option (List Int))

/-- Concrete Perceus flat-array machine state with runtime `live_objects()` counter. -/
structure LiveState where
  heap : Heap
  env : Env
  nextId : Nat
  liveCount : Nat

/-- Pointwise heap update at address `p`. -/
def heapUpdate (h : Heap) (p : Nat) (v : Option FlatArrObj) : Heap :=
  fun q => if q = p then v else h q

/-- Look up variable slot `x` in an option-list environment. -/
def slotGet {α : Type} : List (Option α) → Nat → Option α
  | [], _ => none
  | v :: _, 0 => v
  | _ :: xs, n + 1 => slotGet xs n

/-- Update variable slot `x` in an option-list environment (no-op if out of bounds). -/
def slotSet {α : Type} : List (Option α) → Nat → Option α → List (Option α)
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | y :: xs, n + 1, v => y :: slotSet xs n v

/-- Indicator `1` if `o = some p`, else `0`. -/
def optEq (o : Option Nat) (p : Nat) : Nat :=
  if o = some p then 1 else 0

/-- Number of root references to heap pointer `p` across `env`. -/
def rootRefs : Env → Nat → Nat
  | [], _ => 0
  | o :: xs, p => optEq o p + rootRefs xs p

/-- Indicator `1` if heap address `q` currently holds a live object, else `0`. -/
def isLive (h : Heap) (q : Nat) : Nat :=
  match h q with
  | none => 0
  | some _ => 1

/-- Exact count of live heap objects at addresses `q < limit`. -/
def countLive (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => countLive h n + isLive h n

/-- Every allocated object address is strictly below `nextId`. -/
def HeapBounded (h : Heap) (nextId : Nat) : Prop :=
  ∀ q, nextId ≤ q → h q = none

/-- Every live flat array's element length fits within its allocated capacity. -/
def CapValid (h : Heap) : Prop :=
  ∀ p obj, h p = some obj → obj.elems.length ≤ obj.cap

/-- Exact Perceus reference-counting invariant:
    - freed/unallocated cells have `0` root references (zero UAF),
    - live cells have `rc == rootRefs` and `rc > 0` (zero leaks, exact uniqueness). -/
def RcExact (s : LiveState) : Prop :=
  ∀ p, match s.heap p with
    | none => rootRefs s.env p = 0
    | some obj => obj.rc = rootRefs s.env p ∧ obj.rc > 0

/-- Full well-formedness invariant of the Perceus flat-array machine. -/
structure WellFormed (s : LiveState) : Prop where
  bounded : HeapBounded s.heap s.nextId
  capValid : CapValid s.heap
  rcExact : RcExact s
  liveExact : s.liveCount = countLive s.heap s.nextId

/-- Initial quiescent machine state with `n` empty root slots and `0` live objects. -/
def emptyState (n : Nat) : LiveState :=
  { heap := fun _ => none
    env := List.replicate n none
    nextId := 0
    liveCount := 0 }

/-! ### Basic Helper Lemmas on `heapUpdate`, `slotGet`, `slotSet`, `rootRefs`, `countLive` -/

theorem heapUpdate_same (h : Heap) (p : Nat) (v : Option FlatArrObj) :
    heapUpdate h p v p = v := by
  simp [heapUpdate]

theorem heapUpdate_ne (h : Heap) (p q : Nat) (v : Option FlatArrObj) (hne : q ≠ p) :
    heapUpdate h p v q = h q := by
  simp [heapUpdate, hne]

theorem slotSet_length {α : Type} (env : List (Option α)) (x : Nat) (v : Option α) :
    (slotSet env x v).length = env.length := by
  induction env generalizing x with
  | nil => simp [slotSet]
  | cons y ys ih =>
    cases x with
    | zero => simp [slotSet]
    | succ n => simp [slotSet, ih]

theorem slotGet_ge_len {α : Type} (env : List (Option α)) (x : Nat) (h : env.length ≤ x) :
    slotGet env x = none := by
  induction env generalizing x with
  | nil => simp [slotGet]
  | cons y ys ih =>
    cases x with
    | zero => simp at h
    | succ n =>
      simp only [List.length_cons] at h
      exact ih n (by omega)

theorem slotGet_some_lt {α : Type} (env : List (Option α)) (x : Nat) (v : α)
    (h : slotGet env x = some v) : x < env.length := by
  match Nat.lt_or_ge x env.length with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    rw [slotGet_ge_len env x hge] at h
    contradiction

theorem heap_some_lt (h : Heap) (nextId p : Nat) (obj : FlatArrObj)
    (hb : HeapBounded h nextId) (hp : h p = some obj) : p < nextId := by
  match Nat.lt_or_ge p nextId with
  | Or.inl hlt => exact hlt
  | Or.inr hge =>
    rw [hb p hge] at hp
    contradiction

theorem slotSet_ge_len {α : Type} (env : List (Option α)) (x : Nat) (v : Option α)
    (h : env.length ≤ x) :
    slotSet env x v = env := by
  induction env generalizing x with
  | nil => simp [slotSet]
  | cons y ys ih =>
    cases x with
    | zero => simp at h
    | succ n =>
      simp only [List.length_cons] at h
      simp [slotSet, ih n (by omega)]

theorem slotGet_slotSet_same {α : Type} (env : List (Option α)) (x : Nat) (v : Option α)
    (hx : x < env.length) :
    slotGet (slotSet env x v) x = v := by
  induction env generalizing x with
  | nil => simp at hx
  | cons y ys ih =>
    cases x with
    | zero => simp [slotSet, slotGet]
    | succ n =>
      simp only [List.length_cons] at hx
      simp [slotSet, slotGet, ih n (by omega)]

theorem slotGet_slotSet_ne {α : Type} (env : List (Option α)) (x y : Nat) (v : Option α)
    (hne : y ≠ x) :
    slotGet (slotSet env x v) y = slotGet env y := by
  induction env generalizing x y with
  | nil => simp [slotSet, slotGet]
  | cons a ys ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ m => simp [slotSet, slotGet]
    | succ n =>
      cases y with
      | zero => simp [slotSet, slotGet]
      | succ m =>
        simp [slotSet, slotGet]
        exact ih n m (by omega)

theorem slotSet_slotSet_same {α : Type} (env : List (Option α)) (x : Nat) (v1 v2 : Option α) :
    slotSet (slotSet env x v1) x v2 = slotSet env x v2 := by
  induction env generalizing x with
  | nil => simp [slotSet]
  | cons a ys ih =>
    cases x with
    | zero => simp [slotSet]
    | succ n => simp [slotSet, ih]

theorem optEq_same (p : Nat) : optEq (some p) p = 1 := by
  simp [optEq]

theorem optEq_none (p : Nat) : optEq none p = 0 := by
  simp [optEq]

theorem optEq_ne {p q : Nat} (hne : p ≠ q) : optEq (some p) q = 0 := by
  simp [optEq, hne]

theorem rootRefs_replicate_none (n p : Nat) :
    rootRefs (List.replicate n none) p = 0 := by
  induction n with
  | zero => rfl
  | succ k ih => simp [List.replicate_succ, rootRefs, optEq, ih]

theorem rootRefs_pos_of_slotGet (env : Env) (x p : Nat) (h : slotGet env x = some p) :
    rootRefs env p > 0 := by
  induction env generalizing x with
  | nil => simp [slotGet] at h
  | cons o xs ih =>
    cases x with
    | zero =>
      simp only [slotGet] at h
      subst h
      simp [rootRefs, optEq]
      omega
    | succ n =>
      simp only [slotGet] at h
      have hpos := ih n h
      simp only [rootRefs]
      omega

theorem exists_slot_of_rootRefs_pos (env : Env) (p : Nat) (h : rootRefs env p > 0) :
    ∃ x, x < env.length ∧ slotGet env x = some p := by
  induction env with
  | nil => simp [rootRefs] at h
  | cons o xs ih =>
    simp only [rootRefs] at h
    by_cases ho : o = some p
    · exact ⟨0, by simp, by simp [slotGet, ho]⟩
    · have hopt : optEq o p = 0 := by simp [optEq, ho]
      have hxs : rootRefs xs p > 0 := by omega
      rcases ih hxs with ⟨x, hlt, hget⟩
      exact ⟨x + 1, by simp; omega, by simp [slotGet, hget]⟩

theorem rootRefs_slotSet_add (env : Env) (x : Nat) (v : Option Nat) (p : Nat)
    (hx : x < env.length) :
    rootRefs (slotSet env x v) p + optEq (slotGet env x) p = rootRefs env p + optEq v p := by
  induction env generalizing x with
  | nil => simp at hx
  | cons o xs ih =>
    cases x with
    | zero =>
      simp [slotSet, slotGet, rootRefs]
      omega
    | succ n =>
      simp only [List.length_cons] at hx
      have hrec := ih n (by omega)
      simp only [slotSet, slotGet, rootRefs]
      omega

theorem rootRefs_unique_slot (env : Env) (x y p : Nat)
    (hx : slotGet env x = some p) (hy : slotGet env y = some p) (hne : x ≠ y) :
    rootRefs env p ≥ 2 := by
  induction env generalizing x y with
  | nil => simp [slotGet] at hx
  | cons o xs ih =>
    cases x with
    | zero =>
      cases y with
      | zero => exact absurd rfl hne
      | succ m =>
        simp only [slotGet] at hx hy
        subst hx
        have hpos := rootRefs_pos_of_slotGet xs m p hy
        simp only [rootRefs, optEq_same]
        omega
    | succ n =>
      cases y with
      | zero =>
        simp only [slotGet] at hx hy
        subst hy
        have hpos := rootRefs_pos_of_slotGet xs n p hx
        simp only [rootRefs, optEq_same]
        omega
      | succ m =>
        simp only [slotGet] at hx hy
        have hge := ih n m hx hy (by omega)
        simp only [rootRefs]
        omega

theorem countLive_congr (h1 h2 : Heap) (n : Nat) (heq : ∀ q, q < n → isLive h1 q = isLive h2 q) :
    countLive h1 n = countLive h2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp only [countLive]
    rw [ih (fun q hq => heq q (by omega)), heq k (by omega)]

theorem countLive_update_lt (h : Heap) (n p : Nat) (v : Option FlatArrObj) (hp : p < n) :
    countLive (heapUpdate h p v) n + isLive h p =
      countLive h n + isLive (heapUpdate h p v) p := by
  induction n with
  | zero => omega
  | succ k ih =>
    simp only [countLive]
    by_cases hpk : p = k
    · subst hpk
      have hcongr : countLive (heapUpdate h p v) p = countLive h p := by
        apply countLive_congr
        intro q hq
        simp [isLive, heapUpdate_ne h p q v (by omega)]
      rw [hcongr]
      omega
    · have hlt : p < k := by omega
      have hrec := ih hlt
      have hk : isLive (heapUpdate h p v) k = isLive h k := by
        simp [isLive, heapUpdate_ne h p k v (by omega)]
      rw [hk]
      omega

theorem countLive_update_ge (h : Heap) (n p : Nat) (v : Option FlatArrObj) (hp : n ≤ p) :
    countLive (heapUpdate h p v) n = countLive h n := by
  apply countLive_congr
  intro q hq
  simp [isLive, heapUpdate_ne h p q v (by omega)]

theorem countLive_eq_zero_iff (h : Heap) (n : Nat) :
    countLive h n = 0 ↔ ∀ q, q < n → h q = none := by
  induction n with
  | zero =>
    constructor
    · intro _ q hq; omega
    · intro _; rfl
  | succ k ih =>
    simp only [countLive]
    constructor
    · intro hsum q hq
      have h1 : countLive h k = 0 := by omega
      have h2 : isLive h k = 0 := by omega
      by_cases hqk : q = k
      · subst hqk
        unfold isLive at h2
        cases hq_val : h q with
        | none => rfl
        | some _ => simp [hq_val] at h2
      · exact (ih.mp h1) q (by omega)
    · intro hall
      have h1 : countLive h k = 0 := ih.mpr (fun q hq => hall q (by omega))
      have h2 : isLive h k = 0 := by simp [isLive, hall k (by omega)]
      omega

/-! ### Part 1 Main Theorems -/

/-- Theorem 1: The empty state with `n` root slots is well-formed with `liveCount = 0`. -/
theorem emptyState_wellFormed (n : Nat) : WellFormed (emptyState n) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro q _; rfl
  · intro p obj h; simp [emptyState] at h
  · intro p
    simp [emptyState, rootRefs_replicate_none]
  · rfl

/-- Theorem 2 (Zero Use-After-Free): Every root pointer in a well-formed state
    resolves to a live flat-array object with `rc > 0`. -/
theorem wellFormed_no_uaf (s : LiveState) (hwf : WellFormed s) (x p : Nat)
    (hget : slotGet s.env x = some p) :
    ∃ obj, s.heap p = some obj ∧ obj.rc > 0 := by
  have hrc := hwf.rcExact p
  cases hp : s.heap p with
  | none =>
    simp only [hp] at hrc
    have hpos := rootRefs_pos_of_slotGet s.env x p hget
    omega
  | some obj =>
    simp only [hp] at hrc
    exact ⟨obj, rfl, hrc.2⟩

/-- Theorem 3 (Zero Memory Leaks): Every live flat-array object in a well-formed
    state is referenced by at least one root slot. -/
theorem wellFormed_no_leaks (s : LiveState) (hwf : WellFormed s) (p : Nat) (obj : FlatArrObj)
    (hp : s.heap p = some obj) :
    ∃ x, x < s.env.length ∧ slotGet s.env x = some p := by
  have hrc := hwf.rcExact p
  simp only [hp] at hrc
  have hpos : rootRefs s.env p > 0 := by omega
  exact exists_slot_of_rootRefs_pos s.env p hpos

/-- Theorem 4 (Exact Live-Object Count Conservation at Quiescence):
    When all root slots are `none` in a well-formed state, `liveCount = 0`
    and every heap address is freed. -/
theorem wellFormed_all_dropped_zero_live (s : LiveState) (hwf : WellFormed s)
    (hnone : ∀ x, slotGet s.env x = none) :
    s.liveCount = 0 ∧ ∀ p, s.heap p = none := by
  have hall : ∀ p, s.heap p = none := by
    intro p
    cases hp : s.heap p with
    | none => rfl
    | some obj =>
      rcases wellFormed_no_leaks s hwf p obj hp with ⟨x, _, hget⟩
      rw [hnone x] at hget
      contradiction
  have hcl : countLive s.heap s.nextId = 0 :=
    (countLive_eq_zero_iff s.heap s.nextId).mpr (fun q _ => hall q)
  exact ⟨by rw [hwf.liveExact, hcl], hall⟩

/-- Theorem 5 (Perceus Uniqueness / Zero-Aliasing Lemma):
    If slot `x` points to `p` and `p` has `rc == 1`, then NO other slot `y ≠ x`
    can alias `p`. This is the exact soundness precondition for in-place mutation. -/
theorem wellFormed_rc1_unique_owner (s : LiveState) (hwf : WellFormed s)
    (x y p : Nat) (obj : FlatArrObj)
    (hx : slotGet s.env x = some p)
    (hp : s.heap p = some obj)
    (hrc1 : obj.rc = 1)
    (hne : y ≠ x) :
    slotGet s.env y ≠ some p := by
  intro hy
  have hge := rootRefs_unique_slot s.env x y p hx hy (Ne.symm hne)
  have hrc := hwf.rcExact p
  simp only [hp] at hrc
  omega

/-! ============================================================================
    Part 2: Concrete Perceus Flat-Array CoW Operations & WellFormed Preservation
    ============================================================================ -/

/-- Amortized flat-array capacity growth: keeps existing capacity if `need ≤ cap`,
    otherwise doubles capacity (minimum 4) ensuring `need ≤ growCap cap need`. -/
def growCap (cap need : Nat) : Nat :=
  if need ≤ cap then cap else max need (max 4 (cap * 2))

theorem growCap_ge_need (cap need : Nat) : need ≤ growCap cap need := by
  unfold growCap
  split <;> omega

theorem growCap_spare_eq (cap need : Nat) (h : need ≤ cap) : growCap cap need = cap := by
  simp [growCap, h]

/-- Read element `i` from the flat array in slot `x`. -/
def opRead (s : LiveState) (x i : Nat) : Option Int :=
  match slotGet s.env x with
  | none => none
  | some p =>
    match s.heap p with
    | none => none
    | some obj => obj.elems[i]?

/-- Perceus `drop` on root slot `x`:
    - if `rc == 1`, frees the heap object and decrements `liveCount`,
    - if `rc > 1`, decrements `rc` in place and preserves `liveCount`. -/
def opDrop (s : LiveState) (x : Nat) : LiveState :=
  match slotGet s.env x with
  | none => s
  | some p =>
    let env' := slotSet s.env x none
    match s.heap p with
    | none => { s with env := env' }
    | some obj =>
      if obj.rc = 1 then
        { heap := heapUpdate s.heap p none
          env := env'
          nextId := s.nextId
          liveCount := s.liveCount - 1 }
      else
        { heap := heapUpdate s.heap p (some { obj with rc := obj.rc - 1 })
          env := env'
          nextId := s.nextId
          liveCount := s.liveCount }

/-- Perceus `alloc` into slot `dst`: drops any prior value in `dst`, then allocates
    a fresh unique (`rc = 1`) flat-array object and increments `liveCount`. -/
def opAlloc (s : LiveState) (dst : Nat) (elems : List Int) : LiveState :=
  if dst < s.env.length then
    let s1 := opDrop s dst
    let q := s1.nextId
    let obj : FlatArrObj := { rc := 1, cap := max 4 elems.length, elems := elems }
    { heap := heapUpdate s1.heap q (some obj)
      env := slotSet s1.env dst (some q)
      nextId := s1.nextId + 1
      liveCount := s1.liveCount + 1 }
  else
    s

/-- Perceus `dup` from `src` into `dst`: shares the underlying flat-array pointer
    by incrementing `rc` by 1 (zero copies, zero live-object change). -/
def opDup (s : LiveState) (src dst : Nat) : LiveState :=
  if dst < s.env.length then
    if src = dst then
      s
    else
      let s1 := opDrop s dst
      match slotGet s1.env src with
      | none => s1
      | some p =>
        match s1.heap p with
        | none => s1
        | some obj =>
          { heap := heapUpdate s1.heap p (some { obj with rc := obj.rc + 1 })
            env := slotSet s1.env dst (some p)
            nextId := s1.nextId
            liveCount := s1.liveCount }
  else
    s

/-- Generic Perceus Copy-on-Write flat-array update on slot `x`:
    - If `obj.rc = 1` (unique owner): mutates `obj` **in-place** at `p`
      (zero new object allocation, `nextId` and `liveCount` unchanged).
    - If `obj.rc > 1` (shared owner): deep-copies updated buffer into fresh
      address `q := s.nextId` with `rc = 1`, decrements `obj.rc` at `p`,
      rebinds `x := some q`, and increments `nextId` and `liveCount`. -/
def cowUpdate (s : LiveState) (x : Nat) (f : List Int → List Int)
    (nextCap : Nat → Nat → Nat) : LiveState :=
  match slotGet s.env x with
  | none => s
  | some p =>
    match s.heap p with
    | none => s
    | some obj =>
      let elems' := f obj.elems
      let cap' := nextCap obj.cap elems'.length
      if obj.rc = 1 then
        { heap := heapUpdate s.heap p (some { rc := 1, cap := cap', elems := elems' })
          env := s.env
          nextId := s.nextId
          liveCount := s.liveCount }
      else
        let q := s.nextId
        let heap1 := heapUpdate s.heap p (some { obj with rc := obj.rc - 1 })
        let heap2 := heapUpdate heap1 q (some { rc := 1, cap := cap', elems := elems' })
        { heap := heap2
          env := slotSet s.env x (some q)
          nextId := s.nextId + 1
          liveCount := s.liveCount + 1 }

/-- Perceus CoW `.set(i, v)` on flat-array slot `x`. -/
def opSet (s : LiveState) (x i : Nat) (v : Int) : LiveState :=
  cowUpdate s x (fun xs => xs.set i v) (fun cap _ => cap)

/-- Perceus CoW `.push(v)` on flat-array slot `x`. -/
def opPush (s : LiveState) (x : Nat) (v : Int) : LiveState :=
  cowUpdate s x (fun xs => xs ++ [v]) growCap

/-- Instruction set for flat-array Perceus CoW programs. -/
inductive Instr where
  | alloc (dst : Nat) (elems : List Int)
  | dup (src dst : Nat)
  | drop (x : Nat)
  | set (x i : Nat) (v : Int)
  | push (x : Nat) (v : Int)
  deriving DecidableEq, Repr

/-- Single-step concrete Perceus execution. -/
def step (s : LiveState) : Instr → LiveState
  | .alloc dst elems => opAlloc s dst elems
  | .dup src dst => opDup s src dst
  | .drop x => opDrop s x
  | .set x i v => opSet s x i v
  | .push x v => opPush s x v

/-- Multi-step concrete Perceus execution. -/
def exec (s : LiveState) : List Instr → LiveState
  | [] => s
  | ins :: rest => exec (step s ins) rest

/-! ### Preservation Lemmas for `opDrop`, `opAlloc`, `opDup`, `cowUpdate` -/

theorem opDrop_env_len (s : LiveState) (x : Nat) :
    (opDrop s x).env.length = s.env.length := by
  unfold opDrop
  cases hget : slotGet s.env x with
  | none => rfl
  | some p =>
    dsimp only
    cases hp : s.heap p with
    | none => simp [slotSet_length]
    | some obj =>
      dsimp only
      by_cases hrc : obj.rc = 1 <;> simp [hrc, slotSet_length]

theorem opDrop_slotGet_same (s : LiveState) (x : Nat) :
    slotGet (opDrop s x).env x = none := by
  unfold opDrop
  cases hget : slotGet s.env x with
  | none => exact hget
  | some p =>
    have hx : x < s.env.length := slotGet_some_lt s.env x p hget
    dsimp only
    cases hp : s.heap p with
    | none => simp [slotGet_slotSet_same s.env x none hx]
    | some obj =>
      dsimp only
      by_cases hrc : obj.rc = 1 <;> simp [hrc, slotGet_slotSet_same s.env x none hx]

theorem opDrop_slotGet_ne (s : LiveState) (x y : Nat) (hne : y ≠ x) :
    slotGet (opDrop s x).env y = slotGet s.env y := by
  unfold opDrop
  cases hget : slotGet s.env x with
  | none => rfl
  | some p =>
    dsimp only
    cases hp : s.heap p with
    | none => exact slotGet_slotSet_ne s.env x y none hne
    | some obj =>
      dsimp only
      by_cases hrc : obj.rc = 1 <;> simp [hrc, slotGet_slotSet_ne s.env x y none hne]

/-- Theorem 6: `opDrop` preserves `WellFormed`. -/
theorem opDrop_preserves_wellFormed (s : LiveState) (hwf : WellFormed s) (x : Nat) :
    WellFormed (opDrop s x) := by
  unfold opDrop
  cases hget : slotGet s.env x with
  | none => exact hwf
  | some p =>
    have hx : x < s.env.length := slotGet_some_lt s.env x p hget
    rcases wellFormed_no_uaf s hwf x p hget with ⟨obj, hp, hrcPos⟩
    have hpLt : p < s.nextId := heap_some_lt s.heap s.nextId p obj hwf.bounded hp
    have hrcP := hwf.rcExact p
    simp only [hp] at hrcP
    simp only [hp]
    by_cases hrc1 : obj.rc = 1
    · -- Freeing object at `p` (`rc == 1`)
      simp only [hrc1, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [HeapBounded, CapValid, RcExact])
      · intro q hq
        rw [heapUpdate_ne s.heap p q none (by omega)]
        exact hwf.bounded q hq
      · intro q o hq
        by_cases hqp : q = p
        · subst hqp; simp [heapUpdate_same] at hq
        · rw [heapUpdate_ne s.heap p q none hqp] at hq
          exact hwf.capValid q o hq
      · intro q
        have hrr := rootRefs_slotSet_add s.env x none q hx
        rw [hget, optEq_none] at hrr
        by_cases hqp : q = p
        · subst hqp
          rw [heapUpdate_same]
          dsimp only
          simp only [optEq_same] at hrr
          omega
        · rw [heapUpdate_ne s.heap p q none hqp]
          have hopt : optEq (some p) q = 0 := optEq_ne (Ne.symm hqp)
          rw [hopt] at hrr
          have hrrEq : rootRefs (slotSet s.env x none) q = rootRefs s.env q := by omega
          have hrcQ := hwf.rcExact q
          cases hq : s.heap q with
          | none => simp only [hq] at hrcQ ⊢; omega
          | some o => simp only [hq] at hrcQ ⊢; omega
      · have hcl := countLive_update_lt s.heap s.nextId p none hpLt
        have hliveOld : isLive s.heap p = 1 := by simp [isLive, hp]
        have hliveNew : isLive (heapUpdate s.heap p none) p = 0 := by
          simp [isLive, heapUpdate_same]
        rw [hwf.liveExact]
        omega
    · -- Decrementing `rc > 1` at `p`
      simp only [hrc1, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [HeapBounded, CapValid, RcExact])
      · intro q hq
        rw [heapUpdate_ne s.heap p q _ (by omega)]
        exact hwf.bounded q hq
      · intro q o hq
        by_cases hqp : q = p
        · subst q
          simp only [heapUpdate_same, Option.some.injEq] at hq
          subst hq
          exact hwf.capValid p obj hp
        · rw [heapUpdate_ne s.heap p q _ hqp] at hq
          exact hwf.capValid q o hq
      · intro q
        have hrr := rootRefs_slotSet_add s.env x none q hx
        rw [hget, optEq_none] at hrr
        by_cases hqp : q = p
        · subst hqp
          rw [heapUpdate_same]
          dsimp only
          simp only [optEq_same] at hrr
          omega
        · rw [heapUpdate_ne s.heap p q _ hqp]
          have hopt : optEq (some p) q = 0 := optEq_ne (Ne.symm hqp)
          rw [hopt] at hrr
          have hrrEq : rootRefs (slotSet s.env x none) q = rootRefs s.env q := by omega
          have hrcQ := hwf.rcExact q
          cases hq : s.heap q with
          | none => simp only [hq] at hrcQ ⊢; omega
          | some o => simp only [hq] at hrcQ ⊢; omega
      · have hcl := countLive_update_lt s.heap s.nextId p
          (some { obj with rc := obj.rc - 1 }) hpLt
        have hliveOld : isLive s.heap p = 1 := by simp [isLive, hp]
        have hliveNew : isLive (heapUpdate s.heap p (some { obj with rc := obj.rc - 1 })) p = 1 := by
          simp [isLive, heapUpdate_same]
        rw [hwf.liveExact]
        omega

/-- Theorem 7: `opAlloc` preserves `WellFormed`. -/
theorem opAlloc_preserves_wellFormed (s : LiveState) (hwf : WellFormed s)
    (dst : Nat) (elems : List Int) :
    WellFormed (opAlloc s dst elems) := by
  unfold opAlloc
  by_cases hdst : dst < s.env.length
  · simp only [hdst, ↓reduceIte]
    let s1 := opDrop s dst
    have hwf1 : WellFormed s1 := opDrop_preserves_wellFormed s hwf dst
    have hdst1 : dst < s1.env.length := by rw [opDrop_env_len]; exact hdst
    have hget1 : slotGet s1.env dst = none := opDrop_slotGet_same s dst
    let q := s1.nextId
    let obj : FlatArrObj := { rc := 1, cap := max 4 elems.length, elems := elems }
    have hqNone : s1.heap q = none := hwf1.bounded q (Nat.le_refl q)
    have hqRefs : rootRefs s1.env q = 0 := by
      have hrc := hwf1.rcExact q
      simp only [hqNone] at hrc
      exact hrc
    change WellFormed { heap := heapUpdate s1.heap q (some obj), env := slotSet s1.env dst (some q), nextId := s1.nextId + 1, liveCount := s1.liveCount + 1 }
    refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [HeapBounded, CapValid, RcExact])
    · intro r hr
      rw [heapUpdate_ne s1.heap q r (some obj) (by omega)]
      exact hwf1.bounded r (by omega)
    · intro r o hr
      by_cases hrq : r = q
      · subst r
        simp only [heapUpdate_same, Option.some.injEq] at hr
        subst hr
        exact Nat.le_max_right 4 elems.length
      · rw [heapUpdate_ne s1.heap q r (some obj) hrq] at hr
        exact hwf1.capValid r o hr
    · intro r
      have hrr := rootRefs_slotSet_add s1.env dst (some q) r hdst1
      rw [hget1, optEq_none] at hrr
      by_cases hrq : r = q
      · subst hrq
        rw [heapUpdate_same]
        simp only [optEq_same] at hrr
        exact ⟨by simp [obj]; omega, by simp [obj]⟩
      · rw [heapUpdate_ne s1.heap q r (some obj) hrq]
        have hopt : optEq (some q) r = 0 := optEq_ne (Ne.symm hrq)
        rw [hopt] at hrr
        have hrcR := hwf1.rcExact r
        cases hr : s1.heap r with
        | none => simp only [hr] at hrcR ⊢; omega
        | some o => simp only [hr] at hrcR ⊢; omega
    · simp only [countLive]
      rw [countLive_update_ge s1.heap q q (some obj) (Nat.le_refl q)]
      have hliveQ : isLive (heapUpdate s1.heap q (some obj)) q = 1 := by
        simp [isLive, heapUpdate_same]
      rw [hliveQ, hwf1.liveExact]
  · simp only [hdst, ↓reduceIte]
    exact hwf

/-- Theorem 8: `opDup` preserves `WellFormed`. -/
theorem opDup_preserves_wellFormed (s : LiveState) (hwf : WellFormed s) (src dst : Nat) :
    WellFormed (opDup s src dst) := by
  unfold opDup
  by_cases hdst : dst < s.env.length
  · simp only [hdst, ↓reduceIte]
    by_cases hsd : src = dst
    · simp only [hsd, ↓reduceIte]; exact hwf
    · simp only [hsd, ↓reduceIte]
      let s1 := opDrop s dst
      have hwf1 : WellFormed s1 := opDrop_preserves_wellFormed s hwf dst
      have hdst1 : dst < s1.env.length := by rw [opDrop_env_len]; exact hdst
      have hgetDst : slotGet s1.env dst = none := opDrop_slotGet_same s dst
      cases hgetSrc : slotGet s1.env src with
      | none => exact hwf1
      | some p =>
        rcases wellFormed_no_uaf s1 hwf1 src p hgetSrc with ⟨obj, hp, hrcPos⟩
        have hpLt : p < s1.nextId := heap_some_lt s1.heap s1.nextId p obj hwf1.bounded hp
        have hrcP := hwf1.rcExact p
        simp only [hp] at hrcP
        dsimp only
        change WellFormed (match s1.heap p with
          | none => s1
          | some obj =>
            { heap := heapUpdate s1.heap p (some { obj with rc := obj.rc + 1 })
              env := slotSet s1.env dst (some p)
              nextId := s1.nextId
              liveCount := s1.liveCount })
        rw [hp]
        dsimp only
        refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [HeapBounded, CapValid, RcExact])
        · intro r hr
          rw [heapUpdate_ne s1.heap p r _ (by omega)]
          exact hwf1.bounded r hr
        · intro r o hr
          by_cases hrp : r = p
          · subst r
            simp only [heapUpdate_same, Option.some.injEq] at hr
            subst hr
            exact hwf1.capValid p obj hp
          · rw [heapUpdate_ne s1.heap p r _ hrp] at hr
            exact hwf1.capValid r o hr
        · intro r
          have hrr := rootRefs_slotSet_add s1.env dst (some p) r hdst1
          rw [hgetDst, optEq_none] at hrr
          by_cases hrp : r = p
          · subst hrp
            rw [heapUpdate_same]
            dsimp only
            simp only [optEq_same] at hrr
            omega
          · rw [heapUpdate_ne s1.heap p r _ hrp]
            have hopt : optEq (some p) r = 0 := optEq_ne (Ne.symm hrp)
            rw [hopt] at hrr
            have hrcR := hwf1.rcExact r
            cases hr : s1.heap r with
            | none => simp only [hr] at hrcR ⊢; omega
            | some o => simp only [hr] at hrcR ⊢; omega
        · have hcl := countLive_update_lt s1.heap s1.nextId p
            (some { obj with rc := obj.rc + 1 }) hpLt
          have hliveOld : isLive s1.heap p = 1 := by simp [isLive, hp]
          have hliveNew :
              isLive (heapUpdate s1.heap p (some { obj with rc := obj.rc + 1 })) p = 1 := by
            simp [isLive, heapUpdate_same]
          rw [hwf1.liveExact]
          omega
  · simp only [hdst, ↓reduceIte]
    exact hwf

/-- Theorem 9: Generic Perceus CoW update preserves `WellFormed` for both
    the `rc == 1` in-place fast path and the `rc > 1` deep-copy slow path. -/
theorem cowUpdate_preserves_wellFormed (s : LiveState) (hwf : WellFormed s)
    (x : Nat) (f : List Int → List Int) (nextCap : Nat → Nat → Nat)
    (hCap : ∀ cap elems, elems.length ≤ cap → (f elems).length ≤ nextCap cap (f elems).length) :
    WellFormed (cowUpdate s x f nextCap) := by
  unfold cowUpdate
  cases hget : slotGet s.env x with
  | none => exact hwf
  | some p =>
    have hx : x < s.env.length := slotGet_some_lt s.env x p hget
    rcases wellFormed_no_uaf s hwf x p hget with ⟨obj, hp, hrcPos⟩
    have hpLt : p < s.nextId := heap_some_lt s.heap s.nextId p obj hwf.bounded hp
    have hrcP := hwf.rcExact p
    simp only [hp] at hrcP ⊢
    by_cases hrc1 : obj.rc = 1
    · -- Fast path: `rc == 1` in-place mutation at `p`
      simp only [hrc1, ↓reduceIte]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [HeapBounded, CapValid, RcExact])
      · intro r hr
        rw [heapUpdate_ne s.heap p r _ (by omega)]
        exact hwf.bounded r hr
      · intro r o hr
        by_cases hrp : r = p
        · subst r
          simp only [heapUpdate_same, Option.some.injEq] at hr
          subst hr
          exact hCap obj.cap obj.elems (hwf.capValid p obj hp)
        · rw [heapUpdate_ne s.heap p r _ hrp] at hr
          exact hwf.capValid r o hr
      · intro r
        by_cases hrp : r = p
        · subst hrp
          rw [heapUpdate_same]
          dsimp only
          omega
        · rw [heapUpdate_ne s.heap p r _ hrp]
          exact hwf.rcExact r
      · have hcl := countLive_update_lt s.heap s.nextId p
          (some { rc := 1, cap := nextCap obj.cap (f obj.elems).length, elems := f obj.elems }) hpLt
        have hliveOld : isLive s.heap p = 1 := by simp [isLive, hp]
        have hliveNew : isLive (heapUpdate s.heap p
          (some { rc := 1, cap := nextCap obj.cap (f obj.elems).length, elems := f obj.elems })) p = 1 := by
          simp [isLive, heapUpdate_same]
        rw [hwf.liveExact]
        omega
    · -- Slow path: `rc > 1` deep-copy into fresh address `q = s.nextId`
      simp only [hrc1, ↓reduceIte]
      let q := s.nextId
      let heap1 := heapUpdate s.heap p (some { obj with rc := obj.rc - 1 })
      let newObj : FlatArrObj :=
        { rc := 1, cap := nextCap obj.cap (f obj.elems).length, elems := f obj.elems }
      let heap2 := heapUpdate heap1 q (some newObj)
      have hqNone : s.heap q = none := hwf.bounded q (Nat.le_refl q)
      have hqRefs : rootRefs s.env q = 0 := by
        have hrcQ := hwf.rcExact q
        simp only [hqNone] at hrcQ
        exact hrcQ
      have hpNeQ : p ≠ q := by omega
      change WellFormed { heap := heap2, env := slotSet s.env x (some q), nextId := s.nextId + 1, liveCount := s.liveCount + 1 }
      refine ⟨?_, ?_, ?_, ?_⟩ <;> (try simp only [HeapBounded, CapValid, RcExact])
      · intro r hr
        change heapUpdate heap1 q (some newObj) r = none
        rw [heapUpdate_ne heap1 q r (some newObj) (by omega)]
        change heapUpdate s.heap p (some { obj with rc := obj.rc - 1 }) r = none
        rw [heapUpdate_ne s.heap p r _ (by omega)]
        exact hwf.bounded r (by omega)
      · intro r o hr
        by_cases hrq : r = q
        · subst r
          change heapUpdate heap1 q (some newObj) q = some o at hr
          rw [heapUpdate_same] at hr
          injection hr with heq
          subst heq
          exact hCap obj.cap obj.elems (hwf.capValid p obj hp)
        · change heapUpdate heap1 q (some newObj) r = some o at hr
          rw [heapUpdate_ne heap1 q r (some newObj) hrq] at hr
          by_cases hrp : r = p
          · subst r
            change heapUpdate s.heap p (some { obj with rc := obj.rc - 1 }) p = some o at hr
            rw [heapUpdate_same] at hr
            injection hr with heq
            subst heq
            exact hwf.capValid p obj hp
          · change heapUpdate s.heap p (some { obj with rc := obj.rc - 1 }) r = some o at hr
            rw [heapUpdate_ne s.heap p r _ hrp] at hr
            exact hwf.capValid r o hr
      · intro r
        have hrr := rootRefs_slotSet_add s.env x (some q) r hx
        rw [hget] at hrr
        by_cases hrq : r = q
        · subst r
          change match heapUpdate heap1 q (some newObj) q with
            | none => rootRefs (slotSet s.env x (some q)) q = 0
            | some obj => obj.rc = rootRefs (slotSet s.env x (some q)) q ∧ obj.rc > 0
          rw [heapUpdate_same]
          dsimp only [newObj]
          have hoptP : optEq (some p) q = 0 := optEq_ne hpNeQ
          rw [hoptP, optEq_same] at hrr
          omega
        · change match heapUpdate heap1 q (some newObj) r with
            | none => rootRefs (slotSet s.env x (some q)) r = 0
            | some obj => obj.rc = rootRefs (slotSet s.env x (some q)) r ∧ obj.rc > 0
          rw [heapUpdate_ne heap1 q r (some newObj) hrq]
          have hoptQ : optEq (some q) r = 0 := optEq_ne (Ne.symm hrq)
          rw [hoptQ] at hrr
          by_cases hrp : r = p
          · subst r
            change match heapUpdate s.heap p (some { obj with rc := obj.rc - 1 }) p with
              | none => rootRefs (slotSet s.env x (some q)) p = 0
              | some obj => obj.rc = rootRefs (slotSet s.env x (some q)) p ∧ obj.rc > 0
            rw [heapUpdate_same]
            dsimp only
            rw [optEq_same] at hrr
            omega
          · change match heapUpdate s.heap p (some { obj with rc := obj.rc - 1 }) r with
              | none => rootRefs (slotSet s.env x (some q)) r = 0
              | some obj => obj.rc = rootRefs (slotSet s.env x (some q)) r ∧ obj.rc > 0
            rw [heapUpdate_ne s.heap p r _ hrp]
            have hoptP : optEq (some p) r = 0 := optEq_ne (Ne.symm hrp)
            rw [hoptP] at hrr
            have hrcR := hwf.rcExact r
            cases hr : s.heap r with
            | none => simp only [hr] at hrcR ⊢; omega
            | some o => simp only [hr] at hrcR ⊢; omega
      · change s.liveCount + 1 = countLive heap2 (q + 1)
        simp only [countLive]
        have hclQ : countLive heap2 q = countLive heap1 q :=
          countLive_update_ge heap1 q q (some newObj) (Nat.le_refl q)
        have hclP := countLive_update_lt s.heap q p (some { obj with rc := obj.rc - 1 }) hpLt
        have hliveOldP : isLive s.heap p = 1 := by simp [isLive, hp]
        have hliveNewP : isLive (heapUpdate s.heap p (some { obj with rc := obj.rc - 1 })) p = 1 := by
          simp [isLive, heapUpdate_same]
        have hliveNewQ : isLive heap2 q = 1 := by simp [isLive, heap2, heapUpdate_same]
        rw [hclQ, hliveNewQ, hwf.liveExact]
        change countLive s.heap q + 1 = countLive (heapUpdate s.heap p (some { obj with rc := obj.rc - 1 })) q + 1
        omega

/-- Theorem 10: Perceus CoW `.set` preserves `WellFormed`. -/
theorem opSet_preserves_wellFormed (s : LiveState) (hwf : WellFormed s)
    (x i : Nat) (v : Int) :
    WellFormed (opSet s x i v) := by
  apply cowUpdate_preserves_wellFormed s hwf x (fun xs => xs.set i v) (fun cap _ => cap)
  intro cap elems hlen
  simpa [List.length_set] using hlen

/-- Theorem 11: Perceus CoW `.push` preserves `WellFormed`. -/
theorem opPush_preserves_wellFormed (s : LiveState) (hwf : WellFormed s)
    (x : Nat) (v : Int) :
    WellFormed (opPush s x v) := by
  apply cowUpdate_preserves_wellFormed s hwf x (fun xs => xs ++ [v]) growCap
  intro cap elems _
  exact growCap_ge_need cap (elems ++ [v]).length

/-- Theorem 12: Single-step execution preserves `WellFormed`. -/
theorem step_preserves_wellFormed (s : LiveState) (hwf : WellFormed s) (ins : Instr) :
    WellFormed (step s ins) := by
  cases ins with
  | alloc dst elems => exact opAlloc_preserves_wellFormed s hwf dst elems
  | dup src dst => exact opDup_preserves_wellFormed s hwf src dst
  | drop x => exact opDrop_preserves_wellFormed s hwf x
  | set x i v => exact opSet_preserves_wellFormed s hwf x i v
  | push x v => exact opPush_preserves_wellFormed s hwf x v

/-- Theorem 13: Arbitrary multi-step execution preserves `WellFormed`. -/
theorem exec_preserves_wellFormed (s : LiveState) (hwf : WellFormed s) (prog : List Instr) :
    WellFormed (exec s prog) := by
  induction prog generalizing s with
  | nil => exact hwf
  | cons ins rest ih =>
    exact ih (step s ins) (step_preserves_wellFormed s hwf ins)

/-! ============================================================================
    Part 3: Observational Refinement of Pure Persistent Immutable Array Semantics
    ============================================================================ -/

/-- Abstraction of a single optional pointer into its immutable array value. -/
def absPtr (h : Heap) : Option Nat → Option (List Int)
  | none => none
  | some p =>
    match h p with
    | none => none
    | some obj => some obj.elems

/-- Abstraction map from concrete Perceus `LiveState` to pure persistent `PureEnv`. -/
def absEnv (s : LiveState) : PureEnv :=
  s.env.map (absPtr s.heap)

/-- Pointwise abstract lookup of slot `x`. -/
def absGet (s : LiveState) (x : Nat) : Option (List Int) :=
  slotGet (absEnv s) x

/-- Pure persistent array read. -/
def pureRead (pe : PureEnv) (x i : Nat) : Option Int :=
  match slotGet pe x with
  | none => none
  | some xs => xs[i]?

/-- Pure persistent `alloc`. -/
def pureAlloc (pe : PureEnv) (dst : Nat) (elems : List Int) : PureEnv :=
  slotSet pe dst (some elems)

/-- Pure persistent `dup` (immutable value copy). -/
def pureDup (pe : PureEnv) (src dst : Nat) : PureEnv :=
  slotSet pe dst (slotGet pe src)

/-- Pure persistent `drop`. -/
def pureDrop (pe : PureEnv) (x : Nat) : PureEnv :=
  slotSet pe x none

/-- Pure persistent functional array update on slot `x`. -/
def pureUpdate (pe : PureEnv) (x : Nat) (f : List Int → List Int) : PureEnv :=
  match slotGet pe x with
  | none => pe
  | some xs => slotSet pe x (some (f xs))

/-- Pure persistent `.set(i, v)`. -/
def pureSet (pe : PureEnv) (x i : Nat) (v : Int) : PureEnv :=
  pureUpdate pe x (fun xs => xs.set i v)

/-- Pure persistent `.push(v)`. -/
def purePush (pe : PureEnv) (x : Nat) (v : Int) : PureEnv :=
  pureUpdate pe x (fun xs => xs ++ [v])

/-- Single-step pure persistent execution. -/
def pureStep (pe : PureEnv) : Instr → PureEnv
  | .alloc dst elems => pureAlloc pe dst elems
  | .dup src dst => pureDup pe src dst
  | .drop x => pureDrop pe x
  | .set x i v => pureSet pe x i v
  | .push x v => purePush pe x v

/-- Multi-step pure persistent execution. -/
def pureExec (pe : PureEnv) : List Instr → PureEnv
  | [] => pe
  | ins :: rest => pureExec (pureStep pe ins) rest

/-! ### Abstraction Helper Lemmas -/

theorem slotGet_map {α β : Type} (f : Option α → Option β) (hnone : f none = none)
    (env : List (Option α)) (x : Nat) :
    slotGet (env.map f) x = f (slotGet env x) := by
  induction env generalizing x with
  | nil => simp [slotGet, hnone]
  | cons a xs ih =>
    cases x with
    | zero => simp [slotGet]
    | succ n => exact ih n

theorem slotSet_map {α β : Type} (f : Option α → Option β)
    (env : List (Option α)) (x : Nat) (v : Option α) :
    (slotSet env x v).map f = slotSet (env.map f) x (f v) := by
  induction env generalizing x with
  | nil => simp [slotSet]
  | cons a xs ih =>
    cases x with
    | zero => simp [slotSet]
    | succ n => simp [slotSet, ih]

theorem absGet_eq (s : LiveState) (x : Nat) :
    absGet s x = absPtr s.heap (slotGet s.env x) := by
  unfold absGet absEnv
  exact slotGet_map (absPtr s.heap) rfl s.env x

theorem map_absPtr_congr (h1 h2 : Heap) (env : Env)
    (heq : ∀ p, rootRefs env p > 0 → absPtr h1 (some p) = absPtr h2 (some p)) :
    env.map (absPtr h1) = env.map (absPtr h2) := by
  induction env with
  | nil => rfl
  | cons o xs ih =>
    simp only [List.map_cons]
    have hhead : absPtr h1 o = absPtr h2 o := by
      cases o with
      | none => rfl
      | some p =>
        apply heq p
        simp [rootRefs, optEq_same]
        omega
    have htail : xs.map (absPtr h1) = xs.map (absPtr h2) := by
      apply ih
      intro p hpos
      apply heq p
      simp only [rootRefs]
      omega
    rw [hhead, htail]

theorem slotSet_self_noop {α : Type} (env : List (Option α)) (x : Nat) :
    slotSet env x (slotGet env x) = env := by
  induction env generalizing x with
  | nil => simp [slotSet]
  | cons a xs ih =>
    cases x with
    | zero => simp [slotSet, slotGet]
    | succ n => simp [slotSet, slotGet, ih]

/-! ### Part 3 Main Refinement Theorems -/

/-- Theorem 14: Concrete flat-array read refines pure persistent array read. -/
theorem read_refines_pure (s : LiveState) (x i : Nat) :
    opRead s x i = pureRead (absEnv s) x i := by
  unfold opRead pureRead
  have hg : slotGet (absEnv s) x = absPtr s.heap (slotGet s.env x) := absGet_eq s x
  rw [hg]
  cases slotGet s.env x with
  | none => rfl
  | some p =>
    dsimp only [absPtr]
    cases s.heap p with
    | none => rfl
    | some obj => rfl

/-- Theorem 15: Concrete `opDrop` refines `pureDrop`. -/
theorem absEnv_opDrop (s : LiveState) (hwf : WellFormed s) (x : Nat) :
    absEnv (opDrop s x) = pureDrop (absEnv s) x := by
  unfold opDrop pureDrop
  cases hget : slotGet s.env x with
  | none =>
    have hnone : slotGet (absEnv s) x = none := by
      change absGet s x = none
      rw [absGet_eq, hget]; rfl
    rw [← hnone, slotSet_self_noop]
  | some p =>
    have hx : x < s.env.length := slotGet_some_lt s.env x p hget
    rcases wellFormed_no_uaf s hwf x p hget with ⟨obj, hp, _⟩
    have hrcP := hwf.rcExact p
    simp only [hp] at hrcP ⊢
    by_cases hrc1 : obj.rc = 1
    · simp only [hrc1, ↓reduceIte, absEnv]
      have hrr := rootRefs_slotSet_add s.env x none p hx
      rw [hget, optEq_none, optEq_same] at hrr
      have hrr0 : rootRefs (slotSet s.env x none) p = 0 := by omega
      have hcongr :
          (slotSet s.env x none).map (absPtr (heapUpdate s.heap p none)) =
          (slotSet s.env x none).map (absPtr s.heap) := by
        apply map_absPtr_congr
        intro q hpos
        have hqp : q ≠ p := by
          intro heq; subst heq; omega
        simp [absPtr, heapUpdate_ne s.heap p q none hqp]
      rw [hcongr, slotSet_map]
      rfl
    · simp only [hrc1, ↓reduceIte, absEnv]
      have hcongr :
          (slotSet s.env x none).map (absPtr (heapUpdate s.heap p (some { obj with rc := obj.rc - 1 }))) =
          (slotSet s.env x none).map (absPtr s.heap) := by
        apply map_absPtr_congr
        intro q _
        by_cases hqp : q = p
        · subst hqp; simp [absPtr, heapUpdate_same, hp]
        · simp [absPtr, heapUpdate_ne s.heap p q _ hqp]
      rw [hcongr, slotSet_map]
      rfl

/-- Theorem 16: Concrete `opAlloc` refines `pureAlloc`. -/
theorem absEnv_opAlloc (s : LiveState) (hwf : WellFormed s) (dst : Nat) (elems : List Int) :
    absEnv (opAlloc s dst elems) = pureAlloc (absEnv s) dst elems := by
  unfold opAlloc pureAlloc
  by_cases hdst : dst < s.env.length
  · simp only [hdst, ↓reduceIte]
    let s1 := opDrop s dst
    have hwf1 : WellFormed s1 := opDrop_preserves_wellFormed s hwf dst
    have habs1 : absEnv s1 = pureDrop (absEnv s) dst := absEnv_opDrop s hwf dst
    let q := s1.nextId
    let obj : FlatArrObj := { rc := 1, cap := max 4 elems.length, elems := elems }
    have hqNone : s1.heap q = none := hwf1.bounded q (Nat.le_refl q)
    have hqRefs : rootRefs s1.env q = 0 := by
      have hrc := hwf1.rcExact q
      simp only [hqNone] at hrc
      exact hrc
    simp only [absEnv]
    rw [slotSet_map]
    have hptrQ : absPtr (heapUpdate s1.heap q (some obj)) (some q) = some elems := by
      simp [absPtr, heapUpdate_same, obj]
    rw [hptrQ]
    have hcongr :
        s1.env.map (absPtr (heapUpdate s1.heap q (some obj))) = s1.env.map (absPtr s1.heap) := by
      apply map_absPtr_congr
      intro r hpos
      have hrq : r ≠ q := by
        intro heq; subst heq; omega
      simp [absPtr, heapUpdate_ne s1.heap q r (some obj) hrq]
    rw [hcongr]
    change slotSet (absEnv s1) dst (some elems) = slotSet (absEnv s) dst (some elems)
    rw [habs1]
    unfold pureDrop
    exact slotSet_slotSet_same (absEnv s) dst none (some elems)
  · simp only [hdst, ↓reduceIte]
    have hge : (absEnv s).length ≤ dst := by
      simp only [absEnv, List.length_map]
      omega
    rw [slotSet_ge_len (absEnv s) dst (some elems) hge]

/-- Theorem 17: Concrete `opDup` refines `pureDup`. -/
theorem absEnv_opDup (s : LiveState) (hwf : WellFormed s) (src dst : Nat) :
    absEnv (opDup s src dst) = pureDup (absEnv s) src dst := by
  unfold opDup pureDup
  by_cases hdst : dst < s.env.length
  · simp only [hdst, ↓reduceIte]
    by_cases hsd : src = dst
    · subst hsd
      simp only [↓reduceIte]
      exact (slotSet_self_noop (absEnv s) src).symm
    · simp only [hsd, ↓reduceIte]
      let s1 := opDrop s dst
      have hwf1 : WellFormed s1 := opDrop_preserves_wellFormed s hwf dst
      have habs1 : absEnv s1 = pureDrop (absEnv s) dst := absEnv_opDrop s hwf dst
      have hsrcEq : slotGet s1.env src = slotGet s.env src :=
        opDrop_slotGet_ne s dst src hsd
      have hsrcPure : slotGet (absEnv s1) src = slotGet (absEnv s) src := by
        rw [habs1]
        unfold pureDrop
        exact slotGet_slotSet_ne (absEnv s) dst src none hsd
      cases hgetSrc : slotGet s1.env src with
      | none =>
        have hsrcNone : slotGet (absEnv s) src = none := by
          rw [← hsrcPure]
          change absGet s1 src = none
          rw [absGet_eq, hgetSrc]; rfl
        rw [hsrcNone, habs1]
        rfl
      | some p =>
        rcases wellFormed_no_uaf s1 hwf1 src p hgetSrc with ⟨obj, hp, _⟩
        have hsrcSome : slotGet (absEnv s) src = some obj.elems := by
          rw [← hsrcPure]
          change absGet s1 src = some obj.elems
          rw [absGet_eq, hgetSrc]
          simp [absPtr, hp]
        rw [hsrcSome]
        dsimp only
        change absEnv (match s1.heap p with
          | none => s1
          | some obj =>
            { heap := heapUpdate s1.heap p (some { obj with rc := obj.rc + 1 })
              env := slotSet s1.env dst (some p)
              nextId := s1.nextId
              liveCount := s1.liveCount }) = _
        rw [hp]
        dsimp only
        simp only [absEnv]
        rw [slotSet_map]
        have hptrP :
            absPtr (heapUpdate s1.heap p (some { obj with rc := obj.rc + 1 })) (some p) =
            some obj.elems := by
          simp [absPtr, heapUpdate_same]
        rw [hptrP]
        have hcongr :
            s1.env.map (absPtr (heapUpdate s1.heap p (some { obj with rc := obj.rc + 1 }))) =
            s1.env.map (absPtr s1.heap) := by
          apply map_absPtr_congr
          intro r _
          by_cases hrp : r = p
          · subst hrp; simp [absPtr, heapUpdate_same, hp]
          · simp [absPtr, heapUpdate_ne s1.heap p r _ hrp]
        rw [hcongr]
        change slotSet (absEnv s1) dst (some obj.elems) = slotSet (absEnv s) dst (some obj.elems)
        rw [habs1]
        unfold pureDrop
        exact slotSet_slotSet_same (absEnv s) dst none (some obj.elems)
  · simp only [hdst, ↓reduceIte]
    have hge : (absEnv s).length ≤ dst := by
      simp only [absEnv, List.length_map]
      omega
    rw [slotSet_ge_len (absEnv s) dst (slotGet (absEnv s) src) hge]

/-- Theorem 18: Generic Perceus CoW update refines `pureUpdate` on both the
    `rc == 1` in-place path and the `rc > 1` deep-copy path. -/
theorem absEnv_cowUpdate (s : LiveState) (hwf : WellFormed s)
    (x : Nat) (f : List Int → List Int) (nextCap : Nat → Nat → Nat) :
    absEnv (cowUpdate s x f nextCap) = pureUpdate (absEnv s) x f := by
  unfold cowUpdate pureUpdate
  have hg : slotGet (absEnv s) x = absPtr s.heap (slotGet s.env x) := absGet_eq s x
  rw [hg]
  cases hget : slotGet s.env x with
  | none => rfl
  | some p =>
    have hx : x < s.env.length := slotGet_some_lt s.env x p hget
    rcases wellFormed_no_uaf s hwf x p hget with ⟨obj, hp, _⟩
    simp only [absPtr, hp]
    by_cases hrc1 : obj.rc = 1
    · -- Fast path: `rc == 1` in-place mutation refines pure functional update
      -- because `wellFormed_rc1_unique_owner` guarantees zero aliasing!
      simp only [hrc1, ↓reduceIte]
      let h' := heapUpdate s.heap p
        (some { rc := 1, cap := nextCap obj.cap (f obj.elems).length, elems := f obj.elems })
      have hgetElem : ∀ (L : List (Option (List Int))) (y : Nat) (hy : y < L.length),
          L[y] = slotGet L y := by
        intro L
        induction L with
        | nil => intro y hy; simp at hy
        | cons a xs ih =>
          intro y hy
          cases y with
          | zero => rfl
          | succ n => exact ih n (by simp at hy; omega)
      apply List.ext_getElem
      · simp [absEnv, slotSet_length]
      · intro y hy1 hy2
        rw [hgetElem _ y hy1, hgetElem _ y hy2]
        by_cases hyx : y = x
        · subst y
          have hx' : x < (absEnv s).length := by simp [absEnv]; exact hx
          rw [slotGet_slotSet_same (absEnv s) x (some (f obj.elems)) hx']
          change absGet { heap := h', env := s.env, nextId := s.nextId, liveCount := s.liveCount } x = _
          rw [absGet_eq]
          simp [hget, absPtr, h', heapUpdate_same]
        · rw [slotGet_slotSet_ne (absEnv s) x y (some (f obj.elems)) hyx]
          change absGet { heap := h', env := s.env, nextId := s.nextId, liveCount := s.liveCount } y = absGet s y
          rw [absGet_eq, absGet_eq]
          have hneP : slotGet s.env y ≠ some p :=
            wellFormed_rc1_unique_owner s hwf x y p obj hget hp hrc1 hyx
          cases hyGet : slotGet s.env y with
          | none => rfl
          | some r =>
            have hrp : r ≠ p := by
              intro heq; subst heq; exact hneP hyGet
            simp [absPtr, h', heapUpdate_ne s.heap p r _ hrp]
    · -- Slow path: `rc > 1` deep-copy into fresh address `q = s.nextId`
      simp only [hrc1, ↓reduceIte]
      let q := s.nextId
      let heap1 := heapUpdate s.heap p (some { obj with rc := obj.rc - 1 })
      let newObj : FlatArrObj :=
        { rc := 1, cap := nextCap obj.cap (f obj.elems).length, elems := f obj.elems }
      let heap2 := heapUpdate heap1 q (some newObj)
      have hqNone : s.heap q = none := hwf.bounded q (Nat.le_refl q)
      have hqRefs : rootRefs s.env q = 0 := by
        have hrcQ := hwf.rcExact q
        simp only [hqNone] at hrcQ
        exact hrcQ
      simp only [absEnv]
      rw [slotSet_map]
      have hptrQ : absPtr heap2 (some q) = some (f obj.elems) := by
        simp [absPtr, heap2, heapUpdate_same, newObj]
      rw [hptrQ]
      have hcongr : s.env.map (absPtr heap2) = s.env.map (absPtr s.heap) := by
        apply map_absPtr_congr
        intro r hpos
        have hrq : r ≠ q := by
          intro heq; subst heq; omega
        simp only [absPtr, heap2]
        rw [heapUpdate_ne heap1 q r (some newObj) hrq]
        by_cases hrp : r = p
        · subst hrp
          simp [heap1, heapUpdate_same, hp]
        · simp [heap1, heapUpdate_ne s.heap p r _ hrp]
      rw [hcongr]

/-- Theorem 19: Concrete Perceus CoW `.set` refines pure persistent `.set`. -/
theorem absEnv_opSet (s : LiveState) (hwf : WellFormed s) (x i : Nat) (v : Int) :
    absEnv (opSet s x i v) = pureSet (absEnv s) x i v :=
  absEnv_cowUpdate s hwf x (fun xs => xs.set i v) (fun cap _ => cap)

/-- Theorem 20: Concrete Perceus CoW `.push` refines pure persistent `.push`. -/
theorem absEnv_opPush (s : LiveState) (hwf : WellFormed s) (x : Nat) (v : Int) :
    absEnv (opPush s x v) = purePush (absEnv s) x v :=
  absEnv_cowUpdate s hwf x (fun xs => xs ++ [v]) growCap

/-- Theorem 21: Single-step concrete Perceus execution refines pure persistent semantics. -/
theorem step_refines_pure (s : LiveState) (hwf : WellFormed s) (ins : Instr) :
    absEnv (step s ins) = pureStep (absEnv s) ins := by
  cases ins with
  | alloc dst elems => exact absEnv_opAlloc s hwf dst elems
  | dup src dst => exact absEnv_opDup s hwf src dst
  | drop x => exact absEnv_opDrop s hwf x
  | set x i v => exact absEnv_opSet s hwf x i v
  | push x v => exact absEnv_opPush s hwf x v

/-- Theorem 22 (End-to-End Forward Refinement):
    For any arbitrary sequence of `alloc`/`dup`/`drop`/`set`/`push` instructions,
    concrete Perceus flat-array CoW execution is observationally identical to
    pure persistent immutable array semantics. -/
theorem exec_refines_pure (s : LiveState) (hwf : WellFormed s) (prog : List Instr) :
    absEnv (exec s prog) = pureExec (absEnv s) prog := by
  induction prog generalizing s with
  | nil => rfl
  | cons ins rest ih =>
    simp only [exec, pureExec]
    rw [ih (step s ins) (step_preserves_wellFormed s hwf ins)]
    rw [step_refines_pure s hwf ins]

/-! ============================================================================
    Part 4: Zero-Aliasing Isolation, In-Place Fast Paths & Live-Object Conservation
    ============================================================================ -/

/-- Theorem 23 (Zero-Aliasing Isolation for `.set`):
    Mutating slot `x` via `.set` never changes the observable array of any other
    slot `y ≠ x`, even when `x` and `y` shared the same backing buffer before `.set`. -/
theorem cow_set_preserves_other_slot (s : LiveState) (hwf : WellFormed s)
    (x y i : Nat) (v : Int) (hne : y ≠ x) :
    absGet (opSet s x i v) y = absGet s y := by
  unfold absGet
  rw [absEnv_opSet s hwf x i v]
  unfold pureSet pureUpdate
  cases slotGet (absEnv s) x with
  | none => rfl
  | some xs => exact slotGet_slotSet_ne (absEnv s) x y (some (xs.set i v)) hne

/-- Theorem 24 (Zero-Aliasing Isolation for `.push`):
    Appending to slot `x` via `.push` never changes the observable array of any
    other slot `y ≠ x`, even when `x` and `y` shared the same backing buffer. -/
theorem cow_push_preserves_other_slot (s : LiveState) (hwf : WellFormed s)
    (x y : Nat) (v : Int) (hne : y ≠ x) :
    absGet (opPush s x v) y = absGet s y := by
  unfold absGet
  rw [absEnv_opPush s hwf x v]
  unfold purePush pureUpdate
  cases slotGet (absEnv s) x with
  | none => rfl
  | some xs => exact slotGet_slotSet_ne (absEnv s) x y (some (xs ++ [v])) hne

/-- Theorem 25 (`rc == 1` `.set` Fast Path):
    When `obj.rc = 1`, `opSet` mutates in-place at pointer `p` with zero new
    allocations (`nextId` unchanged, `liveCount` unchanged, `cap` unchanged). -/
theorem rc1_set_inplace_zero_alloc (s : LiveState) (x i p : Nat) (v : Int) (obj : FlatArrObj)
    (hget : slotGet s.env x = some p) (hp : s.heap p = some obj) (hrc1 : obj.rc = 1) :
    let s' := opSet s x i v
    slotGet s'.env x = some p ∧
    s'.nextId = s.nextId ∧
    s'.liveCount = s.liveCount ∧
    s'.heap p = some { rc := 1, cap := obj.cap, elems := obj.elems.set i v } := by
  simp [opSet, cowUpdate, hget, hp, hrc1, heapUpdate_same]

/-- Theorem 26 (`rc == 1` `.push` Fast Path):
    When `obj.rc = 1`, `opPush` mutates in-place at pointer `p` with zero new
    heap objects (`nextId` unchanged, `liveCount` unchanged). -/
theorem rc1_push_inplace_zero_new_obj (s : LiveState) (x p : Nat) (v : Int) (obj : FlatArrObj)
    (hget : slotGet s.env x = some p) (hp : s.heap p = some obj) (hrc1 : obj.rc = 1) :
    let s' := opPush s x v
    slotGet s'.env x = some p ∧
    s'.nextId = s.nextId ∧
    s'.liveCount = s.liveCount ∧
    s'.heap p = some { rc := 1, cap := growCap obj.cap (obj.elems.length + 1), elems := obj.elems ++ [v] } := by
  simp [opPush, cowUpdate, hget, hp, hrc1, heapUpdate_same]

/-- Theorem 27 (`rc == 1` `.push` Spare-Capacity Fast Path):
    When `obj.rc = 1` and `obj.elems.length < obj.cap`, `opPush` writes directly
    into the existing buffer without even reallocating capacity. -/
theorem rc1_push_spare_cap_preserves_cap (s : LiveState) (x p : Nat) (v : Int) (obj : FlatArrObj)
    (hget : slotGet s.env x = some p) (hp : s.heap p = some obj)
    (hrc1 : obj.rc = 1) (hspare : obj.elems.length < obj.cap) :
    (opPush s x v).heap p = some { rc := 1, cap := obj.cap, elems := obj.elems ++ [v] } := by
  have hle : obj.elems.length + 1 ≤ obj.cap := by omega
  simp [opPush, cowUpdate, hget, hp, hrc1, heapUpdate_same, growCap_spare_eq obj.cap _ hle]

/-- Theorem 28 (`rc > 1` `.set` Deep-Copy Slow Path):
    When `obj.rc > 1`, `opSet` allocates a fresh unique object at `q = s.nextId ≠ p`,
    decrements `p`'s `rc` by 1 while leaving `p`'s elements untouched, and increments
    `liveCount` by exactly 1. -/
theorem rc_gt1_set_deep_copies (s : LiveState) (hwf : WellFormed s)
    (x i p : Nat) (v : Int) (obj : FlatArrObj)
    (hget : slotGet s.env x = some p) (hp : s.heap p = some obj) (hrcGt : obj.rc > 1) :
    let s' := opSet s x i v
    let q := s.nextId
    q ≠ p ∧
    slotGet s'.env x = some q ∧
    s'.nextId = s.nextId + 1 ∧
    s'.liveCount = s.liveCount + 1 ∧
    s'.heap p = some { obj with rc := obj.rc - 1 } ∧
    s'.heap q = some { rc := 1, cap := obj.cap, elems := obj.elems.set i v } := by
  have hne1 : obj.rc ≠ 1 := by omega
  have hx : x < s.env.length := slotGet_some_lt s.env x p hget
  have hpLt : p < s.nextId := heap_some_lt s.heap s.nextId p obj hwf.bounded hp
  have hqp : s.nextId ≠ p := by omega
  have hpq : p ≠ s.nextId := by omega
  simp [opSet, cowUpdate, hget, hp, hne1, slotGet_slotSet_same s.env x _ hx,
        heapUpdate_same, heapUpdate_ne _ _ _ _ hpq, hqp]

/-- Theorem 29 (`rc > 1` `.push` Deep-Copy Slow Path):
    When `obj.rc > 1`, `opPush` allocates a fresh unique object at `q = s.nextId ≠ p`,
    decrements `p`'s `rc` by 1 while leaving `p`'s elements untouched, and increments
    `liveCount` by exactly 1. -/
theorem rc_gt1_push_deep_copies (s : LiveState) (hwf : WellFormed s)
    (x p : Nat) (v : Int) (obj : FlatArrObj)
    (hget : slotGet s.env x = some p) (hp : s.heap p = some obj) (hrcGt : obj.rc > 1) :
    let s' := opPush s x v
    let q := s.nextId
    q ≠ p ∧
    slotGet s'.env x = some q ∧
    s'.nextId = s.nextId + 1 ∧
    s'.liveCount = s.liveCount + 1 ∧
    s'.heap p = some { obj with rc := obj.rc - 1 } ∧
    s'.heap q = some { rc := 1, cap := growCap obj.cap (obj.elems.length + 1), elems := obj.elems ++ [v] } := by
  have hne1 : obj.rc ≠ 1 := by omega
  have hx : x < s.env.length := slotGet_some_lt s.env x p hget
  have hpLt : p < s.nextId := heap_some_lt s.heap s.nextId p obj hwf.bounded hp
  have hqp : s.nextId ≠ p := by omega
  have hpq : p ≠ s.nextId := by omega
  simp [opPush, cowUpdate, hget, hp, hne1, slotGet_slotSet_same s.env x _ hx,
        heapUpdate_same, heapUpdate_ne _ _ _ _ hpq, hqp]

/-- Program prefix that drops all root slots `0, 1, ..., n - 1`. -/
def dropAllProg : Nat → List Instr
  | 0 => []
  | n + 1 => .drop n :: dropAllProg n

theorem dropAllProg_clears_below (s : LiveState) (n : Nat) :
    ∀ x, x < n → slotGet (exec s (dropAllProg n)).env x = none := by
  induction n generalizing s with
  | zero =>
    intro x hx; omega
  | succ k ih =>
    intro x hx
    simp only [dropAllProg, exec, step]
    by_cases hxk : x = k
    · subst hxk
      -- `opDrop s x` clears slot `x`, and `dropAllProg x` only touches slots `< x`
      have hclear : ∀ (t : LiveState) (m : Nat),
          slotGet t.env x = none → m ≤ x → slotGet (exec t (dropAllProg m)).env x = none := by
        intro t m
        induction m generalizing t with
        | zero => intro h0 _; exact h0
        | succ j ihj =>
          intro h0 hj
          simp only [dropAllProg, exec, step]
          apply ihj (opDrop t j)
          · rw [opDrop_slotGet_ne t j x (by omega)]
            exact h0
          · omega
      exact hclear (opDrop s x) x (opDrop_slotGet_same s x) (Nat.le_refl x)
    · exact ih (opDrop s k) x (by omega)

theorem cowUpdate_env_len (s : LiveState) (x : Nat) (f : List Int → List Int)
    (nextCap : Nat → Nat → Nat) :
    (cowUpdate s x f nextCap).env.length = s.env.length := by
  unfold cowUpdate
  cases slotGet s.env x with
  | none => rfl
  | some p =>
    dsimp only
    cases s.heap p with
    | none => rfl
    | some obj =>
      dsimp only
      by_cases hrc : obj.rc = 1 <;> simp [hrc, slotSet_length]

theorem exec_env_len (s : LiveState) (prog : List Instr) :
    (exec s prog).env.length = s.env.length := by
  induction prog generalizing s with
  | nil => rfl
  | cons ins rest ih =>
    simp only [exec]
    rw [ih]
    cases ins with
    | alloc dst elems =>
      simp only [step]
      unfold opAlloc
      by_cases h : dst < s.env.length <;> simp [h, slotSet_length, opDrop_env_len]
    | dup src dst =>
      simp only [step]
      unfold opDup
      by_cases h1 : dst < s.env.length
      · simp only [h1, ↓reduceIte]
        by_cases h2 : src = dst
        · simp [h2]
        · simp only [h2, ↓reduceIte]
          cases slotGet (opDrop s dst).env src with
          | none => exact opDrop_env_len s dst
          | some p =>
            dsimp only
            cases (opDrop s dst).heap p with
            | none => exact opDrop_env_len s dst
            | some _ => simp [slotSet_length, opDrop_env_len]
      · simp [h1]
    | drop x =>
      simp only [step]
      exact opDrop_env_len s x
    | set x i v =>
      simp only [step]
      exact cowUpdate_env_len s x (fun xs => xs.set i v) (fun cap _ => cap)
    | push x v =>
      simp only [step]
      exact cowUpdate_env_len s x (fun xs => xs ++ [v]) growCap

/-- Theorem 30 (End-to-End Exact Live-Object Conservation):
    Starting from `emptyState n`, executing any flat-array Perceus CoW program
    `prog` and then dropping all `n` root slots returns `liveCount = 0` and
    leaves zero live objects anywhere in the heap. -/
theorem dropAll_conserves_zero_live (n : Nat) (prog : List Instr) :
    let sFinal := exec (exec (emptyState n) prog) (dropAllProg n)
    sFinal.liveCount = 0 ∧ ∀ p, sFinal.heap p = none := by
  let sMid := exec (emptyState n) prog
  let sFinal := exec sMid (dropAllProg n)
  have hwfMid : WellFormed sMid :=
    exec_preserves_wellFormed (emptyState n) (emptyState_wellFormed n) prog
  have hwfFinal : WellFormed sFinal :=
    exec_preserves_wellFormed sMid hwfMid (dropAllProg n)
  have hlenFinal : sFinal.env.length = n := by
    rw [exec_env_len, exec_env_len]
    simp [emptyState]
  apply wellFormed_all_dropped_zero_live sFinal hwfFinal
  intro x
  by_cases hx : x < n
  · exact dropAllProg_clears_below sMid n x hx
  · exact slotGet_ge_len sFinal.env x (by omega)

/-! ============================================================================
    Part 5: Fail-Closed Negative-Control Counterexamples
    ============================================================================ -/

/-- Buggy `.set` that omits the `rc == 1` uniqueness guard and mutates in-place
    even when `rc > 1`. -/
def buggySetNoCow (s : LiveState) (x i : Nat) (v : Int) : LiveState :=
  match slotGet s.env x with
  | none => s
  | some p =>
    match s.heap p with
    | none => s
    | some obj =>
      { s with heap := heapUpdate s.heap p (some { obj with elems := obj.elems.set i v }) }

/-- Buggy `.push` that omits the `rc == 1` uniqueness guard and appends in-place
    even when `rc > 1`. -/
def buggyPushNoCow (s : LiveState) (x : Nat) (v : Int) : LiveState :=
  match slotGet s.env x with
  | none => s
  | some p =>
    match s.heap p with
    | none => s
    | some obj =>
      { s with heap := heapUpdate s.heap p (some { obj with cap := growCap obj.cap (obj.elems.length + 1), elems := obj.elems ++ [v] }) }

/-- Buggy `drop` that unconditionally frees the object even when `rc > 1`. -/
def buggyDropAlwaysFree (s : LiveState) (x : Nat) : LiveState :=
  match slotGet s.env x with
  | none => s
  | some p =>
    { heap := heapUpdate s.heap p none
      env := slotSet s.env x none
      nextId := s.nextId
      liveCount := s.liveCount - 1 }

/-- Buggy CoW `.set` that allocates a deep copy when `rc > 1` but forgets to
    decrement the original object's `rc`. -/
def buggyCowNoDec (s : LiveState) (x i : Nat) (v : Int) : LiveState :=
  match slotGet s.env x with
  | none => s
  | some p =>
    match s.heap p with
    | none => s
    | some obj =>
      let q := s.nextId
      { heap := heapUpdate s.heap q (some { rc := 1, cap := obj.cap, elems := obj.elems.set i v })
        env := slotSet s.env x (some q)
        nextId := s.nextId + 1
        liveCount := s.liveCount + 1 }

/-- Shared `rc == 2` witness state: slots `0` and `1` both alias `[10, 20]`. -/
def sharedWitness : LiveState :=
  exec (emptyState 2) [.alloc 0 [10, 20], .dup 0 1]

/-- Theorem 31 (Negative Control 1):
    Omitting the `rc == 1` CoW check in `.set` corrupts the aliased slot `1`,
    breaking pure persistent array refinement. -/
theorem neg_unsafe_set_rc2_corrupts_alias :
    absGet (buggySetNoCow sharedWitness 0 0 99) 1 ≠ absGet sharedWitness 1 ∧
    absEnv (buggySetNoCow sharedWitness 0 0 99) ≠ pureSet (absEnv sharedWitness) 0 0 99 := by
  decide

/-- Theorem 32 (Negative Control 2):
    Omitting the `rc == 1` CoW check in `.push` corrupts the aliased slot `1`,
    breaking pure persistent array refinement. -/
theorem neg_unsafe_push_rc2_corrupts_alias :
    absGet (buggyPushNoCow sharedWitness 0 30) 1 ≠ absGet sharedWitness 1 ∧
    absEnv (buggyPushNoCow sharedWitness 0 30) ≠ purePush (absEnv sharedWitness) 0 30 := by
  decide

/-- Theorem 33 (Negative Control 3):
    Unconditionally freeing a shared `rc == 2` flat array on `drop` causes a
    Use-After-Free in surviving slot `1` and violates `WellFormed`. -/
theorem neg_unsafe_free_rc2_causes_uaf :
    let sBad := buggyDropAlwaysFree sharedWitness 0
    slotGet sBad.env 1 = some 0 ∧
    sBad.heap 0 = none ∧
    ¬ WellFormed sBad := by
  refine ⟨by decide, by decide, ?_⟩
  intro hwf
  rcases wellFormed_no_uaf (buggyDropAlwaysFree sharedWitness 0) hwf 1 0 (by decide) with ⟨obj, hp, _⟩
  have hnone : (buggyDropAlwaysFree sharedWitness 0).heap 0 = none := by decide
  rw [hnone] at hp
  contradiction

/-- Theorem 34 (Negative Control 4):
    Deep-copying on `rc == 2` without decrementing the original object's `rc`
    breaks `WellFormed` and leaks a live object (`liveCount = 1 ≠ 0`) even
    after every root slot is dropped. -/
theorem neg_cow_without_rc_dec_leaks_live_count :
    let sLeaky := buggyCowNoDec sharedWitness 0 0 99
    let sAfterDropAll := exec sLeaky (dropAllProg 2)
    ¬ WellFormed sLeaky ∧
    sAfterDropAll.liveCount = 1 := by
  refine ⟨?_, by decide⟩
  intro hwf
  have hrc := hwf.rcExact 0
  have h0 : (buggyCowNoDec sharedWitness 0 0 99).heap 0 =
      some { rc := 2, cap := 4, elems := [10, 20] } := by decide
  have hrr : rootRefs (buggyCowNoDec sharedWitness 0 0 99).env 0 = 1 := by decide
  simp only [h0, hrr] at hrc
  omega

/-! ============================================================================
    Part 6: Zero-Trust Axiom Verification Audit
    ============================================================================ -/

/--
info: 'ZedVerify.FlatArrCowUniqSound.emptyState_wellFormed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.emptyState_wellFormed

/--
info: 'ZedVerify.FlatArrCowUniqSound.wellFormed_no_uaf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.wellFormed_no_uaf

/--
info: 'ZedVerify.FlatArrCowUniqSound.wellFormed_no_leaks' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.wellFormed_no_leaks

/--
info: 'ZedVerify.FlatArrCowUniqSound.wellFormed_all_dropped_zero_live' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.wellFormed_all_dropped_zero_live

/--
info: 'ZedVerify.FlatArrCowUniqSound.wellFormed_rc1_unique_owner' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.wellFormed_rc1_unique_owner

/--
info: 'ZedVerify.FlatArrCowUniqSound.opSet_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.opSet_preserves_wellFormed

/--
info: 'ZedVerify.FlatArrCowUniqSound.opPush_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.opPush_preserves_wellFormed

/--
info: 'ZedVerify.FlatArrCowUniqSound.exec_preserves_wellFormed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.exec_preserves_wellFormed

/--
info: 'ZedVerify.FlatArrCowUniqSound.read_refines_pure' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.read_refines_pure

/--
info: 'ZedVerify.FlatArrCowUniqSound.exec_refines_pure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.exec_refines_pure

/--
info: 'ZedVerify.FlatArrCowUniqSound.cow_set_preserves_other_slot' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.cow_set_preserves_other_slot

/--
info: 'ZedVerify.FlatArrCowUniqSound.cow_push_preserves_other_slot' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.cow_push_preserves_other_slot

/--
info: 'ZedVerify.FlatArrCowUniqSound.rc1_set_inplace_zero_alloc' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.rc1_set_inplace_zero_alloc

/--
info: 'ZedVerify.FlatArrCowUniqSound.rc1_push_inplace_zero_new_obj' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.rc1_push_inplace_zero_new_obj

/--
info: 'ZedVerify.FlatArrCowUniqSound.rc1_push_spare_cap_preserves_cap' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.rc1_push_spare_cap_preserves_cap

/--
info: 'ZedVerify.FlatArrCowUniqSound.rc_gt1_set_deep_copies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.rc_gt1_set_deep_copies

/--
info: 'ZedVerify.FlatArrCowUniqSound.rc_gt1_push_deep_copies' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.rc_gt1_push_deep_copies

/--
info: 'ZedVerify.FlatArrCowUniqSound.dropAll_conserves_zero_live' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.dropAll_conserves_zero_live

/--
info: 'ZedVerify.FlatArrCowUniqSound.neg_unsafe_set_rc2_corrupts_alias' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.neg_unsafe_set_rc2_corrupts_alias

/--
info: 'ZedVerify.FlatArrCowUniqSound.neg_unsafe_push_rc2_corrupts_alias' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.neg_unsafe_push_rc2_corrupts_alias

/--
info: 'ZedVerify.FlatArrCowUniqSound.neg_unsafe_free_rc2_causes_uaf' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.neg_unsafe_free_rc2_causes_uaf

/--
info: 'ZedVerify.FlatArrCowUniqSound.neg_cow_without_rc_dec_leaks_live_count' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.FlatArrCowUniqSound.neg_cow_without_rc_dec_leaks_live_count

end ZedVerify.FlatArrCowUniqSound
