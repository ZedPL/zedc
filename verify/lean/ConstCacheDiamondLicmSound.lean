/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Loop-Invariant `s1_const_cache_get` / `s1_const_cache_put` Diamond Hoisting,
  Dedicated-Exit & Read-Only Array Preservation, and Exact Perceus RC Balance
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/ConstCacheDiamondLicmSound.lean
  Mirrors:
    - `zed/selfhost/stage1_driver/ir_opt_licm_arr_const.zed`
        (loop-invariant `s1_const_cache_get` / `s1_const_cache_put` diamond matcher,
         dedicated-exit CFG verifier, read-only array escape analysis, preheader
         hoisting, and dedicated-exit `s1_rc_drop` placement)
    - `zed/selfhost/stage1_driver/ir_opt_licm_arr.zed`
        (`NatLoop`, `find_loops`, `inv`, `arr_ro`)
    - `zed/selfhost/stage1_driver/lower_ret.zed`
        (`is_cacheable_const_getter`, `emit_const_cache_prologue`,
         `emit_cached_const_return_em`)
    - `zed/selfhost/stage1_driver/rt_shim.c`
        (`S1_RC_IMMORTAL`, `s1_const_is_immortal_leaf`, `s1_const_cache_get`,
         `s1_const_cache_put`, `s1_rc_dup`, `s1_rc_drop`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive/standard-kernel
  proofs only; zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Perceus RC States, Heap Store & `s1_const_cache` Operational Semantics
      - `Addr`, `ConstSlot`, `BlockId`, `RcState` (`.live n` vs `.immortal`), `ObjKind`
      - `HeapObj` with exact `dups`/`drops` audit counters and `mutated` flag
      - `RuntimeState`, `rcDup`, `rcDrop`, `allocArr`, `constCacheGet`, `constCachePut`,
        `arrRead`, `arrLen`, `arrMutateInPlace`
      - `StateWf` well-formedness invariant and full preservation lemmas across all primitives
      - `ObjSemEq` & `StateSemEq` semantic equivalence relation (exact `faulted`, `cache`,
        `heap.length`, `kind`, `elems`, `rc`, `mutated`)
      - Exact RC cancellation & balance lemmas for both immortal and non-immortal cached objects

    Part 2 — CFG Representation, Natural Loops & Dedicated-Exit Analysis
      - `CfgGraph`, `NatLoopSpec`, `LoopStructuralWf`, `HasDedicatedExit`
      - Decidable checkers `loopStructuralWfBool`, `hasDedicatedExitBool` with exact
        soundness bridges to propositional specs
      - CFG execution trace model (`ValidPath`, `countVisits`, `EndsAtReturn`)
      - Exact path-level theorem `validPath_entry_preheader_exit_eq`: every terminating CFG
        path visits `lp.preheader` and `lp.exitBlock` the EXACT same number of times

    Part 3 — `s1_const_cache_get`/`s1_const_cache_put` Diamond Semantics & Read-Only Array Guard
      - `ConstDiamond`, `evalDiamond`, `LoopBodyOp`, `opIsReadOnly`, `bodyIsReadOnly`,
        `canHoistConstDiamond`
      - Diamond well-formedness preservation, cache establishment, address idempotence,
        element preservation, and exact Perceus RC balance after `evalDiamond` + `rcDrop`
      - Read-only body preservation (`evalBodyOps_readOnly_preserves_stateSemEq`,
        `evalBodyOps_readOnly_congr`)

    Part 4 — Unhoisted vs. Hoisted Loop Semantics, Multi-Step Bisimulation & O(1) Reduction
      - `execUnhoistedLoop`, `execHoistedLoop`, `execGuardedHoistedLoop`
      - Inductive multi-iteration bisimulation proving:
        * exact accumulator equality for ALL trip counts `iters : Nat` (0, 1, n+1),
        * exact `StateSemEq` (heap, cache, RC) for all `iters ≥ 1` (cold or warm) and all
          `iters : Nat` (warm cache or guarded hoist),
        * exact Perceus RC balance across preheader init and dedicated-exit drop on `iters = 0`,
        * strict `O(1)` vs `O(iters)` cache-get and RC-drop reduction

    Part 5 — End-to-End CFG Perceus Balance & Master Soundness Theorem
      - `hoisted_cfg_path_rc_balance`: exact `inits = drops` on 100% of terminating CFG paths
      - `const_cache_diamond_licm_sound`: master end-to-end soundness theorem

    Part 6 — Explicit Negative-Control Counterexample Theorems (`¬ ...`)
      - 8 constructive counterexamples proving strict necessity of every guard:
        (1) mutated array breaks read-only preservation & diverges,
        (2) non-dedicated early exit leaks Perceus RC,
        (3) shared exit with external entry triggers invalid drop / double-free fault,
        (4) missing exit drop on non-immortal cached object leaks Perceus RC,
        (5) failing to remove per-iteration body drop causes double-free fault,
        (6) loop-variant / mismatched cache slot diverges,
        (7) escaping unknown call rejected fail-closed by read-only guard,
        (8) multi-entry loop without unique preheader rejected fail-closed

    Part 7 — Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`) &
             Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/ConstCacheDiamondLicmSound.lean
-/

namespace ZedVerify.ConstCacheDiamondLicmSound

/-! ============================================================================
    Part 1: Perceus RC States, Heap Store & `s1_const_cache` Operational Semantics
    ============================================================================ -/

/-- Heap object address (0-based index into `RuntimeState.heap`). -/
abbrev Addr := Nat

/-- Constant-cache slot index passed to `s1_const_cache_get` / `s1_const_cache_put`. -/
abbrev ConstSlot := Nat

/-- Basic-block identifier in a Low-ZIR control-flow graph. -/
abbrev BlockId := Nat

/-- Perceus reference-count state on an `S1RcHdr`:
    - `.live 0` denotes a freed slot;
    - `.live (n + 1)` denotes a live RC-managed object with `n + 1` owners;
    - `.immortal` denotes `S1_RC_IMMORTAL` (`UINT64_MAX`), immune to dup/drop. -/
inductive RcState where
  | live (n : Nat) : RcState
  | immortal : RcState
  deriving DecidableEq, Repr

/-- Perceus `s1_rc_dup` transition on an `RcState`. -/
def RcState.inc : RcState → RcState
  | .live n   => .live (n + 1)
  | .immortal => .immortal

/-- Perceus `s1_rc_drop` transition on an `RcState`. -/
def RcState.dec : RcState → RcState
  | .live (n + 1) => .live n
  | .live 0       => .live 0
  | .immortal     => .immortal

/-- True iff the header represents a live (dereferenceable) heap object. -/
def RcState.isAlive : RcState → Bool
  | .live 0       => false
  | .live (_ + 1) => true
  | .immortal     => true

/-- True iff the header is uniquely owned (`rc == 1`, eligible for in-place COW). -/
def RcState.isUnique : RcState → Bool
  | .live 1 => true
  | _       => false

/-- True iff the header is immortal (`S1_RC_IMMORTAL`). -/
def RcState.isImmortal : RcState → Bool
  | .immortal => true
  | .live _   => false

@[simp] theorem RcState.inc_immortal : RcState.inc .immortal = .immortal := rfl
@[simp] theorem RcState.dec_immortal : RcState.dec .immortal = .immortal := rfl
@[simp] theorem RcState.inc_live (n : Nat) : RcState.inc (.live n) = .live (n + 1) := rfl
@[simp] theorem RcState.dec_live_succ (n : Nat) : RcState.dec (.live (n + 1)) = .live n := rfl
@[simp] theorem RcState.dec_live_zero : RcState.dec (.live 0) = .live 0 := rfl
@[simp] theorem RcState.isAlive_immortal : RcState.isAlive .immortal = true := rfl
@[simp] theorem RcState.isAlive_live_succ (n : Nat) : RcState.isAlive (.live (n + 1)) = true := rfl
@[simp] theorem RcState.isAlive_live_zero : RcState.isAlive (.live 0) = false := rfl

theorem RcState.dec_inc_eq_self : ∀ r : RcState, RcState.dec (RcState.inc r) = r
  | .live _   => rfl
  | .immortal => rfl

theorem RcState.inc_dec_eq_self_of_isAlive :
    ∀ r : RcState, r.isAlive = true → RcState.inc (RcState.dec r) = r
  | .live 0,       h => by simp at h
  | .live (_ + 1), _ => rfl
  | .immortal,     _ => rfl

theorem RcState.isAlive_inc (r : RcState) : (RcState.inc r).isAlive = true := by
  cases r <;> rfl

theorem RcState.isAlive_dec_of_ge_two :
    ∀ n : Nat, (RcState.dec (.live (n + 2))).isAlive = true := fun _ => rfl

/-- Heap object kind mirroring `S1_KIND_*` tags in `rt_shim.c`. -/
inductive ObjKind where
  | arrFlat : ObjKind
  | arrTrie : ObjKind
  | str     : ObjKind
  | box     : ObjKind
  deriving DecidableEq, Repr

/-- Eligibility predicate mirroring `s1_const_is_immortal_leaf` for flat leaf arrays. -/
def ObjKind.isImmortalLeafEligible : ObjKind → Bool
  | .arrFlat => true
  | .str     => true
  | .arrTrie => false
  | .box     => false

/-- A single heap-allocated object with Perceus RC state, payload, and audit counters. -/
structure HeapObj where
  kind    : ObjKind
  elems   : List Int
  rc      : RcState
  dups    : Nat := 0
  drops   : Nat := 0
  mutated : Bool := false
  deriving DecidableEq, Repr

/-- Decidable association-list constant cache mapping `ConstSlot` to `Option Addr`. -/
abbrev ConstCache := List (ConstSlot × Addr)

/-- Look up a `ConstSlot` in `ConstCache`. -/
def cacheLookup : ConstCache → ConstSlot → Option Addr
  | [], _ => none
  | (s, a) :: rest, slot => if s == slot then some a else cacheLookup rest slot

/-- Write-once insertion into `ConstCache`: preserves existing binding if `slot` is already bound. -/
def cacheInsertOnce (c : ConstCache) (slot : ConstSlot) (a : Addr) : ConstCache :=
  match cacheLookup c slot with
  | some _ => c
  | none   => (slot, a) :: c

theorem cacheLookup_nil (slot : ConstSlot) : cacheLookup [] slot = none := rfl

theorem cacheLookup_cons_eq (slot : ConstSlot) (a : Addr) (rest : ConstCache) :
    cacheLookup ((slot, a) :: rest) slot = some a := by
  simp [cacheLookup]

theorem cacheLookup_cons_ne {s slot : ConstSlot} (h : s ≠ slot) (a : Addr) (rest : ConstCache) :
    cacheLookup ((s, a) :: rest) slot = cacheLookup rest slot := by
  have hbeq : (s == slot) = false := beq_false_of_ne h
  simp [cacheLookup, hbeq]

theorem cacheLookup_insertOnce_hit {c : ConstCache} {slot : ConstSlot} {a0 a : Addr}
    (h : cacheLookup c slot = some a0) :
    cacheInsertOnce c slot a = c := by
  simp [cacheInsertOnce, h]

theorem cacheLookup_insertOnce_miss {c : ConstCache} {slot : ConstSlot} (a : Addr)
    (h : cacheLookup c slot = none) :
    cacheLookup (cacheInsertOnce c slot a) slot = some a := by
  simp [cacheInsertOnce, h, cacheLookup]

theorem cacheLookup_insertOnce_other {c : ConstCache} {s slot : ConstSlot} (a : Addr)
    (hne : s ≠ slot) :
    cacheLookup (cacheInsertOnce c s a) slot = cacheLookup c slot := by
  unfold cacheInsertOnce
  cases h : cacheLookup c s with
  | some _ => rfl
  | none   => exact cacheLookup_cons_ne hne a c

theorem cacheLookup_insertOnce_some_preserved {c : ConstCache} {s slot : ConstSlot} {a0 a : Addr}
    (h : cacheLookup c slot = some a0) :
    cacheLookup (cacheInsertOnce c s a) slot = some a0 := by
  by_cases hEq : s = slot
  · subst hEq
    rw [cacheLookup_insertOnce_hit h]
    exact h
  · rw [cacheLookup_insertOnce_other a hEq]
    exact h

/-- Complete runtime machine state for constant-cache LICM verification. -/
structure RuntimeState where
  heap       : List HeapObj
  cache      : ConstCache
  allocCount : Nat := 0
  dropCount  : Nat := 0
  faulted    : Bool := false
  deriving DecidableEq, Repr

/-- Safe 0-based list lookup helper. -/
def heapGet (heap : List HeapObj) (a : Addr) : Option HeapObj :=
  heap[a]?

/-- Functional update of a heap cell at address `a`. -/
def heapSet : List HeapObj → Addr → HeapObj → List HeapObj
  | [], _, _ => []
  | _ :: xs, 0, obj => obj :: xs
  | x :: xs, a + 1, obj => x :: heapSet xs a obj

theorem heapSet_length : ∀ (h : List HeapObj) (a : Addr) (obj : HeapObj),
    (heapSet h a obj).length = h.length
  | [], _, _ => rfl
  | _ :: _, 0, _ => rfl
  | _ :: xs, a + 1, obj => by simp [heapSet, heapSet_length xs a obj]

theorem heapGet_heapSet_eq : ∀ (h : List HeapObj) (a : Addr) (obj : HeapObj),
    a < h.length → heapGet (heapSet h a obj) a = some obj
  | [], _, _, hlt => by simp at hlt
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, a + 1, obj, hlt => by
    have hlt' : a < xs.length := Nat.lt_of_succ_lt_succ hlt
    simpa [heapGet, heapSet] using heapGet_heapSet_eq xs a obj hlt'

theorem heapGet_heapSet_ne : ∀ (h : List HeapObj) (a b : Addr) (obj : HeapObj),
    a ≠ b → heapGet (heapSet h a obj) b = heapGet h b
  | [], _, _, _, _ => rfl
  | _ :: _, 0, 0, _, hne => absurd rfl hne
  | _ :: _, 0, _ + 1, _, _ => rfl
  | _ :: _, _ + 1, 0, _, _ => rfl
  | _ :: xs, a + 1, b + 1, obj, hne => by
    have hne' : a ≠ b := fun h => hne (congrArg Nat.succ h)
    simpa [heapGet, heapSet] using heapGet_heapSet_ne xs a b obj hne'

theorem heapGet_append_left : ∀ (h : List HeapObj) (a : Addr) (obj : HeapObj),
    a < h.length → heapGet (h ++ [obj]) a = heapGet h a
  | [], _, _, hlt => by simp at hlt
  | _ :: _, 0, _, _ => rfl
  | _ :: xs, a + 1, obj, hlt => by
    have hlt' : a < xs.length := Nat.lt_of_succ_lt_succ hlt
    simpa [heapGet] using heapGet_append_left xs a obj hlt'

theorem heapGet_append_last : ∀ (h : List HeapObj) (obj : HeapObj),
    heapGet (h ++ [obj]) h.length = some obj
  | [], _ => rfl
  | _ :: xs, obj => by
    simp [heapGet]

theorem heapGet_some_lt : ∀ {h : List HeapObj} {a : Addr} {obj : HeapObj},
    heapGet h a = some obj → a < h.length
  | [], _, _, h => by simp [heapGet] at h
  | _ :: _, 0, _, _ => Nat.zero_lt_succ _
  | _ :: xs, a + 1, obj, h => by
    have h' : heapGet xs a = some obj := by simpa [heapGet] using h
    exact Nat.succ_lt_succ (heapGet_some_lt h')

theorem heapGet_none_of_ge : ∀ {h : List HeapObj} {a : Addr},
    h.length ≤ a → heapGet h a = none
  | [], _, _ => rfl
  | _ :: _, 0, hge => by simp at hge
  | _ :: xs, a + 1, hge => by
    have hge' : xs.length ≤ a := Nat.le_of_succ_le_succ hge
    simp [heapGet, hge']

/-- Perceus `s1_rc_dup(a)` operational semantics.
    Faults if `a` is out-of-bounds or already freed (`.live 0`).
    For `.immortal`, leaves `rc` unchanged; for `.live (n + 1)`, increments `rc` to `.live (n + 2)`. -/
def rcDup (st : RuntimeState) (a : Addr) : RuntimeState :=
  match heapGet st.heap a with
  | none => { st with faulted := true }
  | some obj =>
    if obj.rc.isAlive then
      let obj' : HeapObj := { obj with rc := obj.rc.inc, dups := obj.dups + 1 }
      { st with heap := heapSet st.heap a obj' }
    else
      { st with faulted := true }

/-- Perceus `s1_rc_drop(a)` operational semantics.
    Faults on invalid address or double-free (`.live 0`).
    For `.immortal`, leaves `rc` unchanged; for `.live (n + 1)`, decrements `rc` to `.live n`. -/
def rcDrop (st : RuntimeState) (a : Addr) : RuntimeState :=
  match heapGet st.heap a with
  | none => { st with faulted := true }
  | some obj =>
    if obj.rc.isAlive then
      let obj' : HeapObj := { obj with rc := obj.rc.dec, drops := obj.drops + 1 }
      { st with heap := heapSet st.heap a obj', dropCount := st.dropCount + 1 }
    else
      { st with faulted := true }

/-- Allocate a fresh heap array with initial RC `.live 1` (owned by the allocating caller). -/
def allocArr (st : RuntimeState) (kind : ObjKind) (elems : List Int) : RuntimeState × Addr :=
  let a : Addr := st.heap.length
  let obj : HeapObj := { kind := kind, elems := elems, rc := .live 1, dups := 0, drops := 0, mutated := false }
  ({ st with heap := st.heap ++ [obj], allocCount := st.allocCount + 1 }, a)

/-- Operational semantics of `s1_const_cache_get(slot)` mirroring `rt_shim.c`:
    - On cache miss: returns `(st, none)`.
    - On cache hit `some a`: calls `rcDup st a` (no-op on `.immortal`, `+1` on `.live`) and returns `(st', some a)`. -/
def constCacheGet (st : RuntimeState) (slot : ConstSlot) : RuntimeState × Option Addr :=
  match cacheLookup st.cache slot with
  | none   => (st, none)
  | some a => (rcDup st a, some a)

/-- Operational semantics of `s1_const_cache_put(slot, a)` mirroring `rt_shim.c`:
    - If `slot` is already populated (write-once guard), returns `(st, a)` unchanged.
    - If `slot` is empty:
      - If `allowImmortal = true` and `obj.kind.isImmortalLeafEligible = true`, promotes
        `obj.rc := .immortal` and installs `(slot, a)` into `st.cache`.
      - Otherwise, performs cache-owned `rcDup st a` (so the cache owns its own reference
        independently of the caller's returned reference) and installs `(slot, a)`. -/
def constCachePut (st : RuntimeState) (slot : ConstSlot) (a : Addr)
    (allowImmortal : Bool) : RuntimeState × Addr :=
  match cacheLookup st.cache slot with
  | some _ => (st, a)
  | none =>
    match heapGet st.heap a with
    | none => ({ st with faulted := true }, a)
    | some obj =>
      if !obj.rc.isAlive then
        ({ st with faulted := true }, a)
      else if allowImmortal && obj.kind.isImmortalLeafEligible then
        let obj' : HeapObj := { obj with rc := .immortal }
        ({ st with heap := heapSet st.heap a obj', cache := cacheInsertOnce st.cache slot a }, a)
      else
        let st1 := rcDup st a
        ({ st1 with cache := cacheInsertOnce st1.cache slot a }, a)

/-- Read element `idx` from a live array `a`. Returns `none` if freed or out-of-bounds. -/
def arrRead (st : RuntimeState) (a : Addr) (idx : Nat) : Option Int :=
  match heapGet st.heap a with
  | some obj => if obj.rc.isAlive then obj.elems[idx]? else none
  | none     => none

/-- Read length of a live array `a`. Returns `none` if freed or invalid. -/
def arrLen (st : RuntimeState) (a : Addr) : Option Nat :=
  match heapGet st.heap a with
  | some obj => if obj.rc.isAlive then some obj.elems.length else none
  | none     => none

/-- Functional list element update for modeling in-place array mutation. -/
def listSetInt : List Int → Nat → Int → List Int
  | [], _, _ => []
  | _ :: xs, 0, v => v :: xs
  | x :: xs, i + 1, v => x :: listSetInt xs i v

/-- Unchecked in-place array mutation (models a mutating op in a loop body). -/
def arrMutateInPlace (st : RuntimeState) (a : Addr) (idx : Nat) (v : Int) : RuntimeState :=
  match heapGet st.heap a with
  | none => { st with faulted := true }
  | some obj =>
    if obj.rc.isAlive then
      let obj' : HeapObj := { obj with elems := listSetInt obj.elems idx v, mutated := true }
      { st with heap := heapSet st.heap a obj' }
    else
      { st with faulted := true }

/-! ### Semantic State Equivalence (`StateSemEq`) & Well-Formedness (`StateWf`) -/

/-- Exact observable object equivalence: identical `kind`, `elems`, `rc`, and `mutated`
    (abstracting away only monotonic audit counters `dups` and `drops`). -/
structure ObjSemEq (o1 o2 : HeapObj) : Prop where
  kind_eq    : o1.kind = o2.kind
  elems_eq   : o1.elems = o2.elems
  rc_eq      : o1.rc = o2.rc
  mutated_eq : o1.mutated = o2.mutated

theorem ObjSemEq.refl (o : HeapObj) : ObjSemEq o o :=
  ⟨rfl, rfl, rfl, rfl⟩

theorem ObjSemEq.symm {o1 o2 : HeapObj} (h : ObjSemEq o1 o2) : ObjSemEq o2 o1 :=
  ⟨h.kind_eq.symm, h.elems_eq.symm, h.rc_eq.symm, h.mutated_eq.symm⟩

theorem ObjSemEq.trans {o1 o2 o3 : HeapObj} (h1 : ObjSemEq o1 o2) (h2 : ObjSemEq o2 o3) :
    ObjSemEq o1 o3 :=
  ⟨h1.kind_eq.trans h2.kind_eq, h1.elems_eq.trans h2.elems_eq,
   h1.rc_eq.trans h2.rc_eq, h1.mutated_eq.trans h2.mutated_eq⟩

/-- Exact observable runtime-state equivalence: identical `faulted`, identical `cache` lookup
    on all slots, identical `heap.length`, and `ObjSemEq` on EVERY heap address `a`. -/
structure StateSemEq (st1 st2 : RuntimeState) : Prop where
  faulted_eq : st1.faulted = st2.faulted
  cache_eq   : ∀ s, cacheLookup st1.cache s = cacheLookup st2.cache s
  len_eq     : st1.heap.length = st2.heap.length
  heap_eq    : ∀ a,
    match heapGet st1.heap a, heapGet st2.heap a with
    | some o1, some o2 => ObjSemEq o1 o2
    | none, none       => True
    | _, _             => False

theorem StateSemEq.refl (st : RuntimeState) : StateSemEq st st := by
  refine ⟨rfl, fun _ => rfl, rfl, fun a => ?_⟩
  cases heapGet st.heap a with
  | none   => trivial
  | some o => exact ObjSemEq.refl o

theorem StateSemEq.symm {st1 st2 : RuntimeState} (h : StateSemEq st1 st2) : StateSemEq st2 st1 := by
  refine ⟨h.faulted_eq.symm, fun s => (h.cache_eq s).symm, h.len_eq.symm, fun a => ?_⟩
  have ha := h.heap_eq a
  cases h1 : heapGet st1.heap a with
  | none =>
    cases h2 : heapGet st2.heap a with
    | none   => trivial
    | some _ => rw [h1, h2] at ha; exact False.elim ha
  | some _ =>
    cases h2 : heapGet st2.heap a with
    | none   => rw [h1, h2] at ha; exact False.elim ha
    | some _ => rw [h1, h2] at ha; exact ha.symm

theorem StateSemEq.trans {st1 st2 st3 : RuntimeState}
    (h1 : StateSemEq st1 st2) (h2 : StateSemEq st2 st3) : StateSemEq st1 st3 := by
  refine ⟨h1.faulted_eq.trans h2.faulted_eq,
          fun s => (h1.cache_eq s).trans (h2.cache_eq s),
          h1.len_eq.trans h2.len_eq,
          fun a => ?_⟩
  have ha1 := h1.heap_eq a
  have ha2 := h2.heap_eq a
  cases g1 : heapGet st1.heap a with
  | none =>
    cases g2 : heapGet st2.heap a with
    | none =>
      cases g3 : heapGet st3.heap a with
      | none   => trivial
      | some _ => rw [g2, g3] at ha2; exact False.elim ha2
    | some _ => rw [g1, g2] at ha1; exact False.elim ha1
  | some _ =>
    cases g2 : heapGet st2.heap a with
    | none => rw [g1, g2] at ha1; exact False.elim ha1
    | some _ =>
      cases g3 : heapGet st3.heap a with
      | none   => rw [g2, g3] at ha2; exact False.elim ha2
      | some _ => rw [g1, g2] at ha1; rw [g2, g3] at ha2; exact ha1.trans ha2

theorem StateSemEq.heapGet_some {st1 st2 : RuntimeState} (h : StateSemEq st1 st2)
    {a : Addr} {o1 : HeapObj} (hg1 : heapGet st1.heap a = some o1) :
    ∃ o2, heapGet st2.heap a = some o2 ∧ ObjSemEq o1 o2 := by
  have ha := h.heap_eq a
  rw [hg1] at ha
  cases hg2 : heapGet st2.heap a with
  | none    => rw [hg2] at ha; exact False.elim ha
  | some o2 => rw [hg2] at ha; exact ⟨o2, rfl, ha⟩

theorem StateSemEq.heapGet_none {st1 st2 : RuntimeState} (h : StateSemEq st1 st2)
    {a : Addr} (hg1 : heapGet st1.heap a = none) :
    heapGet st2.heap a = none := by
  have ha := h.heap_eq a
  rw [hg1] at ha
  cases hg2 : heapGet st2.heap a with
  | none   => rfl
  | some _ => rw [hg2] at ha; exact False.elim ha

theorem StateSemEq.arrRead_eq {st1 st2 : RuntimeState} (h : StateSemEq st1 st2)
    (a : Addr) (idx : Nat) : arrRead st1 a idx = arrRead st2 a idx := by
  unfold arrRead
  cases hg1 : heapGet st1.heap a with
  | none =>
    rw [h.heapGet_none hg1]
  | some o1 =>
    rcases h.heapGet_some hg1 with ⟨o2, hg2, ho⟩
    rw [hg2]; dsimp only []; rw [ho.rc_eq, ho.elems_eq]

theorem StateSemEq.arrLen_eq {st1 st2 : RuntimeState} (h : StateSemEq st1 st2)
    (a : Addr) : arrLen st1 a = arrLen st2 a := by
  unfold arrLen
  cases hg1 : heapGet st1.heap a with
  | none =>
    rw [h.heapGet_none hg1]
  | some o1 =>
    rcases h.heapGet_some hg1 with ⟨o2, hg2, ho⟩
    rw [hg2]; dsimp only []; rw [ho.rc_eq, ho.elems_eq]

/-- A cached object at `a` is well-formed if it exists in `heap` and is alive. -/
def CacheEntryWf (heap : List HeapObj) (a : Addr) : Prop :=
  ∃ obj, heapGet heap a = some obj ∧ obj.rc.isAlive = true

/-- Global runtime state well-formedness:
    1. Machine has not faulted (`st.faulted = false`).
    2. Every cached slot points to a live heap object. -/
structure StateWf (st : RuntimeState) : Prop where
  not_faulted : st.faulted = false
  cache_valid : ∀ slot a, cacheLookup st.cache slot = some a → CacheEntryWf st.heap a

theorem StateSemEq.preserves_wf {st1 st2 : RuntimeState} (heq : StateSemEq st1 st2)
    (hwf : StateWf st1) : StateWf st2 := by
  constructor
  · rw [← heq.faulted_eq]; exact hwf.not_faulted
  · intro slot a hlook2
    have hlook1 : cacheLookup st1.cache slot = some a := by rw [heq.cache_eq]; exact hlook2
    rcases hwf.cache_valid slot a hlook1 with ⟨o1, hg1, hal1⟩
    rcases heq.heapGet_some hg1 with ⟨o2, hg2, ho⟩
    exact ⟨o2, hg2, by rw [← ho.rc_eq]; exact hal1⟩

/-- Stronger RC predicate: object `a` has at least `k` live references (or is `.immortal`). -/
def HasAtLeastRc (heap : List HeapObj) (a : Addr) (k : Nat) : Prop :=
  ∃ obj, heapGet heap a = some obj ∧
    match obj.rc with
    | .immortal => True
    | .live n   => k ≤ n

theorem hasAtLeastRc_isAlive {heap : List HeapObj} {a : Addr} {k : Nat}
    (hk : 1 ≤ k) (h : HasAtLeastRc heap a k) : CacheEntryWf heap a := by
  rcases h with ⟨obj, hget, hrc⟩
  refine ⟨obj, hget, ?_⟩
  cases hrcEq : obj.rc with
  | immortal => rfl
  | live n =>
    rw [hrcEq] at hrc
    cases n with
    | zero => omega
    | succ _ => rfl

theorem rcDup_preserves_heap_len (st : RuntimeState) (a : Addr) :
    (rcDup st a).heap.length = st.heap.length := by
  unfold rcDup
  cases heapGet st.heap a with
  | none => rfl
  | some obj =>
    by_cases hal : obj.rc.isAlive = true
    · simp [hal, heapSet_length]
    · simp [hal]

theorem rcDrop_preserves_heap_len (st : RuntimeState) (a : Addr) :
    (rcDrop st a).heap.length = st.heap.length := by
  unfold rcDrop
  cases heapGet st.heap a with
  | none => rfl
  | some obj =>
    by_cases hal : obj.rc.isAlive = true
    · simp [hal, heapSet_length]
    · simp [hal]

theorem rcDup_preserves_cache (st : RuntimeState) (a : Addr) :
    (rcDup st a).cache = st.cache := by
  unfold rcDup
  cases heapGet st.heap a with
  | none => rfl
  | some obj =>
    by_cases hal : obj.rc.isAlive = true <;> simp [hal]

theorem rcDrop_preserves_cache (st : RuntimeState) (a : Addr) :
    (rcDrop st a).cache = st.cache := by
  unfold rcDrop
  cases heapGet st.heap a with
  | none => rfl
  | some obj =>
    by_cases hal : obj.rc.isAlive = true <;> simp [hal]

theorem rcDup_on_alive {st : RuntimeState} {a : Addr} {obj : HeapObj}
    (hget : heapGet st.heap a = some obj) (hal : obj.rc.isAlive = true) :
    rcDup st a = { st with heap := heapSet st.heap a { obj with rc := obj.rc.inc, dups := obj.dups + 1 } } := by
  simp [rcDup, hget, hal]

theorem rcDrop_on_alive {st : RuntimeState} {a : Addr} {obj : HeapObj}
    (hget : heapGet st.heap a = some obj) (hal : obj.rc.isAlive = true) :
    rcDrop st a = { st with
      heap := heapSet st.heap a { obj with rc := obj.rc.dec, drops := obj.drops + 1 },
      dropCount := st.dropCount + 1 } := by
  simp [rcDrop, hget, hal]

theorem rcDup_congr {st1 st2 : RuntimeState} (h : StateSemEq st1 st2) (a : Addr) :
    StateSemEq (rcDup st1 a) (rcDup st2 a) := by
  cases hg1 : heapGet st1.heap a with
  | none =>
    have hg2 := h.heapGet_none hg1
    simp only [rcDup, hg1, hg2]
    exact ⟨rfl, h.cache_eq, h.len_eq, h.heap_eq⟩
  | some o1 =>
    rcases h.heapGet_some hg1 with ⟨o2, hg2, ho⟩
    by_cases hal : o1.rc.isAlive = true
    · have hal2 : o2.rc.isAlive = true := by rw [← ho.rc_eq]; exact hal
      rw [rcDup_on_alive hg1 hal, rcDup_on_alive hg2 hal2]
      refine ⟨h.faulted_eq, h.cache_eq, ?_, ?_⟩
      · simp [heapSet_length, h.len_eq]
      · intro b
        by_cases hab : a = b
        · subst hab
          have hlt1 : a < st1.heap.length := heapGet_some_lt hg1
          have hlt2 : a < st2.heap.length := heapGet_some_lt hg2
          rw [heapGet_heapSet_eq _ _ _ hlt1, heapGet_heapSet_eq _ _ _ hlt2]
          exact ⟨ho.kind_eq, ho.elems_eq, congrArg RcState.inc ho.rc_eq, ho.mutated_eq⟩
        · rw [heapGet_heapSet_ne _ _ _ _ hab, heapGet_heapSet_ne _ _ _ _ hab]
          exact h.heap_eq b
    · have hal2 : o2.rc.isAlive = false := by
        rw [← ho.rc_eq]
        cases hc : o1.rc.isAlive with
        | false => rfl
        | true  => exact absurd hc hal
      have hal1 : o1.rc.isAlive = false := by
        cases hc : o1.rc.isAlive with
        | false => rfl
        | true  => exact absurd hc hal
      simp only [rcDup, hg1, hg2, hal1, hal2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, h.cache_eq, h.len_eq, h.heap_eq⟩

theorem rcDrop_congr {st1 st2 : RuntimeState} (h : StateSemEq st1 st2) (a : Addr) :
    StateSemEq (rcDrop st1 a) (rcDrop st2 a) := by
  cases hg1 : heapGet st1.heap a with
  | none =>
    have hg2 := h.heapGet_none hg1
    simp only [rcDrop, hg1, hg2]
    exact ⟨rfl, h.cache_eq, h.len_eq, h.heap_eq⟩
  | some o1 =>
    rcases h.heapGet_some hg1 with ⟨o2, hg2, ho⟩
    by_cases hal : o1.rc.isAlive = true
    · have hal2 : o2.rc.isAlive = true := by rw [← ho.rc_eq]; exact hal
      rw [rcDrop_on_alive hg1 hal, rcDrop_on_alive hg2 hal2]
      refine ⟨h.faulted_eq, h.cache_eq, ?_, ?_⟩
      · simp [heapSet_length, h.len_eq]
      · intro b
        by_cases hab : a = b
        · subst hab
          have hlt1 : a < st1.heap.length := heapGet_some_lt hg1
          have hlt2 : a < st2.heap.length := heapGet_some_lt hg2
          rw [heapGet_heapSet_eq _ _ _ hlt1, heapGet_heapSet_eq _ _ _ hlt2]
          exact ⟨ho.kind_eq, ho.elems_eq, congrArg RcState.dec ho.rc_eq, ho.mutated_eq⟩
        · rw [heapGet_heapSet_ne _ _ _ _ hab, heapGet_heapSet_ne _ _ _ _ hab]
          exact h.heap_eq b
    · have hal2 : o2.rc.isAlive = false := by
        rw [← ho.rc_eq]
        cases hc : o1.rc.isAlive with
        | false => rfl
        | true  => exact absurd hc hal
      have hal1 : o1.rc.isAlive = false := by
        cases hc : o1.rc.isAlive with
        | false => rfl
        | true  => exact absurd hc hal
      simp only [rcDrop, hg1, hg2, hal1, hal2, Bool.false_eq_true, ↓reduceIte]
      exact ⟨rfl, h.cache_eq, h.len_eq, h.heap_eq⟩

theorem rcDup_preserves_wf {st : RuntimeState} {a : Addr}
    (hwf : StateWf st) (halive : CacheEntryWf st.heap a) :
    StateWf (rcDup st a) := by
  rcases halive with ⟨obj, hget, hal⟩
  rw [rcDup_on_alive hget hal]
  constructor
  · exact hwf.not_faulted
  · intro slot b hlook
    by_cases hEq : a = b
    · subst hEq
      have hlt : a < st.heap.length := heapGet_some_lt hget
      refine ⟨{ obj with rc := obj.rc.inc, dups := obj.dups + 1 }, ?_, ?_⟩
      · exact heapGet_heapSet_eq st.heap a _ hlt
      · exact RcState.isAlive_inc obj.rc
    · rcases hwf.cache_valid slot b hlook with ⟨objB, hgetB, halB⟩
      refine ⟨objB, ?_, halB⟩
      rw [heapGet_heapSet_ne st.heap a b _ hEq]
      exact hgetB

theorem rcDrop_preserves_wf_of_ge_two {st : RuntimeState} {a : Addr}
    (hwf : StateWf st) (hrc2 : HasAtLeastRc st.heap a 2) :
    StateWf (rcDrop st a) := by
  rcases hrc2 with ⟨obj, hget, hrc⟩
  have hal : obj.rc.isAlive = true := by
    cases hEq : obj.rc with
    | immortal => rfl
    | live n =>
      rw [hEq] at hrc
      cases n with
      | zero => omega
      | succ _ => rfl
  rw [rcDrop_on_alive hget hal]
  constructor
  · exact hwf.not_faulted
  · intro slot b hlook
    by_cases hEq : a = b
    · subst hEq
      have hlt : a < st.heap.length := heapGet_some_lt hget
      refine ⟨{ obj with rc := obj.rc.dec, drops := obj.drops + 1 }, ?_, ?_⟩
      · exact heapGet_heapSet_eq st.heap a _ hlt
      · cases hrcEq : obj.rc with
        | immortal => rfl
        | live n =>
          rw [hrcEq] at hrc
          match n, hrc with
          | _ + 2, _ => rfl
    · rcases hwf.cache_valid slot b hlook with ⟨objB, hgetB, halB⟩
      refine ⟨objB, ?_, halB⟩
      rw [heapGet_heapSet_ne st.heap a b _ hEq]
      exact hgetB

theorem allocArr_preserves_wf {st : RuntimeState} (hwf : StateWf st)
    (kind : ObjKind) (elems : List Int) :
    StateWf (allocArr st kind elems).1 := by
  unfold allocArr
  constructor
  · exact hwf.not_faulted
  · intro slot b hlook
    rcases hwf.cache_valid slot b hlook with ⟨objB, hgetB, halB⟩
    have hlt : b < st.heap.length := heapGet_some_lt hgetB
    refine ⟨objB, ?_, halB⟩
    rw [heapGet_append_left st.heap b _ hlt]
    exact hgetB

theorem constCacheGet_preserves_wf {st : RuntimeState} (hwf : StateWf st) (slot : ConstSlot) :
    StateWf (constCacheGet st slot).1 := by
  unfold constCacheGet
  cases hlook : cacheLookup st.cache slot with
  | none => exact hwf
  | some a =>
    exact rcDup_preserves_wf hwf (hwf.cache_valid slot a hlook)

theorem constCachePut_preserves_wf {st : RuntimeState} {a : Addr}
    (hwf : StateWf st) (halive : CacheEntryWf st.heap a) (slot : ConstSlot) (allowImmortal : Bool) :
    StateWf (constCachePut st slot a allowImmortal).1 := by
  unfold constCachePut
  cases hlook : cacheLookup st.cache slot with
  | some _ => exact hwf
  | none =>
    rcases halive with ⟨obj, hget, hal⟩
    simp only [hget, hal, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases himm : (allowImmortal && obj.kind.isImmortalLeafEligible) = true
    · simp only [himm, ↓reduceIte]
      have hlt : a < st.heap.length := heapGet_some_lt hget
      constructor
      · exact hwf.not_faulted
      · intro s b hlook'
        by_cases hs : slot = s
        · subst hs
          rw [cacheLookup_insertOnce_miss a hlook] at hlook'
          injection hlook' with hab
          subst hab
          exact ⟨{ obj with rc := .immortal }, heapGet_heapSet_eq st.heap a _ hlt, rfl⟩
        · rw [cacheLookup_insertOnce_other a hs] at hlook'
          rcases hwf.cache_valid s b hlook' with ⟨objB, hgetB, halB⟩
          by_cases hab : a = b
          · subst hab
            exact ⟨{ obj with rc := .immortal }, heapGet_heapSet_eq st.heap a _ hlt, rfl⟩
          · refine ⟨objB, ?_, halB⟩
            rw [heapGet_heapSet_ne st.heap a b _ hab]
            exact hgetB
    · have himmF : (allowImmortal && obj.kind.isImmortalLeafEligible) = false := Bool.eq_false_iff.mpr himm
      simp only [himmF, Bool.false_eq_true, ↓reduceIte]
      have hwf1 : StateWf (rcDup st a) := rcDup_preserves_wf hwf ⟨obj, hget, hal⟩
      have hlt : a < st.heap.length := heapGet_some_lt hget
      constructor
      · exact hwf1.not_faulted
      · intro s b hlook'
        rw [rcDup_preserves_cache] at hlook'
        by_cases hs : slot = s
        · subst hs
          rw [cacheLookup_insertOnce_miss a hlook] at hlook'
          injection hlook' with hab
          subst hab
          rw [rcDup_on_alive hget hal]
          exact ⟨{ obj with rc := obj.rc.inc, dups := obj.dups + 1 },
                 heapGet_heapSet_eq st.heap a _ hlt, RcState.isAlive_inc obj.rc⟩
        · rw [cacheLookup_insertOnce_other a hs] at hlook'
          have hlook1 : cacheLookup (rcDup st a).cache s = some b := by
            rw [rcDup_preserves_cache]; exact hlook'
          exact hwf1.cache_valid s b hlook1

/-! ### Exact Perceus RC Balance Lemmas (`rcDup` / `rcDrop` Cancellation) -/

/-- For any live object `a`, `rcDrop (rcDup st a) a` is `StateSemEq` to `st`: exact RC,
    payload, cache, and fault state are 100% preserved! -/
theorem rcDrop_rcDup_stateSemEq {st : RuntimeState} {a : Addr} {obj : HeapObj}
    (hget : heapGet st.heap a = some obj) (hal : obj.rc.isAlive = true) :
    StateSemEq (rcDrop (rcDup st a) a) st := by
  have hlt : a < st.heap.length := heapGet_some_lt hget
  have h1 : rcDup st a = { st with heap := heapSet st.heap a { obj with rc := obj.rc.inc, dups := obj.dups + 1 } } :=
    rcDup_on_alive hget hal
  have hget1 : heapGet (rcDup st a).heap a = some { obj with rc := obj.rc.inc, dups := obj.dups + 1 } := by
    rw [h1]; exact heapGet_heapSet_eq st.heap a _ hlt
  have hal1 : (obj.rc.inc).isAlive = true := RcState.isAlive_inc obj.rc
  have h2 : rcDrop (rcDup st a) a =
      { (rcDup st a) with
        heap := heapSet (rcDup st a).heap a { obj with rc := obj.rc.inc.dec, dups := obj.dups + 1, drops := obj.drops + 1 },
        dropCount := (rcDup st a).dropCount + 1 } :=
    rcDrop_on_alive hget1 hal1
  have hdec : obj.rc.inc.dec = obj.rc := RcState.dec_inc_eq_self obj.rc
  refine ⟨by rw [h2, h1], fun _ => by rw [h2, h1], by rw [h2, heapSet_length, h1, heapSet_length], ?_⟩
  intro b
  by_cases hab : a = b
  · subst hab
    have hlt1 : a < (rcDup st a).heap.length := by rw [rcDup_preserves_heap_len]; exact hlt
    rw [h2, heapGet_heapSet_eq (rcDup st a).heap a _ hlt1, hget, hdec]
    exact ⟨rfl, rfl, rfl, rfl⟩
  · rw [h2, heapGet_heapSet_ne (rcDup st a).heap a b _ hab, h1, heapGet_heapSet_ne st.heap a b _ hab]
    cases heapGet st.heap b with
    | none   => trivial
    | some o => exact ObjSemEq.refl o

/-- Hitting a cached slot via `constCacheGet` and dropping the returned handle is `StateSemEq` to `st`. -/
theorem constCacheGet_hit_then_drop_stateSemEq {st : RuntimeState} {slot : ConstSlot} {a : Addr}
    (hwf : StateWf st) (hlook : cacheLookup st.cache slot = some a) :
    let (st1, res) := constCacheGet st slot
    res = some a ∧ StateSemEq (rcDrop st1 a) st := by
  rcases hwf.cache_valid slot a hlook with ⟨obj, hget, hal⟩
  refine ⟨by simp [hlook], ?_⟩
  simpa [constCacheGet, hlook] using rcDrop_rcDup_stateSemEq hget hal

/-- A fresh `allocArr` followed by `constCachePut` on an empty slot and `rcDrop` of the caller's
    handle leaves the newly cached object alive with exact cache-owned RC (`.immortal` if promoted,
    `.live 1` if non-immortal), zero faults, and zero perturbation to any pre-existing heap cell. -/
theorem alloc_put_drop_exact_cache_rc {st : RuntimeState} {slot : ConstSlot}
    (hwf : StateWf st) (hmiss : cacheLookup st.cache slot = none)
    (kind : ObjKind) (elems : List Int) (allowImmortal : Bool) :
    let (st1, a) := allocArr st kind elems
    let (st2, a') := constCachePut st1 slot a allowImmortal
    let st3 := rcDrop st2 a'
    a' = a ∧
    StateWf st3 ∧
    cacheLookup st3.cache slot = some a ∧
    (∀ s, s ≠ slot → cacheLookup st3.cache s = cacheLookup st.cache s) ∧
    (∃ obj', heapGet st3.heap a = some obj' ∧
      obj'.elems = elems ∧
      obj'.kind = kind ∧
      obj'.rc = (if allowImmortal && kind.isImmortalLeafEligible then .immortal else .live 1) ∧
      obj'.rc.isAlive = true) ∧
    (∀ b, b < st.heap.length → heapGet st3.heap b = heapGet st.heap b) := by
  dsimp only [allocArr]
  let a : Addr := st.heap.length
  let initObj : HeapObj := { kind := kind, elems := elems, rc := .live 1, dups := 0, drops := 0, mutated := false }
  let st1 : RuntimeState := { st with heap := st.heap ++ [initObj], allocCount := st.allocCount + 1 }
  have hget1 : heapGet st1.heap a = some initObj := heapGet_append_last st.heap initObj
  have hlt1 : a < st1.heap.length := by simp [st1, a]
  have hmiss1 : cacheLookup st1.cache slot = none := hmiss
  have hwf1 : StateWf st1 := allocArr_preserves_wf hwf kind elems
  by_cases himm : (allowImmortal && kind.isImmortalLeafEligible) = true
  · have hput : constCachePut st1 slot a allowImmortal =
        ({ st1 with
           heap := heapSet st1.heap a { initObj with rc := .immortal },
           cache := cacheInsertOnce st1.cache slot a }, a) := by
      simp [constCachePut, hmiss1, hget1, initObj, himm]
    rw [hput]
    let st2 : RuntimeState := { st1 with
      heap := heapSet st1.heap a { initObj with rc := .immortal },
      cache := cacheInsertOnce st1.cache slot a }
    have hwf2 : StateWf st2 := by
      have h := constCachePut_preserves_wf hwf1 ⟨initObj, hget1, rfl⟩ slot allowImmortal
      rw [hput] at h; exact h
    have hget2 : heapGet st2.heap a = some { initObj with rc := .immortal } :=
      heapGet_heapSet_eq st1.heap a _ hlt1
    have hrc2 : HasAtLeastRc st2.heap a 2 := ⟨{ initObj with rc := .immortal }, hget2, trivial⟩
    have hwf3 : StateWf (rcDrop st2 a) := rcDrop_preserves_wf_of_ge_two hwf2 hrc2
    have hdrop : rcDrop st2 a =
        { st2 with
          heap := heapSet st2.heap a { initObj with rc := .immortal, drops := 1 },
          dropCount := st2.dropCount + 1 } :=
      rcDrop_on_alive hget2 rfl
    refine ⟨rfl, hwf3, ?_, ?_, ?_, ?_⟩
    · rw [hdrop]; exact cacheLookup_insertOnce_miss a hmiss
    · intro s hne; rw [hdrop]; exact cacheLookup_insertOnce_other a (Ne.symm hne)
    · refine ⟨{ initObj with rc := .immortal, drops := 1 }, ?_, rfl, rfl, by simp [himm], rfl⟩
      rw [hdrop]
      have hlt2 : a < st2.heap.length := by simp [st2, heapSet_length, hlt1]
      exact heapGet_heapSet_eq st2.heap a _ hlt2
    · intro b hblt
      have hne : a ≠ b := Nat.ne_of_gt hblt
      rw [hdrop, heapGet_heapSet_ne st2.heap a b _ hne]
      dsimp only [st2]
      rw [heapGet_heapSet_ne st1.heap a b _ hne]
      exact heapGet_append_left st.heap b initObj hblt
  · have hput : constCachePut st1 slot a allowImmortal =
        ({ (rcDup st1 a) with cache := cacheInsertOnce (rcDup st1 a).cache slot a }, a) := by
      simp [constCachePut, hmiss1, hget1, initObj, himm]
    rw [hput]
    have hdup1 : rcDup st1 a =
        { st1 with heap := heapSet st1.heap a { initObj with rc := .live 2, dups := 1 } } :=
      rcDup_on_alive hget1 rfl
    let st2 : RuntimeState := { (rcDup st1 a) with cache := cacheInsertOnce (rcDup st1 a).cache slot a }
    have hwf2 : StateWf st2 := by
      have h := constCachePut_preserves_wf hwf1 ⟨initObj, hget1, rfl⟩ slot allowImmortal
      rw [hput] at h; exact h
    have hget2 : heapGet st2.heap a = some { initObj with rc := .live 2, dups := 1 } := by
      dsimp only [st2]; rw [hdup1]; exact heapGet_heapSet_eq st1.heap a _ hlt1
    have hrc2 : HasAtLeastRc st2.heap a 2 := ⟨{ initObj with rc := .live 2, dups := 1 }, hget2, Nat.le_refl 2⟩
    have hwf3 : StateWf (rcDrop st2 a) := rcDrop_preserves_wf_of_ge_two hwf2 hrc2
    have hdrop : rcDrop st2 a =
        { st2 with
          heap := heapSet st2.heap a { initObj with rc := .live 1, dups := 1, drops := 1 },
          dropCount := st2.dropCount + 1 } :=
      rcDrop_on_alive hget2 rfl
    refine ⟨rfl, hwf3, ?_, ?_, ?_, ?_⟩
    · rw [hdrop]; dsimp only [st2]; rw [rcDup_preserves_cache]; exact cacheLookup_insertOnce_miss a hmiss
    · intro s hne
      rw [hdrop]; dsimp only [st2]; rw [rcDup_preserves_cache]
      exact cacheLookup_insertOnce_other a (Ne.symm hne)
    · refine ⟨{ initObj with rc := .live 1, dups := 1, drops := 1 }, ?_, rfl, rfl, by simp [himm], rfl⟩
      rw [hdrop]
      have hlt2 : a < st2.heap.length := by
        dsimp only [st2]; rw [rcDup_preserves_heap_len]; exact hlt1
      exact heapGet_heapSet_eq st2.heap a _ hlt2
    · intro b hblt
      have hne : a ≠ b := Nat.ne_of_gt hblt
      rw [hdrop, heapGet_heapSet_ne st2.heap a b _ hne]
      dsimp only [st2]
      rw [hdup1, heapGet_heapSet_ne st1.heap a b _ hne]
      exact heapGet_append_left st.heap b initObj hblt

/-! ============================================================================
    Part 2: CFG Representation, Natural Loops & Dedicated-Exit Analysis
    ============================================================================ -/

/-- Decidable block membership in a list of block IDs. -/
def memBlock (b : BlockId) (bs : List BlockId) : Bool :=
  bs.any (fun x => x == b)

theorem memBlock_eq_true_iff (b : BlockId) (bs : List BlockId) :
    memBlock b bs = true ↔ b ∈ bs := by
  induction bs with
  | nil => simp [memBlock]
  | cons x xs ih =>
    simp only [memBlock, List.any_cons, Bool.or_eq_true, beq_iff_eq, List.mem_cons]
    constructor
    · intro h; cases h with
      | inl h => exact Or.inl h.symm
      | inr h => exact Or.inr (ih.mp h)
    · intro h; cases h with
      | inl h => exact Or.inl h.symm
      | inr h => exact Or.inr (ih.mpr h)

theorem memBlock_eq_false_iff (b : BlockId) (bs : List BlockId) :
    memBlock b bs = false ↔ b ∉ bs := by
  constructor
  · intro hf hmem
    have ht : memBlock b bs = true := (memBlock_eq_true_iff b bs).mpr hmem
    rw [hf] at ht; cases ht
  · intro hnot
    cases h : memBlock b bs with
    | false => rfl
    | true  => exact absurd ((memBlock_eq_true_iff b bs).mp h) hnot

/-- Control-Flow Graph (CFG) with explicit block list, entry block, and successor adjacency. -/
structure CfgGraph where
  blocks : List BlockId
  entry  : BlockId
  succs  : BlockId → List BlockId

/-- Natural loop descriptor mirroring `NatLoop` in `ir_opt_licm_arr.zed` plus `exitBlock`
    for `ir_opt_licm_arr_const.zed` diamond hoisting. -/
structure NatLoopSpec where
  preheader  : BlockId
  header     : BlockId
  latch      : BlockId
  bodyBlocks : List BlockId
  exitBlock  : BlockId
  deriving DecidableEq, Repr

/-- Directed CFG edge predicate: `t` is a successor of `b` in `cfg`. -/
def CfgEdge (cfg : CfgGraph) (b t : BlockId) : Prop :=
  t ∈ cfg.succs b

/-- Structural well-formedness of a single-preheader natural loop:
    1. `preheader`, `header`, `latch`, `exitBlock` are valid blocks in `cfg.blocks`.
    2. `header ∈ bodyBlocks`, `latch ∈ bodyBlocks`, `preheader ∉ bodyBlocks`, `exitBlock ∉ bodyBlocks`.
    3. `preheader ≠ exitBlock`.
    4. `preheader` unconditionally jumps ONLY to `header` (`cfg.succs preheader = [header]`).
    5. Single loop entry: every CFG edge `(p, b)` with `p ∉ bodyBlocks` and `b ∈ bodyBlocks`
       must satisfy `p = preheader ∧ b = header`.
    6. `entry ∉ bodyBlocks` and `entry ≠ exitBlock`. -/
structure LoopStructuralWf (cfg : CfgGraph) (lp : NatLoopSpec) : Prop where
  pre_in_cfg      : lp.preheader ∈ cfg.blocks
  hdr_in_cfg      : lp.header ∈ cfg.blocks
  lat_in_cfg      : lp.latch ∈ cfg.blocks
  exit_in_cfg     : lp.exitBlock ∈ cfg.blocks
  hdr_in_loop     : lp.header ∈ lp.bodyBlocks
  lat_in_loop     : lp.latch ∈ lp.bodyBlocks
  pre_not_in_loop : lp.preheader ∉ lp.bodyBlocks
  exit_not_in_lp  : lp.exitBlock ∉ lp.bodyBlocks
  pre_ne_exit     : lp.preheader ≠ lp.exitBlock
  pre_jmp_hdr     : cfg.succs lp.preheader = [lp.header]
  single_entry    : ∀ p b, p ∈ cfg.blocks → CfgEdge cfg p b →
                      p ∉ lp.bodyBlocks → b ∈ lp.bodyBlocks →
                      p = lp.preheader ∧ b = lp.header
  entry_outside   : cfg.entry ∉ lp.bodyBlocks
  entry_ne_exit   : cfg.entry ≠ lp.exitBlock

/-- Dedicated-exit predicate for `ir_opt_licm_arr_const.zed`:
    1. Unique loop exit: every CFG edge `(b, t)` exiting the loop (`b ∈ bodyBlocks`, `t ∉ bodyBlocks`)
       targets `t = lp.exitBlock`.
    2. Dedicated exit: every CFG edge `(p, lp.exitBlock)` entering `lp.exitBlock` comes from
       inside the loop (`p ∈ lp.bodyBlocks`). -/
structure HasDedicatedExit (cfg : CfgGraph) (lp : NatLoopSpec) : Prop where
  unique_loop_exit : ∀ b t, b ∈ lp.bodyBlocks → CfgEdge cfg b t → t ∉ lp.bodyBlocks → t = lp.exitBlock
  dedicated_preds  : ∀ p, p ∈ cfg.blocks → CfgEdge cfg p lp.exitBlock → p ∈ lp.bodyBlocks

/-- Executable decidable checker for `LoopStructuralWf`. -/
def loopStructuralWfBool (cfg : CfgGraph) (lp : NatLoopSpec) : Bool :=
  memBlock lp.preheader cfg.blocks &&
  memBlock lp.header cfg.blocks &&
  memBlock lp.latch cfg.blocks &&
  memBlock lp.exitBlock cfg.blocks &&
  memBlock lp.header lp.bodyBlocks &&
  memBlock lp.latch lp.bodyBlocks &&
  !(memBlock lp.preheader lp.bodyBlocks) &&
  !(memBlock lp.exitBlock lp.bodyBlocks) &&
  (lp.preheader != lp.exitBlock) &&
  (cfg.succs lp.preheader == [lp.header]) &&
  cfg.blocks.all (fun p =>
    if memBlock p lp.bodyBlocks then true
    else (cfg.succs p).all (fun b =>
      if memBlock b lp.bodyBlocks then (p == lp.preheader) && (b == lp.header)
      else true)) &&
  !(memBlock cfg.entry lp.bodyBlocks) &&
  (cfg.entry != lp.exitBlock)

/-- Executable decidable checker for `HasDedicatedExit`. -/
def hasDedicatedExitBool (cfg : CfgGraph) (lp : NatLoopSpec) : Bool :=
  lp.bodyBlocks.all (fun b =>
    (cfg.succs b).all (fun t =>
      if memBlock t lp.bodyBlocks then true else t == lp.exitBlock)) &&
  cfg.blocks.all (fun p =>
    if memBlock lp.exitBlock (cfg.succs p) then memBlock p lp.bodyBlocks else true)

theorem loopStructuralWfBool_sound {cfg : CfgGraph} {lp : NatLoopSpec}
    (h : loopStructuralWfBool cfg lp = true) : LoopStructuralWf cfg lp := by
  unfold loopStructuralWfBool at h
  simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩, h9⟩, h10⟩, h11⟩, h12⟩, h13⟩
  refine ⟨
    (memBlock_eq_true_iff _ _).mp h1,
    (memBlock_eq_true_iff _ _).mp h2,
    (memBlock_eq_true_iff _ _).mp h3,
    (memBlock_eq_true_iff _ _).mp h4,
    (memBlock_eq_true_iff _ _).mp h5,
    (memBlock_eq_true_iff _ _).mp h6,
    (memBlock_eq_false_iff _ _).mp h7,
    (memBlock_eq_false_iff _ _).mp h8,
    h9,
    h10,
    ?_,
    (memBlock_eq_false_iff _ _).mp h12,
    h13⟩
  intro p b hp hedge hpNot hbIn
  have hpF : memBlock p lp.bodyBlocks = false := (memBlock_eq_false_iff p lp.bodyBlocks).mpr hpNot
  have hbT : memBlock b lp.bodyBlocks = true := (memBlock_eq_true_iff b lp.bodyBlocks).mpr hbIn
  have h11p := h11 p hp
  simp only [hpF, Bool.false_eq_true, ↓reduceIte, List.all_eq_true] at h11p
  have h11pb := h11p b hedge
  simp only [hbT, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at h11pb
  exact h11pb

theorem hasDedicatedExitBool_sound {cfg : CfgGraph} {lp : NatLoopSpec}
    (h : hasDedicatedExitBool cfg lp = true) : HasDedicatedExit cfg lp := by
  unfold hasDedicatedExitBool at h
  simp only [Bool.and_eq_true, List.all_eq_true] at h
  rcases h with ⟨hExit, hPred⟩
  constructor
  · intro b t hb hedge htNot
    have htCheck := hExit b hb t hedge
    have htF : memBlock t lp.bodyBlocks = false := (memBlock_eq_false_iff t lp.bodyBlocks).mpr htNot
    simp only [htF, Bool.false_eq_true, ↓reduceIte, beq_iff_eq] at htCheck
    exact htCheck
  · intro p hp hedge
    have hpCheck := hPred p hp
    have heT : memBlock lp.exitBlock (cfg.succs p) = true :=
      (memBlock_eq_true_iff lp.exitBlock (cfg.succs p)).mpr hedge
    simp only [heT, ↓reduceIte] at hpCheck
    exact (memBlock_eq_true_iff p lp.bodyBlocks).mp hpCheck

/-! ### CFG Path Validity & Exact Visit-Count Conservation -/

/-- A valid finite execution path in `cfg`: every block is in `cfg.blocks` and consecutive
    blocks follow `CfgEdge`. -/
inductive ValidPath (cfg : CfgGraph) : List BlockId → Prop where
  | single {b : BlockId} (hb : b ∈ cfg.blocks) : ValidPath cfg [b]
  | step {b next : BlockId} {rest : List BlockId}
      (hb : b ∈ cfg.blocks)
      (hedge : CfgEdge cfg b next)
      (hrest : ValidPath cfg (next :: rest)) :
      ValidPath cfg (b :: next :: rest)

/-- Number of occurrences of block `target` along an execution path. -/
def countVisits (target : BlockId) : List BlockId → Nat
  | [] => 0
  | b :: rest => (if b == target then 1 else 0) + countVisits target rest

@[simp] theorem countVisits_nil (t : BlockId) : countVisits t [] = 0 := rfl
@[simp] theorem countVisits_cons (t b : BlockId) (rest : List BlockId) :
    countVisits t (b :: rest) = (if b == t then 1 else 0) + countVisits t rest := rfl

/-- Predicate: a non-empty path ends at a return/terminal block outside the loop
    and distinct from `lp.preheader` (since `preheader` unconditionally jumps to `header`). -/
def EndsAtReturn (lp : NatLoopSpec) : List BlockId → Prop
  | []      => True
  | [b]     => b ∉ lp.bodyBlocks ∧ b ≠ lp.preheader
  | _ :: xs => EndsAtReturn lp xs

/-- Fundamental CFG path balance invariant:
    Along ANY valid terminating path starting at `b`:
    - If `b ∈ lp.bodyBlocks` or `b = lp.exitBlock`, then `countVisits exit = countVisits pre + 1`.
    - Otherwise, `countVisits pre = countVisits exit`. -/
theorem validPath_preheader_exit_balance {cfg : CfgGraph} {lp : NatLoopSpec}
    (hstr : LoopStructuralWf cfg lp) (hded : HasDedicatedExit cfg lp) :
    ∀ path, ValidPath cfg path → EndsAtReturn lp path →
      match path with
      | [] => True
      | b :: _ =>
        if b ∈ lp.bodyBlocks ∨ b = lp.exitBlock then
          countVisits lp.exitBlock path = countVisits lp.preheader path + 1
        else
          countVisits lp.preheader path = countVisits lp.exitBlock path := by
  intro path hvp
  induction hvp with
  | @single b hb =>
    intro hend
    rcases hend with ⟨hbNotIn, hbNePre⟩
    by_cases hcond : b ∈ lp.bodyBlocks ∨ b = lp.exitBlock
    · simp only [hcond, ↓reduceIte]
      rcases hcond with hIn | hExit
      · exact absurd hIn hbNotIn
      · subst hExit
        have hne : (lp.exitBlock == lp.preheader) = false := beq_false_of_ne (Ne.symm hstr.pre_ne_exit)
        simp [countVisits, hne]
    · simp only [hcond, ↓reduceIte]
      have hneExit : b ≠ lp.exitBlock := fun h => hcond (Or.inr h)
      have h1 : (b == lp.preheader) = false := beq_false_of_ne hbNePre
      have h2 : (b == lp.exitBlock) = false := beq_false_of_ne hneExit
      simp [countVisits, h1, h2]
  | @step b next rest hb hedge hrest ih =>
    intro hend
    have ih' := ih hend
    by_cases hbIn : b ∈ lp.bodyBlocks
    · have hbNePre : b ≠ lp.preheader := fun h => hstr.pre_not_in_loop (h ▸ hbIn)
      have hbNeExit : b ≠ lp.exitBlock := fun h => hstr.exit_not_in_lp (h ▸ hbIn)
      have h1 : (b == lp.preheader) = false := beq_false_of_ne hbNePre
      have h2 : (b == lp.exitBlock) = false := beq_false_of_ne hbNeExit
      have hnextCond : next ∈ lp.bodyBlocks ∨ next = lp.exitBlock := by
        by_cases hnIn : next ∈ lp.bodyBlocks
        · exact Or.inl hnIn
        · exact Or.inr (hded.unique_loop_exit b next hbIn hedge hnIn)
      simp only [hnextCond, ↓reduceIte] at ih'
      simp only [Or.inl hbIn, ↓reduceIte, countVisits_cons, h1, h2, Bool.false_eq_true, Nat.zero_add]
      exact ih'
    · by_cases hbExit : b = lp.exitBlock
      · subst hbExit
        have h1 : (lp.exitBlock == lp.preheader) = false := beq_false_of_ne (Ne.symm hstr.pre_ne_exit)
        have hnextNotIn : next ∉ lp.bodyBlocks := by
          intro hnIn
          have hpre := (hstr.single_entry lp.exitBlock next hb hedge hstr.exit_not_in_lp hnIn).1
          exact hstr.pre_ne_exit hpre.symm
        have hnextNeExit : next ≠ lp.exitBlock := by
          intro hnExit
          subst hnExit
          exact hstr.exit_not_in_lp (hded.dedicated_preds lp.exitBlock hb hedge)
        have hnextCond : ¬ (next ∈ lp.bodyBlocks ∨ next = lp.exitBlock) := by
          intro hc; rcases hc with hIn | hEq
          · exact hnextNotIn hIn
          · exact hnextNeExit hEq
        simp only [hnextCond, ↓reduceIte] at ih'
        simp only [or_true, ↓reduceIte]
        rw [countVisits_cons lp.exitBlock, countVisits_cons lp.preheader]
        simp only [beq_self_eq_true, h1, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
        omega
      · have hcond : ¬ (b ∈ lp.bodyBlocks ∨ b = lp.exitBlock) := by
          intro hc; rcases hc with hIn | hEq
          · exact hbIn hIn
          · exact hbExit hEq
        simp only [hcond, ↓reduceIte]
        have h2 : (b == lp.exitBlock) = false := beq_false_of_ne hbExit
        by_cases hbPre : b = lp.preheader
        · subst hbPre
          have hnextHdr : next = lp.header := by
            unfold CfgEdge at hedge
            rw [hstr.pre_jmp_hdr] at hedge
            simpa using hedge
          have hnextIn : next ∈ lp.bodyBlocks := hnextHdr ▸ hstr.hdr_in_loop
          have hnextCond : next ∈ lp.bodyBlocks ∨ next = lp.exitBlock := Or.inl hnextIn
          simp only [hnextCond, ↓reduceIte] at ih'
          rw [countVisits_cons lp.preheader, countVisits_cons lp.exitBlock]
          simp only [beq_self_eq_true, h2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          omega
        · have h1 : (b == lp.preheader) = false := beq_false_of_ne hbPre
          have hnextNotIn : next ∉ lp.bodyBlocks := by
            intro hnIn
            have hpre := (hstr.single_entry b next hb hedge hbIn hnIn).1
            exact hbPre hpre
          have hnextNeExit : next ≠ lp.exitBlock := by
            intro hnExit
            subst hnExit
            exact hbIn (hded.dedicated_preds b hb hedge)
          have hnextCond : ¬ (next ∈ lp.bodyBlocks ∨ next = lp.exitBlock) := by
            intro hc; rcases hc with hIn | hEq
            · exact hnextNotIn hIn
            · exact hnextNeExit hEq
          simp only [hnextCond, ↓reduceIte] at ih'
          simp only [countVisits_cons, h1, h2, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]
          exact ih'

/-- Corollary: Every terminating execution path starting at `cfg.entry` visits `lp.preheader`
    and `lp.exitBlock` the EXACT same number of times (`inits = drops`)! -/
theorem validPath_entry_preheader_exit_eq {cfg : CfgGraph} {lp : NatLoopSpec}
    (hstr : LoopStructuralWf cfg lp) (hded : HasDedicatedExit cfg lp)
    {rest : List BlockId}
    (hvp : ValidPath cfg (cfg.entry :: rest))
    (hend : EndsAtReturn lp (cfg.entry :: rest)) :
    countVisits lp.preheader (cfg.entry :: rest) = countVisits lp.exitBlock (cfg.entry :: rest) := by
  have h := validPath_preheader_exit_balance hstr hded (cfg.entry :: rest) hvp hend
  have hcond : ¬ (cfg.entry ∈ lp.bodyBlocks ∨ cfg.entry = lp.exitBlock) := by
    intro hc; rcases hc with hIn | hEq
    · exact hstr.entry_outside hIn
    · exact hstr.entry_ne_exit hEq
  simpa [hcond] using h

/-! ============================================================================
    Part 3: `s1_const_cache_get`/`s1_const_cache_put` Diamond & Read-Only Guard
    ============================================================================ -/

/-- Formal specification of a loop-invariant `s1_const_cache_get` / `s1_const_cache_put`
    diamond as lowered by `lower_ret.zed` and matched by `ir_opt_licm_arr_const.zed`. -/
structure ConstDiamond where
  slot          : ConstSlot
  kind          : ObjKind
  constElems    : List Int
  allowImmortal : Bool
  dropInBody    : Bool
  deriving DecidableEq, Repr

/-- Operational semantics of a single `s1_const_cache_get` / `s1_const_cache_put` diamond:
    1. Calls `constCacheGet st d.slot`.
    2. On hit (`some a`), returns `(st1, a)` (caller owns a dup'd ref or immortal ref).
    3. On miss (`none`), allocates `d.constElems` via `allocArr`, stores it via
       `constCachePut st2 d.slot a d.allowImmortal`, and returns `(st3, a)`. -/
def evalDiamond (st : RuntimeState) (d : ConstDiamond) : RuntimeState × Addr :=
  match constCacheGet st d.slot with
  | (st1, some a) => (st1, a)
  | (st1, none)   =>
    let (st2, a) := allocArr st1 d.kind d.constElems
    constCachePut st2 d.slot a d.allowImmortal

/-- Loop body operations acting on the loop-invariant cached array `arr`. -/
inductive LoopBodyOp where
  | readIdx    (idxFn : Nat → Nat)        : LoopBodyOp
  | addLen                                : LoopBodyOp
  | dupAndDrop                            : LoopBodyOp
  | scalarStep (stepFn : Int → Nat → Int) : LoopBodyOp
  | mutateIdx  (idx : Nat) (val : Int)    : LoopBodyOp
  | escapeCall                            : LoopBodyOp

/-- Decidable read-only guard mirroring `arr_ro` in `ir_opt_licm_arr.zed` / `ir_opt_licm_arr_const.zed`:
    permits element reads (`s1_arr_get*`), length loads (`s1_arr_len`), balanced `s1_rc_dup`/`drop`,
    and pure scalar instructions; rejects in-place mutations and unknown escaping calls. -/
def opIsReadOnly : LoopBodyOp → Bool
  | .readIdx _     => true
  | .addLen        => true
  | .dupAndDrop    => true
  | .scalarStep _  => true
  | .mutateIdx _ _ => false
  | .escapeCall    => false

/-- Decidable read-only guard for an entire loop body. -/
def bodyIsReadOnly (ops : List LoopBodyOp) : Bool :=
  ops.all opIsReadOnly

/-- Complete decidable compiler legality guard for `ir_opt_licm_arr_const.zed`:
    1. Loop has valid single-preheader natural loop structure (`loopStructuralWfBool`).
    2. Loop has a unique, dedicated exit block (`hasDedicatedExitBool`).
    3. The unhoisted diamond drops its fetched handle in the loop body (`d.dropInBody = true`).
    4. All loop-body operations on the cached array are strictly read-only (`bodyIsReadOnly`). -/
def canHoistConstDiamond (cfg : CfgGraph) (lp : NatLoopSpec) (d : ConstDiamond)
    (ops : List LoopBodyOp) : Bool :=
  loopStructuralWfBool cfg lp &&
  hasDedicatedExitBool cfg lp &&
  d.dropInBody &&
  bodyIsReadOnly ops

/-- Single-instruction operational semantics of `LoopBodyOp`. -/
def evalBodyOp (st : RuntimeState) (arr : Addr) (iter : Nat) (acc : Int) :
    LoopBodyOp → RuntimeState × Int
  | .readIdx idxFn =>
    match arrRead st arr (idxFn iter) with
    | some v => (st, acc + v)
    | none   =>
      match heapGet st.heap arr with
      | some obj => if obj.rc.isAlive then (st, acc) else ({ st with faulted := true }, acc)
      | none     => ({ st with faulted := true }, acc)
  | .addLen =>
    match arrLen st arr with
    | some n => (st, acc + Int.ofNat n)
    | none   => ({ st with faulted := true }, acc)
  | .dupAndDrop => (rcDrop (rcDup st arr) arr, acc)
  | .scalarStep f => (st, f acc iter)
  | .mutateIdx idx val => (arrMutateInPlace st arr idx val, acc)
  | .escapeCall => ({ st with faulted := true }, acc)

/-- Multi-instruction operational semantics of a loop body. -/
def evalBodyOps (st : RuntimeState) (arr : Addr) (iter : Nat) :
    List LoopBodyOp → Int → RuntimeState × Int
  | [], acc => (st, acc)
  | op :: rest, acc =>
    let (st1, acc1) := evalBodyOp st arr iter acc op
    evalBodyOps st1 arr iter rest acc1

/-! ### Diamond Preservation, Idempotence & RC Balance Lemmas -/

theorem evalDiamond_hit {st : RuntimeState} {d : ConstDiamond} {a : Addr}
    (hlook : cacheLookup st.cache d.slot = some a) :
    evalDiamond st d = (rcDup st a, a) := by
  simp [evalDiamond, constCacheGet, hlook]

theorem evalDiamond_miss {st : RuntimeState} {d : ConstDiamond}
    (hmiss : cacheLookup st.cache d.slot = none) :
    evalDiamond st d =
      let (st2, a) := allocArr st d.kind d.constElems
      constCachePut st2 d.slot a d.allowImmortal := by
  simp [evalDiamond, constCacheGet, hmiss]

theorem evalDiamond_preserves_wf {st : RuntimeState} (hwf : StateWf st) (d : ConstDiamond) :
    StateWf (evalDiamond st d).1 := by
  cases hlook : cacheLookup st.cache d.slot with
  | some a =>
    rw [evalDiamond_hit hlook]
    exact rcDup_preserves_wf hwf (hwf.cache_valid d.slot a hlook)
  | none =>
    rw [evalDiamond_miss hlook]
    dsimp only []
    have hwf1 : StateWf (allocArr st d.kind d.constElems).1 :=
      allocArr_preserves_wf hwf d.kind d.constElems
    have halive : CacheEntryWf (allocArr st d.kind d.constElems).1.heap
        (allocArr st d.kind d.constElems).2 := by
      unfold allocArr
      exact ⟨_, heapGet_append_last st.heap _, rfl⟩
    exact constCachePut_preserves_wf hwf1 halive d.slot d.allowImmortal

/-- After `evalDiamond st d`, the returned address `a` is bound in `st'.cache d.slot = some a`
    and has at least 2 live references (1 cache-owned + 1 caller-owned) or is `.immortal`! -/
theorem evalDiamond_establishes_cache_and_rc2 {st : RuntimeState} (hwf : StateWf st)
    (d : ConstDiamond) :
    let (st', a) := evalDiamond st d
    StateWf st' ∧
    cacheLookup st'.cache d.slot = some a ∧
    HasAtLeastRc st'.heap a 2 := by
  cases hlook : cacheLookup st.cache d.slot with
  | some a =>
    rw [evalDiamond_hit hlook]
    rcases hwf.cache_valid d.slot a hlook with ⟨obj, hget, hal⟩
    have hlt : a < st.heap.length := heapGet_some_lt hget
    refine ⟨rcDup_preserves_wf hwf ⟨obj, hget, hal⟩, ?_, ?_⟩
    · rw [rcDup_preserves_cache]; exact hlook
    · rw [rcDup_on_alive hget hal]
      refine ⟨{ obj with rc := obj.rc.inc, dups := obj.dups + 1 },
              heapGet_heapSet_eq st.heap a _ hlt, ?_⟩
      cases hrc : obj.rc with
      | immortal => trivial
      | live n =>
        rw [hrc] at hal
        cases n with
        | zero => simp at hal
        | succ m =>
          change 2 ≤ m + 2
          omega
  | none =>
    rw [evalDiamond_miss hlook]
    dsimp only [allocArr]
    let a : Addr := st.heap.length
    let initObj : HeapObj := { kind := d.kind, elems := d.constElems, rc := .live 1, dups := 0, drops := 0, mutated := false }
    let st1 : RuntimeState := { st with heap := st.heap ++ [initObj], allocCount := st.allocCount + 1 }
    have hget1 : heapGet st1.heap a = some initObj := heapGet_append_last st.heap initObj
    have hlt1 : a < st1.heap.length := by simp [st1, a]
    have hwf1 : StateWf st1 := allocArr_preserves_wf hwf d.kind d.constElems
    have hmiss1 : cacheLookup st1.cache d.slot = none := hlook
    have hwf2 : StateWf (constCachePut st1 d.slot a d.allowImmortal).1 :=
      constCachePut_preserves_wf hwf1 ⟨initObj, hget1, rfl⟩ d.slot d.allowImmortal
    by_cases himm : (d.allowImmortal && d.kind.isImmortalLeafEligible) = true
    · have hput : constCachePut st1 d.slot a d.allowImmortal =
          ({ st1 with
             heap := heapSet st1.heap a { initObj with rc := .immortal },
             cache := cacheInsertOnce st1.cache d.slot a }, a) := by
        simp [constCachePut, hmiss1, hget1, initObj, himm]
      rw [hput] at hwf2 ⊢
      refine ⟨hwf2, cacheLookup_insertOnce_miss a hlook, ?_⟩
      exact ⟨{ initObj with rc := .immortal }, heapGet_heapSet_eq st1.heap a _ hlt1, trivial⟩
    · have hput : constCachePut st1 d.slot a d.allowImmortal =
          ({ (rcDup st1 a) with cache := cacheInsertOnce (rcDup st1 a).cache d.slot a }, a) := by
        simp [constCachePut, hmiss1, hget1, initObj, himm]
      rw [hput] at hwf2 ⊢
      have hdup1 : rcDup st1 a =
          { st1 with heap := heapSet st1.heap a { initObj with rc := .live 2, dups := 1 } } :=
        rcDup_on_alive hget1 rfl
      refine ⟨hwf2, ?_, ?_⟩
      · dsimp only []; rw [rcDup_preserves_cache]; exact cacheLookup_insertOnce_miss a hlook
      · dsimp only []; rw [hdup1]
        exact ⟨{ initObj with rc := .live 2, dups := 1 }, heapGet_heapSet_eq st1.heap a _ hlt1, Nat.le_refl 2⟩

/-- On a pre-warmed slot (`cacheLookup st.cache d.slot = some a`), `evalDiamond` followed by
    `rcDrop` is `StateSemEq` to `st` (exact zero net RC delta!). -/
theorem evalDiamond_hit_then_drop_stateSemEq {st : RuntimeState} {d : ConstDiamond} {a : Addr}
    (hwf : StateWf st) (hlook : cacheLookup st.cache d.slot = some a) :
    let (st1, a') := evalDiamond st d
    a' = a ∧ StateSemEq (rcDrop st1 a') st := by
  rw [evalDiamond_hit hlook]
  rcases hwf.cache_valid d.slot a hlook with ⟨obj, hget, hal⟩
  exact ⟨rfl, rcDrop_rcDup_stateSemEq hget hal⟩

/-! ### Read-Only Loop Body Preservation & Congruence Lemmas -/

theorem evalBodyOp_readOnly_preserves_stateSemEq {st : RuntimeState} {arr : Addr}
    (halive : CacheEntryWf st.heap arr) (iter : Nat) (acc : Int)
    {op : LoopBodyOp} (hro : opIsReadOnly op = true) :
    StateSemEq (evalBodyOp st arr iter acc op).1 st := by
  rcases halive with ⟨obj, hget, hal⟩
  cases op with
  | readIdx idxFn =>
    dsimp only [evalBodyOp]
    cases arrRead st arr (idxFn iter) with
    | some _ => exact StateSemEq.refl st
    | none   => simp only [hget, hal, ↓reduceIte]; exact StateSemEq.refl st
  | addLen =>
    dsimp only [evalBodyOp, arrLen]
    simp only [hget, hal, ↓reduceIte]
    exact StateSemEq.refl st
  | dupAndDrop =>
    dsimp only [evalBodyOp]
    exact rcDrop_rcDup_stateSemEq hget hal
  | scalarStep _ =>
    exact StateSemEq.refl st
  | mutateIdx _ _ => simp [opIsReadOnly] at hro
  | escapeCall    => simp [opIsReadOnly] at hro

theorem evalBodyOp_readOnly_congr {st1 st2 : RuntimeState} (heq : StateSemEq st1 st2)
    (arr : Addr) (iter : Nat) (acc : Int)
    {op : LoopBodyOp} (hro : opIsReadOnly op = true) :
    StateSemEq (evalBodyOp st1 arr iter acc op).1 (evalBodyOp st2 arr iter acc op).1 ∧
    (evalBodyOp st1 arr iter acc op).2 = (evalBodyOp st2 arr iter acc op).2 := by
  cases op with
  | readIdx idxFn =>
    dsimp only [evalBodyOp]
    rw [heq.arrRead_eq arr (idxFn iter)]
    cases arrRead st2 arr (idxFn iter) with
    | some _ => exact ⟨heq, rfl⟩
    | none =>
      cases hg1 : heapGet st1.heap arr with
      | none =>
        rw [heq.heapGet_none hg1]
        exact ⟨⟨rfl, heq.cache_eq, heq.len_eq, heq.heap_eq⟩, rfl⟩
      | some o1 =>
        rcases heq.heapGet_some hg1 with ⟨o2, hg2, ho⟩
        rw [hg2]; dsimp only []; rw [ho.rc_eq]
        by_cases hal : o2.rc.isAlive = true
        · simp only [hal, ↓reduceIte]; exact ⟨heq, trivial⟩
        · have halF : o2.rc.isAlive = false := Bool.eq_false_iff.mpr hal
          simp only [halF, Bool.false_eq_true, ↓reduceIte]
          exact ⟨⟨rfl, heq.cache_eq, heq.len_eq, heq.heap_eq⟩, trivial⟩
  | addLen =>
    dsimp only [evalBodyOp]
    rw [heq.arrLen_eq arr]
    cases arrLen st2 arr with
    | some _ => exact ⟨heq, rfl⟩
    | none   => exact ⟨⟨rfl, heq.cache_eq, heq.len_eq, heq.heap_eq⟩, rfl⟩
  | dupAndDrop =>
    exact ⟨rcDrop_congr (rcDup_congr heq arr) arr, rfl⟩
  | scalarStep _ =>
    exact ⟨heq, rfl⟩
  | mutateIdx _ _ => simp [opIsReadOnly] at hro
  | escapeCall    => simp [opIsReadOnly] at hro

/-- Executing any read-only loop body preserves `StateSemEq` to the input state! -/
theorem evalBodyOps_readOnly_preserves_stateSemEq :
    ∀ (ops : List LoopBodyOp) (st : RuntimeState) (arr : Addr) (iter : Nat) (acc : Int),
      bodyIsReadOnly ops = true →
      CacheEntryWf st.heap arr →
      StateSemEq (evalBodyOps st arr iter ops acc).1 st
  | [], st, _, _, _, _, _ => StateSemEq.refl st
  | op :: rest, st, arr, iter, acc, hro, halive => by
    simp only [bodyIsReadOnly, List.all_cons, Bool.and_eq_true] at hro
    rcases hro with ⟨hroOp, hroRest⟩
    dsimp only [evalBodyOps]
    have hstep : StateSemEq (evalBodyOp st arr iter acc op).1 st :=
      evalBodyOp_readOnly_preserves_stateSemEq halive iter acc hroOp
    have halive1 : CacheEntryWf (evalBodyOp st arr iter acc op).1.heap arr := by
      rcases halive with ⟨o, hg, hal⟩
      rcases hstep.symm.heapGet_some hg with ⟨o1, hg1, ho⟩
      exact ⟨o1, hg1, by rw [← ho.rc_eq]; exact hal⟩
    have hrest := evalBodyOps_readOnly_preserves_stateSemEq rest
      (evalBodyOp st arr iter acc op).1 arr iter (evalBodyOp st arr iter acc op).2 hroRest halive1
    exact hrest.trans hstep

/-- Executing a read-only loop body on `StateSemEq` states produces the EXACT same accumulator
    and `StateSemEq` output states! -/
theorem evalBodyOps_readOnly_congr :
    ∀ (ops : List LoopBodyOp) (st1 st2 : RuntimeState) (arr : Addr) (iter : Nat) (acc : Int),
      StateSemEq st1 st2 →
      bodyIsReadOnly ops = true →
      StateSemEq (evalBodyOps st1 arr iter ops acc).1 (evalBodyOps st2 arr iter ops acc).1 ∧
      (evalBodyOps st1 arr iter ops acc).2 = (evalBodyOps st2 arr iter ops acc).2
  | [], _, _, _, _, _, heq, _ => ⟨heq, rfl⟩
  | op :: rest, st1, st2, arr, iter, acc, heq, hro => by
    simp only [bodyIsReadOnly, List.all_cons, Bool.and_eq_true] at hro
    rcases hro with ⟨hroOp, hroRest⟩
    dsimp only [evalBodyOps]
    rcases evalBodyOp_readOnly_congr heq arr iter acc hroOp with ⟨heq1, hacc1⟩
    rw [hacc1]
    exact evalBodyOps_readOnly_congr rest
      (evalBodyOp st1 arr iter acc op).1 (evalBodyOp st2 arr iter acc op).1
      arr iter (evalBodyOp st2 arr iter acc op).2 heq1 hroRest

/-- Read-only body execution preserves `arr`'s `HasAtLeastRc` and `StateWf`. -/
theorem evalBodyOps_readOnly_preserves_wf {st : RuntimeState} {arr : Addr}
    (hwf : StateWf st) (halive : CacheEntryWf st.heap arr)
    (ops : List LoopBodyOp) (hro : bodyIsReadOnly ops = true) (iter : Nat) (acc : Int) :
    StateWf (evalBodyOps st arr iter ops acc).1 :=
  (evalBodyOps_readOnly_preserves_stateSemEq ops st arr iter acc hro halive).symm.preserves_wf hwf

theorem evalBodyOps_readOnly_preserves_rc {st : RuntimeState} {arr : Addr} {k : Nat}
    (hrc : HasAtLeastRc st.heap arr k) (hk : 1 ≤ k)
    (ops : List LoopBodyOp) (hro : bodyIsReadOnly ops = true) (iter : Nat) (acc : Int) :
    HasAtLeastRc (evalBodyOps st arr iter ops acc).1.heap arr k := by
  have halive : CacheEntryWf st.heap arr := hasAtLeastRc_isAlive hk hrc
  have heq := evalBodyOps_readOnly_preserves_stateSemEq ops st arr iter acc hro halive
  rcases hrc with ⟨o, hg, hok⟩
  rcases heq.symm.heapGet_some hg with ⟨o', hg', ho⟩
  refine ⟨o', hg', ?_⟩
  rw [← ho.rc_eq]
  exact hok

/-- Core read-only invariant: if `st1` and `st2` both have `arr` alive with identical `elems`,
    then `evalBodyOps` computes the EXACT same accumulator regardless of `rc`! -/
theorem evalBodyOp_readOnly_acc_eq_of_elems {st1 st2 : RuntimeState} {arr : Addr}
    {o1 o2 : HeapObj}
    (hg1 : heapGet st1.heap arr = some o1) (hal1 : o1.rc.isAlive = true)
    (hg2 : heapGet st2.heap arr = some o2) (hal2 : o2.rc.isAlive = true)
    (helems : o1.elems = o2.elems)
    (iter : Nat) (acc : Int) {op : LoopBodyOp} (hro : opIsReadOnly op = true) :
    (evalBodyOp st1 arr iter acc op).2 = (evalBodyOp st2 arr iter acc op).2 := by
  cases op with
  | readIdx idxFn =>
    simp only [evalBodyOp, arrRead, hg1, hal1, hg2, hal2, helems, ↓reduceIte]
    cases o2.elems[idxFn iter]? <;> rfl
  | addLen =>
    simp [evalBodyOp, arrLen, hg1, hal1, hg2, hal2, helems]
  | dupAndDrop => rfl
  | scalarStep _ => rfl
  | mutateIdx _ _ => simp [opIsReadOnly] at hro
  | escapeCall    => simp [opIsReadOnly] at hro

theorem evalBodyOps_readOnly_acc_eq_of_elems :
    ∀ (ops : List LoopBodyOp) (st1 st2 : RuntimeState) (arr : Addr) (iter : Nat) (acc : Int),
      bodyIsReadOnly ops = true →
      (∃ o1 o2, heapGet st1.heap arr = some o1 ∧ o1.rc.isAlive = true ∧
                heapGet st2.heap arr = some o2 ∧ o2.rc.isAlive = true ∧
                o1.elems = o2.elems) →
      (evalBodyOps st1 arr iter ops acc).2 = (evalBodyOps st2 arr iter ops acc).2
  | [], _, _, _, _, _, _, _ => rfl
  | op :: rest, st1, st2, arr, iter, acc, hro, hex => by
    simp only [bodyIsReadOnly, List.all_cons, Bool.and_eq_true] at hro
    rcases hro with ⟨hroOp, hroRest⟩
    rcases hex with ⟨o1, o2, hg1, hal1, hg2, hal2, helems⟩
    dsimp only [evalBodyOps]
    have hacc := evalBodyOp_readOnly_acc_eq_of_elems hg1 hal1 hg2 hal2 helems iter acc hroOp
    rw [hacc]
    have hsem1 := evalBodyOp_readOnly_preserves_stateSemEq ⟨o1, hg1, hal1⟩ iter acc hroOp
    have hsem2 := evalBodyOp_readOnly_preserves_stateSemEq ⟨o2, hg2, hal2⟩ iter acc hroOp
    rcases hsem1.symm.heapGet_some hg1 with ⟨o1', hg1', ho1⟩
    rcases hsem2.symm.heapGet_some hg2 with ⟨o2', hg2', ho2⟩
    apply evalBodyOps_readOnly_acc_eq_of_elems rest
      (evalBodyOp st1 arr iter acc op).1 (evalBodyOp st2 arr iter acc op).1
      arr iter (evalBodyOp st2 arr iter acc op).2 hroRest
    refine ⟨o1', o2', hg1', by rw [← ho1.rc_eq]; exact hal1,
                     hg2', by rw [← ho2.rc_eq]; exact hal2,
                     by rw [← ho1.elems_eq, ← ho2.elems_eq]; exact helems⟩

/-! ============================================================================
    Part 4: Unhoisted vs. Hoisted Loop Operational Semantics & Multi-Step Bisimulation
    ============================================================================ -/

/-- Outcome of executing a loop, including observable accumulator, final runtime state,
    and exact dynamic counts of `s1_const_cache_get` calls and hoisted/body `s1_rc_drop`s. -/
structure LoopResult where
  state        : RuntimeState
  acc          : Int
  cacheGets    : Nat
  diamondDrops : Nat
  deriving DecidableEq, Repr

/-- Unhoisted loop step for iterations `start, start + 1, ..., start + rem - 1`:
    Each iteration executes `evalDiamond`, runs `ops`, and (if `d.dropInBody`) drops `arr`. -/
def execUnhoistedLoopAux (st : RuntimeState) (d : ConstDiamond) (ops : List LoopBodyOp)
    (start : Nat) : Nat → Int → Nat → Nat → LoopResult
  | 0, acc, gets, drops => ⟨st, acc, gets, drops⟩
  | rem + 1, acc, gets, drops =>
    let (st1, arr) := evalDiamond st d
    let (st2, acc1) := evalBodyOps st1 arr start ops acc
    let st3 := if d.dropInBody then rcDrop st2 arr else st2
    let drops' := if d.dropInBody then drops + 1 else drops
    execUnhoistedLoopAux st3 d ops (start + 1) rem acc1 (gets + 1) drops'

/-- Complete unhoisted loop execution for `iters` iterations. -/
def execUnhoistedLoop (st : RuntimeState) (d : ConstDiamond) (ops : List LoopBodyOp)
    (iters : Nat) (acc0 : Int) : LoopResult :=
  execUnhoistedLoopAux st d ops 0 iters acc0 0 0

/-- Hoisted loop body (post-preheader): ZERO `evalDiamond` calls and ZERO per-iteration
    `rcDrop` calls on `arr`; simply executes `ops` with the hoisted `arr` handle. -/
def execHoistedBodyAux (st : RuntimeState) (arr : Addr) (ops : List LoopBodyOp)
    (start : Nat) : Nat → Int → RuntimeState × Int
  | 0, acc => (st, acc)
  | rem + 1, acc =>
    let (st1, acc1) := evalBodyOps st arr start ops acc
    execHoistedBodyAux st1 arr ops (start + 1) rem acc1

/-- Unconditional preheader-hoisted loop with dedicated-exit `rcDrop`:
    1. Preheader executes `evalDiamond st d` ONCE (`cacheGets = 1`).
    2. Loop body runs `iters` times with ZERO cache calls and ZERO body drops.
    3. Dedicated exit block executes `rcDrop` ONCE (`diamondDrops = 1`). -/
def execHoistedLoop (st : RuntimeState) (d : ConstDiamond) (ops : List LoopBodyOp)
    (iters : Nat) (acc0 : Int) : LoopResult :=
  let (st1, arr) := evalDiamond st d
  let (st2, acc1) := execHoistedBodyAux st1 arr ops 0 iters acc0
  let st3 := rcDrop st2 arr
  ⟨st3, acc1, 1, 1⟩

/-- Zero-trip-guarded hoisted loop (guards preheader diamond & exit drop on `iters > 0`):
    Avoids warming a cold cache on 0-trip loops while still doing `O(1)` work for `iters ≥ 1`. -/
def execGuardedHoistedLoop (st : RuntimeState) (d : ConstDiamond) (ops : List LoopBodyOp)
    (iters : Nat) (acc0 : Int) : LoopResult :=
  if iters == 0 then
    ⟨st, acc0, 0, 0⟩
  else
    execHoistedLoop st d ops iters acc0

/-! ### Multi-Step Preservation & Bisimulation Theorems -/

/-- `execHoistedBodyAux` on a read-only body preserves `StateSemEq` to its entry state! -/
theorem execHoistedBodyAux_readOnly_stateSemEq :
    ∀ (rem start : Nat) (st : RuntimeState) (arr : Addr) (ops : List LoopBodyOp) (acc : Int),
      bodyIsReadOnly ops = true →
      CacheEntryWf st.heap arr →
      StateSemEq (execHoistedBodyAux st arr ops start rem acc).1 st
  | 0, _, st, _, _, _, _, _ => StateSemEq.refl st
  | rem + 1, start, st, arr, ops, acc, hro, halive => by
    dsimp only [execHoistedBodyAux]
    have h1 : StateSemEq (evalBodyOps st arr start ops acc).1 st :=
      evalBodyOps_readOnly_preserves_stateSemEq ops st arr start acc hro halive
    have halive1 : CacheEntryWf (evalBodyOps st arr start ops acc).1.heap arr := by
      rcases halive with ⟨o, hg, hal⟩
      rcases h1.symm.heapGet_some hg with ⟨o1, hg1, ho⟩
      exact ⟨o1, hg1, by rw [← ho.rc_eq]; exact hal⟩
    have hrest := execHoistedBodyAux_readOnly_stateSemEq rem (start + 1)
      (evalBodyOps st arr start ops acc).1 arr ops (evalBodyOps st arr start ops acc).2 hro halive1
    exact hrest.trans h1

/-- `execHoistedBodyAux` accumulator depends only on `arr`'s elements (not its `rc`)! -/
theorem execHoistedBodyAux_readOnly_acc_eq_of_elems :
    ∀ (rem start : Nat) (st1 st2 : RuntimeState) (arr : Addr) (ops : List LoopBodyOp) (acc : Int),
      bodyIsReadOnly ops = true →
      (∃ o1 o2, heapGet st1.heap arr = some o1 ∧ o1.rc.isAlive = true ∧
                heapGet st2.heap arr = some o2 ∧ o2.rc.isAlive = true ∧
                o1.elems = o2.elems) →
      (execHoistedBodyAux st1 arr ops start rem acc).2 =
      (execHoistedBodyAux st2 arr ops start rem acc).2
  | 0, _, _, _, _, _, _, _, _ => rfl
  | rem + 1, start, st1, st2, arr, ops, acc, hro, hex => by
    rcases hex with ⟨o1, o2, hg1, hal1, hg2, hal2, helems⟩
    dsimp only [execHoistedBodyAux]
    have hacc1 := evalBodyOps_readOnly_acc_eq_of_elems ops st1 st2 arr start acc hro
      ⟨o1, o2, hg1, hal1, hg2, hal2, helems⟩
    rw [hacc1]
    have hsem1 := evalBodyOps_readOnly_preserves_stateSemEq ops st1 arr start acc hro ⟨o1, hg1, hal1⟩
    have hsem2 := evalBodyOps_readOnly_preserves_stateSemEq ops st2 arr start acc hro ⟨o2, hg2, hal2⟩
    rcases hsem1.symm.heapGet_some hg1 with ⟨o1', hg1', ho1⟩
    rcases hsem2.symm.heapGet_some hg2 with ⟨o2', hg2', ho2⟩
    exact execHoistedBodyAux_readOnly_acc_eq_of_elems rem (start + 1)
      (evalBodyOps st1 arr start ops acc).1 (evalBodyOps st2 arr start ops acc).1
      arr ops (evalBodyOps st2 arr start ops acc).2 hro
      ⟨o1', o2', hg1', by rw [← ho1.rc_eq]; exact hal1,
                 hg2', by rw [← ho2.rc_eq]; exact hal2,
                 by rw [← ho1.elems_eq, ← ho2.elems_eq]; exact helems⟩

/-- Core Inductive Bisimulation (Pre-Warmed Cache):
    When `cacheLookup st.cache d.slot = some arr`, running `rem` unhoisted iterations
    (each doing `evalDiamond` + `ops` + `rcDrop`) produces:
    1. Exact `StateSemEq` to `st`,
    2. Identical accumulator to `execHoistedBodyAux st arr ops start rem acc`,
    3. Exact dynamic counts `cacheGets = gets + rem` and `diamondDrops = drops + rem`. -/
theorem unhoisted_warm_bisim :
    ∀ (rem start : Nat) (st : RuntimeState) (d : ConstDiamond) (ops : List LoopBodyOp)
      (arr : Addr) (acc : Int) (gets drops : Nat),
      StateWf st →
      cacheLookup st.cache d.slot = some arr →
      d.dropInBody = true →
      bodyIsReadOnly ops = true →
      let rU := execUnhoistedLoopAux st d ops start rem acc gets drops
      let rH := execHoistedBodyAux st arr ops start rem acc
      StateSemEq rU.state st ∧
      rU.acc = rH.2 ∧
      rU.cacheGets = gets + rem ∧
      rU.diamondDrops = drops + rem
  | 0, _, st, _, _, _, _, gets, drops, _, _, _, _ => by
    exact ⟨StateSemEq.refl st, rfl, rfl, rfl⟩
  | rem + 1, start, st, d, ops, arr, acc, gets, drops, hwf, hlook, hdrop, hro => by
    dsimp only [execUnhoistedLoopAux, execHoistedBodyAux]
    rw [evalDiamond_hit hlook]
    rcases hwf.cache_valid d.slot arr hlook with ⟨o0, hg0, hal0⟩
    have hlt0 : arr < st.heap.length := heapGet_some_lt hg0
    let st1 : RuntimeState := rcDup st arr
    have hwf1 : StateWf st1 := rcDup_preserves_wf hwf ⟨o0, hg0, hal0⟩
    have hg1 : heapGet st1.heap arr = some { o0 with rc := o0.rc.inc, dups := o0.dups + 1 } := by
      dsimp only [st1]; rw [rcDup_on_alive hg0 hal0]; exact heapGet_heapSet_eq st.heap arr _ hlt0
    have hal1 : (o0.rc.inc).isAlive = true := RcState.isAlive_inc o0.rc
    have hacc1 : (evalBodyOps st1 arr start ops acc).2 = (evalBodyOps st arr start ops acc).2 :=
      evalBodyOps_readOnly_acc_eq_of_elems ops st1 st arr start acc hro
        ⟨_, o0, hg1, hal1, hg0, hal0, rfl⟩
    let st2 : RuntimeState := (evalBodyOps st1 arr start ops acc).1
    have hsem21 : StateSemEq st2 st1 :=
      evalBodyOps_readOnly_preserves_stateSemEq ops st1 arr start acc hro ⟨_, hg1, hal1⟩
    have hdropEq : (if d.dropInBody then rcDrop st2 arr else st2) = rcDrop st2 arr := by
      simp [hdrop]
    have hdropsEq : (if d.dropInBody then drops + 1 else drops) = drops + 1 := by
      simp [hdrop]
    rw [hdropEq, hdropsEq]
    let st3 : RuntimeState := rcDrop st2 arr
    have hsem3 : StateSemEq st3 st :=
      (rcDrop_congr hsem21 arr).trans (rcDrop_rcDup_stateSemEq hg0 hal0)
    have hwf3 : StateWf st3 := hsem3.symm.preserves_wf hwf
    have hlook3 : cacheLookup st3.cache d.slot = some arr := by
      rw [hsem3.cache_eq]; exact hlook
    have ih := unhoisted_warm_bisim rem (start + 1) st3 d ops arr
      (evalBodyOps st1 arr start ops acc).2 (gets + 1) (drops + 1) hwf3 hlook3 hdrop hro
    rcases ih with ⟨hsemFinal, haccFinal, hgetsFinal, hdropsFinal⟩
    have hsemBodySt : StateSemEq (evalBodyOps st arr start ops acc).1 st :=
      evalBodyOps_readOnly_preserves_stateSemEq ops st arr start acc hro ⟨o0, hg0, hal0⟩
    rcases hsem3.symm.heapGet_some hg0 with ⟨o3, hg3, ho3⟩
    have haccBody :
        (execHoistedBodyAux st3 arr ops (start + 1) rem (evalBodyOps st1 arr start ops acc).2).2 =
        (execHoistedBodyAux (evalBodyOps st arr start ops acc).1 arr ops (start + 1) rem
          (evalBodyOps st arr start ops acc).2).2 := by
      rw [hacc1]
      apply execHoistedBodyAux_readOnly_acc_eq_of_elems rem (start + 1)
        st3 (evalBodyOps st arr start ops acc).1 arr ops (evalBodyOps st arr start ops acc).2 hro
      rcases hsemBodySt.symm.heapGet_some hg0 with ⟨oB', hgB', hoB'⟩
      exact ⟨o3, oB', hg3, by rw [← ho3.rc_eq]; exact hal0,
                     hgB', by rw [← hoB'.rc_eq]; exact hal0,
                     by rw [← ho3.elems_eq, ← hoB'.elems_eq]⟩
    refine ⟨hsemFinal.trans hsem3, ?_, ?_, ?_⟩
    · rw [haccFinal, haccBody]
    · rw [hgetsFinal]; omega
    · rw [hdropsFinal]; omega

/-- Master Bisimulation Theorem 1 (Warm Cache, ALL `iters : Nat`):
    When `cacheLookup st.cache d.slot = some arr`, `execHoistedLoop` and `execUnhoistedLoop`
    produce `StateSemEq` final states (exact same RC, heap, cache, zero faults) AND
    identical accumulators for EVERY `iters : Nat` (0, 1, 2, ...)! -/
theorem hoisted_vs_unhoisted_warm_exact {st : RuntimeState} {d : ConstDiamond}
    {ops : List LoopBodyOp} {arr : Addr}
    (hwf : StateWf st) (hlook : cacheLookup st.cache d.slot = some arr)
    (hdrop : d.dropInBody = true) (hro : bodyIsReadOnly ops = true)
    (iters : Nat) (acc0 : Int) :
    let rH := execHoistedLoop st d ops iters acc0
    let rU := execUnhoistedLoop st d ops iters acc0
    StateSemEq rH.state rU.state ∧
    StateWf rH.state ∧
    rH.acc = rU.acc ∧
    rH.cacheGets = 1 ∧
    rH.diamondDrops = 1 ∧
    rU.cacheGets = iters ∧
    rU.diamondDrops = iters := by
  dsimp only [execHoistedLoop, execUnhoistedLoop]
  rw [evalDiamond_hit hlook]
  rcases hwf.cache_valid d.slot arr hlook with ⟨o0, hg0, hal0⟩
  have hlt0 : arr < st.heap.length := heapGet_some_lt hg0
  let st1 : RuntimeState := rcDup st arr
  have hg1 : heapGet st1.heap arr = some { o0 with rc := o0.rc.inc, dups := o0.dups + 1 } := by
    dsimp only [st1]; rw [rcDup_on_alive hg0 hal0]; exact heapGet_heapSet_eq st.heap arr _ hlt0
  have hal1 : (o0.rc.inc).isAlive = true := RcState.isAlive_inc o0.rc
  have hbodySem : StateSemEq (execHoistedBodyAux st1 arr ops 0 iters acc0).1 st1 :=
    execHoistedBodyAux_readOnly_stateSemEq iters 0 st1 arr ops acc0 hro ⟨_, hg1, hal1⟩
  have hHsemSt : StateSemEq (rcDrop (execHoistedBodyAux st1 arr ops 0 iters acc0).1 arr) st :=
    (rcDrop_congr hbodySem arr).trans (rcDrop_rcDup_stateSemEq hg0 hal0)
  have hHacc : (execHoistedBodyAux st1 arr ops 0 iters acc0).2 =
               (execHoistedBodyAux st arr ops 0 iters acc0).2 :=
    execHoistedBodyAux_readOnly_acc_eq_of_elems iters 0 st1 st arr ops acc0 hro
      ⟨_, o0, hg1, hal1, hg0, hal0, rfl⟩
  have hU := unhoisted_warm_bisim iters 0 st d ops arr acc0 0 0 hwf hlook hdrop hro
  rcases hU with ⟨hUsemSt, hUacc, hUgets, hUdrops⟩
  refine ⟨hHsemSt.trans hUsemSt.symm, hHsemSt.symm.preserves_wf hwf, ?_, rfl, rfl, ?_, ?_⟩
  · rw [hHacc, ← hUacc]
  · simpa using hUgets
  · simpa using hUdrops

/-- Master Bisimulation Theorem 2 (Any Cache State — Cold or Warm, `iters ≥ 1`):
    For ANY non-empty loop (`iters = n + 1`), regardless of whether `d.slot` starts cold
    (`none`) or warm (`some a`), `execHoistedLoop` and `execUnhoistedLoop` produce:
    1. `StateSemEq` final states (100% identical `faulted`, `cache`, `heap.length`, `kind`,
       `elems`, `rc`, `mutated` on EVERY object — both immortal and non-immortal!),
    2. `StateWf` preserved (`faulted = false`),
    3. Exact same accumulator `rH.acc = rU.acc`,
    4. Strict O(1) vs O(iters) reduction (`1` get & `1` drop vs `n + 1` gets & `n + 1` drops)! -/
theorem hoisted_vs_unhoisted_nonempty_exact {st : RuntimeState} {d : ConstDiamond}
    {ops : List LoopBodyOp}
    (hwf : StateWf st) (hdrop : d.dropInBody = true) (hro : bodyIsReadOnly ops = true)
    (n : Nat) (acc0 : Int) :
    let rH := execHoistedLoop st d ops (n + 1) acc0
    let rU := execUnhoistedLoop st d ops (n + 1) acc0
    StateSemEq rH.state rU.state ∧
    StateWf rH.state ∧
    rH.acc = rU.acc ∧
    rH.cacheGets = 1 ∧
    rH.diamondDrops = 1 ∧
    rU.cacheGets = n + 1 ∧
    rU.diamondDrops = n + 1 := by
  dsimp only [execHoistedLoop, execUnhoistedLoop, execUnhoistedLoopAux, execHoistedBodyAux]
  let p := evalDiamond st d
  let st1 : RuntimeState := p.1
  let arr : Addr := p.2
  have hEst := evalDiamond_establishes_cache_and_rc2 hwf d
  have hwf1 : StateWf st1 := hEst.1
  have hlook1 : cacheLookup st1.cache d.slot = some arr := hEst.2.1
  have hrc1 : HasAtLeastRc st1.heap arr 2 := hEst.2.2
  have halive1 : CacheEntryWf st1.heap arr := hasAtLeastRc_isAlive (by omega) hrc1
  -- Step 0 of both loops runs `evalBodyOps st1 arr 0 ops acc0` on the EXACT same `(st1, arr)`!
  let b0 := evalBodyOps st1 arr 0 ops acc0
  let st2 : RuntimeState := b0.1
  let acc1 : Int := b0.2
  have hsem21 : StateSemEq st2 st1 :=
    evalBodyOps_readOnly_preserves_stateSemEq ops st1 arr 0 acc0 hro halive1
  have hwf2 : StateWf st2 := hsem21.symm.preserves_wf hwf1
  have hrc2 : HasAtLeastRc st2.heap arr 2 :=
    evalBodyOps_readOnly_preserves_rc hrc1 (by omega) ops hro 0 acc0
  have halive2 : CacheEntryWf st2.heap arr := hasAtLeastRc_isAlive (by omega) hrc2
  -- Unhoisted loop drops `arr` after iteration 0 to obtain `st3 = rcDrop st2 arr`
  have hdropEq : (if d.dropInBody then rcDrop st2 arr else st2) = rcDrop st2 arr := by
    simp [hdrop]
  have hdropsEq : (if d.dropInBody then 0 + 1 else 0) = 1 := by
    simp [hdrop]
  rw [hdropEq, hdropsEq]
  let st3 : RuntimeState := rcDrop st2 arr
  have hwf3 : StateWf st3 := rcDrop_preserves_wf_of_ge_two hwf2 hrc2
  have hlook3 : cacheLookup st3.cache d.slot = some arr := by
    dsimp only [st3]; rw [rcDrop_preserves_cache, hsem21.cache_eq]; exact hlook1
  -- Remaining `n` iterations of unhoisted loop run on warm `st3`
  have hUrem := unhoisted_warm_bisim n 1 st3 d ops arr acc1 1 1 hwf3 hlook3 hdrop hro
  rcases hUrem with ⟨hUsem3, hUacc, hUgets, hUdrops⟩
  -- Remaining `n` iterations of hoisted loop run on `st2`, then drop `arr` at dedicated exit
  have hHbodySem : StateSemEq (execHoistedBodyAux st2 arr ops 1 n acc1).1 st2 :=
    execHoistedBodyAux_readOnly_stateSemEq n 1 st2 arr ops acc1 hro halive2
  have hHfinalSem3 : StateSemEq (rcDrop (execHoistedBodyAux st2 arr ops 1 n acc1).1 arr) st3 :=
    rcDrop_congr hHbodySem arr
  -- Accumulator agreement for remaining `n` iterations: `st2` and `st3` have identical `elems` at `arr`!
  rcases hrc2 with ⟨o2, hg2, hrc2val⟩
  have hal2 : o2.rc.isAlive = true := by
    cases hEq : o2.rc with
    | immortal => rfl
    | live m =>
      rw [hEq] at hrc2val
      cases m with
      | zero => omega
      | succ _ => rfl
  have hlt2 : arr < st2.heap.length := heapGet_some_lt hg2
  have hg3 : heapGet st3.heap arr = some { o2 with rc := o2.rc.dec, drops := o2.drops + 1 } := by
    dsimp only [st3]; rw [rcDrop_on_alive hg2 hal2]; exact heapGet_heapSet_eq st2.heap arr _ hlt2
  have hal3 : o2.rc.dec.isAlive = true := by
    cases hEq : o2.rc with
    | immortal => rfl
    | live m =>
      rw [hEq] at hrc2val
      match m, hrc2val with
      | _ + 2, _ => rfl
  have hHaccEq :
      (execHoistedBodyAux st2 arr ops 1 n acc1).2 =
      (execHoistedBodyAux st3 arr ops 1 n acc1).2 :=
    execHoistedBodyAux_readOnly_acc_eq_of_elems n 1 st2 st3 arr ops acc1 hro
      ⟨o2, _, hg2, hal2, hg3, hal3, rfl⟩
  refine ⟨hHfinalSem3.trans hUsem3.symm, hHfinalSem3.symm.preserves_wf hwf3, ?_, rfl, rfl, ?_, ?_⟩
  · rw [hHaccEq, ← hUacc]
  · rw [hUgets]; omega
  · rw [hUdrops]; omega

/-- Master Theorem 3 (Zero-Trip Loop, `iters = 0`):
    Even when `iters = 0` and the cache slot starts cold, unconditional preheader hoisting
    with dedicated-exit `rcDrop`:
    1. Produces the EXACT same accumulator `acc0`,
    2. Preserves `StateWf` (`faulted = false`),
    3. Leaves every pre-existing heap cell (`b < st.heap.length`) untouched,
    4. Achieves EXACT Perceus RC balance (0 leaked caller refs: if newly allocated, the cached
       object has exact cache-owned RC `.immortal` or `.live 1`; if already cached, exact `StateSemEq`!). -/
theorem hoisted_vs_unhoisted_zero_trip_sound {st : RuntimeState} {d : ConstDiamond}
    {ops : List LoopBodyOp} (hwf : StateWf st) (acc0 : Int) :
    let rH := execHoistedLoop st d ops 0 acc0
    let rU := execUnhoistedLoop st d ops 0 acc0
    rH.acc = rU.acc ∧
    StateWf rH.state ∧
    rH.cacheGets = 1 ∧
    rH.diamondDrops = 1 ∧
    (∀ s, s ≠ d.slot → cacheLookup rH.state.cache s = cacheLookup st.cache s) ∧
    (∀ a, cacheLookup st.cache d.slot = some a → StateSemEq rH.state st) ∧
    (cacheLookup st.cache d.slot = none →
      ∃ a obj',
        cacheLookup rH.state.cache d.slot = some a ∧
        heapGet rH.state.heap a = some obj' ∧
        obj'.elems = d.constElems ∧
        obj'.rc = (if d.allowImmortal && d.kind.isImmortalLeafEligible then .immortal else .live 1) ∧
        (∀ b, b < st.heap.length → heapGet rH.state.heap b = heapGet st.heap b)) := by
  dsimp only [execHoistedLoop, execUnhoistedLoop, execUnhoistedLoopAux, execHoistedBodyAux]
  cases hlook : cacheLookup st.cache d.slot with
  | some a =>
    rw [evalDiamond_hit hlook]
    rcases hwf.cache_valid d.slot a hlook with ⟨o0, hg0, hal0⟩
    have hsem : StateSemEq (rcDrop (rcDup st a) a) st := rcDrop_rcDup_stateSemEq hg0 hal0
    refine ⟨rfl, hsem.symm.preserves_wf hwf, rfl, rfl, fun s _ => hsem.cache_eq s, ?_, ?_⟩
    · intro _ _; exact hsem
    · intro hnone; simp at hnone
  | none =>
    rw [evalDiamond_miss hlook]
    have hap := alloc_put_drop_exact_cache_rc hwf hlook d.kind d.constElems d.allowImmortal
    dsimp only [] at hap
    rcases hap with ⟨haEq, hwf3, hlook3, hother3, ⟨obj', hget3, helems3, _, hrc3, _⟩, hpre3⟩
    refine ⟨rfl, hwf3, rfl, rfl, hother3, ?_, ?_⟩
    · intro _ hsome; simp at hsome
    · intro _
      refine ⟨(allocArr st d.kind d.constElems).2, obj', ?_, ?_, helems3, hrc3, hpre3⟩
      · exact hlook3
      · exact hget3

/-- Master Theorem 4 (Exact Accumulator Equality for ALL `iters : Nat`):
    For EVERY `iters : Nat` (0, 1, 2, ...), cold or warm, immortal or non-immortal,
    `execHoistedLoop` and `execUnhoistedLoop` compute the EXACT same accumulator! -/
theorem hoisted_vs_unhoisted_all_iters_acc_eq {st : RuntimeState} {d : ConstDiamond}
    {ops : List LoopBodyOp}
    (hwf : StateWf st) (hdrop : d.dropInBody = true) (hro : bodyIsReadOnly ops = true)
    (iters : Nat) (acc0 : Int) :
    (execHoistedLoop st d ops iters acc0).acc = (execUnhoistedLoop st d ops iters acc0).acc := by
  cases iters with
  | zero => exact (hoisted_vs_unhoisted_zero_trip_sound hwf acc0).1
  | succ n => exact (hoisted_vs_unhoisted_nonempty_exact hwf hdrop hro n acc0).2.2.1

/-- Master Theorem 5 (Zero-Trip-Guarded Hoist — Exact `StateSemEq` for ALL `iters : Nat`):
    With a zero-trip guard, `execGuardedHoistedLoop` and `execUnhoistedLoop` are 100%
    `StateSemEq` AND accumulator-identical for ALL `iters : Nat` (including `iters = 0` on
    a cold cache)! -/
theorem guarded_hoisted_vs_unhoisted_all_iters_exact {st : RuntimeState} {d : ConstDiamond}
    {ops : List LoopBodyOp}
    (hwf : StateWf st) (hdrop : d.dropInBody = true) (hro : bodyIsReadOnly ops = true)
    (iters : Nat) (acc0 : Int) :
    let rG := execGuardedHoistedLoop st d ops iters acc0
    let rU := execUnhoistedLoop st d ops iters acc0
    StateSemEq rG.state rU.state ∧ StateWf rG.state ∧ rG.acc = rU.acc := by
  cases iters with
  | zero =>
    dsimp only [execGuardedHoistedLoop, execUnhoistedLoop, execUnhoistedLoopAux]
    exact ⟨StateSemEq.refl st, hwf, rfl⟩
  | succ n =>
    dsimp only [execGuardedHoistedLoop]
    have h := hoisted_vs_unhoisted_nonempty_exact hwf hdrop hro n acc0
    exact ⟨h.1, h.2.1, h.2.2.1⟩

/-! ============================================================================
    Part 5: End-to-End CFG Perceus Balance & Master Soundness Theorem
    ============================================================================ -/

/-- End-to-End Master Soundness Theorem for `ir_opt_licm_arr_const.zed`:
    Whenever the compiler legality predicate `canHoistConstDiamond cfg lp d ops = true` holds:
    1. `LoopStructuralWf cfg lp` and `HasDedicatedExit cfg lp` both hold.
    2. On EVERY terminating CFG path from `cfg.entry`, the hoisted preheader init and
       dedicated-exit `s1_rc_drop` execute the EXACT same number of times (`inits = drops`).
    3. For EVERY well-formed runtime state `st` and EVERY `iters : Nat`:
       - Exact accumulator preservation (`rH.acc = rU.acc`),
       - `StateWf` preservation (`faulted = false`),
       - For all `iters ≥ 1`: exact `StateSemEq` (heap, cache, RC) + `O(1)` vs `O(iters)`
         cache-get & drop reduction,
       - For `iters = 0`: exact Perceus RC balance (0 leaked caller refs). -/
theorem const_cache_diamond_licm_sound
    {cfg : CfgGraph} {lp : NatLoopSpec} {d : ConstDiamond} {ops : List LoopBodyOp}
    (hguard : canHoistConstDiamond cfg lp d ops = true) :
    LoopStructuralWf cfg lp ∧
    HasDedicatedExit cfg lp ∧
    (∀ rest, ValidPath cfg (cfg.entry :: rest) → EndsAtReturn lp (cfg.entry :: rest) →
      countVisits lp.preheader (cfg.entry :: rest) = countVisits lp.exitBlock (cfg.entry :: rest)) ∧
    (∀ st, StateWf st → ∀ iters acc0,
      (execHoistedLoop st d ops iters acc0).acc = (execUnhoistedLoop st d ops iters acc0).acc ∧
      StateWf (execHoistedLoop st d ops iters acc0).state) ∧
    (∀ st, StateWf st → ∀ n acc0,
      StateSemEq (execHoistedLoop st d ops (n + 1) acc0).state
                 (execUnhoistedLoop st d ops (n + 1) acc0).state ∧
      (execHoistedLoop st d ops (n + 1) acc0).cacheGets = 1 ∧
      (execUnhoistedLoop st d ops (n + 1) acc0).cacheGets = n + 1) := by
  unfold canHoistConstDiamond at hguard
  simp only [Bool.and_eq_true] at hguard
  rcases hguard with ⟨⟨⟨hstrB, hdedB⟩, hdrop⟩, hro⟩
  have hstr : LoopStructuralWf cfg lp := loopStructuralWfBool_sound hstrB
  have hded : HasDedicatedExit cfg lp := hasDedicatedExitBool_sound hdedB
  refine ⟨hstr, hded, ?_, ?_, ?_⟩
  · intro rest hvp hend
    exact validPath_entry_preheader_exit_eq hstr hded hvp hend
  · intro st hwf iters acc0
    cases iters with
    | zero =>
      have hz := hoisted_vs_unhoisted_zero_trip_sound (d := d) (ops := ops) hwf acc0
      exact ⟨hz.1, hz.2.1⟩
    | succ n =>
      have hn := hoisted_vs_unhoisted_nonempty_exact hwf hdrop hro n acc0
      exact ⟨hn.2.2.1, hn.2.1⟩
  · intro st hwf n acc0
    have hn := hoisted_vs_unhoisted_nonempty_exact hwf hdrop hro n acc0
    exact ⟨hn.1, hn.2.2.2.1, hn.2.2.2.2.2.1⟩

/-! ============================================================================
    Part 6: Explicit Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Shared valid 5-block natural-loop CFG used as baseline for negative controls:
    0 (entry) -> 1 (preheader) -> 2 (header) -> {3 (body), 4 (exit)}
    3 (body/latch) -> 2 (header), 4 (exit) -> [] (return). -/
def validLoopCfg : CfgGraph where
  blocks := [0, 1, 2, 3, 4]
  entry  := 0
  succs  := fun b =>
    match b with
    | 0 => [1]
    | 1 => [2]
    | 2 => [3, 4]
    | 3 => [2]
    | _ => []

def validLoopSpec : NatLoopSpec where
  preheader  := 1
  header     := 2
  latch      := 3
  bodyBlocks := [2, 3]
  exitBlock  := 4

/-- Negative Control 1: Mutated array in loop body breaks read-only preservation!
    When the loop body mutates `arr[0] := 999`, `bodyIsReadOnly` returns `false`,
    `canHoistConstDiamond` rejects hoisting, AND the mutated array is permanently
    corrupted (`mutated = true`, `elems = [999, 20] ≠ [10, 20]`) — proving why
    read-only array preservation is strictly required! -/
theorem neg_ctrl_mutated_array_rejected_and_corrupts :
    let d : ConstDiamond := { slot := 0, kind := .arrFlat, constElems := [10, 20],
                              allowImmortal := true, dropInBody := true }
    let mutOps : List LoopBodyOp := [.readIdx (fun _ => 0), .mutateIdx 0 999]
    let st0 : RuntimeState := { heap := [], cache := [] }
    canHoistConstDiamond validLoopCfg validLoopSpec d mutOps = false ∧
    (arrRead (execHoistedLoop st0 d mutOps 2 0).state 0 0 = some 999) ∧
    (execHoistedLoop st0 d mutOps 2 0).acc = 1009 ∧
    (execHoistedLoop st0 d mutOps 2 0).acc ≠ 20 := by
  decide

/-- Negative Control 2: Missing dedicated exit (early-exit edge `3 -> 5` bypassing `exitBlock = 4`).
    When the loop has a second exit block `5 ≠ 4`:
    1. `hasDedicatedExitBool` rejects the CFG (`false`).
    2. Along the valid terminating path `[0, 1, 2, 3, 5]`, `preheader (1)` is visited `1` time
       while `exitBlock (4)` is visited `0` times (`1 ≠ 0`), leaking a Perceus RC reference!
    3. On a non-immortal cached object (`.live 1`), skipping the drop permanently inflates `rc`
       from `.live 1` to `.live 2`! -/
def earlyExitCfg : CfgGraph where
  blocks := [0, 1, 2, 3, 4, 5]
  entry  := 0
  succs  := fun b =>
    match b with
    | 0 => [1]
    | 1 => [2]
    | 2 => [3, 4]
    | 3 => [2, 5]   -- early exit to block 5, bypassing exitBlock 4!
    | _ => []

theorem neg_ctrl_early_exit_leaks_perceus_rc :
    let path : List BlockId := [0, 1, 2, 3, 5]
    let st0 : RuntimeState := {
      heap  := [{ kind := .arrTrie, elems := [10, 20], rc := .live 1 }],
      cache := [(0, 0)]
    }
    let d : ConstDiamond := { slot := 0, kind := .arrTrie, constElems := [10, 20],
                              allowImmortal := false, dropInBody := true }
    hasDedicatedExitBool earlyExitCfg validLoopSpec = false ∧
    ¬ HasDedicatedExit earlyExitCfg validLoopSpec ∧
    countVisits validLoopSpec.preheader path = 1 ∧
    countVisits validLoopSpec.exitBlock path = 0 ∧
    countVisits validLoopSpec.preheader path ≠ countVisits validLoopSpec.exitBlock path ∧
    (heapGet (evalDiamond st0 d).1.heap 0).map (·.rc) = some (.live 2) := by
  refine ⟨by decide, ?_, rfl, rfl, by decide, by decide⟩
  intro hded
  have h5 : (5 : BlockId) = validLoopSpec.exitBlock :=
    hded.unique_loop_exit 3 5 (by decide) (by unfold CfgEdge; decide) (by decide)
  cases h5

/-- Negative Control 3: Shared exit block (external edge `0 -> 4` directly entering `exitBlock = 4`).
    When `exitBlock = 4` has a non-loop predecessor `0 ∉ [2, 3]`:
    1. `hasDedicatedExitBool` rejects the CFG (`false`).
    2. Along the valid path `[0, 4]`, `preheader (1)` is visited `0` times while `exitBlock (4)`
       is visited `1` time (`0 ≠ 1`), executing `s1_rc_drop` without a matching init!
    3. Dropping an uninitialized/already-dropped handle (`rc = .live 0`) triggers a
       Perceus double-free / use-after-free fault (`faulted = true`)! -/
def sharedExitCfg : CfgGraph where
  blocks := [0, 1, 2, 3, 4]
  entry  := 0
  succs  := fun b =>
    match b with
    | 0 => [1, 4]   -- external jump straight into exitBlock 4!
    | 1 => [2]
    | 2 => [3, 4]
    | 3 => [2]
    | _ => []

theorem neg_ctrl_shared_exit_causes_invalid_drop_fault :
    let path : List BlockId := [0, 4]
    let stFreed : RuntimeState := {
      heap  := [{ kind := .arrTrie, elems := [10, 20], rc := .live 0 }],
      cache := []
    }
    hasDedicatedExitBool sharedExitCfg validLoopSpec = false ∧
    ¬ HasDedicatedExit sharedExitCfg validLoopSpec ∧
    countVisits validLoopSpec.preheader path = 0 ∧
    countVisits validLoopSpec.exitBlock path = 1 ∧
    countVisits validLoopSpec.preheader path ≠ countVisits validLoopSpec.exitBlock path ∧
    (rcDrop stFreed 0).faulted = true := by
  refine ⟨by decide, ?_, rfl, rfl, by decide, by decide⟩
  intro hded
  have h0in : (0 : BlockId) ∈ validLoopSpec.bodyBlocks :=
    hded.dedicated_preds 0 (by decide) (by unfold CfgEdge; decide)
  simp [validLoopSpec] at h0in

/-- Negative Control 4: Omitting the hoisted `rcDrop` at `exitBlock` on a non-immortal
    cached object permanently leaks 1 Perceus reference per loop invocation! -/
theorem neg_ctrl_missing_exit_drop_leaks_non_immortal_rc :
    let st0 : RuntimeState := {
      heap  := [{ kind := .arrTrie, elems := [5, 7], rc := .live 1 }],
      cache := [(0, 0)]
    }
    let d : ConstDiamond := { slot := 0, kind := .arrTrie, constElems := [5, 7],
                              allowImmortal := false, dropInBody := true }
    let ops : List LoopBodyOp := [.addLen]
    let stAfterBody := (execHoistedBodyAux (evalDiamond st0 d).1 (evalDiamond st0 d).2 ops 0 3 0).1
    let stWithExitDrop := (execHoistedLoop st0 d ops 3 0).state
    (heapGet stAfterBody.heap 0).map (·.rc) = some (.live 2) ∧
    (heapGet stWithExitDrop.heap 0).map (·.rc) = some (.live 1) ∧
    (heapGet stAfterBody.heap 0).map (·.rc) ≠ (heapGet st0.heap 0).map (·.rc) := by
  decide

/-- Negative Control 5: Buggy hoist that inserts preheader init + exit drop WITHOUT
    removing the per-iteration `rcDrop` inside the loop body causes a Perceus
    use-after-free / double-free fault (`faulted = true`) on a 2-iteration loop! -/
def buggyHoistKeepsBodyDrop (st : RuntimeState) (d : ConstDiamond) (iters : Nat) : RuntimeState :=
  let (st1, arr) := evalDiamond st d
  let rec loopBody (s : RuntimeState) : Nat → RuntimeState
    | 0 => s
    | k + 1 => loopBody (rcDrop s arr) k
  rcDrop (loopBody st1 iters) arr

theorem neg_ctrl_keeping_body_drop_causes_double_free :
    let st0 : RuntimeState := {
      heap  := [{ kind := .arrTrie, elems := [1, 2, 3], rc := .live 1 }],
      cache := [(0, 0)]
    }
    let d : ConstDiamond := { slot := 0, kind := .arrTrie, constElems := [1, 2, 3],
                              allowImmortal := false, dropInBody := true }
    (buggyHoistKeepsBodyDrop st0 d 2).faulted = true ∧
    (execHoistedLoop st0 d [.addLen] 2 0).state.faulted = false := by
  decide

/-- Negative Control 6: Hoisting with a mismatched constant-cache slot ID diverges
    from the unhoisted loop's accumulator! -/
theorem neg_ctrl_mismatched_slot_diverges :
    let st0 : RuntimeState := {
      heap := [
        { kind := .arrFlat, elems := [10, 20], rc := .immortal },
        { kind := .arrFlat, elems := [100, 200], rc := .immortal }
      ],
      cache := [(0, 0), (1, 1)]
    }
    let d0 : ConstDiamond := { slot := 0, kind := .arrFlat, constElems := [10, 20],
                               allowImmortal := true, dropInBody := true }
    let d1 : ConstDiamond := { slot := 1, kind := .arrFlat, constElems := [100, 200],
                               allowImmortal := true, dropInBody := true }
    let ops : List LoopBodyOp := [.readIdx (fun _ => 0)]
    (execUnhoistedLoop st0 d0 ops 3 0).acc = 30 ∧
    (execHoistedLoop st0 d1 ops 3 0).acc = 300 ∧
    (execUnhoistedLoop st0 d0 ops 3 0).acc ≠ (execHoistedLoop st0 d1 ops 3 0).acc := by
  decide

/-- Negative Control 7: Unknown escaping call taking the cached array is rejected
    fail-closed by `bodyIsReadOnly` and `canHoistConstDiamond`! -/
theorem neg_ctrl_escaping_call_rejected_fail_closed :
    let d : ConstDiamond := { slot := 0, kind := .arrFlat, constElems := [1, 2],
                              allowImmortal := true, dropInBody := true }
    let escOps : List LoopBodyOp := [.addLen, .escapeCall]
    bodyIsReadOnly escOps = false ∧
    canHoistConstDiamond validLoopCfg validLoopSpec d escOps = false := by
  decide

/-- Negative Control 8: Multi-entry loop (second external predecessor `6 -> 2` into header)
    lacks a unique preheader, so `loopStructuralWfBool` and `canHoistConstDiamond`
    reject hoisting fail-closed! -/
def multiEntryCfg : CfgGraph where
  blocks := [0, 1, 2, 3, 4, 6]
  entry  := 0
  succs  := fun b =>
    match b with
    | 0 => [1, 6]
    | 1 => [2]
    | 6 => [2]   -- second external entry directly into header 2, bypassing preheader 1!
    | 2 => [3, 4]
    | 3 => [2]
    | _ => []

theorem neg_ctrl_multi_entry_loop_rejected_fail_closed :
    let d : ConstDiamond := { slot := 0, kind := .arrFlat, constElems := [1, 2],
                              allowImmortal := true, dropInBody := true }
    loopStructuralWfBool multiEntryCfg validLoopSpec = false ∧
    ¬ LoopStructuralWf multiEntryCfg validLoopSpec ∧
    canHoistConstDiamond multiEntryCfg validLoopSpec d [.addLen] = false := by
  refine ⟨by decide, ?_, by decide⟩
  intro hstr
  have h6 : (6 : BlockId) = validLoopSpec.preheader :=
    (hstr.single_entry 6 2 (by decide) (by unfold CfgEdge; decide) (by decide) (by decide)).1
  cases h6

/-! ============================================================================
    Part 7: Kernel-Checked Executable Positive Witnesses (`rfl` / `decide`)
    ============================================================================ -/

/-- Positive Witness 1: Valid single-preheader dedicated-exit CFG + read-only body
    passes `canHoistConstDiamond` and matches accumulator across 0, 1, and 5 iterations
    on a cold immortal flat-array cache slot! -/
theorem witness_immortal_cold_hoist_exact :
    let d : ConstDiamond := { slot := 7, kind := .arrFlat, constElems := [3, 5, 8, 13],
                              allowImmortal := true, dropInBody := true }
    let ops : List LoopBodyOp := [.readIdx (fun i => i % 4), .addLen, .dupAndDrop]
    let st0 : RuntimeState := { heap := [], cache := [] }
    canHoistConstDiamond validLoopCfg validLoopSpec d ops = true ∧
    (execHoistedLoop st0 d ops 0 0).acc = (execUnhoistedLoop st0 d ops 0 0).acc ∧
    (execHoistedLoop st0 d ops 1 0).acc = (execUnhoistedLoop st0 d ops 1 0).acc ∧
    (execHoistedLoop st0 d ops 5 0).acc = (execUnhoistedLoop st0 d ops 5 0).acc ∧
    (execHoistedLoop st0 d ops 5 0).acc = 52 ∧
    (execHoistedLoop st0 d ops 5 0).cacheGets = 1 ∧
    (execUnhoistedLoop st0 d ops 5 0).cacheGets = 5 ∧
    (heapGet (execHoistedLoop st0 d ops 5 0).state.heap 0).map (·.rc) = some .immortal := by
  decide

/-- Positive Witness 2: Non-immortal RC-managed cached object (`.arrTrie`, `allowImmortal = false`)
    maintains exact Perceus RC = `.live 1` after preheader init + 4 iterations + dedicated-exit drop,
    with 1 cache get & 1 drop vs 4 cache gets & 4 drops! -/
theorem witness_non_immortal_rc_exact_balance :
    let d : ConstDiamond := { slot := 2, kind := .arrTrie, constElems := [10, 20, 30],
                              allowImmortal := false, dropInBody := true }
    let ops : List LoopBodyOp := [.readIdx (fun i => i % 3), .dupAndDrop]
    let st0 : RuntimeState := { heap := [], cache := [] }
    canHoistConstDiamond validLoopCfg validLoopSpec d ops = true ∧
    (execHoistedLoop st0 d ops 4 0).acc = 70 ∧
    (execUnhoistedLoop st0 d ops 4 0).acc = 70 ∧
    (execHoistedLoop st0 d ops 4 0).state.faulted = false ∧
    (heapGet (execHoistedLoop st0 d ops 4 0).state.heap 0).map (·.rc) = some (.live 1) ∧
    (heapGet (execUnhoistedLoop st0 d ops 4 0).state.heap 0).map (·.rc) = some (.live 1) ∧
    (execHoistedLoop st0 d ops 4 0).cacheGets = 1 ∧
    (execHoistedLoop st0 d ops 4 0).diamondDrops = 1 ∧
    (execUnhoistedLoop st0 d ops 4 0).cacheGets = 4 ∧
    (execUnhoistedLoop st0 d ops 4 0).diamondDrops = 4 := by
  decide

/-- Positive Witness 3: Terminating CFG paths through `validLoopCfg` (0-trip and 3-trip)
    satisfy exact `countVisits preheader = countVisits exitBlock`! -/
theorem witness_cfg_paths_balanced :
    let p0 : List BlockId := [0, 1, 2, 4]
    let p3 : List BlockId := [0, 1, 2, 3, 2, 3, 2, 3, 2, 4]
    countVisits validLoopSpec.preheader p0 = countVisits validLoopSpec.exitBlock p0 ∧
    countVisits validLoopSpec.preheader p3 = countVisits validLoopSpec.exitBlock p3 ∧
    countVisits validLoopSpec.preheader p3 = 1 := by
  decide

end ZedVerify.ConstCacheDiamondLicmSound

/-! ### Zero-Trust Kernel Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.ConstCacheDiamondLicmSound.alloc_put_drop_exact_cache_rc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ConstCacheDiamondLicmSound.alloc_put_drop_exact_cache_rc

/-- info: 'ZedVerify.ConstCacheDiamondLicmSound.validPath_entry_preheader_exit_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ConstCacheDiamondLicmSound.validPath_entry_preheader_exit_eq

/-- info: 'ZedVerify.ConstCacheDiamondLicmSound.hoisted_vs_unhoisted_warm_exact' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ConstCacheDiamondLicmSound.hoisted_vs_unhoisted_warm_exact

/-- info: 'ZedVerify.ConstCacheDiamondLicmSound.hoisted_vs_unhoisted_nonempty_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ConstCacheDiamondLicmSound.hoisted_vs_unhoisted_nonempty_exact

/-- info: 'ZedVerify.ConstCacheDiamondLicmSound.hoisted_vs_unhoisted_zero_trip_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ConstCacheDiamondLicmSound.hoisted_vs_unhoisted_zero_trip_sound

/-- info: 'ZedVerify.ConstCacheDiamondLicmSound.const_cache_diamond_licm_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ConstCacheDiamondLicmSound.const_cache_diamond_licm_sound

/-- info: 'ZedVerify.ConstCacheDiamondLicmSound.neg_ctrl_mutated_array_rejected_and_corrupts' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.ConstCacheDiamondLicmSound.neg_ctrl_mutated_array_rejected_and_corrupts

/-- info: 'ZedVerify.ConstCacheDiamondLicmSound.neg_ctrl_early_exit_leaks_perceus_rc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.ConstCacheDiamondLicmSound.neg_ctrl_early_exit_leaks_perceus_rc
