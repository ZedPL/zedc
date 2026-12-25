/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (`w34_lean_loop_branch_phi_push_sound`):
  Audit #21 F-02 — `lower_ctrl.zed`'s `alloc_join_loop_phis` Environment Merge Across
  `if`/`else`/`match` Inside a Loop Followed by `x*.push(v)`

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/LoopBranchPhiPushSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `opaque`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Perceus Reference-Counted Heap, Unique `rc == 1` Reuse & Capacity Growth
      - `HeapSlot` (`.freed` / `.live rc elems`), `Heap`, `HeapWf`, `liveCount`, `totalRc`
      - `heapAlloc`, `heapInc`, `heapDrop`, `heapPush` (unique `rc == 1` in-place reuse vs.
        shared `rc >= 2` COW copy vs. freed-slot UAF), `heapPushGrow` (reallocating unique push)
      - Exact RC balance, leak-freedom, UAF-freedom, and `elems ++ vs` preservation lemmas

    Part 2 — Compiler Lowering State (`lower_ctrl.zed` & `lower_rt_coll.zed`)
      - `EnvKey` (`.base v` modeling `lv_nm`, `.primed v` modeling `lv_nm ++ "'"`)
      - `LowerState (env, primed)` and `lookupLoopVal` (`lower_util.zed:203-210`)
      - `stepMutMethodDone` (`lower_rt_coll.zed:385-443`) and `execStarPush` / `execStarPushSeq`
      - `allocJoinLoopPhi` (`lower_ctrl.zed:368-395`) in both `.fixedBindBaseAndPrimed`
        and `.buggyStaleBaseEnv` modes

    Part 3 — Main Soundness Theorems (`if`/`else`, `match`, Realloc, Multi-Iter Loops & Framing)
      - `fixed_branch_phi_push_sound`: exact `base ++ branch_pushes ++ post_pushes`
        and exact Perceus RC balance (`rc == 1` reuse, `liveCount`, `totalRc`, `0` UAF, framing)
      - `fixed_if_else_branch_phi_push_sound`: both `then` and `else` arms
      - `fixed_match_branch_phi_push_sound`: arbitrary `n`-arm `match` expressions
      - `fixed_loop_exit_zero_leaks`: dropping final handle yields `liveCount = 0`, `uafCount = 0`
      - `fixed_branch_phi_push_grow_sound`: exact semantics and RC balance under buffer growth
      - `fixed_loop_multi_iter_sound`: inductive soundness over `N` loop iterations

    Part 4 — Audit #21 F-02 Counterexample & Bug Theorems (Stale `base_env` Restoration)
      - `buggy_stale_base_env_drops_all_branch_pushes`: universal theorem proving that
        under `.buggyStaleBaseEnv`, any non-empty `branch_pushes` followed by any non-empty
        `post_pushes` silently drops every `branch_pushes` element (`base ++ post_pushes ≠
        base ++ branch_pushes ++ post_pushes`) AND leaks the branch buffer (`liveCount + 1`)
      - `counterexample_stale_base_env_drops_branch_pushes`: concrete counterexample
        (`base = [1]`, `branch_pushes = [2, 3]`, `post_pushes = [4]`) showing fixed yields
        `[1, 2, 3, 4]` with 0 leaks while buggy yields `[1, 4]` with 1 leaked buffer
      - `counterexample_stale_base_env_uaf_on_realloc`: concrete counterexample proving
        stale `base_env` causes immediate Use-After-Free (`uafCount = 1`) on buffer growth
      - `neg_ctrl_stale_base_env_unsound`: explicit refutation (`¬ ∀ ...`) of stale `base_env`

    Part 5 — Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Guards

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/LoopBranchPhiPushSound.lean
-/

namespace ZedVerify.LoopBranchPhiPushSound

/-! ============================================================================
    Part 1: Perceus Reference-Counted Heap & Unique `rc == 1` Array Push Model
    ============================================================================ -/

/-- Heap allocation address. -/
abbrev Addr := Nat

/-- Heap slot state: either freed or live with reference count `rc` and array elements. -/
inductive HeapSlot where
  | freed
  | live (rc : Nat) (elems : List Int)
  deriving Repr, DecidableEq

/-- Perceus-managed heap tracking live/freed slots, bump allocator cursor, and UAF counter. -/
structure Heap where
  slots    : Addr → HeapSlot
  nextPtr  : Addr
  uafCount : Nat

/-- Update a single heap slot at address `p`. -/
def Heap.setSlot (h : Heap) (p : Addr) (s : HeapSlot) : Heap :=
  { h with slots := fun q => if q == p then s else h.slots q }

/-- Number of live slots in `[0, n)`. -/
def liveCountUpTo (slots : Addr → HeapSlot) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    liveCountUpTo slots n +
      match slots n with
      | .freed    => 0
      | .live _ _ => 1

/-- Total number of live heap objects in `h` (objects with addresses `< h.nextPtr`). -/
def Heap.liveCount (h : Heap) : Nat :=
  liveCountUpTo h.slots h.nextPtr

/-- Sum of reference counts across all live slots in `[0, n)`. -/
def totalRcUpTo (slots : Addr → HeapSlot) : Nat → Nat
  | 0 => 0
  | n + 1 =>
    totalRcUpTo slots n +
      match slots n with
      | .freed     => 0
      | .live rc _ => rc

/-- Total live reference count across `h`. -/
def Heap.totalRc (h : Heap) : Nat :=
  totalRcUpTo h.slots h.nextPtr

/-- Well-formedness of a Perceus heap:
    1. Every unallocated address `a ≥ h.nextPtr` is `.freed`.
    2. Every live slot has strictly positive reference count (`rc ≥ 1`).
    3. Zero Use-After-Free faults (`h.uafCount = 0`). -/
structure HeapWf (h : Heap) : Prop where
  fresh_freed : ∀ a : Addr, h.nextPtr ≤ a → h.slots a = .freed
  live_rc_pos : ∀ (a : Addr) (rc : Nat) (es : List Int), h.slots a = .live rc es → 1 ≤ rc
  no_uaf      : h.uafCount = 0

theorem HeapWf.live_lt_nextPtr {h : Heap} (hwf : HeapWf h) {p rc : Nat} {es : List Int}
    (hp : h.slots p = .live rc es) : p < h.nextPtr := by
  exact Nat.lt_of_not_ge fun hge => by
    have hf := hwf.fresh_freed p hge
    rw [hp] at hf
    cases hf

/-- Empty initial heap. -/
def Heap.empty : Heap :=
  { slots := fun _ => .freed, nextPtr := 0, uafCount := 0 }

theorem Heap.empty_wf : HeapWf Heap.empty := by
  refine ⟨?_, ?_, rfl⟩
  · intro _ _; rfl
  · intro _ _ _ h; cases h

theorem Heap.empty_liveCount : Heap.empty.liveCount = 0 := rfl

theorem Heap.empty_totalRc : Heap.empty.totalRc = 0 := rfl

/-- Allocate a fresh unique (`rc = 1`) array holding `elems`. -/
def heapAlloc (h : Heap) (elems : List Int) : Heap × Addr :=
  let p := h.nextPtr
  let h' : Heap := {
    slots    := fun q => if q == p then .live 1 elems else h.slots q
    nextPtr  := p + 1
    uafCount := h.uafCount
  }
  (h', p)

/-- Increment reference count of slot `p` (Perceus `rc_inc`); accessing `.freed` records UAF. -/
def heapInc (h : Heap) (p : Addr) : Heap :=
  match h.slots p with
  | .live rc es => h.setSlot p (.live (rc + 1) es)
  | .freed      => { h with uafCount := h.uafCount + 1 }

/-- Decrement reference count of slot `p` (Perceus `rc_drop`), freeing when `rc ≤ 1`. -/
def heapDrop (h : Heap) (p : Addr) : Heap :=
  match h.slots p with
  | .live rc es =>
      if rc ≤ 1 then h.setSlot p .freed
      else h.setSlot p (.live (rc - 1) es)
  | .freed => { h with uafCount := h.uafCount + 1 }

/-- Perceus array push (`s1_arr_push`):
    - If `rc == 1` (unique): reuses slot `p` in place with `rc = 1` and `es ++ [v]`.
    - If `rc >= 2` (shared): COW copies to fresh slot `nextPtr` with `rc = 1`, decrementing `p`.
    - If `.freed` or `rc == 0`: records Use-After-Free (`uafCount + 1`). -/
def heapPush (h : Heap) (p : Addr) (v : Int) : Heap × Addr :=
  match h.slots p with
  | .live 1 es =>
      (h.setSlot p (.live 1 (es ++ [v])), p)
  | .live (rc + 2) es =>
      let h1 := h.setSlot p (.live (rc + 1) es)
      heapAlloc h1 (es ++ [v])
  | .live 0 _ =>
      ({ h with uafCount := h.uafCount + 1 }, p)
  | .freed =>
      ({ h with uafCount := h.uafCount + 1 }, p)

/-- Reallocating Perceus array push (models capacity-growth `realloc`/fresh buffer):
    - If `rc == 1` (unique): frees old buffer `p` and allocates fresh unique buffer `nextPtr`
      with `es ++ [v]` and `rc = 1` (net `liveCount` unchanged, `0` leaks, `0` UAF).
    - If `rc >= 2` (shared): COW copies to fresh slot `nextPtr`, decrementing `p`.
    - If `.freed` or `rc == 0`: records UAF (`uafCount + 1`). -/
def heapPushGrow (h : Heap) (p : Addr) (v : Int) : Heap × Addr :=
  match h.slots p with
  | .live 1 es =>
      let h1 := h.setSlot p .freed
      heapAlloc h1 (es ++ [v])
  | .live (rc + 2) es =>
      let h1 := h.setSlot p (.live (rc + 1) es)
      heapAlloc h1 (es ++ [v])
  | .live 0 _ =>
      ({ h with uafCount := h.uafCount + 1 }, p)
  | .freed =>
      ({ h with uafCount := h.uafCount + 1 }, p)

/-! ### Helper Lemmas on `liveCountUpTo` and `totalRcUpTo` -/

theorem liveCountUpTo_congr {s1 s2 : Addr → HeapSlot} (n : Nat)
    (h : ∀ a, a < n → s1 a = s2 a) :
    liveCountUpTo s1 n = liveCountUpTo s2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [liveCountUpTo]
      rw [ih (fun a ha => h a (Nat.lt_succ_of_lt ha)), h k (Nat.lt_succ_self k)]

theorem totalRcUpTo_congr {s1 s2 : Addr → HeapSlot} (n : Nat)
    (h : ∀ a, a < n → s1 a = s2 a) :
    totalRcUpTo s1 n = totalRcUpTo s2 n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [totalRcUpTo]
      rw [ih (fun a ha => h a (Nat.lt_succ_of_lt ha)), h k (Nat.lt_succ_self k)]

theorem liveCountUpTo_set_live_to_live {slots : Addr → HeapSlot} {n p rc1 rc2 : Nat}
    {es1 es2 : List Int} (hp : slots p = .live rc1 es1) :
    liveCountUpTo (fun q => if q == p then .live rc2 es2 else slots q) n =
      liveCountUpTo slots n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [liveCountUpTo, ih]
      by_cases hk : k = p
      · subst hk
        simp [hp]
      · have hne : (k == p) = false := beq_false_of_ne hk
        simp [hne]

theorem totalRcUpTo_set_same_rc {slots : Addr → HeapSlot} {n p rc : Nat}
    {es1 es2 : List Int} (hp : slots p = .live rc es1) :
    totalRcUpTo (fun q => if q == p then .live rc es2 else slots q) n =
      totalRcUpTo slots n := by
  induction n with
  | zero => rfl
  | succ k ih =>
      simp only [totalRcUpTo, ih]
      by_cases hk : k = p
      · subst hk
        simp [hp]
      · have hne : (k == p) = false := beq_false_of_ne hk
        simp [hne]

theorem liveCountUpTo_set_live_to_freed {slots : Addr → HeapSlot} {n p rc : Nat}
    {es : List Int} (hlt : p < n) (hp : slots p = .live rc es) :
    liveCountUpTo (fun q => if q == p then .freed else slots q) n + 1 =
      liveCountUpTo slots n := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [liveCountUpTo]
      by_cases hk : k = p
      · subst hk
        have hcongr :
            liveCountUpTo (fun q => if q == k then .freed else slots q) k =
              liveCountUpTo slots k := by
          apply liveCountUpTo_congr
          intro a ha
          have hne : (a == k) = false := beq_false_of_ne (Nat.ne_of_lt ha)
          simp [hne]
        rw [hcongr]
        simp [hp]
      · have hlt' : p < k := by omega
        have hne : (k == p) = false := beq_false_of_ne hk
        have hrec := ih hlt'
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        omega

theorem totalRcUpTo_set_live_to_freed {slots : Addr → HeapSlot} {n p rc : Nat}
    {es : List Int} (hlt : p < n) (hp : slots p = .live rc es) :
    totalRcUpTo (fun q => if q == p then .freed else slots q) n + rc =
      totalRcUpTo slots n := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [totalRcUpTo]
      by_cases hk : k = p
      · subst hk
        have hcongr :
            totalRcUpTo (fun q => if q == k then .freed else slots q) k =
              totalRcUpTo slots k := by
          apply totalRcUpTo_congr
          intro a ha
          have hne : (a == k) = false := beq_false_of_ne (Nat.ne_of_lt ha)
          simp [hne]
        rw [hcongr]
        simp [hp]
      · have hlt' : p < k := by omega
        have hne : (k == p) = false := beq_false_of_ne hk
        have hrec := ih hlt'
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        omega

theorem totalRcUpTo_set_inc {slots : Addr → HeapSlot} {n p rc : Nat}
    {es : List Int} (hlt : p < n) (hp : slots p = .live rc es) :
    totalRcUpTo (fun q => if q == p then .live (rc + 1) es else slots q) n =
      totalRcUpTo slots n + 1 := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [totalRcUpTo]
      by_cases hk : k = p
      · subst hk
        have hcongr :
            totalRcUpTo (fun q => if q == k then .live (rc + 1) es else slots q) k =
              totalRcUpTo slots k := by
          apply totalRcUpTo_congr
          intro a ha
          have hne : (a == k) = false := beq_false_of_ne (Nat.ne_of_lt ha)
          simp [hne]
        rw [hcongr]
        simp [hp, Nat.add_assoc]
      · have hlt' : p < k := by omega
        have hne : (k == p) = false := beq_false_of_ne hk
        have hrec := ih hlt'
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        omega

theorem totalRcUpTo_set_dec {slots : Addr → HeapSlot} {n p rc : Nat}
    {es : List Int} (hlt : p < n) (hp : slots p = .live (rc + 1) es) :
    totalRcUpTo (fun q => if q == p then .live rc es else slots q) n + 1 =
      totalRcUpTo slots n := by
  induction n with
  | zero => omega
  | succ k ih =>
      simp only [totalRcUpTo]
      by_cases hk : k = p
      · subst hk
        have hcongr :
            totalRcUpTo (fun q => if q == k then .live rc es else slots q) k =
              totalRcUpTo slots k := by
          apply totalRcUpTo_congr
          intro a ha
          have hne : (a == k) = false := beq_false_of_ne (Nat.ne_of_lt ha)
          simp [hne]
        rw [hcongr]
        simp [hp, Nat.add_assoc]
      · have hlt' : p < k := by omega
        have hne : (k == p) = false := beq_false_of_ne hk
        have hrec := ih hlt'
        simp only [hne, Bool.false_eq_true, ↓reduceIte]
        omega

/-! ### Core Perceus Heap Invariants -/

theorem heapAlloc_spec (h : Heap) (hwf : HeapWf h) (elems : List Int) :
    let r := heapAlloc h elems
    r.2 = h.nextPtr ∧
    r.1.nextPtr = h.nextPtr + 1 ∧
    r.1.slots r.2 = .live 1 elems ∧
    (∀ q, q ≠ r.2 → r.1.slots q = h.slots q) ∧
    r.1.liveCount = h.liveCount + 1 ∧
    r.1.totalRc = h.totalRc + 1 ∧
    HeapWf r.1 := by
  refine ⟨rfl, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · simp [heapAlloc]
  · intro q hq
    simp only [heapAlloc] at hq ⊢
    have hne : (q == h.nextPtr) = false := beq_false_of_ne hq
    simp [hne]
  · unfold Heap.liveCount heapAlloc
    simp only [liveCountUpTo, beq_self_eq_true, ↓reduceIte]
    have hc : liveCountUpTo (fun q => if q == h.nextPtr then .live 1 elems else h.slots q)
        h.nextPtr = liveCountUpTo h.slots h.nextPtr := by
      apply liveCountUpTo_congr
      intro a ha
      have hne : (a == h.nextPtr) = false := beq_false_of_ne (Nat.ne_of_lt ha)
      simp [hne]
    rw [hc]
  · unfold Heap.totalRc heapAlloc
    simp only [totalRcUpTo, beq_self_eq_true, ↓reduceIte]
    have hc : totalRcUpTo (fun q => if q == h.nextPtr then .live 1 elems else h.slots q)
        h.nextPtr = totalRcUpTo h.slots h.nextPtr := by
      apply totalRcUpTo_congr
      intro a ha
      have hne : (a == h.nextPtr) = false := beq_false_of_ne (Nat.ne_of_lt ha)
      simp [hne]
    rw [hc]
  · refine ⟨?_, ?_, hwf.no_uaf⟩
    · intro a ha
      simp only [heapAlloc] at ha ⊢
      have hlt_a : h.nextPtr < a := ha
      have hne : (a == h.nextPtr) = false := beq_false_of_ne (Nat.ne_of_gt hlt_a)
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hwf.fresh_freed a (Nat.le_of_lt hlt_a)
    · intro a rc es ha
      simp only [heapAlloc] at ha
      by_cases hEq : a = h.nextPtr
      · subst hEq
        simp at ha
        omega
      · have hne : (a == h.nextPtr) = false := beq_false_of_ne hEq
        simp [hne] at ha
        exact hwf.live_rc_pos a rc es ha

theorem heapInc_spec {h : Heap} (hwf : HeapWf h) {p rc : Nat} {es : List Int}
    (hp : h.slots p = .live rc es) :
    let h' := heapInc h p
    h'.nextPtr = h.nextPtr ∧
    h'.slots p = .live (rc + 1) es ∧
    (∀ q, q ≠ p → h'.slots q = h.slots q) ∧
    h'.liveCount = h.liveCount ∧
    h'.totalRc = h.totalRc + 1 ∧
    HeapWf h' := by
  have hlt : p < h.nextPtr := hwf.live_lt_nextPtr hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [heapInc, hp, Heap.setSlot]
  · simp [heapInc, hp, Heap.setSlot]
  · intro q hq
    have hne : (q == p) = false := beq_false_of_ne hq
    simp only [heapInc, hp, Heap.setSlot, hne, Bool.false_eq_true, ↓reduceIte]
  · simp only [heapInc, hp, Heap.setSlot, Heap.liveCount]
    exact liveCountUpTo_set_live_to_live hp
  · simp only [heapInc, hp, Heap.setSlot, Heap.totalRc]
    exact totalRcUpTo_set_inc hlt hp
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [heapInc, hp, Heap.setSlot] at ha ⊢
      have hne : (a == p) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ha))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hwf.fresh_freed a ha
    · intro a rc' es' ha
      simp only [heapInc, hp, Heap.setSlot] at ha
      by_cases hEq : a = p
      · subst hEq
        simp at ha
        omega
      · have hne : (a == p) = false := beq_false_of_ne hEq
        simp [hne] at ha
        exact hwf.live_rc_pos a rc' es' ha
    · simp [heapInc, hp, Heap.setSlot, hwf.no_uaf]

theorem heapDrop_unique_spec {h : Heap} (hwf : HeapWf h) {p : Addr} {es : List Int}
    (hp : h.slots p = .live 1 es) :
    let h' := heapDrop h p
    h'.nextPtr = h.nextPtr ∧
    h'.slots p = .freed ∧
    (∀ q, q ≠ p → h'.slots q = h.slots q) ∧
    h'.liveCount + 1 = h.liveCount ∧
    h'.totalRc + 1 = h.totalRc ∧
    HeapWf h' := by
  have hlt : p < h.nextPtr := hwf.live_lt_nextPtr hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [heapDrop, hp, Heap.setSlot]
  · simp [heapDrop, hp, Heap.setSlot]
  · intro q hq
    have hne : (q == p) = false := beq_false_of_ne hq
    simp only [heapDrop, hp, Heap.setSlot, Nat.le_refl, ↓reduceIte, hne, Bool.false_eq_true]
  · simp only [heapDrop, hp, Heap.setSlot, Heap.liveCount, Nat.le_refl, ↓reduceIte]
    exact liveCountUpTo_set_live_to_freed hlt hp
  · simp only [heapDrop, hp, Heap.setSlot, Heap.totalRc, Nat.le_refl, ↓reduceIte]
    exact totalRcUpTo_set_live_to_freed hlt hp
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [heapDrop, hp, Heap.setSlot, Nat.le_refl, ↓reduceIte] at ha ⊢
      have hne : (a == p) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ha))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hwf.fresh_freed a ha
    · intro a rc' es' ha
      simp only [heapDrop, hp, Heap.setSlot, Nat.le_refl, ↓reduceIte] at ha
      by_cases hEq : a = p
      · subst hEq; simp at ha
      · have hne : (a == p) = false := beq_false_of_ne hEq
        simp [hne] at ha
        exact hwf.live_rc_pos a rc' es' ha
    · simp [heapDrop, hp, Heap.setSlot, hwf.no_uaf]

/-- Unique `rc == 1` `heapPush` reuses slot `p` in place with exact RC balance and 0 allocations. -/
theorem heapPush_unique_reuse {h : Heap} (hwf : HeapWf h) {p : Addr} {es : List Int}
    (hp : h.slots p = .live 1 es) (v : Int) :
    let r := heapPush h p v
    r.2 = p ∧
    r.1.nextPtr = h.nextPtr ∧
    r.1.slots p = .live 1 (es ++ [v]) ∧
    (∀ q, q ≠ p → r.1.slots q = h.slots q) ∧
    r.1.liveCount = h.liveCount ∧
    r.1.totalRc = h.totalRc ∧
    HeapWf r.1 := by
  have hlt : p < h.nextPtr := hwf.live_lt_nextPtr hp
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simp [heapPush, hp]
  · simp [heapPush, hp, Heap.setSlot]
  · simp [heapPush, hp, Heap.setSlot]
  · intro q hq
    have hne : (q == p) = false := beq_false_of_ne hq
    simp only [heapPush, hp, Heap.setSlot, hne, Bool.false_eq_true, ↓reduceIte]
  · simp only [heapPush, hp, Heap.setSlot, Heap.liveCount]
    exact liveCountUpTo_set_live_to_live hp
  · simp only [heapPush, hp, Heap.setSlot, Heap.totalRc]
    exact totalRcUpTo_set_same_rc hp
  · refine ⟨?_, ?_, ?_⟩
    · intro a ha
      simp only [heapPush, hp, Heap.setSlot] at ha ⊢
      have hne : (a == p) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ha))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hwf.fresh_freed a ha
    · intro a rc' es' ha
      simp only [heapPush, hp, Heap.setSlot] at ha
      by_cases hEq : a = p
      · subst hEq
        simp at ha
        omega
      · have hne : (a == p) = false := beq_false_of_ne hEq
        simp [hne] at ha
        exact hwf.live_rc_pos a rc' es' ha
    · simp [heapPush, hp, Heap.setSlot, hwf.no_uaf]

/-- Shared `rc >= 2` `heapPush` COW-copies to a fresh `rc == 1` slot while keeping `p` live
    at `rc - 1` (increasing `liveCount` by 1 while preserving `totalRc`). -/
theorem heapPush_shared_cow {h : Heap} (hwf : HeapWf h) {p rc : Nat} {es : List Int}
    (hp : h.slots p = .live (rc + 2) es) (v : Int) :
    let r := heapPush h p v
    r.2 = h.nextPtr ∧
    r.2 ≠ p ∧
    r.1.slots p = .live (rc + 1) es ∧
    r.1.slots r.2 = .live 1 (es ++ [v]) ∧
    r.1.liveCount = h.liveCount + 1 ∧
    r.1.totalRc = h.totalRc ∧
    HeapWf r.1 := by
  have hlt : p < h.nextPtr := hwf.live_lt_nextPtr hp
  have hwf1 : HeapWf (h.setSlot p (.live (rc + 1) es)) := by
    refine ⟨?_, ?_, hwf.no_uaf⟩
    · intro a ha
      simp only [Heap.setSlot] at ha ⊢
      have hne : (a == p) = false := beq_false_of_ne (Nat.ne_of_gt (Nat.lt_of_lt_of_le hlt ha))
      simp only [hne, Bool.false_eq_true, ↓reduceIte]
      exact hwf.fresh_freed a ha
    · intro a rc' es' ha
      simp only [Heap.setSlot] at ha
      by_cases hEq : a = p
      · subst hEq; simp at ha; omega
      · have hne : (a == p) = false := beq_false_of_ne hEq
        simp [hne] at ha
        exact hwf.live_rc_pos a rc' es' ha
  have hlive1 : (h.setSlot p (.live (rc + 1) es)).liveCount = h.liveCount := by
    simp only [Heap.setSlot, Heap.liveCount]
    exact liveCountUpTo_set_live_to_live hp
  have hrc1 : (h.setSlot p (.live (rc + 1) es)).totalRc + 1 = h.totalRc := by
    simp only [Heap.setSlot, Heap.totalRc]
    exact totalRcUpTo_set_dec hlt hp
  have halloc := heapAlloc_spec (h.setSlot p (.live (rc + 1) es)) hwf1 (es ++ [v])
  obtain ⟨hp2, _hnext2, hslot2, hother2, hlive2, hrc2, hwf2⟩ := halloc
  have hne_p : h.nextPtr ≠ p := Nat.ne_of_gt hlt
  simp only [heapPush, hp]
  refine ⟨hp2, ?_, ?_, hslot2, ?_, ?_, hwf2⟩
  · rw [hp2]; exact hne_p
  · have hq := hother2 p (by rw [hp2]; exact hne_p.symm)
    rw [hq]
    simp [Heap.setSlot]
  · rw [hlive2, hlive1]
  · rw [hrc2, hrc1]

/-- Reallocating unique `rc == 1` `heapPushGrow` frees `p` and allocates fresh `nextPtr`
    with `rc = 1` and `es ++ [v]`, preserving exact `liveCount`, `totalRc`, and `HeapWf`. -/
theorem heapPushGrow_unique_spec {h : Heap} (hwf : HeapWf h) {p : Addr} {es : List Int}
    (hp : h.slots p = .live 1 es) (v : Int) :
    let r := heapPushGrow h p v
    r.2 = h.nextPtr ∧
    r.2 ≠ p ∧
    r.1.slots p = .freed ∧
    r.1.slots r.2 = .live 1 (es ++ [v]) ∧
    (∀ q, q ≠ p → q ≠ r.2 → r.1.slots q = h.slots q) ∧
    r.1.liveCount = h.liveCount ∧
    r.1.totalRc = h.totalRc ∧
    HeapWf r.1 := by
  have hdrop := heapDrop_unique_spec hwf hp
  obtain ⟨hnext1, hslotp1, hother1, hlive1, hrc1, hwf1⟩ := hdrop
  have heq_h1 : h.setSlot p .freed = heapDrop h p := by
    simp [heapDrop, hp]
  have hlt : p < h.nextPtr := hwf.live_lt_nextPtr hp
  have halloc := heapAlloc_spec (heapDrop h p) hwf1 (es ++ [v])
  obtain ⟨hp2, _hnext2, hslot2, hother2, hlive2, hrc2, hwf2⟩ := halloc
  simp only [heapPushGrow, hp, heq_h1]
  refine ⟨?_, ?_, ?_, hslot2, ?_, ?_, ?_, hwf2⟩
  · rw [hp2, hnext1]
  · rw [hp2, hnext1]; exact Nat.ne_of_gt hlt
  · have hq := hother2 p (by rw [hp2, hnext1]; exact Nat.ne_of_lt hlt)
    rw [hq, hslotp1]
  · intro q hqp hqr
    rw [hother2 q hqr, hother1 q hqp]
  · rw [hlive2, hlive1]
  · rw [hrc2, hrc1]

/-! ============================================================================
    Part 2: Compiler Lowering State (`lower_ctrl.zed` & `lower_rt_coll.zed`)
    ============================================================================ -/

/-- Loop variable identifier. -/
abbrev VarId := Nat

/-- Lexical environment key:
    - `.base v` models `lv_nm` (the loop variable's lexical name)
    - `.primed v` models `lv_nm ++ "'"` (the primed next-state alias in `env`) -/
inductive EnvKey where
  | base   (v : VarId)
  | primed (v : VarId)
  deriving Repr, DecidableEq

/-- Lexical environment `env : Map(Utf8String, LowerVal)` storing array handles. -/
abbrev LowerEnv := EnvKey → Option Addr

/-- Pending loop primed map `primed : Map(Utf8String, LowerVal)`. -/
abbrev PrimedMap := VarId → Option Addr

/-- Update `LowerEnv` at a single key. -/
def LowerEnv.set (env : LowerEnv) (k : EnvKey) (a : Addr) : LowerEnv :=
  fun k' => if k' == k then some a else env k'

/-- Update `PrimedMap` at a single variable. -/
def PrimedMap.set (pm : PrimedMap) (v : VarId) (a : Addr) : PrimedMap :=
  fun v' => if v' == v then some a else pm v'

/-- Lowering state tracked across loop body lowering (`LowerSt` projection). -/
structure LowerState where
  env    : LowerEnv
  primed : PrimedMap

/-- Exact model of `lower_util.zed:203-210` (`lookup_loop_val`):
    checks `primed[x]` first, falling back to `env[base x]`. -/
def lookupLoopVal (env : LowerEnv) (primed : PrimedMap) (x : VarId) : Option Addr :=
  match primed x with
  | some a => some a
  | none   => env (.base x)

/-- Exact model of `lower_rt_coll.zed:385-443` (`step_mut_method_done` inside a loop):
    binds `env[base x]`, `env[primed x]`, and `primed[x]` to the updated array handle `newPtr`. -/
def stepMutMethodDone (st : LowerState) (x : VarId) (newPtr : Addr) : LowerState :=
  { env    := (st.env.set (.base x) newPtr).set (.primed x) newPtr
    primed := st.primed.set x newPtr }

/-- Execute one `x*.push(v)` statement under `heapPush`:
    1. Evaluates receiver `x` from `st.env (.base x)`.
    2. Applies `heapPush h p v = (h', p')`.
    3. Commits `stepMutMethodDone st x p'`. -/
def execStarPush (h : Heap) (st : LowerState) (x : VarId) (v : Int) :
    Option (Heap × LowerState) :=
  match st.env (.base x) with
  | none   => none
  | some p =>
      let (h', p') := heapPush h p v
      some (h', stepMutMethodDone st x p')

/-- Execute a sequence of `x*.push(v)` statements under `heapPush`. -/
def execStarPushSeq (h : Heap) (st : LowerState) (x : VarId) :
    List Int → Option (Heap × LowerState)
  | []      => some (h, st)
  | v :: vs =>
      match execStarPush h st x v with
      | none          => none
      | some (h1, s1) => execStarPushSeq h1 s1 x vs

/-- Execute one `x*.push(v)` statement under reallocating `heapPushGrow`. -/
def execStarPushGrow (h : Heap) (st : LowerState) (x : VarId) (v : Int) :
    Option (Heap × LowerState) :=
  match st.env (.base x) with
  | none   => none
  | some p =>
      let (h', p') := heapPushGrow h p v
      some (h', stepMutMethodDone st x p')

/-- Execute a sequence of `x*.push(v)` statements under `heapPushGrow`. -/
def execStarPushGrowSeq (h : Heap) (st : LowerState) (x : VarId) :
    List Int → Option (Heap × LowerState)
  | []      => some (h, st)
  | v :: vs =>
      match execStarPushGrow h st x v with
      | none          => none
      | some (h1, s1) => execStarPushGrowSeq h1 s1 x vs

/-- Merge mode for `lower_ctrl.zed`'s `alloc_join_loop_phis` (lines 368-395):
    - `.fixedBindBaseAndPrimed`: binds `pm[x]`, `je[primed x]`, AND `je[base x]` to `phiPtr`.
    - `.buggyStaleBaseEnv`: Audit #21 F-02 bug — binds only `pm[x]` and `je[primed x]`,
      restoring `je[base x]` to stale `base_env[base x]`. -/
inductive JoinMergeMode where
  | fixedBindBaseAndPrimed
  | buggyStaleBaseEnv
  deriving Repr, DecidableEq

/-- Exact model of `lower_ctrl.zed:368-395` (`alloc_join_loop_phis`) for changed loop var `x`. -/
def allocJoinLoopPhi (mode : JoinMergeMode) (baseEnv : LowerEnv) (basePrimed : PrimedMap)
    (x : VarId) (phiPtr : Addr) : LowerState :=
  match mode with
  | .fixedBindBaseAndPrimed =>
      { env    := (baseEnv.set (.base x) phiPtr).set (.primed x) phiPtr
        primed := basePrimed.set x phiPtr }
  | .buggyStaleBaseEnv =>
      { env    := baseEnv.set (.primed x) phiPtr
        primed := basePrimed.set x phiPtr }

theorem stepMutMethodDone_base (st : LowerState) (x : VarId) (p : Addr) :
    (stepMutMethodDone st x p).env (.base x) = some p := by
  simp [stepMutMethodDone, LowerEnv.set]

theorem stepMutMethodDone_primed_env (st : LowerState) (x : VarId) (p : Addr) :
    (stepMutMethodDone st x p).env (.primed x) = some p := by
  simp [stepMutMethodDone, LowerEnv.set]

theorem stepMutMethodDone_primed_map (st : LowerState) (x : VarId) (p : Addr) :
    (stepMutMethodDone st x p).primed x = some p := by
  simp [stepMutMethodDone, PrimedMap.set]

theorem stepMutMethodDone_other_env (st : LowerState) {x y : VarId} (hxy : y ≠ x) (p : Addr) :
    (stepMutMethodDone st x p).env (.base y) = st.env (.base y) ∧
    (stepMutMethodDone st x p).env (.primed y) = st.env (.primed y) := by
  have hb : (EnvKey.base y == EnvKey.base x) = false := by
    apply beq_false_of_ne; intro h; cases h; exact hxy rfl
  have hp : (EnvKey.primed y == EnvKey.primed x) = false := by
    apply beq_false_of_ne; intro h; cases h; exact hxy rfl
  have hbp : (EnvKey.base y == EnvKey.primed x) = false := by
    apply beq_false_of_ne; intro h; cases h
  have hpb : (EnvKey.primed y == EnvKey.base x) = false := by
    apply beq_false_of_ne; intro h; cases h
  simp [stepMutMethodDone, LowerEnv.set, hb, hp, hbp, hpb]

theorem allocJoinLoopPhi_fixed_base (baseEnv : LowerEnv) (basePrimed : PrimedMap)
    (x : VarId) (phiPtr : Addr) :
    (allocJoinLoopPhi .fixedBindBaseAndPrimed baseEnv basePrimed x phiPtr).env (.base x) =
      some phiPtr := by
  simp [allocJoinLoopPhi, LowerEnv.set]

theorem allocJoinLoopPhi_buggy_base (baseEnv : LowerEnv) (basePrimed : PrimedMap)
    (x : VarId) (phiPtr : Addr) :
    (allocJoinLoopPhi .buggyStaleBaseEnv baseEnv basePrimed x phiPtr).env (.base x) =
      baseEnv (.base x) := by
  simp [allocJoinLoopPhi, LowerEnv.set]

/-! ============================================================================
    Part 3: Branch-Inside-Loop Model & Main Soundness Theorems
    ============================================================================ -/

/-- Branch execution inside a loop followed by post-join `x*.push` statements:
    - Under `.fixedBindBaseAndPrimed`: `base_env[x]` is dead after the branch, so `p0`
      enters the branch uniquely (`rc == 1`), executes `branchPushes`, transfers ownership
      to the join PHI `phiPtr`, binds `env[base x] := phiPtr`, and executes `postPushes`.
    - Under `.buggyStaleBaseEnv`: because `base_env[x]` remains live in post-join `env[base x]`,
      Perceus inserts `heapInc h p0` before the branch (`rc == 2`), forcing a COW copy inside
      the branch when `branchPushes ≠ []`; at join, `env[base x]` is restored to stale `p0`,
      so `postPushes` mutate `p0` instead of `phiPtr`. -/
def runLoopIterBranchAndPost (mode : JoinMergeMode) (h0 : Heap) (baseEnv : LowerEnv)
    (basePrimed : PrimedMap) (x : VarId) (branchPushes postPushes : List Int) :
    Option (Heap × LowerState × Addr) :=
  match baseEnv (.base x) with
  | none    => none
  | some p0 =>
      let hEntry :=
        match mode with
        | .fixedBindBaseAndPrimed => h0
        | .buggyStaleBaseEnv      => heapInc h0 p0
      let armInitSt : LowerState := { env := baseEnv, primed := basePrimed }
      match execStarPushSeq hEntry armInitSt x branchPushes with
      | none => none
      | some (hAfterBranch, stAfterBranch) =>
          match lookupLoopVal stAfterBranch.env stAfterBranch.primed x with
          | none => none
          | some phiPtr =>
              let stPostJoin := allocJoinLoopPhi mode baseEnv basePrimed x phiPtr
              match execStarPushSeq hAfterBranch stPostJoin x postPushes with
              | none => none
              | some (hFinal, stFinal) =>
                  match lookupLoopVal stFinal.env stFinal.primed x with
                  | none        => none
                  | some outPtr => some (hFinal, stFinal, outPtr)

/-- `if cond then thenPushes else elsePushes` followed by `postPushes` inside a loop. -/
def runLoopIterIfElse (mode : JoinMergeMode) (h0 : Heap) (baseEnv : LowerEnv)
    (basePrimed : PrimedMap) (x : VarId) (cond : Bool)
    (thenPushes elsePushes postPushes : List Int) : Option (Heap × LowerState × Addr) :=
  let chosen := if cond then thenPushes else elsePushes
  runLoopIterBranchAndPost mode h0 baseEnv basePrimed x chosen postPushes

/-- `match armIdx { ... }` across an arbitrary list of arm push sequences followed by `postPushes`. -/
def runLoopIterMatch (mode : JoinMergeMode) (h0 : Heap) (baseEnv : LowerEnv)
    (basePrimed : PrimedMap) (x : VarId) (arms : List (List Int)) (armIdx : Nat)
    (postPushes : List Int) : Option (Heap × LowerState × Addr) :=
  match arms[armIdx]? with
  | none        => none
  | some chosen => runLoopIterBranchAndPost mode h0 baseEnv basePrimed x chosen postPushes

/-- Variant using reallocating `heapPushGrow` (models buffer capacity growth). -/
def runLoopIterBranchAndPostGrow (mode : JoinMergeMode) (h0 : Heap) (baseEnv : LowerEnv)
    (basePrimed : PrimedMap) (x : VarId) (branchPushes postPushes : List Int) :
    Option (Heap × LowerState × Addr) :=
  match baseEnv (.base x) with
  | none    => none
  | some _p0 =>
      let armInitSt : LowerState := { env := baseEnv, primed := basePrimed }
      match execStarPushGrowSeq h0 armInitSt x branchPushes with
      | none => none
      | some (hAfterBranch, stAfterBranch) =>
          match lookupLoopVal stAfterBranch.env stAfterBranch.primed x with
          | none => none
          | some phiPtr =>
              let stPostJoin := allocJoinLoopPhi mode baseEnv basePrimed x phiPtr
              match execStarPushGrowSeq hAfterBranch stPostJoin x postPushes with
              | none => none
              | some (hFinal, stFinal) =>
                  match lookupLoopVal stFinal.env stFinal.primed x with
                  | none        => none
                  | some outPtr => some (hFinal, stFinal, outPtr)

/-- Multi-iteration loop driver executing a list of `(branchPushes, postPushes)` iterations. -/
def runLoopMultiIter (mode : JoinMergeMode) (h0 : Heap) (baseEnv : LowerEnv)
    (basePrimed : PrimedMap) (x : VarId) :
    List (List Int × List Int) → Option (Heap × LowerState × Addr)
  | [] =>
      match lookupLoopVal baseEnv basePrimed x with
      | none   => none
      | some p => some (h0, { env := baseEnv, primed := basePrimed }, p)
  | (bp, pp) :: rest =>
      match runLoopIterBranchAndPost mode h0 baseEnv basePrimed x bp pp with
      | none               => none
      | some (h1, st1, _p) => runLoopMultiIter mode h1 st1.env st1.primed x rest

/-- Pure functional reference semantics for a multi-iteration loop of `(branchPushes, postPushes)`. -/
def expectedMultiIterElems (base : List Int) : List (List Int × List Int) → List Int
  | []               => base
  | (bp, pp) :: rest => expectedMultiIterElems (base ++ bp ++ pp) rest

/-- Exact `execStarPushSeq` invariant under unique `rc == 1` ownership. -/
theorem execStarPushSeq_unique_consistent {h : Heap} (hwf : HeapWf h) {st : LowerState}
    {x : VarId} {p : Addr} {es : List Int}
    (henv : st.env (.base x) = some p)
    (hpm : st.primed x = none ∨ st.primed x = some p)
    (hp : h.slots p = .live 1 es) (vs : List Int) :
    ∃ h' st',
      execStarPushSeq h st x vs = some (h', st') ∧
      st'.env (.base x) = some p ∧
      (st'.primed x = none ∨ st'.primed x = some p) ∧
      (st.primed x = some p → st'.primed x = some p) ∧
      lookupLoopVal st'.env st'.primed x = some p ∧
      h'.slots p = .live 1 (es ++ vs) ∧
      (∀ q, q ≠ p → h'.slots q = h.slots q) ∧
      (∀ y, y ≠ x → st'.env (.base y) = st.env (.base y)) ∧
      h'.nextPtr = h.nextPtr ∧
      h'.liveCount = h.liveCount ∧
      h'.totalRc = h.totalRc ∧
      HeapWf h' := by
  induction vs generalizing h st es with
  | nil =>
      have hlook : lookupLoopVal st.env st.primed x = some p := by
        unfold lookupLoopVal
        rcases hpm with hnone | hsome
        · rw [hnone]; exact henv
        · rw [hsome]
      refine ⟨h, st, rfl, henv, hpm, id, hlook, ?_, fun _ _ => rfl, fun _ _ => rfl,
              rfl, rfl, rfl, hwf⟩
      simpa using hp
  | cons v vs ih =>
      have hpush := heapPush_unique_reuse hwf hp v
      obtain ⟨hp1, hnext1, hslot1, hother1, hlive1, hrc1, hwf1⟩ := hpush
      let st1 := stepMutMethodDone st x (heapPush h p v).2
      have henv1 : st1.env (.base x) = some p := by
        simpa [st1, hp1] using stepMutMethodDone_base st x (heapPush h p v).2
      have hpm1_eq : st1.primed x = some p := by
        simpa [st1, hp1] using stepMutMethodDone_primed_map st x (heapPush h p v).2
      have hpm1 : st1.primed x = none ∨ st1.primed x = some p := Or.inr hpm1_eq
      have hstep : execStarPush h st x v = some ((heapPush h p v).1, st1) := by
        simp [execStarPush, henv, st1]
      have hrec := ih hwf1 henv1 hpm1 hslot1
      obtain ⟨h', st', hseq, henv', hpm', hpmKeep', hlook', hslot', hother', hframe',
              hnext', hlive', hrc', hwf'⟩ := hrec
      refine ⟨h', st', ?_, henv', hpm', fun _ => hpmKeep' hpm1_eq, hlook', ?_, ?_, ?_,
              ?_, ?_, ?_, hwf'⟩
      · simp [execStarPushSeq, hstep, hseq]
      · simpa [List.append_assoc] using hslot'
      · intro q hq
        rw [hother' q hq, hother1 q hq]
      · intro y hy
        rw [hframe' y hy, (stepMutMethodDone_other_env st hy (heapPush h p v).2).1]
      · rw [hnext', hnext1]
      · rw [hlive', hlive1]
      · rw [hrc', hrc1]

/-- Exact `execStarPushGrowSeq` invariant under unique `rc == 1` ownership (reallocating pushes). -/
theorem execStarPushGrowSeq_unique_consistent {h : Heap} (hwf : HeapWf h) {st : LowerState}
    {x : VarId} {p : Addr} {es : List Int}
    (henv : st.env (.base x) = some p)
    (hpm : st.primed x = none ∨ st.primed x = some p)
    (hp : h.slots p = .live 1 es) (vs : List Int) :
    ∃ h' st' p',
      execStarPushGrowSeq h st x vs = some (h', st') ∧
      st'.env (.base x) = some p' ∧
      (st'.primed x = none ∨ st'.primed x = some p') ∧
      lookupLoopVal st'.env st'.primed x = some p' ∧
      h'.slots p' = .live 1 (es ++ vs) ∧
      h'.liveCount = h.liveCount ∧
      h'.totalRc = h.totalRc ∧
      HeapWf h' := by
  induction vs generalizing h st p es with
  | nil =>
      have hlook : lookupLoopVal st.env st.primed x = some p := by
        unfold lookupLoopVal
        rcases hpm with hnone | hsome
        · rw [hnone]; exact henv
        · rw [hsome]
      refine ⟨h, st, p, rfl, henv, hpm, hlook, ?_, rfl, rfl, hwf⟩
      simpa using hp
  | cons v vs ih =>
      have hpush := heapPushGrow_unique_spec hwf hp v
      obtain ⟨_hp1, _hne1, _hfreed1, hslot1, _hother1, hlive1, hrc1, hwf1⟩ := hpush
      let st1 := stepMutMethodDone st x (heapPushGrow h p v).2
      have henv1 : st1.env (.base x) = some (heapPushGrow h p v).2 :=
        stepMutMethodDone_base st x (heapPushGrow h p v).2
      have hpm1 : st1.primed x = none ∨ st1.primed x = some (heapPushGrow h p v).2 :=
        Or.inr (stepMutMethodDone_primed_map st x (heapPushGrow h p v).2)
      have hstep : execStarPushGrow h st x v = some ((heapPushGrow h p v).1, st1) := by
        simp [execStarPushGrow, henv, st1]
      have hrec := ih hwf1 henv1 hpm1 hslot1
      obtain ⟨h', st', p', hseq, henv', hpm', hlook', hslot', hlive', hrc', hwf'⟩ := hrec
      refine ⟨h', st', p', ?_, henv', hpm', hlook', ?_, ?_, ?_, hwf'⟩
      · simp [execStarPushGrowSeq, hstep, hseq]
      · simpa [List.append_assoc] using hslot'
      · rw [hlive', hlive1]
      · rw [hrc', hrc1]

/-- **Main Theorem 1 (Core Join-PHI + Post-Push Soundness)**:
    Under `.fixedBindBaseAndPrimed`, binding post-join `env[base x]` to the join PHI
    preserves exact list-append semantics (`base ++ branchPushes ++ postPushes`) AND
    exact Perceus RC balance (`rc == 1` in-place reuse, `0` leaks, `0` UAF, exact framing). -/
theorem fixed_branch_phi_push_sound {h0 : Heap} (hwf : HeapWf h0)
    {baseEnv : LowerEnv} {basePrimed : PrimedMap} {x : VarId} {p0 : Addr} {base : List Int}
    (henv : baseEnv (.base x) = some p0)
    (hpm : basePrimed x = none ∨ basePrimed x = some p0)
    (hp0 : h0.slots p0 = .live 1 base)
    (branchPushes postPushes : List Int) :
    ∃ hFinal stFinal,
      runLoopIterBranchAndPost .fixedBindBaseAndPrimed h0 baseEnv basePrimed x
        branchPushes postPushes = some (hFinal, stFinal, p0) ∧
      hFinal.slots p0 = .live 1 (base ++ branchPushes ++ postPushes) ∧
      stFinal.env (.base x) = some p0 ∧
      stFinal.primed x = some p0 ∧
      hFinal.nextPtr = h0.nextPtr ∧
      hFinal.liveCount = h0.liveCount ∧
      hFinal.totalRc = h0.totalRc ∧
      hFinal.uafCount = 0 ∧
      (∀ q, q ≠ p0 → hFinal.slots q = h0.slots q) ∧
      (∀ y, y ≠ x → stFinal.env (.base y) = baseEnv (.base y)) ∧
      HeapWf hFinal := by
  have hB := execStarPushSeq_unique_consistent hwf
    (st := { env := baseEnv, primed := basePrimed }) henv hpm hp0 branchPushes
  obtain ⟨h1, st1, hseq1, _henv1, _hpm1, _hpmKeep1, hlook1, hslot1, hother1, _hframe1,
          hnext1, hlive1, hrc1, hwf1⟩ := hB
  let stJoin := allocJoinLoopPhi .fixedBindBaseAndPrimed baseEnv basePrimed x p0
  have henvJoin : stJoin.env (.base x) = some p0 :=
    allocJoinLoopPhi_fixed_base baseEnv basePrimed x p0
  have hpmJoinEq : stJoin.primed x = some p0 := by
    simp [stJoin, allocJoinLoopPhi, PrimedMap.set]
  have hP := execStarPushSeq_unique_consistent hwf1 henvJoin (Or.inr hpmJoinEq) hslot1 postPushes
  obtain ⟨h2, st2, hseq2, henv2, _hpm2, hpmKeep2, hlook2, hslot2, hother2, hframe2,
          hnext2, hlive2, hrc2, hwf2⟩ := hP
  refine ⟨h2, st2, ?_, hslot2, henv2, hpmKeep2 hpmJoinEq, ?_, ?_, ?_, hwf2.no_uaf, ?_, ?_, hwf2⟩
  · simp [runLoopIterBranchAndPost, henv, hseq1, hlook1, stJoin, hseq2, hlook2]
  · rw [hnext2, hnext1]
  · rw [hlive2, hlive1]
  · rw [hrc2, hrc1]
  · intro q hq; rw [hother2 q hq, hother1 q hq]
  · intro y hy
    rw [hframe2 y hy]
    have hb : (EnvKey.base y == EnvKey.base x) = false := by
      apply beq_false_of_ne; intro h; cases h; exact hy rfl
    have hbp : (EnvKey.base y == EnvKey.primed x) = false := by
      apply beq_false_of_ne; intro h; cases h
    simp [stJoin, allocJoinLoopPhi, LowerEnv.set, hb, hbp]

/-- **Main Theorem 2 (`if`/`else` Inside Loop Soundness)**:
    Both `then` and `else` arms preserve exact list-append semantics and Perceus RC balance. -/
theorem fixed_if_else_branch_phi_push_sound {h0 : Heap} (hwf : HeapWf h0)
    {baseEnv : LowerEnv} {basePrimed : PrimedMap} {x : VarId} {p0 : Addr} {base : List Int}
    (henv : baseEnv (.base x) = some p0)
    (hpm : basePrimed x = none ∨ basePrimed x = some p0)
    (hp0 : h0.slots p0 = .live 1 base)
    (cond : Bool) (thenPushes elsePushes postPushes : List Int) :
    let expectedBranch := if cond then thenPushes else elsePushes
    ∃ hFinal stFinal,
      runLoopIterIfElse .fixedBindBaseAndPrimed h0 baseEnv basePrimed x
        cond thenPushes elsePushes postPushes = some (hFinal, stFinal, p0) ∧
      hFinal.slots p0 = .live 1 (base ++ expectedBranch ++ postPushes) ∧
      hFinal.liveCount = h0.liveCount ∧
      hFinal.totalRc = h0.totalRc ∧
      hFinal.uafCount = 0 ∧
      HeapWf hFinal := by
  have h := fixed_branch_phi_push_sound hwf henv hpm hp0
    (if cond then thenPushes else elsePushes) postPushes
  obtain ⟨hFinal, stFinal, hrun, hslot, _, _, _, hlive, hrc, huaf, _, _, hwfF⟩ := h
  exact ⟨hFinal, stFinal, hrun, hslot, hlive, hrc, huaf, hwfF⟩

/-- **Main Theorem 3 (`match` Multi-Arm Inside Loop Soundness)**:
    Every arm `armIdx < arms.length` of a `match` inside a loop followed by `x*.push`
    preserves exact list-append semantics and Perceus RC balance. -/
theorem fixed_match_branch_phi_push_sound {h0 : Heap} (hwf : HeapWf h0)
    {baseEnv : LowerEnv} {basePrimed : PrimedMap} {x : VarId} {p0 : Addr} {base : List Int}
    (henv : baseEnv (.base x) = some p0)
    (hpm : basePrimed x = none ∨ basePrimed x = some p0)
    (hp0 : h0.slots p0 = .live 1 base)
    (arms : List (List Int)) (armIdx : Nat) (hIdx : armIdx < arms.length)
    (postPushes : List Int) :
    ∃ hFinal stFinal,
      runLoopIterMatch .fixedBindBaseAndPrimed h0 baseEnv basePrimed x
        arms armIdx postPushes = some (hFinal, stFinal, p0) ∧
      hFinal.slots p0 = .live 1 (base ++ arms[armIdx] ++ postPushes) ∧
      hFinal.liveCount = h0.liveCount ∧
      hFinal.totalRc = h0.totalRc ∧
      hFinal.uafCount = 0 ∧
      HeapWf hFinal := by
  have hget : arms[armIdx]? = some arms[armIdx] := List.getElem?_eq_getElem hIdx
  have h := fixed_branch_phi_push_sound hwf henv hpm hp0 arms[armIdx] postPushes
  obtain ⟨hFinal, stFinal, hrun, hslot, _, _, _, hlive, hrc, huaf, _, _, hwfF⟩ := h
  refine ⟨hFinal, stFinal, ?_, hslot, hlive, hrc, huaf, hwfF⟩
  simp [runLoopIterMatch, hget, hrun]

/-- **Main Theorem 4 (End-to-End Zero-Leak Loop Exit)**:
    Starting from a freshly allocated `base` array in `Heap.empty`, running any branch +
    post-join pushes under `.fixedBindBaseAndPrimed` and dropping the loop variable at exit
    leaves `liveCount = 0`, `totalRc = 0`, and `uafCount = 0` (exact 0 leaks, 0 UAF). -/
theorem fixed_loop_exit_zero_leaks (x : VarId) (base branchPushes postPushes : List Int) :
    let (h0, p0) := heapAlloc Heap.empty base
    let baseEnv : LowerEnv := fun k => if k == .base x then some p0 else none
    let basePrimed : PrimedMap := fun _ => none
    ∃ hFinal stFinal,
      runLoopIterBranchAndPost .fixedBindBaseAndPrimed h0 baseEnv basePrimed x
        branchPushes postPushes = some (hFinal, stFinal, p0) ∧
      hFinal.slots p0 = .live 1 (base ++ branchPushes ++ postPushes) ∧
      (heapDrop hFinal p0).liveCount = 0 ∧
      (heapDrop hFinal p0).totalRc = 0 ∧
      (heapDrop hFinal p0).uafCount = 0 := by
  have halloc := heapAlloc_spec Heap.empty Heap.empty_wf base
  obtain ⟨hp0eq, _hnext0, hslot0, _hother0, hlive0, hrc0, hwf0⟩ := halloc
  let h0 := (heapAlloc Heap.empty base).1
  let p0 := (heapAlloc Heap.empty base).2
  let baseEnv : LowerEnv := fun k => if k == .base x then some p0 else none
  let basePrimed : PrimedMap := fun _ => none
  have hmain := fixed_branch_phi_push_sound hwf0 (baseEnv := baseEnv) (basePrimed := basePrimed)
    (x := x) (p0 := p0) (base := base) (by simp [baseEnv]) (Or.inl rfl) hslot0
    branchPushes postPushes
  obtain ⟨hFinal, stFinal, hrun, hslotF, _, _, _, hliveF, hrcF, _, _, _, hwfF⟩ := hmain
  have hdrop := heapDrop_unique_spec hwfF hslotF
  obtain ⟨_, _, _, hliveD, hrcD, hwfD⟩ := hdrop
  have hE1 : Heap.empty.liveCount = 0 := rfl
  have hE2 : Heap.empty.totalRc = 0 := rfl
  refine ⟨hFinal, stFinal, hrun, hslotF, ?_, ?_, hwfD.no_uaf⟩
  · change (heapDrop hFinal p0).liveCount = 0; omega
  · change (heapDrop hFinal p0).totalRc = 0; omega

/-- **Main Theorem 5 (Capacity-Growth Reallocation Soundness)**:
    Even when every push reallocates to a fresh buffer (`heapPushGrow`, freeing the old
    unique buffer), `.fixedBindBaseAndPrimed` preserves exact `base ++ branchPushes ++ postPushes`
    AND exact Perceus RC balance (`rc == 1`, `liveCount`, `totalRc`, `0` UAF). -/
theorem fixed_branch_phi_push_grow_sound {h0 : Heap} (hwf : HeapWf h0)
    {baseEnv : LowerEnv} {basePrimed : PrimedMap} {x : VarId} {p0 : Addr} {base : List Int}
    (henv : baseEnv (.base x) = some p0)
    (hpm : basePrimed x = none ∨ basePrimed x = some p0)
    (hp0 : h0.slots p0 = .live 1 base)
    (branchPushes postPushes : List Int) :
    ∃ hFinal stFinal pFinal,
      runLoopIterBranchAndPostGrow .fixedBindBaseAndPrimed h0 baseEnv basePrimed x
        branchPushes postPushes = some (hFinal, stFinal, pFinal) ∧
      hFinal.slots pFinal = .live 1 (base ++ branchPushes ++ postPushes) ∧
      hFinal.liveCount = h0.liveCount ∧
      hFinal.totalRc = h0.totalRc ∧
      hFinal.uafCount = 0 ∧
      HeapWf hFinal := by
  have hB := execStarPushGrowSeq_unique_consistent hwf
    (st := { env := baseEnv, primed := basePrimed }) henv hpm hp0 branchPushes
  obtain ⟨h1, st1, p1, hseq1, _henv1, _hpm1, hlook1, hslot1, hlive1, hrc1, hwf1⟩ := hB
  let stJoin := allocJoinLoopPhi .fixedBindBaseAndPrimed baseEnv basePrimed x p1
  have henvJoin : stJoin.env (.base x) = some p1 :=
    allocJoinLoopPhi_fixed_base baseEnv basePrimed x p1
  have hpmJoin : stJoin.primed x = none ∨ stJoin.primed x = some p1 := by
    right; simp [stJoin, allocJoinLoopPhi, PrimedMap.set]
  have hP := execStarPushGrowSeq_unique_consistent hwf1 henvJoin hpmJoin hslot1 postPushes
  obtain ⟨h2, st2, p2, hseq2, _henv2, _hpm2, hlook2, hslot2, hlive2, hrc2, hwf2⟩ := hP
  refine ⟨h2, st2, p2, ?_, hslot2, ?_, ?_, hwf2.no_uaf, hwf2⟩
  · simp [runLoopIterBranchAndPostGrow, henv, hseq1, hlook1, stJoin, hseq2, hlook2]
  · rw [hlive2, hlive1]
  · rw [hrc2, hrc1]

/-- **Main Theorem 6 (Multi-Iteration Loop Inductive Soundness)**:
    Across any finite sequence of loop iterations `iters`, `.fixedBindBaseAndPrimed`
    preserves exact cumulative list-append semantics `expectedMultiIterElems base iters`
    and exact Perceus RC balance (`rc == 1`, `0` leaks, `0` UAF). -/
theorem fixed_loop_multi_iter_sound {h0 : Heap} (hwf : HeapWf h0)
    {baseEnv : LowerEnv} {basePrimed : PrimedMap} {x : VarId} {p0 : Addr} {base : List Int}
    (henv : baseEnv (.base x) = some p0)
    (hpm : basePrimed x = none ∨ basePrimed x = some p0)
    (hp0 : h0.slots p0 = .live 1 base)
    (iters : List (List Int × List Int)) :
    ∃ hFinal stFinal,
      runLoopMultiIter .fixedBindBaseAndPrimed h0 baseEnv basePrimed x iters =
        some (hFinal, stFinal, p0) ∧
      hFinal.slots p0 = .live 1 (expectedMultiIterElems base iters) ∧
      hFinal.liveCount = h0.liveCount ∧
      hFinal.totalRc = h0.totalRc ∧
      hFinal.uafCount = 0 ∧
      HeapWf hFinal := by
  induction iters generalizing h0 baseEnv basePrimed base with
  | nil =>
      have hlook : lookupLoopVal baseEnv basePrimed x = some p0 := by
        unfold lookupLoopVal
        rcases hpm with hnone | hsome
        · rw [hnone]; exact henv
        · rw [hsome]
      refine ⟨h0, { env := baseEnv, primed := basePrimed }, ?_, hp0, rfl, rfl, hwf.no_uaf, hwf⟩
      simp [runLoopMultiIter, hlook]
  | cons hd tl ih =>
      rcases hd with ⟨bp, pp⟩
      have h1 := fixed_branch_phi_push_sound hwf henv hpm hp0 bp pp
      obtain ⟨h1, st1, hrun1, hslot1, henv1, hpm1, _hnext1, hlive1, hrc1, _huaf1, _, _, hwf1⟩ := h1
      have h2 := ih hwf1 henv1 (Or.inr hpm1) hslot1
      obtain ⟨hFinal, stFinal, hrun2, hslotF, hliveF, hrcF, huafF, hwfF⟩ := h2
      refine ⟨hFinal, stFinal, ?_, hslotF, ?_, ?_, huafF, hwfF⟩
      · simp [runLoopMultiIter, hrun1, hrun2]
      · rw [hliveF, hlive1]
      · rw [hrcF, hrc1]

/-! ============================================================================
    Part 4: Audit #21 F-02 Counterexample & Bug Theorems (Stale `base_env`)
    ============================================================================ -/

/-- **Universal Bug Theorem (Audit #21 F-02)**:
    When `alloc_join_loop_phis` restores `env[base x]` to stale `base_env`
    (`.buggyStaleBaseEnv`), for EVERY initial array `base`, EVERY non-empty
    `branchPushes = b :: bs`, and EVERY non-empty `postPushes = w :: ws`:
    1. Post-join `x*.push` reads stale `p0` instead of the join PHI `phiPtr`, producing
       `base ++ (w :: ws)` — **silently dropping EVERY `branchPushes` element**.
    2. The output strictly disagrees with the true semantics:
       `base ++ (w :: ws) ≠ base ++ (b :: bs) ++ (w :: ws)`.
    3. The branch's COW buffer `phiPtr` (`base ++ (b :: bs)`) is **leaked**
       (`hFinal.liveCount = h0.liveCount + 1`, so dropping `p0` still leaves 1 live leak). -/
theorem buggy_stale_base_env_drops_all_branch_pushes {h0 : Heap} (hwf : HeapWf h0)
    {baseEnv : LowerEnv} {basePrimed : PrimedMap} {x : VarId} {p0 : Addr} {base : List Int}
    (henv : baseEnv (.base x) = some p0)
    (hp0 : h0.slots p0 = .live 1 base)
    (b : Int) (bs : List Int) (w : Int) (ws : List Int) :
    ∃ hFinal stFinal,
      runLoopIterBranchAndPost .buggyStaleBaseEnv h0 baseEnv basePrimed x
        (b :: bs) (w :: ws) = some (hFinal, stFinal, p0) ∧
      hFinal.slots p0 = .live 1 (base ++ (w :: ws)) ∧
      hFinal.slots h0.nextPtr = .live 1 (base ++ (b :: bs)) ∧
      (base ++ (w :: ws)) ≠ (base ++ (b :: bs) ++ (w :: ws)) ∧
      hFinal.liveCount = h0.liveCount + 1 ∧
      HeapWf hFinal := by
  have hinc := heapInc_spec hwf hp0
  obtain ⟨hnextInc, hslotInc, _hotherInc, hliveInc, _hrcInc, hwfInc⟩ := hinc
  have hcow := heapPush_shared_cow hwfInc (rc := 0) hslotInc b
  obtain ⟨hpBranch, hpBranchNe, hslotP0AfterCow, hslotBranch1, hliveCow, _hrcCow, hwfCow⟩ := hcow
  have hpBranchEq : (heapPush (heapInc h0 p0) p0 b).2 = h0.nextPtr := by
    rw [hpBranch, hnextInc]
  let pBranch := (heapPush (heapInc h0 p0) p0 b).2
  let stAfterB := stepMutMethodDone { env := baseEnv, primed := basePrimed } x pBranch
  have hstepB : execStarPush (heapInc h0 p0) { env := baseEnv, primed := basePrimed } x b =
      some ((heapPush (heapInc h0 p0) p0 b).1, stAfterB) := by
    simp [execStarPush, henv, stAfterB, pBranch]
  have hbs := execStarPushSeq_unique_consistent hwfCow
    (st := stAfterB) (stepMutMethodDone_base _ x pBranch)
    (Or.inr (stepMutMethodDone_primed_map _ x pBranch))
    hslotBranch1 bs
  obtain ⟨hAfterBranch, stAfterBranch, hseqBs, _henvB, _hpmB, _hpmKeepB, hlookB,
          hslotBranchAll, hotherB, _hframeB, _hnextB, hliveB, _hrcB, hwfB⟩ := hbs
  have hseqBranch :
      execStarPushSeq (heapInc h0 p0) { env := baseEnv, primed := basePrimed } x (b :: bs) =
        some (hAfterBranch, stAfterBranch) := by
    simp [execStarPushSeq, hstepB, hseqBs]
  have hslotP0StillBase : hAfterBranch.slots p0 = .live 1 base := by
    rw [hotherB p0 hpBranchNe.symm]
    exact hslotP0AfterCow
  let stPostJoin := allocJoinLoopPhi .buggyStaleBaseEnv baseEnv basePrimed x pBranch
  have hbuggyEnv : stPostJoin.env (.base x) = some p0 := by
    rw [allocJoinLoopPhi_buggy_base, henv]
  have hpushW := heapPush_unique_reuse hwfB hslotP0StillBase w
  obtain ⟨hpW, _hnextW, hslotP0W, hotherW, hliveW, _hrcW, hwfW⟩ := hpushW
  let stAfterW := stepMutMethodDone stPostJoin x p0
  have hstepW : execStarPush hAfterBranch stPostJoin x w =
      some ((heapPush hAfterBranch p0 w).1, stAfterW) := by
    simp [execStarPush, hbuggyEnv, stAfterW, hpW]
  have hws := execStarPushSeq_unique_consistent hwfW
    (st := stAfterW) (stepMutMethodDone_base _ x p0)
    (Or.inr (stepMutMethodDone_primed_map _ x p0))
    hslotP0W ws
  obtain ⟨hFinal, stFinal, hseqWs, _henvF, _hpmF, _hpmKeepF, hlookF,
          hslotP0F, hotherF, _hframeF, _hnextF, hliveF, _hrcF, hwfF⟩ := hws
  have hseqPost : execStarPushSeq hAfterBranch stPostJoin x (w :: ws) =
      some (hFinal, stFinal) := by
    simp [execStarPushSeq, hstepW, hseqWs]
  refine ⟨hFinal, stFinal, ?_, ?_, ?_, ?_, ?_, hwfF⟩
  · simp [runLoopIterBranchAndPost, henv, hseqBranch, hlookB, stPostJoin, hseqPost, hlookF]
  · simpa [List.append_assoc] using hslotP0F
  · rw [← hpBranchEq, hotherF pBranch hpBranchNe, hotherW pBranch hpBranchNe]
    simpa [List.append_assoc] using hslotBranchAll
  · intro heq
    have hlen := congrArg List.length heq
    simp only [List.length_append, List.length_cons] at hlen
    omega
  · omega

/-- **Concrete Counterexample Theorem 1 (Silent Drop + Memory Leak)**:
    With `base = [1]`, branch `x*.push(2); x*.push(3)`, and post-join `x*.push(4)`:
    - Fixed `alloc_join_loop_phis` yields `[1, 2, 3, 4]`, `rc = 1`, `liveCount = 1`
      (`0` leaks after drop, `0` UAF).
    - Buggy stale `base_env` yields `[1, 4]` (silently dropping `[2, 3]`!) and leaks the
      branch buffer `[1, 2, 3]` (`liveCount = 2`, leaving `1` leak even after dropping `x`). -/
theorem counterexample_stale_base_env_drops_branch_pushes :
    let (h0, p0) := heapAlloc Heap.empty [1]
    let baseEnv : LowerEnv := fun k => if k == .base 0 then some p0 else none
    let basePrimed : PrimedMap := fun _ => none
    ∃ hFix stFix pFix hBug stBug pBug,
      runLoopIterBranchAndPost .fixedBindBaseAndPrimed h0 baseEnv basePrimed 0 [2, 3] [4] =
        some (hFix, stFix, pFix) ∧
      runLoopIterBranchAndPost .buggyStaleBaseEnv h0 baseEnv basePrimed 0 [2, 3] [4] =
        some (hBug, stBug, pBug) ∧
      hFix.slots pFix = .live 1 [1, 2, 3, 4] ∧
      hBug.slots pBug = .live 1 [1, 4] ∧
      hFix.slots pFix ≠ hBug.slots pBug ∧
      (heapDrop hFix pFix).liveCount = 0 ∧
      (heapDrop hBug pBug).liveCount = 1 := by
  have halloc := heapAlloc_spec Heap.empty Heap.empty_wf [1]
  obtain ⟨_hp0, _hnext0, hslot0, _hother0, hlive0, _hrc0, hwf0⟩ := halloc
  let h0 := (heapAlloc Heap.empty [1]).1
  let p0 := (heapAlloc Heap.empty [1]).2
  let baseEnv : LowerEnv := fun k => if k == .base 0 then some p0 else none
  let basePrimed : PrimedMap := fun _ => none
  have hFix := fixed_branch_phi_push_sound hwf0 (baseEnv := baseEnv) (basePrimed := basePrimed)
    (x := 0) (p0 := p0) (base := [1]) (by simp [baseEnv]) (Or.inl rfl) hslot0 [2, 3] [4]
  obtain ⟨hF, stF, hrunF, hslotF, _, _, _, hliveF, _, _, _, _, hwfF⟩ := hFix
  have hBug := buggy_stale_base_env_drops_all_branch_pushes hwf0
    (baseEnv := baseEnv) (basePrimed := basePrimed) (x := 0) (p0 := p0) (base := [1])
    (by simp [baseEnv]) hslot0 2 [3] 4 []
  obtain ⟨hB, stB, hrunB, hslotB, _hslotLeak, _hne, hliveB, hwfB⟩ := hBug
  have hdropF := heapDrop_unique_spec hwfF hslotF
  obtain ⟨_, _, _, hliveDF, _, _⟩ := hdropF
  have hdropB := heapDrop_unique_spec hwfB hslotB
  obtain ⟨_, _, _, hliveDB, _, _⟩ := hdropB
  have hE : Heap.empty.liveCount = 0 := rfl
  refine ⟨hF, stF, p0, hB, stB, p0, hrunF, hrunB, hslotF, hslotB, ?_, ?_, ?_⟩
  · rw [hslotF, hslotB]; decide
  · omega
  · omega

/-- **Concrete Counterexample Theorem 2 (Use-After-Free on Buffer Growth)**:
    When a branch push reallocates/frees the old unique buffer `p0` (`heapPushGrow`),
    restoring stale `base_env[x] = p0` causes an immediate Use-After-Free (`uafCount = 1`)
    on post-join `x*.push(4)`, whereas `.fixedBindBaseAndPrimed` succeeds with `[1, 2, 3, 4]`,
    `rc = 1`, `liveCount = 1`, and `uafCount = 0`. -/
theorem counterexample_stale_base_env_uaf_on_realloc :
    let (h0, p0) := heapAlloc Heap.empty [1]
    let baseEnv : LowerEnv := fun k => if k == .base 0 then some p0 else none
    let basePrimed : PrimedMap := fun _ => none
    (∃ hFix stFix pFix,
      runLoopIterBranchAndPostGrow .fixedBindBaseAndPrimed h0 baseEnv basePrimed 0 [2, 3] [4] =
        some (hFix, stFix, pFix) ∧
      hFix.slots pFix = .live 1 [1, 2, 3, 4] ∧
      hFix.liveCount = 1 ∧
      hFix.uafCount = 0) ∧
    (∃ hBug stBug pBug,
      runLoopIterBranchAndPostGrow .buggyStaleBaseEnv h0 baseEnv basePrimed 0 [2, 3] [4] =
        some (hBug, stBug, pBug) ∧
      hBug.slots pBug = .freed ∧
      hBug.uafCount = 1) := by
  let h0 := (heapAlloc Heap.empty [1]).1
  let p0 := (heapAlloc Heap.empty [1]).2
  let baseEnv : LowerEnv := fun k => if k == .base 0 then some p0 else none
  let basePrimed : PrimedMap := fun _ => none
  constructor
  · have halloc := heapAlloc_spec Heap.empty Heap.empty_wf [1]
    obtain ⟨_, _, hslot0, _, hlive0, _, hwf0⟩ := halloc
    have hFix := fixed_branch_phi_push_grow_sound hwf0
      (baseEnv := baseEnv) (basePrimed := basePrimed) (x := 0) (p0 := p0) (base := [1])
      (by simp [baseEnv]) (Or.inl rfl) hslot0 [2, 3] [4]
    obtain ⟨hF, stF, pF, hrunF, hslotF, hliveF, _, huafF, _⟩ := hFix
    have hE : Heap.empty.liveCount = 0 := rfl
    exact ⟨hF, stF, pF, hrunF, hslotF, by omega, huafF⟩
  · cases hres : runLoopIterBranchAndPostGrow .buggyStaleBaseEnv h0 baseEnv basePrimed 0 [2, 3] [4] with
    | none =>
        have hsome : (runLoopIterBranchAndPostGrow .buggyStaleBaseEnv h0 baseEnv basePrimed
            0 [2, 3] [4]).isSome = true := by decide
        rw [hres] at hsome
        cases hsome
    | some triple =>
        rcases triple with ⟨hBug, stBug, pBug⟩
        refine ⟨hBug, stBug, pBug, hres, ?_, ?_⟩
        · have hslot : (match runLoopIterBranchAndPostGrow .buggyStaleBaseEnv h0 baseEnv basePrimed
              0 [2, 3] [4] with
              | some (h, _, p) => h.slots p
              | none => .live 0 []) = .freed := by decide
          rw [hres] at hslot
          exact hslot
        · have huaf : (match runLoopIterBranchAndPostGrow .buggyStaleBaseEnv h0 baseEnv basePrimed
              0 [2, 3] [4] with
              | some (h, _, _) => h.uafCount
              | none => 0) = 1 := by decide
          rw [hres] at huaf
          exact huaf

/-- **Fail-Closed Negative Control**:
    Restoring `env[base x]` to stale `base_env` is NOT semantically equivalent to binding
    post-join `env[base x]` to the join PHI. -/
theorem neg_ctrl_stale_base_env_unsound :
    ¬ (∀ (h0 : Heap) (baseEnv : LowerEnv) (basePrimed : PrimedMap) (x : VarId)
         (p0 : Addr) (base bp pp : List Int),
         HeapWf h0 →
         baseEnv (.base x) = some p0 →
         h0.slots p0 = .live 1 base →
         ∃ hBug stBug pBug,
           runLoopIterBranchAndPost .buggyStaleBaseEnv h0 baseEnv basePrimed x bp pp =
             some (hBug, stBug, pBug) ∧
           hBug.slots pBug = .live 1 (base ++ bp ++ pp)) := by
  intro hall
  have halloc := heapAlloc_spec Heap.empty Heap.empty_wf [1]
  obtain ⟨_, _, hslot0, _, _, _, hwf0⟩ := halloc
  let h0 := (heapAlloc Heap.empty [1]).1
  let p0 := (heapAlloc Heap.empty [1]).2
  let baseEnv : LowerEnv := fun k => if k == .base 0 then some p0 else none
  let basePrimed : PrimedMap := fun _ => none
  have h1 := hall h0 baseEnv basePrimed 0 p0 [1] [2, 3] [4] hwf0 (by simp [baseEnv]) hslot0
  obtain ⟨hB1, stB1, pB1, hrun1, hslot1⟩ := h1
  have h2 := buggy_stale_base_env_drops_all_branch_pushes hwf0
    (baseEnv := baseEnv) (basePrimed := basePrimed) (x := 0) (p0 := p0) (base := [1])
    (by simp [baseEnv]) hslot0 2 [3] 4 []
  obtain ⟨hB2, stB2, hrun2, hslot2, _, _hne, _, _⟩ := h2
  rw [hrun2] at hrun1
  cases hrun1
  rw [hslot2] at hslot1
  cases hslot1

/-! ============================================================================
    Part 5: Executable Kernel-Checked Witnesses (`decide`) & Zero-Trust Axiom Guards
    ============================================================================ -/

/-- Helper extracting `(result_slot, liveCount, uafCount)` from an execution result. -/
def inspectResult (r : Option (Heap × LowerState × Addr)) : Option (HeapSlot × Nat × Nat) :=
  match r with
  | none              => none
  | some (h, _st, p)  => some (h.slots p, h.liveCount, h.uafCount)

/-- Witness 1: `if true` branch `[10, 20]` + post-join `[30]` yields `[1, 10, 20, 30]`
    with `rc = 1`, `liveCount = 1`, `uafCount = 0` under fixed mode, vs. `[1, 30]` and
    `liveCount = 2` (1 leaked buffer) under buggy mode. -/
theorem witness_if_true_fixed_vs_buggy :
    let (h0, p0) := heapAlloc Heap.empty [1]
    let env : LowerEnv := fun k => if k == .base 0 then some p0 else none
    let pm : PrimedMap := fun _ => none
    inspectResult (runLoopIterIfElse .fixedBindBaseAndPrimed h0 env pm 0 true [10, 20] [99] [30]) =
      some (.live 1 [1, 10, 20, 30], 1, 0) ∧
    inspectResult (runLoopIterIfElse .buggyStaleBaseEnv h0 env pm 0 true [10, 20] [99] [30]) =
      some (.live 1 [1, 30], 2, 0) := by
  decide

/-- Witness 2: 3-arm `match` selecting arm 2 (`[7, 8]`) + post-join `[9]` yields
    `[0, 7, 8, 9]` with `rc = 1, liveCount = 1, uafCount = 0`. -/
theorem witness_match_arm2_fixed :
    let (h0, p0) := heapAlloc Heap.empty [0]
    let env : LowerEnv := fun k => if k == .base 0 then some p0 else none
    let pm : PrimedMap := fun _ => none
    inspectResult (runLoopIterMatch .fixedBindBaseAndPrimed h0 env pm 0 [[1], [2, 3], [7, 8]] 2 [9]) =
      some (.live 1 [0, 7, 8, 9], 1, 0) := by
  decide

/-- Witness 3: 3-iteration loop under fixed mode accumulates all branch and post pushes
    in exact order with `rc = 1, liveCount = 1, uafCount = 0`. -/
theorem witness_multi_iter_3_fixed :
    let (h0, p0) := heapAlloc Heap.empty []
    let env : LowerEnv := fun k => if k == .base 0 then some p0 else none
    let pm : PrimedMap := fun _ => none
    let iters : List (List Int × List Int) := [([1], [2]), ([3, 4], [5]), ([], [6])]
    inspectResult (runLoopMultiIter .fixedBindBaseAndPrimed h0 env pm 0 iters) =
      some (.live 1 [1, 2, 3, 4, 5, 6], 1, 0) := by
  decide

/-! ### Zero-Trust Axiom Guards (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.LoopBranchPhiPushSound.fixed_branch_phi_push_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixed_branch_phi_push_sound

/-- info: 'ZedVerify.LoopBranchPhiPushSound.fixed_if_else_branch_phi_push_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixed_if_else_branch_phi_push_sound

/-- info: 'ZedVerify.LoopBranchPhiPushSound.fixed_match_branch_phi_push_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixed_match_branch_phi_push_sound

/-- info: 'ZedVerify.LoopBranchPhiPushSound.fixed_loop_exit_zero_leaks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms fixed_loop_exit_zero_leaks

/-- info: 'ZedVerify.LoopBranchPhiPushSound.fixed_branch_phi_push_grow_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixed_branch_phi_push_grow_sound

/-- info: 'ZedVerify.LoopBranchPhiPushSound.fixed_loop_multi_iter_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms fixed_loop_multi_iter_sound

/-- info: 'ZedVerify.LoopBranchPhiPushSound.buggy_stale_base_env_drops_all_branch_pushes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms buggy_stale_base_env_drops_all_branch_pushes

/-- info: 'ZedVerify.LoopBranchPhiPushSound.counterexample_stale_base_env_drops_branch_pushes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms counterexample_stale_base_env_drops_branch_pushes

/-- info: 'ZedVerify.LoopBranchPhiPushSound.counterexample_stale_base_env_uaf_on_realloc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms counterexample_stale_base_env_uaf_on_realloc

/-- info: 'ZedVerify.LoopBranchPhiPushSound.neg_ctrl_stale_base_env_unsound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_stale_base_env_unsound

end ZedVerify.LoopBranchPhiPushSound
