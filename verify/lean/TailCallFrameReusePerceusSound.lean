/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Tail-Call Optimization (TCO) with Stack-Frame Reuse and Perceus Drop-Before-Jmp
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/TailCallFrameReusePerceusSound.lean
  Mirrors:
    - `zed/backend/x64_full/tailcall_opt.zed` (tail-call eligibility gate, pending
      post-call Perceus RC drop rejection, frame-reuse tail jump lowering)
    - `zed/selfhost/stage1_driver/ir_opt_loop_tco.zed` (self-tail-call to loop /
      in-place frame reuse lowering)
    - `zed/backend/x64_full/lower.zed` (Perceus drop-before-jmp emission and
      constant-depth stack-frame reuse)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (pure total definitions and constructive proofs only;
  zero proof holes, zero custom postulates, zero escape hatches) covering:

    Part 1 — Perceus Reference-Counted Heap & Exact Live-RC Accounting
      - `ObjId`, `Val`, `RcHeap`, `HeapWf`, `liveRc`, `rcAlloc`, `rcDup`, `rcDrop`,
        `rcRead`, `rcDropList`, `rcAllocMany`
      - Exact `liveRc` accounting laws for alloc, dup, drop, batch alloc, and batch drop
      - Zero-leak equivalence: `liveRc h = 0 ↔ ∀ id, h.rc id = 0` under `HeapWf h`
      - Disjointness preservation: dropping `ids` with `x ∉ ids` preserves `rc x` and `val x`
      - Commutativity of distinct local drops (`rcDropList_comm_pair`)

    Part 2 — Tail-Call Eligibility Gate & Pending Post-Call Drop Rejection
      - `PostCallOp`, `TcoEligibility`, `checkTcoEligible`
      - Theorem `tco_rejects_pending_post_call_drops`: any call site with `postDrops ≠ []`
        is unconditionally rejected (`≠ .eligible`)
      - Theorem `tco_eligible_implies_all_invariants`: eligibility guarantees tail position
        (`postOp = .identity`), zero pending post-call drops (`postDrops = []`), and
        strict disjointness between `preDrops` and live callee arguments

    Part 3 — Operational Semantics: Standard Recursion (`call` + `ret`) vs.
             Perceus Drop-Before-Jmp Frame-Reuse TCO (`evalStd` vs. `evalTco`)
      - Explicit stack frames (`StackFrame`), stack depth, and peak stack depth (`maxDepth`)
      - `TailRecSpec` modeling arbitrary recursion depth `k : Nat`, arbitrary per-step
        local Perceus heap allocations (`tempsPerStep`), owned argument handoff, and
        scalar accumulator updates
      - Guarded TCO compiler pass (`execCallSiteGuardedTco`) that applies frame reuse only
        when `checkTcoEligible = .eligible` and safely falls back to standard `call` +
        post-call `drop` when pending post-call drops exist

    Part 4 — Main Soundness Theorems (All 4 Pillars)
      1. Exact return value preservation (`tco_preserves_exact_return_value`)
         plus exact final heap-state bisimulation (`evalTco_evalStd_same_heap_and_val`)
      2. Zero heap leaks: `liveRc == 0` & `∀ id, rc id = 0` (`tco_zero_heap_leaks`)
         plus O(1) bounded live-RC invariant across every tail-jump boundary
      3. O(1) bounded stack frame depth across arbitrary recursion depth `k : Nat`
         (`tco_o1_stack_depth`, contrasted with `tco_strict_one_frame_vs_std_linear`)
      4. Rejection of calls with pending post-call drops (`tco_rejects_pending_post_call_drops`)

    Part 5 — Master Combined Soundness Theorem (`tailcall_frame_reuse_perceus_master_sound`)

    Part 6 — Constructive Negative-Control Counterexample Theorems (`¬ ...`)
      - CE1: Bypassing the pending post-call drop gate leaks heap objects (`liveRc ≠ 0`)
      - CE2: Dropping a live callee argument before `jmp` triggers Use-After-Free (`none`)
      - CE3: Non-tail post-call operation is rejected and would corrupt return value
      - CE4: Standard non-TCO recursion exceeds any fixed stack depth bound `B`

  Verification command:
    lean --trust=0 -DwarningAsError=true verify/lean/TailCallFrameReusePerceusSound.lean
-/

namespace ZedVerify.TailCallFrameReusePerceusSound

/-! ## Part 1: Perceus Reference-Counted Heap & Exact Live-RC Accounting -/

/-- Heap object identifier. -/
abbrev ObjId := Nat

/-- Scalar payload stored in a heap object or register accumulator. -/
abbrev Val := Int

/-- Perceus reference-counted heap with a strict upper bound on allocated IDs.
    An object `id` is live iff `rc id > 0`; `rc id = 0` means unallocated or freed. -/
structure RcHeap where
  rc : ObjId → Nat
  val : ObjId → Val
  bound : Nat

/-- Well-formedness: no object at or above `bound` has a non-zero reference count. -/
def HeapWf (h : RcHeap) : Prop :=
  ∀ id, h.bound ≤ id → h.rc id = 0

/-- The empty Perceus heap. -/
def emptyHeap : RcHeap :=
  { rc := fun _ => 0, val := fun _ => 0, bound := 0 }

theorem emptyHeap_wf : HeapWf emptyHeap := by
  intro _ _
  rfl

/-- Sum of reference counts for all object IDs strictly below `n`. -/
def liveRcUpTo (rc : ObjId → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => liveRcUpTo rc n + rc n

/-- Total live reference count across the entire heap (`live_rc`). -/
def liveRc (h : RcHeap) : Nat :=
  liveRcUpTo h.rc h.bound

theorem liveRc_empty : liveRc emptyHeap = 0 := rfl

/-- Updating a single slot's refcount in `liveRcUpTo` when `id ≥ n` leaves the prefix sum unchanged. -/
theorem liveRcUpTo_update_ge (rc : ObjId → Nat) (id newRc : Nat) :
    ∀ n, n ≤ id →
      liveRcUpTo (fun i => if i = id then newRc else rc i) n = liveRcUpTo rc n
  | 0, _ => rfl
  | n + 1, hle => by
      have hlt : n < id := Nat.lt_of_lt_of_le (Nat.lt_succ_self n) hle
      have hne : n ≠ id := Nat.ne_of_lt hlt
      simp only [liveRcUpTo, hne, ↓reduceIte]
      rw [liveRcUpTo_update_ge rc id newRc n (Nat.le_of_lt hlt)]

/-- Incrementing `rc id` by 1 when `id < n` increases `liveRcUpTo` by 1. -/
theorem liveRcUpTo_inc_lt (rc : ObjId → Nat) (id : Nat) :
    ∀ n, id < n →
      liveRcUpTo (fun i => if i = id then rc id + 1 else rc i) n = liveRcUpTo rc n + 1
  | 0, hlt => absurd hlt (Nat.not_lt_zero id)
  | n + 1, hlt => by
      simp only [liveRcUpTo]
      by_cases heq : n = id
      · subst heq
        simp only [↓reduceIte]
        rw [liveRcUpTo_update_ge rc n (rc n + 1) n (Nat.le_refl n)]
        omega
      · have hlt' : id < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (Ne.symm heq)
        simp only [heq, ↓reduceIte]
        rw [liveRcUpTo_inc_lt rc id n hlt']
        omega

/-- Decrementing `rc id` by 1 when `id < n` and `rc id > 0` decreases `liveRcUpTo` by 1. -/
theorem liveRcUpTo_dec_lt (rc : ObjId → Nat) (id : Nat) (hpos : rc id > 0) :
    ∀ n, id < n →
      liveRcUpTo (fun i => if i = id then rc id - 1 else rc i) n + 1 = liveRcUpTo rc n
  | 0, hlt => absurd hlt (Nat.not_lt_zero id)
  | n + 1, hlt => by
      simp only [liveRcUpTo]
      by_cases heq : n = id
      · subst heq
        simp only [↓reduceIte]
        rw [liveRcUpTo_update_ge rc n (rc n - 1) n (Nat.le_refl n)]
        omega
      · have hlt' : id < n := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) (Ne.symm heq)
        simp only [heq, ↓reduceIte]
        have ih := liveRcUpTo_dec_lt rc id hpos n hlt'
        omega

/-- If `liveRcUpTo rc n = 0`, then every `id < n` has `rc id = 0`. -/
theorem liveRcUpTo_eq_zero_iff (rc : ObjId → Nat) :
    ∀ n, liveRcUpTo rc n = 0 ↔ ∀ id, id < n → rc id = 0
  | 0 => by
      constructor
      · intro _ id hlt; exact absurd hlt (Nat.not_lt_zero id)
      · intro _; rfl
  | n + 1 => by
      constructor
      · intro hzero id hlt
        simp only [liveRcUpTo] at hzero
        have hleft : liveRcUpTo rc n = 0 := by omega
        have hright : rc n = 0 := by omega
        by_cases heq : id = n
        · subst heq; exact hright
        · exact (liveRcUpTo_eq_zero_iff rc n).mp hleft id
            (Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hlt) heq)
      · intro hall
        simp only [liveRcUpTo]
        have hleft : liveRcUpTo rc n = 0 :=
          (liveRcUpTo_eq_zero_iff rc n).mpr (fun id hlt => hall id (Nat.lt_succ_of_lt hlt))
        have hright : rc n = 0 := hall n (Nat.lt_succ_self n)
        omega

/-- Under `HeapWf`, `liveRc h = 0` iff every heap object has reference count 0 (zero leaks). -/
theorem liveRc_eq_zero_iff_all_freed (h : RcHeap) (hwf : HeapWf h) :
    liveRc h = 0 ↔ ∀ id, h.rc id = 0 := by
  constructor
  · intro hzero id
    rcases Nat.lt_or_ge id h.bound with hlt | hge
    · exact (liveRcUpTo_eq_zero_iff h.rc h.bound).mp hzero id hlt
    · exact hwf id hge
  · intro hall
    exact (liveRcUpTo_eq_zero_iff h.rc h.bound).mpr (fun id _ => hall id)

/-- Helper: under `HeapWf`, any live object (`h.rc id > 0`) lies strictly below `h.bound`. -/
theorem heapWf_lt_of_pos (h : RcHeap) (hwf : HeapWf h) (id : ObjId) (hpos : h.rc id > 0) :
    id < h.bound := by
  rcases Nat.lt_or_ge id h.bound with hlt | hge
  · exact hlt
  · have hz := hwf id hge
    omega

/-- Allocate a fresh Perceus heap object with `rc = 1` and payload `v`. -/
def rcAlloc (h : RcHeap) (v : Val) : ObjId × RcHeap :=
  let id := h.bound
  let h' : RcHeap :=
    { rc := fun i => if i = id then 1 else h.rc i
      val := fun i => if i = id then v else h.val i
      bound := h.bound + 1 }
  (id, h')

/-- Duplicate a reference (`rc_dup`): requires object to be live (`rc id > 0`). -/
def rcDup (h : RcHeap) (id : ObjId) : Option RcHeap :=
  if h.rc id > 0 then
    some { h with rc := fun i => if i = id then h.rc id + 1 else h.rc i }
  else
    none

/-- Drop a reference (`rc_drop`): requires object to be live (`rc id > 0`), preventing double-free. -/
def rcDrop (h : RcHeap) (id : ObjId) : Option RcHeap :=
  if h.rc id > 0 then
    some { h with rc := fun i => if i = id then h.rc id - 1 else h.rc i }
  else
    none

/-- Read a heap object's payload: requires object to be live (`rc id > 0`), preventing UAF. -/
def rcRead (h : RcHeap) (id : ObjId) : Option Val :=
  if h.rc id > 0 then some (h.val id) else none

/-- Execute a sequence of Perceus `rc_drop` operations left-to-right. -/
def rcDropList (h : RcHeap) : List ObjId → Option RcHeap
  | [] => some h
  | id :: rest =>
      match rcDrop h id with
      | none => none
      | some h' => rcDropList h' rest

/-- Allocate `m` temporary Perceus objects using payload generator `mkVal`.
    Returns `(allocatedIds, newHeap)` with `allocatedIds.length = m`. -/
def rcAllocMany (h : RcHeap) (m : Nat) (mkVal : Nat → Val) : List ObjId × RcHeap :=
  match m with
  | 0 => ([], h)
  | m' + 1 =>
      let (id, h1) := rcAlloc h (mkVal m')
      let (rest, h2) := rcAllocMany h1 m' mkVal
      (id :: rest, h2)

/-- Pairwise distinctness of a list of object IDs. -/
def AllDistinct : List ObjId → Prop
  | [] => True
  | x :: xs => x ∉ xs ∧ AllDistinct xs

theorem rcAlloc_id (h : RcHeap) (v : Val) : (rcAlloc h v).1 = h.bound := rfl

theorem rcAlloc_bound (h : RcHeap) (v : Val) : (rcAlloc h v).2.bound = h.bound + 1 := rfl

theorem rcAlloc_wf (h : RcHeap) (v : Val) (hwf : HeapWf h) :
    HeapWf (rcAlloc h v).2 := by
  intro id hge
  simp only [rcAlloc] at hge ⊢
  have hne : id ≠ h.bound := by omega
  simp only [hne, ↓reduceIte]
  exact hwf id (by omega)

theorem rcAlloc_liveRc (h : RcHeap) (v : Val) :
    liveRc (rcAlloc h v).2 = liveRc h + 1 := by
  simp only [rcAlloc, liveRc, liveRcUpTo, ↓reduceIte]
  rw [liveRcUpTo_update_ge h.rc h.bound 1 h.bound (Nat.le_refl h.bound)]

theorem rcAlloc_rc_self (h : RcHeap) (v : Val) :
    (rcAlloc h v).2.rc (rcAlloc h v).1 = 1 := by
  simp [rcAlloc]

theorem rcAlloc_val_self (h : RcHeap) (v : Val) :
    (rcAlloc h v).2.val (rcAlloc h v).1 = v := by
  simp [rcAlloc]

theorem rcAlloc_rc_other (h : RcHeap) (v : Val) (id : ObjId) (hne : id ≠ h.bound) :
    (rcAlloc h v).2.rc id = h.rc id := by
  simp [rcAlloc, hne]

theorem rcAlloc_val_other (h : RcHeap) (v : Val) (id : ObjId) (hne : id ≠ h.bound) :
    (rcAlloc h v).2.val id = h.val id := by
  simp [rcAlloc, hne]

theorem rcDup_wf (h h' : RcHeap) (id : ObjId) (hwf : HeapWf h)
    (hdup : rcDup h id = some h') : HeapWf h' := by
  simp only [rcDup] at hdup
  split at hdup
  · rename_i hpos
    cases hdup
    intro j hge
    by_cases heq : j = id
    · subst heq
      have hz := hwf j hge
      omega
    · simp only [heq, ↓reduceIte]
      exact hwf j hge
  · cases hdup

theorem rcDup_liveRc (h h' : RcHeap) (id : ObjId) (hwf : HeapWf h)
    (hdup : rcDup h id = some h') : liveRc h' = liveRc h + 1 := by
  simp only [rcDup] at hdup
  split at hdup
  · rename_i hpos
    cases hdup
    exact liveRcUpTo_inc_lt h.rc id h.bound (heapWf_lt_of_pos h hwf id hpos)
  · cases hdup

theorem rcDrop_wf (h h' : RcHeap) (id : ObjId) (hwf : HeapWf h)
    (hdrop : rcDrop h id = some h') : HeapWf h' := by
  simp only [rcDrop] at hdrop
  split at hdrop
  · cases hdrop
    intro j hge
    by_cases heq : j = id
    · subst heq
      have hz := hwf j hge
      omega
    · simp only [heq, ↓reduceIte]
      exact hwf j hge
  · cases hdrop

theorem rcDrop_liveRc (h h' : RcHeap) (id : ObjId) (hwf : HeapWf h)
    (hdrop : rcDrop h id = some h') : liveRc h' + 1 = liveRc h := by
  simp only [rcDrop] at hdrop
  split at hdrop
  · rename_i hpos
    cases hdrop
    exact liveRcUpTo_dec_lt h.rc id hpos h.bound (heapWf_lt_of_pos h hwf id hpos)
  · cases hdrop

theorem rcDrop_rc_other (h h' : RcHeap) (id other : ObjId) (hne : other ≠ id)
    (hdrop : rcDrop h id = some h') : h'.rc other = h.rc other := by
  simp only [rcDrop] at hdrop
  split at hdrop
  · cases hdrop
    simp [hne]
  · cases hdrop

theorem rcDrop_val (h h' : RcHeap) (id other : ObjId)
    (hdrop : rcDrop h id = some h') : h'.val other = h.val other := by
  simp only [rcDrop] at hdrop
  split at hdrop
  · cases hdrop; rfl
  · cases hdrop

theorem rcDrop_bound (h h' : RcHeap) (id : ObjId)
    (hdrop : rcDrop h id = some h') : h'.bound = h.bound := by
  simp only [rcDrop] at hdrop
  split at hdrop
  · cases hdrop; rfl
  · cases hdrop

theorem rcDropList_wf (ids : List ObjId) :
    ∀ h h', HeapWf h → rcDropList h ids = some h' → HeapWf h' := by
  induction ids with
  | nil =>
      intro h h' hwf heq
      cases heq; exact hwf
  | cons id rest ih =>
      intro h h' hwf hdrop
      simp only [rcDropList] at hdrop
      cases hd : rcDrop h id with
      | none => simp [hd] at hdrop
      | some h1 =>
          simp [hd] at hdrop
          exact ih h1 h' (rcDrop_wf h h1 id hwf hd) hdrop

theorem rcDropList_liveRc (ids : List ObjId) :
    ∀ h h', HeapWf h → rcDropList h ids = some h' → liveRc h' + ids.length = liveRc h := by
  induction ids with
  | nil =>
      intro h h' _ heq
      cases heq; simp
  | cons id rest ih =>
      intro h h' hwf hdrop
      simp only [rcDropList] at hdrop
      cases hd : rcDrop h id with
      | none => simp [hd] at hdrop
      | some h1 =>
          simp [hd] at hdrop
          have h1wf := rcDrop_wf h h1 id hwf hd
          have h1rc := rcDrop_liveRc h h1 id hwf hd
          have h2rc := ih h1 h' h1wf hdrop
          simp only [List.length_cons]
          omega

theorem rcDropList_preserves_disjoint (ids : List ObjId) (other : ObjId) :
    ∀ h h', other ∉ ids → rcDropList h ids = some h' →
      h'.rc other = h.rc other ∧ h'.val other = h.val other ∧ h'.bound = h.bound := by
  induction ids with
  | nil =>
      intro h h' _ heq
      cases heq; exact ⟨rfl, rfl, rfl⟩
  | cons id rest ih =>
      intro h h' hnotin hdrop
      have hne : other ≠ id := fun heq => hnotin (heq ▸ List.Mem.head rest)
      have hnotrest : other ∉ rest := fun hmem => hnotin (List.Mem.tail id hmem)
      simp only [rcDropList] at hdrop
      cases hd : rcDrop h id with
      | none => simp [hd] at hdrop
      | some h1 =>
          simp [hd] at hdrop
          have ⟨hrc, hval, hbd⟩ := ih h1 h' hnotrest hdrop
          exact ⟨by rw [hrc, rcDrop_rc_other h h1 id other hne hd],
                 by rw [hval, rcDrop_val h h1 id other hd],
                 by rw [hbd, rcDrop_bound h h1 id hd]⟩

/-- Dropping a pairwise-distinct list of live objects always succeeds. -/
theorem rcDropList_succeeds_of_distinct (ids : List ObjId) :
    ∀ h, AllDistinct ids → (∀ id ∈ ids, h.rc id > 0) →
      ∃ h', rcDropList h ids = some h' := by
  induction ids with
  | nil =>
      intro h _ _
      exact ⟨h, rfl⟩
  | cons id rest ih =>
      intro h ⟨hnotin, hdist⟩ hall
      have hpos : h.rc id > 0 := hall id (List.Mem.head rest)
      let h1 : RcHeap := { h with rc := fun i => if i = id then h.rc id - 1 else h.rc i }
      have hdrop : rcDrop h id = some h1 := by
        simp [rcDrop, hpos, h1]
      have hall' : ∀ x ∈ rest, h1.rc x > 0 := by
        intro x hx
        have hne : x ≠ id := fun heq => hnotin (heq ▸ hx)
        simp only [h1, hne, ↓reduceIte]
        exact hall x (List.Mem.tail id hx)
      have ⟨h', hr⟩ := ih h1 hdist hall'
      exact ⟨h', by simp only [rcDropList, hdrop]; exact hr⟩

/-- Dropping two distinct live objects commutes (order-invariance of independent Perceus drops). -/
theorem rcDropList_comm_pair (h : RcHeap) (a b : ObjId) (hne : a ≠ b) :
    rcDropList h [a, b] = rcDropList h [b, a] := by
  simp only [rcDropList, rcDrop]
  by_cases ha : h.rc a > 0 <;> by_cases hb : h.rc b > 0
  · simp [ha, hb, hne, Ne.symm hne]
    funext i
    by_cases hia : i = a <;> by_cases hib : i = b
    · exact absurd (hia.symm.trans hib) hne
    · simp [hia, hne]
    · simp [hib, Ne.symm hne]
    · simp [hia, hib]
  · simp [ha, hb, Ne.symm hne]
  · simp [ha, hb, hne]
  · simp [ha, hb]

theorem rcAllocMany_length (h : RcHeap) (m : Nat) (mkVal : Nat → Val) :
    (rcAllocMany h m mkVal).1.length = m := by
  induction m generalizing h with
  | zero => rfl
  | succ m' ih =>
      simp only [rcAllocMany, List.length_cons]
      rw [ih]

theorem rcAllocMany_bound (h : RcHeap) (m : Nat) (mkVal : Nat → Val) :
    (rcAllocMany h m mkVal).2.bound = h.bound + m := by
  induction m generalizing h with
  | zero => simp [rcAllocMany]
  | succ m' ih =>
      simp only [rcAllocMany]
      rw [ih (rcAlloc h (mkVal m')).2, rcAlloc_bound]
      omega

theorem rcAllocMany_wf (h : RcHeap) (m : Nat) (mkVal : Nat → Val) (hwf : HeapWf h) :
    HeapWf (rcAllocMany h m mkVal).2 := by
  induction m generalizing h with
  | zero => exact hwf
  | succ m' ih =>
      simp only [rcAllocMany]
      exact ih (rcAlloc h (mkVal m')).2 (rcAlloc_wf h (mkVal m') hwf)

theorem rcAllocMany_liveRc (h : RcHeap) (m : Nat) (mkVal : Nat → Val) :
    liveRc (rcAllocMany h m mkVal).2 = liveRc h + m := by
  induction m generalizing h with
  | zero => simp [rcAllocMany]
  | succ m' ih =>
      simp only [rcAllocMany]
      rw [ih (rcAlloc h (mkVal m')).2, rcAlloc_liveRc]
      omega

theorem rcAllocMany_ids_range (h : RcHeap) (m : Nat) (mkVal : Nat → Val) :
    ∀ id ∈ (rcAllocMany h m mkVal).1, h.bound ≤ id ∧ id < h.bound + m := by
  induction m generalizing h with
  | zero =>
      intro id hmem; cases hmem
  | succ m' ih =>
      intro id hmem
      simp only [rcAllocMany, List.mem_cons] at hmem
      rcases hmem with heq | hrest
      · rw [heq, rcAlloc_id]
        exact ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (Nat.succ_pos m')⟩
      · have ⟨hlo, hhi⟩ := ih (rcAlloc h (mkVal m')).2 id hrest
        rw [rcAlloc_bound] at hlo hhi
        exact ⟨Nat.le_of_succ_le hlo, by rw [Nat.add_right_comm] at hhi; exact hhi⟩

theorem rcAllocMany_preserves_old (h : RcHeap) (m : Nat) (mkVal : Nat → Val)
    (id : ObjId) (hlt : id < h.bound) :
    (rcAllocMany h m mkVal).2.rc id = h.rc id ∧
    (rcAllocMany h m mkVal).2.val id = h.val id := by
  induction m generalizing h with
  | zero => exact ⟨rfl, rfl⟩
  | succ m' ih =>
      simp only [rcAllocMany]
      have hne : id ≠ h.bound := Nat.ne_of_lt hlt
      have hlt1 : id < (rcAlloc h (mkVal m')).2.bound := by
        rw [rcAlloc_bound]; exact Nat.lt_succ_of_lt hlt
      have ⟨hrc, hval⟩ := ih (rcAlloc h (mkVal m')).2 hlt1
      rw [hrc, hval, rcAlloc_rc_other h (mkVal m') id hne,
          rcAlloc_val_other h (mkVal m') id hne]
      exact ⟨rfl, rfl⟩

theorem rcAllocMany_distinct (h : RcHeap) (m : Nat) (mkVal : Nat → Val) :
    AllDistinct (rcAllocMany h m mkVal).1 := by
  induction m generalizing h with
  | zero => trivial
  | succ m' ih =>
      simp only [rcAllocMany, AllDistinct]
      constructor
      · intro hmem
        have ⟨hlo, _⟩ := rcAllocMany_ids_range (rcAlloc h (mkVal m')).2 m' mkVal
          (rcAlloc h (mkVal m')).1 hmem
        rw [rcAlloc_id, rcAlloc_bound] at hlo
        omega
      · exact ih (rcAlloc h (mkVal m')).2

theorem rcAllocMany_rc_mem (h : RcHeap) (m : Nat) (mkVal : Nat → Val) :
    ∀ id ∈ (rcAllocMany h m mkVal).1, (rcAllocMany h m mkVal).2.rc id = 1 := by
  induction m generalizing h with
  | zero =>
      intro id hmem; cases hmem
  | succ m' ih =>
      intro id hmem
      simp only [rcAllocMany, List.mem_cons] at hmem
      rcases hmem with rfl | hrest
      · simp only [rcAllocMany]
        have hlt : (rcAlloc h (mkVal m')).1 < (rcAlloc h (mkVal m')).2.bound := by
          rw [rcAlloc_id, rcAlloc_bound]; exact Nat.lt_succ_self h.bound
        have ⟨hrc, _⟩ := rcAllocMany_preserves_old (rcAlloc h (mkVal m')).2 m' mkVal
          (rcAlloc h (mkVal m')).1 hlt
        rw [hrc, rcAlloc_rc_self]
      · simp only [rcAllocMany]
        exact ih (rcAlloc h (mkVal m')).2 id hrest

/-! ## Part 2: Tail-Call Eligibility Gate & Pending Post-Call Drop Rejection -/

/-- Operation applied to the callee's return value before returning to the caller. -/
inductive PostCallOp where
  | identity
  | nonTailAdd (delta : Val)
  deriving DecidableEq, Repr

/-- Verdict of the Perceus-aware TCO eligibility gate (`tailcall_opt.zed`). -/
inductive TcoEligibility where
  | eligible
  | rejectedNonTailReturn
  | rejectedPendingPostCallDrops (pendingCount : Nat)
  | rejectedArgDroppedBeforeJmp
  deriving DecidableEq, Repr

/-- Perceus-aware tail-call eligibility checker.
    A call site may be lowered to stack-frame reuse + `jmp` if and only if:
      1. The call is in true tail position (`postOp = .identity`),
      2. There are ZERO pending post-call Perceus drops (`postDrops = []`), and
      3. No live argument passed to the callee appears in `preDrops` (prevents UAF). -/
def checkTcoEligible (preDrops postDrops : List ObjId)
    (postOp : PostCallOp) (liveArgs : List ObjId) : TcoEligibility :=
  match postOp with
  | .nonTailAdd _ => .rejectedNonTailReturn
  | .identity =>
      if !postDrops.isEmpty then
        .rejectedPendingPostCallDrops postDrops.length
      else if liveArgs.any (fun a => preDrops.contains a) then
        .rejectedArgDroppedBeforeJmp
      else
        .eligible

/-- **Pillar 4 (Exact Rejection of Pending Post-Call Drops)**:
    Any call site with one or more pending post-call Perceus drops (`postDrops ≠ []`)
    is strictly rejected by `checkTcoEligible` (never returns `.eligible`). -/
theorem tco_rejects_pending_post_call_drops
    (preDrops postDrops : List ObjId) (postOp : PostCallOp) (liveArgs : List ObjId)
    (hpending : postDrops ≠ []) :
    checkTcoEligible preDrops postDrops postOp liveArgs ≠ .eligible := by
  cases postOp with
  | nonTailAdd _ =>
      simp [checkTcoEligible]
  | identity =>
      cases postDrops with
      | nil => exact absurd rfl hpending
      | cons d ds =>
          simp [checkTcoEligible]

/-- When a call is in tail position (`postOp = .identity`) but has pending post-call drops,
    the gate specifically reports `.rejectedPendingPostCallDrops postDrops.length`. -/
theorem tco_rejects_pending_post_call_drops_exact
    (preDrops postDrops : List ObjId) (liveArgs : List ObjId)
    (hpending : postDrops ≠ []) :
    checkTcoEligible preDrops postDrops .identity liveArgs =
      .rejectedPendingPostCallDrops postDrops.length := by
  cases postDrops with
  | nil => exact absurd rfl hpending
  | cons d ds =>
      simp [checkTcoEligible]

/-- Eligibility extraction: if `checkTcoEligible = .eligible`, then all three soundness
    invariants hold simultaneously: tail position, zero post-call drops, and argument
    disjointness from `preDrops`. -/
theorem tco_eligible_implies_all_invariants
    (preDrops postDrops : List ObjId) (postOp : PostCallOp) (liveArgs : List ObjId)
    (helig : checkTcoEligible preDrops postDrops postOp liveArgs = .eligible) :
    postOp = .identity ∧
    postDrops = [] ∧
    (∀ a ∈ liveArgs, a ∉ preDrops) := by
  cases postOp with
  | nonTailAdd _ =>
      simp [checkTcoEligible] at helig
  | identity =>
      cases postDrops with
      | cons d ds => simp [checkTcoEligible] at helig
      | nil =>
          simp [checkTcoEligible] at helig
          exact ⟨rfl, rfl, helig⟩

/-- Conversely, when `postOp = .identity`, `postDrops = []`, and `∀ a ∈ liveArgs, a ∉ preDrops`,
    `checkTcoEligible` returns `.eligible`. -/
theorem tco_eligible_of_invariants
    (preDrops : List ObjId) (liveArgs : List ObjId)
    (hdisj : ∀ a ∈ liveArgs, a ∉ preDrops) :
    checkTcoEligible preDrops [] .identity liveArgs = .eligible := by
  simp [checkTcoEligible]
  exact hdisj

/-! ## Part 3: Operational Semantics — Standard Call vs. Frame-Reuse TCO with Perceus Drops -/

/-- Activation record on the call stack. -/
structure StackFrame where
  argId : ObjId
  acc : Val
  deriving DecidableEq, Repr

/-- Observable execution result after a call completes. -/
structure EvalResult where
  retVal : Val
  heap : RcHeap
  stack : List StackFrame
  maxDepth : Nat

/-- Specification of an arbitrary tail-recursive computation with per-step Perceus
    local heap allocations, owned heap-argument handoff, and accumulator threading. -/
structure TailRecSpec where
  /-- Number of temporary heap objects allocated in step `k`. -/
  tempsPerStep : Nat → Nat
  /-- Payload of temporary object `j` allocated in step `k`. -/
  tempVal : Nat → Nat → Val
  /-- Next heap argument payload computed from current argument payload and accumulator. -/
  nextArgVal : Val → Val → Val
  /-- Next scalar accumulator computed from current argument payload and accumulator. -/
  nextAcc : Val → Val → Val
  /-- Base-case return value computed from final argument payload and accumulator. -/
  baseReturn : Val → Val → Val

/-- Pure mathematical specification of the exact return value after `k` recursive steps. -/
def pureReturn (spec : TailRecSpec) : Nat → Val → Val → Val
  | 0, argVal, acc => spec.baseReturn argVal acc
  | k + 1, argVal, acc =>
      pureReturn spec k (spec.nextArgVal argVal acc) (spec.nextAcc argVal acc)

/-- Standard non-TCO recursive evaluation (`call` + `ret`):
    Every recursive step pushes a new `StackFrame` onto `stack`, executes all local
    Perceus drops before calling (or on return in the base case), recurses, and pops
    the frame on return. Stack depth grows linearly as `baseDepth + k + 1`. -/
def evalStd (spec : TailRecSpec) :
    Nat → RcHeap → ObjId → Val → List StackFrame → Nat → Option EvalResult
  | 0, h, argId, acc, stk, maxD =>
      let stk1 := StackFrame.mk argId acc :: stk
      let maxD1 := max maxD stk1.length
      match rcRead h argId with
      | none => none
      | some v =>
          let (temps, h1) := rcAllocMany h (spec.tempsPerStep 0) (spec.tempVal 0)
          let ret := spec.baseReturn v acc
          let drops := argId :: temps
          match rcDropList h1 drops with
          | none => none
          | some h2 =>
              some { retVal := ret, heap := h2, stack := stk, maxDepth := maxD1 }
  | k + 1, h, argId, acc, stk, maxD =>
      let stk1 := StackFrame.mk argId acc :: stk
      let maxD1 := max maxD stk1.length
      match rcRead h argId with
      | none => none
      | some v =>
          let (temps, h1) := rcAllocMany h (spec.tempsPerStep (k + 1)) (spec.tempVal (k + 1))
          let (nextArgId, h2) := rcAlloc h1 (spec.nextArgVal v acc)
          let nextAcc := spec.nextAcc v acc
          let preDrops := argId :: temps
          match rcDropList h2 preDrops with
          | none => none
          | some h3 =>
              match evalStd spec k h3 nextArgId nextAcc stk1 maxD1 with
              | none => none
              | some res =>
                  some { retVal := res.retVal
                         heap := res.heap
                         stack := stk
                         maxDepth := res.maxDepth }

/-- Inner loop of TCO (`drop`-before-`jmp` + in-place stack-frame reuse):
    Assumes a single active frame is already at the top of `baseStk` (`activeFrame :: baseStk`).
    On every recursive step `k + 1`, executes all local Perceus `preDrops` strictly BEFORE
    jumping, verifies `checkTcoEligible = .eligible`, overwrites the top frame in place
    (zero stack growth!), and jumps to `k`. On base case `k = 0`, drops final locals + arg
    and pops the single frame, restoring `baseStk`. -/
def evalTcoLoop (spec : TailRecSpec) :
    Nat → RcHeap → ObjId → Val → List StackFrame → Nat → Option EvalResult
  | 0, h, argId, acc, baseStk, maxD =>
      let curDepth := baseStk.length + 1
      let maxD1 := max maxD curDepth
      match rcRead h argId with
      | none => none
      | some v =>
          let (temps, h1) := rcAllocMany h (spec.tempsPerStep 0) (spec.tempVal 0)
          let ret := spec.baseReturn v acc
          let drops := argId :: temps
          match rcDropList h1 drops with
          | none => none
          | some h2 =>
              some { retVal := ret, heap := h2, stack := baseStk, maxDepth := maxD1 }
  | k + 1, h, argId, acc, baseStk, maxD =>
      let curDepth := baseStk.length + 1
      let maxD1 := max maxD curDepth
      match rcRead h argId with
      | none => none
      | some v =>
          let (temps, h1) := rcAllocMany h (spec.tempsPerStep (k + 1)) (spec.tempVal (k + 1))
          let (nextArgId, h2) := rcAlloc h1 (spec.nextArgVal v acc)
          let nextAcc := spec.nextAcc v acc
          let preDrops := argId :: temps
          -- Perceus-aware TCO gate checked before emitting drop-before-jmp
          match checkTcoEligible preDrops [] .identity [nextArgId] with
          | .eligible =>
              -- Execute all local Perceus drops strictly BEFORE stack-frame reuse + jmp
              match rcDropList h2 preDrops with
              | none => none
              | some h3 =>
                  -- Frame reuse: overwrite top frame in-place, stack depth remains `baseStk.length + 1`
                  evalTcoLoop spec k h3 nextArgId nextAcc baseStk maxD1
          | _ => none

/-- Entry point for TCO evaluation: pushes exactly ONE stack frame on entry and reuses it
    across all `k` recursive tail jumps. -/
def evalTco (spec : TailRecSpec) (k : Nat) (h : RcHeap) (argId : ObjId) (acc : Val)
    (baseStk : List StackFrame) (maxD : Nat) : Option EvalResult :=
  evalTcoLoop spec k h argId acc baseStk (max maxD (baseStk.length + 1))

/-! ## Part 4: Main Soundness Theorems (All 4 Pillars) -/

/-- Key single-step heap lemma for both `evalStd` and `evalTco`:
    Starting from a well-formed heap `h` with a single owned argument `argId` (`h.rc argId = 1`,
    `liveRc h = 1`), executing one recursive step (allocate `m` temps, allocate `nextArgId`,
    drop `argId :: temps`) always succeeds, satisfies `checkTcoEligible = .eligible`,
    preserves `HeapWf`, preserves `liveRc = 1`, and leaves `nextArgId` live with `rc = 1`
    and exact payload `nextArgVal (h.val argId) acc`. -/
theorem step_perceus_drop_before_jmp_invariant
    (spec : TailRecSpec) (k : Nat) (h : RcHeap) (argId : ObjId) (acc : Val)
    (hwf : HeapWf h) (hrcArg : h.rc argId = 1) (hlive : liveRc h = 1) :
    let m := spec.tempsPerStep (k + 1)
    let temps := (rcAllocMany h m (spec.tempVal (k + 1))).1
    let h1 := (rcAllocMany h m (spec.tempVal (k + 1))).2
    let nextArgId := (rcAlloc h1 (spec.nextArgVal (h.val argId) acc)).1
    let h2 := (rcAlloc h1 (spec.nextArgVal (h.val argId) acc)).2
    let preDrops := argId :: temps
    checkTcoEligible preDrops [] .identity [nextArgId] = .eligible ∧
    ∃ h3, rcDropList h2 preDrops = some h3 ∧
      HeapWf h3 ∧
      h3.rc nextArgId = 1 ∧
      h3.val nextArgId = spec.nextArgVal (h.val argId) acc ∧
      liveRc h3 = 1 := by
  intro m temps h1 nextArgId h2 preDrops
  have hArgLt : argId < h.bound := heapWf_lt_of_pos h hwf argId (by omega)
  have h1Bound : h1.bound = h.bound + m :=
    rcAllocMany_bound h m (spec.tempVal (k + 1))
  have hNextId : nextArgId = h.bound + m := by
    change (rcAlloc h1 (spec.nextArgVal (h.val argId) acc)).1 = _
    rw [rcAlloc_id, h1Bound]
  have hNextNotInPre : nextArgId ∉ preDrops := by
    intro hmem
    simp only [preDrops, List.mem_cons] at hmem
    rcases hmem with heq | hmemTemps
    · have h1 : h.bound + m = argId := hNextId.symm.trans heq
      exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hArgLt (Nat.le_add_right h.bound m)) h1.symm
    · have ⟨_, hhi⟩ := rcAllocMany_ids_range h m (spec.tempVal (k + 1)) nextArgId hmemTemps
      rw [hNextId] at hhi
      exact Nat.lt_irrefl _ hhi
  have hElig : checkTcoEligible preDrops [] .identity [nextArgId] = .eligible := by
    apply tco_eligible_of_invariants
    intro a ha
    simp only [List.mem_singleton] at ha
    subst ha
    exact hNextNotInPre
  have hArgNotInTemps : argId ∉ temps := by
    intro hmem
    have ⟨hlo, _⟩ := rcAllocMany_ids_range h m (spec.tempVal (k + 1)) argId hmem
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hArgLt hlo)
  have hDist : AllDistinct preDrops :=
    ⟨hArgNotInTemps, rcAllocMany_distinct h m (spec.tempVal (k + 1))⟩
  have h1Wf : HeapWf h1 := rcAllocMany_wf h m (spec.tempVal (k + 1)) hwf
  have h2Wf : HeapWf h2 := rcAlloc_wf h1 (spec.nextArgVal (h.val argId) acc) h1Wf
  have hAllLive : ∀ id ∈ preDrops, h2.rc id > 0 := by
    intro id hmem
    simp only [preDrops, List.mem_cons] at hmem
    rcases hmem with heq | hmemTemps
    · rw [heq]
      have hne : argId ≠ h1.bound := by
        rw [h1Bound]
        exact Nat.ne_of_lt (Nat.lt_of_lt_of_le hArgLt (Nat.le_add_right h.bound m))
      have hrc2 : h2.rc argId = h1.rc argId := rcAlloc_rc_other h1 _ argId hne
      have ⟨hrc1, _⟩ := rcAllocMany_preserves_old h m (spec.tempVal (k + 1)) argId hArgLt
      rw [hrc2, hrc1, hrcArg]
      omega
    · have ⟨_, hhi⟩ := rcAllocMany_ids_range h m (spec.tempVal (k + 1)) id hmemTemps
      have hne : id ≠ h1.bound := by rw [h1Bound]; exact Nat.ne_of_lt hhi
      have hrc2 : h2.rc id = h1.rc id := rcAlloc_rc_other h1 _ id hne
      have hrc1 : h1.rc id = 1 := rcAllocMany_rc_mem h m (spec.tempVal (k + 1)) id hmemTemps
      rw [hrc2, hrc1]
      omega
  have ⟨h3, hDrop3⟩ := rcDropList_succeeds_of_distinct preDrops h2 hDist hAllLive
  have h3Wf : HeapWf h3 := rcDropList_wf preDrops h2 h3 h2Wf hDrop3
  have ⟨h3RcNext, h3ValNext, _⟩ :=
    rcDropList_preserves_disjoint preDrops nextArgId h2 h3 hNextNotInPre hDrop3
  have h2RcNext : h2.rc nextArgId = 1 := rcAlloc_rc_self h1 (spec.nextArgVal (h.val argId) acc)
  have h2ValNext : h2.val nextArgId = spec.nextArgVal (h.val argId) acc :=
    rcAlloc_val_self h1 (spec.nextArgVal (h.val argId) acc)
  have h2Live : liveRc h2 = liveRc h + m + 1 := by
    change liveRc (rcAlloc h1 (spec.nextArgVal (h.val argId) acc)).2 = _
    rw [rcAlloc_liveRc, rcAllocMany_liveRc]
  have h3LiveEq : liveRc h3 + preDrops.length = liveRc h2 :=
    rcDropList_liveRc preDrops h2 h3 h2Wf hDrop3
  have hTempsLen : temps.length = m := rcAllocMany_length h m (spec.tempVal (k + 1))
  have hPreLen : preDrops.length = m + 1 := by
    simp only [preDrops, List.length_cons, hTempsLen]
  have h3Live : liveRc h3 = 1 := by omega
  exact ⟨hElig, h3, hDrop3, h3Wf, h3RcNext.trans h2RcNext, h3ValNext.trans h2ValNext, h3Live⟩

/-- Base-case heap lemma (`k = 0`):
    Allocating `tempsPerStep 0` temporaries and dropping `argId :: temps` succeeds,
    preserves `HeapWf`, and leaves `liveRc = 0` (zero leaks!). -/
theorem base_perceus_drop_zero_leak
    (spec : TailRecSpec) (h : RcHeap) (argId : ObjId)
    (hwf : HeapWf h) (hrcArg : h.rc argId = 1) (hlive : liveRc h = 1) :
    let temps := (rcAllocMany h (spec.tempsPerStep 0) (spec.tempVal 0)).1
    let h1 := (rcAllocMany h (spec.tempsPerStep 0) (spec.tempVal 0)).2
    let drops := argId :: temps
    ∃ h2, rcDropList h1 drops = some h2 ∧
      HeapWf h2 ∧
      liveRc h2 = 0 ∧
      (∀ id, h2.rc id = 0) := by
  intro temps h1 drops
  have hArgLt : argId < h.bound := heapWf_lt_of_pos h hwf argId (by omega)
  have hArgNotInTemps : argId ∉ temps := by
    intro hmem
    have ⟨hlo, _⟩ := rcAllocMany_ids_range h (spec.tempsPerStep 0) (spec.tempVal 0) argId hmem
    exact Nat.lt_irrefl _ (Nat.lt_of_lt_of_le hArgLt hlo)
  have hDist : AllDistinct drops :=
    ⟨hArgNotInTemps, rcAllocMany_distinct h (spec.tempsPerStep 0) (spec.tempVal 0)⟩
  have h1Wf : HeapWf h1 := rcAllocMany_wf h (spec.tempsPerStep 0) (spec.tempVal 0) hwf
  have hAllLive : ∀ id ∈ drops, h1.rc id > 0 := by
    intro id hmem
    simp only [drops, List.mem_cons] at hmem
    rcases hmem with heq | hmemTemps
    · rw [heq]
      have ⟨hrc1, _⟩ := rcAllocMany_preserves_old h (spec.tempsPerStep 0) (spec.tempVal 0)
        argId hArgLt
      rw [hrc1, hrcArg]; omega
    · have hrc1 : h1.rc id = 1 :=
        rcAllocMany_rc_mem h (spec.tempsPerStep 0) (spec.tempVal 0) id hmemTemps
      rw [hrc1]; omega
  have ⟨h2, hDrop2⟩ := rcDropList_succeeds_of_distinct drops h1 hDist hAllLive
  have h2Wf : HeapWf h2 := rcDropList_wf drops h1 h2 h1Wf hDrop2
  have h1Live : liveRc h1 = liveRc h + spec.tempsPerStep 0 :=
    rcAllocMany_liveRc h (spec.tempsPerStep 0) (spec.tempVal 0)
  have h2LiveEq : liveRc h2 + drops.length = liveRc h1 :=
    rcDropList_liveRc drops h1 h2 h1Wf hDrop2
  have hTempsLen : temps.length = spec.tempsPerStep 0 :=
    rcAllocMany_length h (spec.tempsPerStep 0) (spec.tempVal 0)
  have hDropsLen : drops.length = spec.tempsPerStep 0 + 1 := by
    simp only [drops, List.length_cons, hTempsLen]
  have h2Live : liveRc h2 = 0 := by omega
  have hAllZero : ∀ id, h2.rc id = 0 := (liveRc_eq_zero_iff_all_freed h2 h2Wf).mp h2Live
  exact ⟨h2, hDrop2, h2Wf, h2Live, hAllZero⟩

/-- Complete characterization of `evalStd` across arbitrary recursion depth `k : Nat`:
    succeeds with exact return value `pureReturn`, zero leaks (`liveRc = 0`), restored stack,
    and linear `O(k)` peak stack depth `max maxD (stk.length + k + 1)`. -/
theorem evalStd_complete (spec : TailRecSpec) (k : Nat) :
    ∀ h argId acc stk maxD,
      HeapWf h → h.rc argId = 1 → liveRc h = 1 →
      ∃ res, evalStd spec k h argId acc stk maxD = some res ∧
        res.retVal = pureReturn spec k (h.val argId) acc ∧
        HeapWf res.heap ∧
        liveRc res.heap = 0 ∧
        (∀ id, res.heap.rc id = 0) ∧
        res.stack = stk ∧
        res.maxDepth = max maxD (stk.length + k + 1) := by
  induction k with
  | zero =>
      intro h argId acc stk maxD hwf hrcArg hlive
      have hRead : rcRead h argId = some (h.val argId) := by
        simp [rcRead, hrcArg]
      have ⟨h2, hDrop2, h2Wf, h2Live, h2AllZero⟩ :=
        base_perceus_drop_zero_leak spec h argId hwf hrcArg hlive
      refine ⟨{ retVal := spec.baseReturn (h.val argId) acc
                heap := h2
                stack := stk
                maxDepth := max maxD (stk.length + 1) }, ?_, rfl, h2Wf, h2Live, h2AllZero, rfl, ?_⟩
      · simp only [evalStd, hRead, List.length_cons]
        rw [hDrop2]
      · simp
  | succ k ih =>
      intro h argId acc stk maxD hwf hrcArg hlive
      have hRead : rcRead h argId = some (h.val argId) := by
        simp [rcRead, hrcArg]
      have ⟨_, h3, hDrop3, h3Wf, h3RcNext, h3ValNext, h3Live⟩ :=
        step_perceus_drop_before_jmp_invariant spec k h argId acc hwf hrcArg hlive
      let h1 := (rcAllocMany h (spec.tempsPerStep (k + 1)) (spec.tempVal (k + 1))).2
      let nextArgId := (rcAlloc h1 (spec.nextArgVal (h.val argId) acc)).1
      let nextAcc := spec.nextAcc (h.val argId) acc
      let stk1 := StackFrame.mk argId acc :: stk
      let maxD1 := max maxD stk1.length
      have ⟨res, hEval, hRet, hResWf, hResLive, hResZero, _, hResMax⟩ :=
        ih h3 nextArgId nextAcc stk1 maxD1 h3Wf h3RcNext h3Live
      refine ⟨{ retVal := res.retVal, heap := res.heap, stack := stk, maxDepth := res.maxDepth },
        ?_, ?_, hResWf, hResLive, hResZero, rfl, ?_⟩
      · simp only [evalStd, hRead]
        rw [hDrop3]
        dsimp only
        rw [show evalStd spec k h3
              (rcAlloc (rcAllocMany h (spec.tempsPerStep (k + 1)) (spec.tempVal (k + 1))).2
                (spec.nextArgVal (h.val argId) acc)).1
              (spec.nextAcc (h.val argId) acc) (StackFrame.mk argId acc :: stk)
              (max maxD (StackFrame.mk argId acc :: stk).length) = some res from hEval]
      · rw [hRet, h3ValNext]
        rfl
      · rw [hResMax]
        simp only [maxD1, stk1, List.length_cons]
        omega

/-- Complete characterization of `evalTcoLoop` across arbitrary recursion depth `k : Nat`:
    succeeds with exact return value `pureReturn`, zero leaks (`liveRc = 0`), restored stack,
    and **strictly O(1) constant peak stack depth** `max maxD (baseStk.length + 1)`
    independent of `k`! -/
theorem evalTcoLoop_complete (spec : TailRecSpec) (k : Nat) :
    ∀ h argId acc baseStk maxD,
      HeapWf h → h.rc argId = 1 → liveRc h = 1 →
      ∃ res, evalTcoLoop spec k h argId acc baseStk maxD = some res ∧
        res.retVal = pureReturn spec k (h.val argId) acc ∧
        HeapWf res.heap ∧
        liveRc res.heap = 0 ∧
        (∀ id, res.heap.rc id = 0) ∧
        res.stack = baseStk ∧
        res.maxDepth = max maxD (baseStk.length + 1) := by
  induction k with
  | zero =>
      intro h argId acc baseStk maxD hwf hrcArg hlive
      have hRead : rcRead h argId = some (h.val argId) := by
        simp [rcRead, hrcArg]
      have ⟨h2, hDrop2, h2Wf, h2Live, h2AllZero⟩ :=
        base_perceus_drop_zero_leak spec h argId hwf hrcArg hlive
      refine ⟨{ retVal := spec.baseReturn (h.val argId) acc
                heap := h2
                stack := baseStk
                maxDepth := max maxD (baseStk.length + 1) },
        ?_, rfl, h2Wf, h2Live, h2AllZero, rfl, rfl⟩
      simp only [evalTcoLoop, hRead]
      rw [hDrop2]
  | succ k ih =>
      intro h argId acc baseStk maxD hwf hrcArg hlive
      have hRead : rcRead h argId = some (h.val argId) := by
        simp [rcRead, hrcArg]
      have ⟨hElig, h3, hDrop3, h3Wf, h3RcNext, h3ValNext, h3Live⟩ :=
        step_perceus_drop_before_jmp_invariant spec k h argId acc hwf hrcArg hlive
      let h1 := (rcAllocMany h (spec.tempsPerStep (k + 1)) (spec.tempVal (k + 1))).2
      let nextArgId := (rcAlloc h1 (spec.nextArgVal (h.val argId) acc)).1
      let nextAcc := spec.nextAcc (h.val argId) acc
      let maxD1 := max maxD (baseStk.length + 1)
      have ⟨res, hEval, hRet, hResWf, hResLive, hResZero, hResStk, hResMax⟩ :=
        ih h3 nextArgId nextAcc baseStk maxD1 h3Wf h3RcNext h3Live
      refine ⟨res, ?_, ?_, hResWf, hResLive, hResZero, hResStk, ?_⟩
      · simp only [evalTcoLoop, hRead]
        rw [hElig]
        dsimp only
        rw [hDrop3]
        dsimp only
        exact hEval
      · rw [hRet, h3ValNext]
        rfl
      · rw [hResMax]
        simp only [maxD1]
        omega

/-- Exact heap-state & return-value bisimulation between `evalStd` and `evalTcoLoop`
    across independent stack contexts: both return values AND final Perceus heaps are identical! -/
theorem evalTcoLoop_evalStd_same_heap_and_val (spec : TailRecSpec) (k : Nat) :
    ∀ h argId acc stkStd maxStd stkTco maxTco resStd resTco,
      HeapWf h → h.rc argId = 1 → liveRc h = 1 →
      evalStd spec k h argId acc stkStd maxStd = some resStd →
      evalTcoLoop spec k h argId acc stkTco maxTco = some resTco →
      resTco.retVal = resStd.retVal ∧ resTco.heap = resStd.heap := by
  induction k with
  | zero =>
      intro h argId acc stkStd maxStd stkTco maxTco resStd resTco hwf hrcArg hlive hStd hTco
      have hRead : rcRead h argId = some (h.val argId) := by simp [rcRead, hrcArg]
      have ⟨h2, hDrop2, _, _, _⟩ :=
        base_perceus_drop_zero_leak spec h argId hwf hrcArg hlive
      simp only [evalStd, hRead] at hStd
      rw [hDrop2] at hStd
      simp only [evalTcoLoop, hRead] at hTco
      rw [hDrop2] at hTco
      cases hStd; cases hTco
      exact ⟨rfl, rfl⟩
  | succ k ih =>
      intro h argId acc stkStd maxStd stkTco maxTco resStd resTco hwf hrcArg hlive hStd hTco
      have hRead : rcRead h argId = some (h.val argId) := by simp [rcRead, hrcArg]
      have ⟨hElig, h3, hDrop3, h3Wf, h3RcNext, _, h3Live⟩ :=
        step_perceus_drop_before_jmp_invariant spec k h argId acc hwf hrcArg hlive
      let h1 := (rcAllocMany h (spec.tempsPerStep (k + 1)) (spec.tempVal (k + 1))).2
      let nextArgId := (rcAlloc h1 (spec.nextArgVal (h.val argId) acc)).1
      let nextAcc := spec.nextAcc (h.val argId) acc
      simp only [evalStd, hRead] at hStd
      rw [hDrop3] at hStd
      dsimp only at hStd
      have ⟨resStd', hStdRec, _, _, _, _, _, _⟩ :=
        evalStd_complete spec k h3 nextArgId nextAcc (StackFrame.mk argId acc :: stkStd)
          (max maxStd (StackFrame.mk argId acc :: stkStd).length) h3Wf h3RcNext h3Live
      have hStdRec' : evalStd spec k h3
            (rcAlloc (rcAllocMany h (spec.tempsPerStep (k + 1)) (spec.tempVal (k + 1))).2
              (spec.nextArgVal (h.val argId) acc)).1
            (spec.nextAcc (h.val argId) acc) (StackFrame.mk argId acc :: stkStd)
            (max maxStd (StackFrame.mk argId acc :: stkStd).length) = some resStd' := hStdRec
      rw [hStdRec'] at hStd
      dsimp only at hStd
      cases hStd
      simp only [evalTcoLoop, hRead] at hTco
      rw [hElig] at hTco
      dsimp only at hTco
      rw [hDrop3] at hTco
      dsimp only at hTco
      exact ih h3 nextArgId nextAcc
        (StackFrame.mk argId acc :: stkStd)
        (max maxStd (StackFrame.mk argId acc :: stkStd).length)
        stkTco (max maxTco (stkTco.length + 1))
        resStd' resTco h3Wf h3RcNext h3Live hStdRec hTco

/-- **Pillar 1 (Exact Return Value & Heap-State Preservation)**:
    For every `TailRecSpec`, arbitrary recursion depth `k : Nat`, initial owned argument `argId`,
    accumulator `acc`, and caller stack `baseStk`, TCO with Perceus drop-before-jmp + frame reuse
    produces the exact same return value AND final heap as standard recursion. -/
theorem tco_preserves_exact_return_value
    (spec : TailRecSpec) (k : Nat) (h : RcHeap) (argId : ObjId) (acc : Val)
    (baseStk : List StackFrame) (maxD : Nat)
    (hwf : HeapWf h) (hrcArg : h.rc argId = 1) (hlive : liveRc h = 1) :
    ∃ resStd resTco,
      evalStd spec k h argId acc baseStk maxD = some resStd ∧
      evalTco spec k h argId acc baseStk maxD = some resTco ∧
      resTco.retVal = resStd.retVal ∧
      resTco.heap = resStd.heap := by
  have ⟨resStd, hStd, _, _, _, _, _, _⟩ :=
    evalStd_complete spec k h argId acc baseStk maxD hwf hrcArg hlive
  have ⟨resTco, hTco, _, _, _, _, _, _⟩ :=
    evalTcoLoop_complete spec k h argId acc baseStk (max maxD (baseStk.length + 1))
      hwf hrcArg hlive
  have ⟨hRetEq, hHeapEq⟩ :=
    evalTcoLoop_evalStd_same_heap_and_val spec k h argId acc
      baseStk maxD baseStk (max maxD (baseStk.length + 1)) resStd resTco
      hwf hrcArg hlive hStd hTco
  exact ⟨resStd, resTco, hStd, hTco, hRetEq, hHeapEq⟩

/-- **Pillar 2 (Zero Heap Leaks: `live_rc == 0`)**:
    After TCO execution across arbitrary recursion depth `k : Nat`, `liveRc resTco.heap = 0`
    and every object ID in the entire heap has reference count `0`. -/
theorem tco_zero_heap_leaks
    (spec : TailRecSpec) (k : Nat) (h : RcHeap) (argId : ObjId) (acc : Val)
    (baseStk : List StackFrame) (maxD : Nat)
    (hwf : HeapWf h) (hrcArg : h.rc argId = 1) (hlive : liveRc h = 1) :
    ∃ resTco,
      evalTco spec k h argId acc baseStk maxD = some resTco ∧
      HeapWf resTco.heap ∧
      liveRc resTco.heap = 0 ∧
      (∀ id, resTco.heap.rc id = 0) := by
  have ⟨resTco, hTco, _, hWf, hLive, hAllZero, _, _⟩ :=
    evalTcoLoop_complete spec k h argId acc baseStk (max maxD (baseStk.length + 1))
      hwf hrcArg hlive
  exact ⟨resTco, hTco, hWf, hLive, hAllZero⟩

/-- **Pillar 3 (O(1) Bounded Stack Frame Depth across Arbitrary Recursion Depth `k : Nat`)**:
    TCO maintains constant peak stack depth `max maxD (baseStk.length + 1)` — completely
    independent of `k` — and restores `baseStk` on return. In particular, from an empty
    caller stack (`baseStk = []`, `maxD = 0`), `resTco.maxDepth = 1` for ALL `k : Nat`. -/
theorem tco_o1_stack_depth
    (spec : TailRecSpec) (k : Nat) (h : RcHeap) (argId : ObjId) (acc : Val)
    (baseStk : List StackFrame) (maxD : Nat)
    (hwf : HeapWf h) (hrcArg : h.rc argId = 1) (hlive : liveRc h = 1) :
    ∃ resTco,
      evalTco spec k h argId acc baseStk maxD = some resTco ∧
      resTco.stack = baseStk ∧
      resTco.maxDepth = max maxD (baseStk.length + 1) := by
  have ⟨resTco, hTco, _, _, _, _, hStk, hMax⟩ :=
    evalTcoLoop_complete spec k h argId acc baseStk (max maxD (baseStk.length + 1))
      hwf hrcArg hlive
  refine ⟨resTco, hTco, hStk, ?_⟩
  rw [hMax]
  omega

/-- Corollary: starting from an empty caller stack, TCO uses strictly 1 stack frame
    (`resTco.maxDepth = 1`) for EVERY recursion depth `k : Nat`, while standard recursion
    requires `k + 1` stack frames (`resStd.maxDepth = k + 1`). -/
theorem tco_strict_one_frame_vs_std_linear
    (spec : TailRecSpec) (k : Nat) (h : RcHeap) (argId : ObjId) (acc : Val)
    (hwf : HeapWf h) (hrcArg : h.rc argId = 1) (hlive : liveRc h = 1) :
    ∃ resStd resTco,
      evalStd spec k h argId acc [] 0 = some resStd ∧
      evalTco spec k h argId acc [] 0 = some resTco ∧
      resTco.maxDepth = 1 ∧
      resStd.maxDepth = k + 1 := by
  have ⟨resStd, hStd, _, _, _, _, _, hMaxStd⟩ :=
    evalStd_complete spec k h argId acc [] 0 hwf hrcArg hlive
  have ⟨resTco, hTco, _, _, _, _, _, hMaxTco⟩ :=
    evalTcoLoop_complete spec k h argId acc [] (max 0 (([] : List StackFrame).length + 1))
      hwf hrcArg hlive
  refine ⟨resStd, resTco, hStd, hTco, ?_, ?_⟩
  · rw [hMaxTco]; simp
  · rw [hMaxStd]; simp

/-! ## Part 4B: Guarded Call-Site Compiler Pass (With Fallback for Pending Post-Call Drops) -/

/-- A general single call site with pre-call drops, post-call drops, and post-call return op. -/
structure GeneralCallSite where
  preDrops : List ObjId
  postDrops : List ObjId
  postOp : PostCallOp
  calleeArg : ObjId

/-- Apply `PostCallOp` to a callee return value. -/
def applyPostOp : PostCallOp → Val → Val
  | .identity, v => v
  | .nonTailAdd d, v => v + d

/-- Standard (unoptimized) call-site execution:
    1. Execute `preDrops`,
    2. Push caller frame and invoke callee (`evalStd`),
    3. Execute `postDrops` on return,
    4. Apply `postOp` and pop caller frame. -/
def execCallSiteStd (site : GeneralCallSite) (spec : TailRecSpec) (k : Nat)
    (h : RcHeap) (acc : Val) (baseStk : List StackFrame) (maxD : Nat) : Option EvalResult :=
  let stk1 := StackFrame.mk site.calleeArg acc :: baseStk
  let maxD1 := max maxD stk1.length
  match rcDropList h site.preDrops with
  | none => none
  | some h1 =>
      match evalStd spec k h1 site.calleeArg acc stk1 maxD1 with
      | none => none
      | some res =>
          match rcDropList res.heap site.postDrops with
          | none => none
          | some h2 =>
              some { retVal := applyPostOp site.postOp res.retVal
                     heap := h2
                     stack := baseStk
                     maxDepth := res.maxDepth }

/-- Guarded TCO pass (`tailcall_opt.zed`):
    - If `checkTcoEligible = .eligible`, drops `preDrops` before `jmp` and reuses frame via `evalTco`.
    - Otherwise (e.g., pending `postDrops ≠ []` or non-tail `postOp`), rejects TCO and falls back
      to `execCallSiteStd`, preserving exact return value and zero leaks! -/
def execCallSiteGuardedTco (site : GeneralCallSite) (spec : TailRecSpec) (k : Nat)
    (h : RcHeap) (acc : Val) (baseStk : List StackFrame) (maxD : Nat) : Option EvalResult :=
  match checkTcoEligible site.preDrops site.postDrops site.postOp [site.calleeArg] with
  | .eligible =>
      match rcDropList h site.preDrops with
      | none => none
      | some h1 =>
          evalTco spec k h1 site.calleeArg acc baseStk maxD
  | _ =>
      execCallSiteStd site spec k h acc baseStk maxD

/-- When `site.postDrops ≠ []`, the guarded TCO pass rejects TCO and falls back identically
    to `execCallSiteStd`, preserving exact semantics and zero leaks. -/
theorem guarded_tco_rejects_and_falls_back_on_post_drops
    (site : GeneralCallSite) (spec : TailRecSpec) (k : Nat)
    (h : RcHeap) (acc : Val) (baseStk : List StackFrame) (maxD : Nat)
    (hpending : site.postDrops ≠ []) :
    checkTcoEligible site.preDrops site.postDrops site.postOp [site.calleeArg] ≠ .eligible ∧
    execCallSiteGuardedTco site spec k h acc baseStk maxD =
      execCallSiteStd site spec k h acc baseStk maxD := by
  have hRej := tco_rejects_pending_post_call_drops site.preDrops site.postDrops site.postOp
    [site.calleeArg] hpending
  refine ⟨hRej, ?_⟩
  unfold execCallSiteGuardedTco
  split
  · next hEq => exact absurd hEq hRej
  · rfl

/-! ## Part 5: Master Combined Soundness Theorem -/

/-- **Master Combined Soundness Theorem (`tailcall_frame_reuse_perceus_master_sound`)**:
    Transforming a tail call into stack-frame reuse + `jmp` AFTER executing all local
    Perceus `drop`s simultaneously guarantees:
      (1) **Exact return value & heap preservation**
          (`resTco.retVal = resStd.retVal ∧ resTco.heap = resStd.heap`),
      (2) **Zero heap leaks** (`liveRc resTco.heap = 0 ∧ ∀ id, resTco.heap.rc id = 0`),
      (3) **O(1) bounded stack frame depth** across arbitrary recursion depth `k : Nat`
          (`resTco.maxDepth = max maxD (baseStk.length + 1)` and `resTco.stack = baseStk`,
          versus `resStd.maxDepth = max maxD (baseStk.length + k + 1)`), and
      (4) **Unconditional rejection of calls with pending post-call drops**
          (`∀ pre post op live, post ≠ [] → checkTcoEligible pre post op live ≠ .eligible`). -/
theorem tailcall_frame_reuse_perceus_master_sound
    (spec : TailRecSpec) (k : Nat) (h : RcHeap) (argId : ObjId) (acc : Val)
    (baseStk : List StackFrame) (maxD : Nat)
    (hwf : HeapWf h) (hrcArg : h.rc argId = 1) (hlive : liveRc h = 1) :
    (∃ resStd resTco,
      evalStd spec k h argId acc baseStk maxD = some resStd ∧
      evalTco spec k h argId acc baseStk maxD = some resTco ∧
      -- (1) Exact return value & heap-state preservation
      resTco.retVal = resStd.retVal ∧
      resTco.heap = resStd.heap ∧
      -- (2) Zero heap leaks (live_rc == 0 & every object freed)
      HeapWf resTco.heap ∧
      liveRc resTco.heap = 0 ∧
      (∀ id, resTco.heap.rc id = 0) ∧
      -- (3) O(1) bounded stack frame depth vs O(k) standard recursion
      resTco.stack = baseStk ∧
      resTco.maxDepth = max maxD (baseStk.length + 1) ∧
      resStd.maxDepth = max maxD (baseStk.length + k + 1)) ∧
    -- (4) Rejection of calls with pending post-call drops
    (∀ preDrops postDrops postOp liveArgs,
      postDrops ≠ [] →
      checkTcoEligible preDrops postDrops postOp liveArgs ≠ .eligible) := by
  have ⟨resStd, hStd, _, _, _, _, _, hMaxStd⟩ :=
    evalStd_complete spec k h argId acc baseStk maxD hwf hrcArg hlive
  have ⟨resTco, hTco, _, hWfTco, hLiveTco, hZeroTco, hStkTco, hMaxTco⟩ :=
    evalTcoLoop_complete spec k h argId acc baseStk (max maxD (baseStk.length + 1))
      hwf hrcArg hlive
  have ⟨hRetEq, hHeapEq⟩ :=
    evalTcoLoop_evalStd_same_heap_and_val spec k h argId acc
      baseStk maxD baseStk (max maxD (baseStk.length + 1)) resStd resTco
      hwf hrcArg hlive hStd hTco
  refine ⟨⟨resStd, resTco, hStd, hTco, hRetEq, hHeapEq,
           hWfTco, hLiveTco, hZeroTco, hStkTco, ?_, hMaxStd⟩, ?_⟩
  · rw [hMaxTco]; omega
  · intro preDrops postDrops postOp liveArgs hpending
    exact tco_rejects_pending_post_call_drops preDrops postDrops postOp liveArgs hpending

/-! ## Part 6: Constructive Negative-Control Counterexamples (`¬ ...`) -/

/-- Simple concrete `TailRecSpec` for negative-control witnesses (adds payload + 1 to acc). -/
def witnessSpec : TailRecSpec :=
  { tempsPerStep := fun _ => 0
    tempVal := fun _ _ => 0
    nextArgVal := fun v _ => v + 1
    nextAcc := fun v acc => acc + v
    baseReturn := fun v acc => acc + v }

/-- **CE1 (Bypassing Pending Post-Call Drop Gate Causes a Heap Leak)**:
    Suppose object `0` is a caller-local heap allocation scheduled in `postDrops = [0]`
    (e.g., borrowed or kept live across the call), and object `1` is the owned argument
    passed to the callee (`argId = 1`).
    - `checkTcoEligible` rejects this site with `.rejectedPendingPostCallDrops 1`.
    - An unsound compiler that ignores the gate and executes a tail `jmp` (skipping `postDrops`)
      leaves `liveRc = 1 ≠ 0` — a guaranteed Perceus memory leak! -/
theorem neg_ctrl_bypass_post_drop_gate_causes_leak :
    let (localId, h1) := rcAlloc emptyHeap 42
    let (argId, h2) := rcAlloc h1 10
    checkTcoEligible [] [localId] .identity [argId] = .rejectedPendingPostCallDrops 1 ∧
    (∃ resUnsound,
      evalTco witnessSpec 0 h2 argId 0 [] 0 = some resUnsound ∧
      liveRc resUnsound.heap = 1 ∧
      ¬ (liveRc resUnsound.heap = 0)) := by
  refine ⟨rfl, ?_⟩
  let h1 := (rcAlloc emptyHeap 42).2
  let h2 := (rcAlloc h1 10).2
  refine ⟨{ retVal := 10
            heap := { h2 with rc := fun i => if i = 1 then h2.rc 1 - 1 else h2.rc i }
            stack := []
            maxDepth := 1 }, ?_, ?_, ?_⟩
  · simp [evalTco, evalTcoLoop, witnessSpec, rcAllocMany, rcDropList, rcRead, rcDrop,
      h2, h1, rcAlloc, emptyHeap]
  · simp [liveRc, liveRcUpTo, h2, h1, rcAlloc, emptyHeap]
  · simp [liveRc, liveRcUpTo, h2, h1, rcAlloc, emptyHeap]

/-- **CE2 (Dropping a Live Callee Argument Before `jmp` Causes Use-After-Free)**:
    If `argId` (with `rc = 1`) is included in `preDrops` before jumping to the callee:
    - `checkTcoEligible` rejects it with `.rejectedArgDroppedBeforeJmp`.
    - Executing `rcDropList` before `jmp` frees `argId` (`rc = 0`), causing `rcRead` in the
      callee to fail with `none` (Use-After-Free!). -/
theorem neg_ctrl_drop_arg_before_jmp_causes_uaf :
    let (argId, h1) := rcAlloc emptyHeap 99
    checkTcoEligible [argId] [] .identity [argId] = .rejectedArgDroppedBeforeJmp ∧
    (∃ hDropped,
      rcDropList h1 [argId] = some hDropped ∧
      rcRead hDropped argId = none ∧
      evalTco witnessSpec 0 hDropped argId 0 [] 0 = none) := by
  refine ⟨rfl, ?_⟩
  let h1 := (rcAlloc emptyHeap 99).2
  let hDropped : RcHeap := { h1 with rc := fun i => if i = 0 then h1.rc 0 - 1 else h1.rc i }
  refine ⟨hDropped, ?_, ?_, ?_⟩
  · simp [h1, hDropped, rcAlloc, rcDropList, rcDrop, emptyHeap]
  · simp [h1, hDropped, rcAlloc, rcRead, emptyHeap]
  · simp [h1, hDropped, rcAlloc, rcRead, emptyHeap, evalTco, evalTcoLoop]

/-- **CE3 (Non-Tail Return Operation Is Rejected and Unsound TCO Corrupts Return Value)**:
    For a call site with `postOp = .nonTailAdd 5`, `checkTcoEligible` returns
    `.rejectedNonTailReturn`, and bypassing the check produces `10 ≠ 15` (wrong return value). -/
theorem neg_ctrl_non_tail_op_rejected_and_corrupts_value :
    let (argId, h1) := rcAlloc emptyHeap 10
    let site : GeneralCallSite :=
      { preDrops := [], postDrops := [], postOp := .nonTailAdd 5, calleeArg := argId }
    checkTcoEligible site.preDrops site.postDrops site.postOp [site.calleeArg] =
      .rejectedNonTailReturn ∧
    (∃ resStd resUnsound,
      execCallSiteStd site witnessSpec 0 h1 0 [] 0 = some resStd ∧
      evalTco witnessSpec 0 h1 argId 0 [] 0 = some resUnsound ∧
      resStd.retVal = 15 ∧
      resUnsound.retVal = 10 ∧
      resUnsound.retVal ≠ resStd.retVal) := by
  refine ⟨rfl, ?_⟩
  let h1 := (rcAlloc emptyHeap 10).2
  have h1Wf : HeapWf h1 := rcAlloc_wf emptyHeap 10 emptyHeap_wf
  have h1Rc : h1.rc 0 = 1 := rcAlloc_rc_self emptyHeap 10
  have h1Live : liveRc h1 = 1 := by rw [rcAlloc_liveRc, liveRc_empty]
  have ⟨resStd0, hStd0, hRetStd0, _, _, _, _, _⟩ :=
    evalStd_complete witnessSpec 0 h1 0 0 [StackFrame.mk 0 0] 1 h1Wf h1Rc h1Live
  have ⟨resTco0, hTco0, hRetTco0, _, _, _, _, _⟩ :=
    evalTcoLoop_complete witnessSpec 0 h1 0 0 [] 1 h1Wf h1Rc h1Live
  refine ⟨{ retVal := applyPostOp (.nonTailAdd 5) resStd0.retVal
            heap := resStd0.heap
            stack := []
            maxDepth := resStd0.maxDepth },
          resTco0, ?_, ?_, ?_, ?_, ?_⟩
  · change (match evalStd witnessSpec 0 h1 0 0 [StackFrame.mk 0 0] 1 with
      | none => none
      | some res => some ({ retVal := applyPostOp (.nonTailAdd 5) res.retVal
                            heap := res.heap
                            stack := []
                            maxDepth := res.maxDepth } : EvalResult)) = _
    rw [hStd0]
  · exact hTco0
  · rw [hRetStd0]
    simp [applyPostOp, pureReturn, witnessSpec, h1, rcAlloc, emptyHeap]
  · rw [hRetTco0]
    simp [pureReturn, witnessSpec, h1, rcAlloc, emptyHeap]
  · rw [hRetStd0, hRetTco0]
    simp [applyPostOp, pureReturn, witnessSpec, h1, rcAlloc, emptyHeap]

/-- **CE4 (Standard Non-TCO Recursion Exceeds Any Fixed Stack Bound `B`)**:
    For every stack depth bound `B : Nat`, there exists a recursion depth (`k = B`) where
    standard recursion overflows `B` (`resStd.maxDepth = B + 1 > B`), whereas TCO stays at
    strictly `1` frame (`resTco.maxDepth = 1`). -/
theorem neg_ctrl_std_recursion_exceeds_any_stack_bound (B : Nat) :
    let (argId, h1) := rcAlloc emptyHeap 1
    ∃ resStd resTco,
      evalStd witnessSpec B h1 argId 0 [] 0 = some resStd ∧
      evalTco witnessSpec B h1 argId 0 [] 0 = some resTco ∧
      resStd.maxDepth > B ∧
      resTco.maxDepth = 1 := by
  let h1 := (rcAlloc emptyHeap 1).2
  have h1Wf : HeapWf h1 := rcAlloc_wf emptyHeap 1 emptyHeap_wf
  have h1Rc : h1.rc 0 = 1 := rcAlloc_rc_self emptyHeap 1
  have h1Live : liveRc h1 = 1 := by rw [rcAlloc_liveRc, liveRc_empty]
  have ⟨resStd, resTco, hStd, hTco, hMaxTco, hMaxStd⟩ :=
    tco_strict_one_frame_vs_std_linear witnessSpec B h1 0 0 h1Wf h1Rc h1Live
  exact ⟨resStd, resTco, hStd, hTco, by omega, hMaxTco⟩

end ZedVerify.TailCallFrameReusePerceusSound

#print axioms ZedVerify.TailCallFrameReusePerceusSound.tailcall_frame_reuse_perceus_master_sound
#print axioms ZedVerify.TailCallFrameReusePerceusSound.tco_preserves_exact_return_value
#print axioms ZedVerify.TailCallFrameReusePerceusSound.tco_zero_heap_leaks
#print axioms ZedVerify.TailCallFrameReusePerceusSound.tco_o1_stack_depth
#print axioms ZedVerify.TailCallFrameReusePerceusSound.tco_rejects_pending_post_call_drops
#print axioms ZedVerify.TailCallFrameReusePerceusSound.neg_ctrl_bypass_post_drop_gate_causes_leak
#print axioms ZedVerify.TailCallFrameReusePerceusSound.neg_ctrl_drop_arg_before_jmp_causes_uaf
#print axioms ZedVerify.TailCallFrameReusePerceusSound.neg_ctrl_non_tail_op_rejected_and_corrupts_value
#print axioms ZedVerify.TailCallFrameReusePerceusSound.neg_ctrl_std_recursion_exceeds_any_stack_bound
