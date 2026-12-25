/-
  Beyond-Perceus Wave 57 — Acyclic Value-DAG Exact Garbage-Free Deallocation Theorem
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/BeyondPerceusNoCycleExactDeallocSound.lean
  Zero-trust, pure Lean 4.36 formalization proving that under Zed's single-write,
  non-cyclic value-DAG discipline, exact Perceus reference counting with immediate
  drop cascades achieves exact operational parity with stop-the-world tracing GC:
    - Zero memory leaks (every live node is reachable from roots, proved by strong
      induction on DAG depth `nextId - x`).
    - Zero dangling pointers (every reachable node is live).
    - Exact step-by-step equivalence between Perceus `opDrop` cascades and tracing
      GC reachability from remaining roots.
    - Preservation, progress, subgraph non-interference, monotonicity, and
      termination of `alloc`, `dup`, `drop`, and full root draining.
    - Fail-closed negative control showing that relaxing acyclicity admits a
      2-node cyclic heap satisfying exact RC accounting that permanently leaks.
  Check with:
    lean --trust=0 -DwarningAsError=true -R verify/lean \
      -o /tmp/BeyondPerceusNoCycleExactDeallocSound.olean \
      verify/lean/BeyondPerceusNoCycleExactDeallocSound.lean
-/

namespace ZedVerify.BeyondPerceusNoCycleExactDeallocSound

/-! ## Section 1: List Multiset Counting & Root Removal Helpers -/
def countId (x : Nat) : List Nat → Nat
  | [] => 0
  | y :: ys => (if y == x then 1 else 0) + countId x ys
def removeOne (x : Nat) : List Nat → List Nat
  | [] => []
  | y :: ys => if y == x then ys else y :: removeOne x ys
theorem countId_append (x : Nat) : ∀ xs ys : List Nat,
    countId x (xs ++ ys) = countId x xs + countId x ys
  | [], _ => by simp [countId]
  | _ :: xs, ys => by simp only [List.cons_append, countId, countId_append x xs ys]; omega
theorem countId_pos_iff_mem (x : Nat) : ∀ xs : List Nat, countId x xs ≥ 1 ↔ x ∈ xs
  | [] => by simp [countId]
  | y :: ys => by
      by_cases h : y = x
      · subst h; simp [countId]
      · simp only [countId, beq_iff_eq, h, ↓reduceIte, Nat.zero_add, List.mem_cons]
        exact ⟨fun hc => Or.inr ((countId_pos_iff_mem x ys).mp hc),
               fun hm => hm.elim (fun heq => False.elim (h heq.symm)) (countId_pos_iff_mem x ys).mpr⟩
theorem countId_eq_zero_iff_not_mem (x : Nat) (xs : List Nat) : countId x xs = 0 ↔ x ∉ xs := by
  have h := countId_pos_iff_mem x xs
  refine ⟨fun h0 hm => by have := h.mpr hm; omega, fun hn => ?_⟩
  cases hc : countId x xs with | zero => rfl | succ _ => exact False.elim (hn (h.mp (by omega)))
theorem countId_removeOne_eq (x : Nat) : ∀ xs : List Nat,
    x ∈ xs → countId x (removeOne x xs) + 1 = countId x xs
  | [], h => by cases h
  | y :: ys, h => by
      by_cases hyx : y = x
      · subst hyx; simp [removeOne, countId, Nat.add_comm]
      · simp only [removeOne, countId, beq_iff_eq, hyx, ↓reduceIte, Nat.zero_add]
        exact countId_removeOne_eq x ys ((List.mem_cons.mp h).resolve_left (Ne.symm hyx))
theorem countId_removeOne_ne {x y : Nat} (hne : y ≠ x) : ∀ xs : List Nat,
    countId y (removeOne x xs) = countId y xs
  | [] => rfl
  | z :: zs => by
      by_cases hzx : z = x
      · subst hzx; have hzy : z ≠ y := Ne.symm hne; simp [removeOne, countId, hzy]
      · simp only [removeOne, countId, beq_iff_eq, hzx, ↓reduceIte]; rw [countId_removeOne_ne hne zs]
theorem mem_removeOne_imp {x y : Nat} : ∀ {xs : List Nat}, y ∈ removeOne x xs → y ∈ xs
  | [], h => h
  | z :: zs, h => by
      by_cases hzx : z = x
      · subst hzx; simp only [removeOne, beq_self_eq_true, ↓reduceIte] at h; exact List.mem_cons_of_mem z h
      · simp only [removeOne, beq_iff_eq, hzx, ↓reduceIte, List.mem_cons] at h ⊢
        exact h.elim Or.inl (fun hm => Or.inr (mem_removeOne_imp hm))
theorem length_removeOne_of_mem {x : Nat} : ∀ {xs : List Nat},
    x ∈ xs → (removeOne x xs).length + 1 = xs.length
  | [], h => by cases h
  | y :: ys, h => by
      by_cases hyx : y = x
      · subst hyx; simp [removeOne]
      · simp only [removeOne, beq_iff_eq, hyx, ↓reduceIte, List.length_cons]
        have := length_removeOne_of_mem ((List.mem_cons.mp h).resolve_left (Ne.symm hyx)); omega

/-! ## Section 2: Acyclic Value-DAG Heap Model & Reachability -/
structure Node where
  rc       : Nat
  children : List Nat
  deriving DecidableEq, Repr
abbrev Heap := Nat → Option Node
def setHeap (h : Heap) (c : Nat) (val : Option Node) : Heap :=
  fun w => if w == c then val else h w
@[simp] theorem setHeap_eq (h : Heap) (c : Nat) (val : Option Node) :
    setHeap h c val c = val := by simp [setHeap]
theorem setHeap_ne (h : Heap) {c w : Nat} (hne : w ≠ c) (val : Option Node) :
    setHeap h c val w = h w := by simp [setHeap, hne]
theorem setHeap_none_some {h : Heap} {c u : Nat} {nd : Node}
    (hu : setHeap h c none u = some nd) : u ≠ c ∧ h u = some nd := by
  by_cases huc : u = c
  · subst huc; simp at hu
  · rw [setHeap_ne h huc] at hu; exact ⟨huc, hu⟩
theorem setHeap_some_isSome {h : Heap} {c u : Nat} {val : Node}
    (hu : (h u).isSome) : (setHeap h c (some val) u).isSome := by
  by_cases huc : u = c
  · subst huc; rw [setHeap_eq]; rfl
  · rw [setHeap_ne h huc]; exact hu
structure State where
  roots  : List Nat
  heap   : Heap
  nextId : Nat
def heapIncoming (h : Heap) : Nat → Nat → Nat
  | 0, _ => 0
  | n + 1, x => heapIncoming h n x + match h n with | none => 0 | some nd => countId x nd.children
def expectedRC (st : State) (x : Nat) : Nat :=
  countId x st.roots + heapIncoming st.heap st.nextId x
def liveCount (h : Heap) : Nat → Nat
  | 0 => 0
  | n + 1 => liveCount h n + match h n with | none => 0 | some _ => 1
def Bounded (h : Heap) (nextId : Nat) : Prop := ∀ u, u ≥ nextId → h u = none
theorem bounded_lt {h : Heap} {n u : Nat} {nd : Node}
    (hb : Bounded h n) (hu : h u = some nd) : u < n :=
  (Nat.lt_or_ge u n).elim id (fun hge => by rw [hb u hge] at hu; cases hu)
theorem bounded_isSome_lt {h : Heap} {n u : Nat}
    (hb : Bounded h n) (hu : (h u).isSome) : u < n :=
  (Nat.lt_or_ge u n).elim id (fun hge => by rw [hb u hge] at hu; cases hu)
def Acyclic (h : Heap) : Prop := ∀ u nd c, h u = some nd → c ∈ nd.children → c < u
inductive Path (h : Heap) : Nat → Nat → Prop where
  | edge (u v : Nat) (nd : Node) (hu : h u = some nd) (hc : v ∈ nd.children) : Path h u v
  | step (u w v : Nat) (nd : Node) (hu : h u = some nd) (hc : w ∈ nd.children)
      (hp : Path h w v) : Path h u v
inductive Reachable (h : Heap) (roots : List Nat) : Nat → Prop where
  | root (x : Nat) (hx : x ∈ roots) : Reachable h roots x
  | step (u x : Nat) (nd : Node) (hu : Reachable h roots u)
      (hnode : h u = some nd) (hchild : x ∈ nd.children) : Reachable h roots x
structure WellFormed (st : State) : Prop where
  bounded         : Bounded st.heap st.nextId
  acyclic         : Acyclic st.heap
  noDanglingRoots : ∀ r ∈ st.roots, (st.heap r).isSome
  noDanglingEdges : ∀ u nd c, st.heap u = some nd → c ∈ nd.children → (st.heap c).isSome
  rcExact         : ∀ u nd, st.heap u = some nd → nd.rc = expectedRC st u
  rcPositive      : ∀ u nd, st.heap u = some nd → nd.rc ≥ 1
/-- Theorem 1: Every non-empty directed path in an acyclic heap strictly decreases node IDs. -/
theorem acyclic_path_lt {h : Heap} (hacyc : Acyclic h) {u v : Nat} (hp : Path h u v) : v < u := by
  induction hp with
  | edge u v nd hu hc => exact hacyc u nd v hu hc
  | step u w v nd hu hc _ ih => have := hacyc u nd w hu hc; omega
/-- Theorem 2: An acyclic heap contains no directed cycles of any positive length. -/
theorem acyclic_no_cycle {h : Heap} (hacyc : Acyclic h) (u : Nat) : ¬ Path h u u :=
  fun hp => Nat.lt_irrefl u (acyclic_path_lt hacyc hp)
/-- Theorem 3: Positive `heapIncoming` iff some live node `< n` points to `x`. -/
theorem heapIncoming_pos_iff (h : Heap) (x : Nat) : ∀ n : Nat,
    heapIncoming h n x ≥ 1 ↔ ∃ u, u < n ∧ ∃ nd, h u = some nd ∧ x ∈ nd.children
  | 0 => by simp [heapIncoming]
  | n + 1 => by
      simp only [heapIncoming]
      constructor
      · intro hge
        cases hn : h n with
        | none =>
            rw [hn] at hge; simp only [Nat.add_zero] at hge
            rcases (heapIncoming_pos_iff h x n).mp hge with ⟨u, hu, nd, hnd, hmem⟩
            exact ⟨u, Nat.lt_succ_of_lt hu, nd, hnd, hmem⟩
        | some nd =>
            rw [hn] at hge; dsimp only at hge
            by_cases h1 : heapIncoming h n x ≥ 1
            · rcases (heapIncoming_pos_iff h x n).mp h1 with ⟨u, hu, nd', hnd', hmem⟩
              exact ⟨u, Nat.lt_succ_of_lt hu, nd', hnd', hmem⟩
            · exact ⟨n, Nat.lt_succ_self n, nd, hn, (countId_pos_iff_mem x nd.children).mp (by omega)⟩
      · rintro ⟨u, hu, nd, hnd, hmem⟩
        by_cases hun : u = n
        · subst hun; rw [hnd]; dsimp only
          have := (countId_pos_iff_mem x nd.children).mpr hmem; omega
        · have := (heapIncoming_pos_iff h x n).mpr ⟨u, by omega, nd, hnd, hmem⟩; omega
theorem heapIncoming_setHeap_ge (h : Heap) (c : Nat) (val : Option Node) (x : Nat) :
    ∀ m, m ≤ c → heapIncoming (setHeap h c val) m x = heapIncoming h m x
  | 0, _ => rfl
  | k + 1, hm => by
      simp only [heapIncoming, setHeap_ne h (by omega : k ≠ c)]
      rw [heapIncoming_setHeap_ge h c val x k (by omega)]
/-- Theorem 4: Freeing a live node `c < n` subtracts its outgoing edges from `heapIncoming`. -/
theorem heapIncoming_free_node (h : Heap) (c : Nat) (nd : Node) (hc : h c = some nd) (x : Nat) :
    ∀ n : Nat, c < n →
      heapIncoming h n x = heapIncoming (setHeap h c none) n x + countId x nd.children
  | 0, hlt => by omega
  | n + 1, hlt => by
      simp only [heapIncoming]
      by_cases hnc : n = c
      · subst hnc; rw [hc, setHeap_eq, heapIncoming_setHeap_ge h n none x n (Nat.le_refl n)]; simp
      · rw [setHeap_ne h hnc none, heapIncoming_free_node h c nd hc x n (by omega)]; omega
/-- Theorem 5: Updating only `rc` of a node leaves `heapIncoming` unchanged. -/
theorem heapIncoming_update_rc (h : Heap) (c : Nat) (nd : Node) (hc : h c = some nd)
    (newRc : Nat) (x : Nat) :
    ∀ n : Nat, heapIncoming (setHeap h c (some { nd with rc := newRc })) n x = heapIncoming h n x
  | 0 => rfl
  | n + 1 => by
      simp only [heapIncoming]; rw [heapIncoming_update_rc h c nd hc newRc x n]
      by_cases hnc : n = c
      · subst hnc; rw [hc, setHeap_eq]
      · rw [setHeap_ne h hnc]
/-- Theorem 6: Allocating a fresh node at `n` adds its children to `heapIncoming` at `n + 1`. -/
theorem heapIncoming_alloc_node (h : Heap) (n : Nat) (cs : List Nat) (rcVal : Nat) (x : Nat) :
    heapIncoming (setHeap h n (some { rc := rcVal, children := cs })) (n + 1) x =
      heapIncoming h n x + countId x cs := by
  simp only [heapIncoming, setHeap_eq, heapIncoming_setHeap_ge h n _ x n (Nat.le_refl n)]

/-! ## Section 3: Exact Garbage-Free Deallocation & Tracing-GC Parity -/
private theorem live_implies_reachable_aux {st : State} (hwf : WellFormed st) :
    ∀ d x nd, st.nextId - x ≤ d → st.heap x = some nd → Reachable st.heap st.roots x
  | 0, x, nd, hd, hx => by have := bounded_lt hwf.bounded hx; omega
  | d + 1, x, nd, hd, hx => by
      have hpos := hwf.rcPositive x nd hx
      rw [hwf.rcExact x nd hx, expectedRC] at hpos
      by_cases hr : countId x st.roots ≥ 1
      · exact Reachable.root x ((countId_pos_iff_mem x st.roots).mp hr)
      · rcases (heapIncoming_pos_iff st.heap x st.nextId).mp (by omega) with ⟨u, _, ndU, hndU, hmem⟩
        have hxu := hwf.acyclic u ndU x hndU hmem
        exact Reachable.step u x ndU (live_implies_reachable_aux hwf d u ndU (by omega) hndU) hndU hmem
/-- Theorem 7 (Zero-Leak Soundness): Every live node in a well-formed acyclic heap is reachable. -/
theorem live_implies_reachable {st : State} (hwf : WellFormed st) {x : Nat} {nd : Node}
    (hx : st.heap x = some nd) : Reachable st.heap st.roots x :=
  live_implies_reachable_aux hwf (st.nextId - x) x nd (Nat.le_refl _) hx
/-- Theorem 8 (Zero-Dangling Safety): Every reachable node in a well-formed heap is live. -/
theorem reachable_implies_live {st : State} (hwf : WellFormed st) {x : Nat}
    (hr : Reachable st.heap st.roots x) : (st.heap x).isSome := by
  induction hr with
  | root x hx => exact hwf.noDanglingRoots x hx
  | step u x nd _ hnode hchild _ => exact hwf.noDanglingEdges u nd x hnode hchild
/-- Theorem 9 (Exact Parity with Tracing GC): Heap liveness iff reachability from roots. -/
theorem exact_gc_parity {st : State} (hwf : WellFormed st) (x : Nat) :
    (st.heap x).isSome ↔ Reachable st.heap st.roots x :=
  ⟨fun hs => by cases hx : st.heap x with | none => rw [hx] at hs; cases hs | some _ => exact live_implies_reachable hwf hx,
   reachable_implies_live hwf⟩
/-- Theorem 10 (Zero Retained Garbage): Every unreachable node is already deallocated (`none`). -/
theorem unreachable_is_freed {st : State} (hwf : WellFormed st) {x : Nat}
    (hunreach : ¬ Reachable st.heap st.roots x) : st.heap x = none := by
  cases hx : st.heap x with
  | none => rfl
  | some _ => exact False.elim (hunreach (live_implies_reachable hwf hx))
/-- Theorem 11 (Empty Roots Implies Empty Heap): Dropping all roots leaves zero live nodes. -/
theorem empty_roots_empty_heap {st : State} (hwf : WellFormed st) (hroots : st.roots = []) :
    ∀ x, st.heap x = none := fun x =>
  unreachable_is_freed hwf (fun hr => by
    induction hr with
    | root _ hy => rw [hroots] at hy; cases hy
    | step _ _ _ _ _ _ ih => exact ih)

/-! ## Section 4: Perceus Drop Cascade — Termination, Non-Interference & Preservation -/
def dropList (bound : Nat) (h : Heap) : List Nat → Heap
  | [] => h
  | c :: cs =>
      if _hlt : c < bound then
        let h1 := match h c with
          | none => h
          | some nd =>
              if nd.rc ≤ 1 then dropList c (setHeap h c none) nd.children
              else setHeap h c (some { nd with rc := nd.rc - 1 })
        dropList bound h1 cs
      else dropList bound h cs
termination_by cs => (bound, cs.length)
decreasing_by all_goals first | exact Prod.Lex.left _ _ ‹_› | exact Prod.Lex.right _ (Nat.lt_succ_self _)
def dropNode (h : Heap) (u : Nat) : Heap := dropList (u + 1) h [u]
structure DropInv (roots : List Nat) (nextId : Nat) (bound : Nat) (h : Heap)
    (pending : List Nat) : Prop where
  bounded         : Bounded h nextId
  boundLe         : bound ≤ nextId
  acyclic         : Acyclic h
  pendingLt       : ∀ c ∈ pending, c < bound
  noDanglingRoots : ∀ r ∈ roots, (h r).isSome
  noDanglingPend  : ∀ c ∈ pending, (h c).isSome
  noDanglingEdges : ∀ u nd c, h u = some nd → c ∈ nd.children → (h c).isSome
  rcExact         : ∀ u nd, h u = some nd →
      nd.rc = countId u roots + heapIncoming h nextId u + countId u pending
  rcPositive      : ∀ u nd, h u = some nd → nd.rc ≥ 1
theorem dropList_surviving_spec (bound : Nat) (h : Heap) (cs : List Nat) (v : Nat) (nd' : Node)
    (hsurv : (dropList bound h cs) v = some nd') :
    ∃ nd, h v = some nd ∧ nd'.children = nd.children ∧ nd'.rc ≤ nd.rc := by
  match cs with
  | [] => simp only [dropList] at hsurv; exact ⟨nd', hsurv, rfl, Nat.le_refl _⟩
  | c :: rest =>
      rw [dropList] at hsurv
      by_cases hlt : c < bound
      · simp only [hlt, ↓reduceDIte] at hsurv
        cases hc : h c with
        | none => rw [hc] at hsurv; exact dropList_surviving_spec bound h rest v nd' hsurv
        | some ndC =>
            rw [hc] at hsurv
            by_cases hrc : ndC.rc ≤ 1
            · simp only [hrc, ↓reduceIte] at hsurv
              rcases dropList_surviving_spec bound _ rest v nd' hsurv with ⟨ndM, hM, hcM, hrM⟩
              rcases dropList_surviving_spec c _ ndC.children v ndM hM with ⟨nd0, h0, hc0, hr0⟩
              by_cases hvc : v = c
              · subst hvc; simp at h0
              · rw [setHeap_ne h hvc] at h0; exact ⟨nd0, h0, hcM.trans hc0, Nat.le_trans hrM hr0⟩
            · simp only [hrc, ↓reduceIte] at hsurv
              rcases dropList_surviving_spec bound _ rest v nd' hsurv with ⟨nd1, h1, hc1, hr1⟩
              by_cases hvc : v = c
              · subst hvc; rw [setHeap_eq] at h1; cases h1; dsimp only at hr1; exact ⟨ndC, hc, hc1, by omega⟩
              · rw [setHeap_ne h hvc] at h1; exact ⟨nd1, h1, hc1, hr1⟩
      · simp only [hlt, ↓reduceDIte] at hsurv; exact dropList_surviving_spec bound h rest v nd' hsurv
termination_by (bound, cs.length)
decreasing_by all_goals first | exact Prod.Lex.left _ _ ‹_› | exact Prod.Lex.right _ (Nat.lt_succ_self _)
/-- Theorem 12 (Monotonicity): Drop cascades never allocate new nodes. -/
theorem dropList_monotone_none (bound : Nat) (h : Heap) (cs : List Nat) (v : Nat)
    (hnone : h v = none) : (dropList bound h cs) v = none := by
  cases hres : (dropList bound h cs) v with
  | none => rfl
  | some nd' =>
      rcases dropList_surviving_spec bound h cs v nd' hres with ⟨_, hv, _, _⟩
      rw [hnone] at hv; cases hv
/-- Theorem 13 (Horizon Non-Interference): `dropList bound` never touches any node `v ≥ bound`. -/
theorem dropList_noninterference_ge (bound : Nat) (h : Heap) (cs : List Nat) (v : Nat)
    (hge : v ≥ bound) : (dropList bound h cs) v = h v := by
  match cs with
  | [] => simp [dropList]
  | c :: rest =>
      rw [dropList]
      by_cases hlt : c < bound
      · simp only [hlt, ↓reduceDIte]
        have hvc : v ≠ c := by omega
        cases hc : h c with
        | none => exact dropList_noninterference_ge bound h rest v hge
        | some nd =>
            by_cases hrc : nd.rc ≤ 1
            · simp only [hrc, ↓reduceIte]
              rw [dropList_noninterference_ge bound _ rest v hge,
                  dropList_noninterference_ge c _ nd.children v (by omega), setHeap_ne h hvc]
            · simp only [hrc, ↓reduceIte]
              rw [dropList_noninterference_ge bound _ rest v hge, setHeap_ne h hvc]
      · simp only [hlt, ↓reduceDIte]; exact dropList_noninterference_ge bound h rest v hge
termination_by (bound, cs.length)
decreasing_by all_goals first | exact Prod.Lex.left _ _ ‹_› | exact Prod.Lex.right _ (Nat.lt_succ_self _)
private theorem path_of_heap_sub {h1 h2 : Heap}
    (hsub : ∀ a nd, h1 a = some nd → ∃ nd', h2 a = some nd' ∧ nd.children = nd'.children)
    {u v : Nat} (hp : Path h1 u v) : Path h2 u v := by
  induction hp with
  | edge a b nd ha hb => rcases hsub a nd ha with ⟨nd', h', hc⟩; exact Path.edge a b nd' h' (hc ▸ hb)
  | step a b e nd ha hb _ ih => rcases hsub a nd ha with ⟨nd', h', hc⟩; exact Path.step a b e nd' h' (hc ▸ hb) ih
private theorem path_of_setHeap_none {h : Heap} {c u v : Nat} (hp : Path (setHeap h c none) u v) : Path h u v :=
  path_of_heap_sub (fun _ nd ha => ⟨nd, (setHeap_none_some ha).2, rfl⟩) hp
private theorem path_of_setHeap_rc {h : Heap} {c newRc u v : Nat} {ndC : Node}
    (hc : h c = some ndC) (hp : Path (setHeap h c (some { ndC with rc := newRc })) u v) : Path h u v :=
  path_of_heap_sub (fun a nd ha => if h' : a = c then by subst h'; rw [setHeap_eq] at ha; cases ha; exact ⟨ndC, hc, rfl⟩
    else by rw [setHeap_ne h h'] at ha; exact ⟨nd, ha, rfl⟩) hp
theorem dropList_path_reflects (bound : Nat) (h : Heap) (cs : List Nat) {u v : Nat}
    (hp : Path (dropList bound h cs) u v) : Path h u v :=
  path_of_heap_sub (fun a nd ha => let ⟨nd', h', hc, _⟩ := dropList_surviving_spec bound h cs a nd ha; ⟨nd', h', hc⟩) hp
/-- Theorem 14 (Subgraph Non-Interference): Dropping `cs` leaves any node `v` untouched if
    `v ∉ cs` and `v` is not reachable by a directed path from any `c ∈ cs`. -/
theorem dropList_noninterference_not_reach (bound : Nat) (h : Heap) (cs : List Nat) (v : Nat)
    (hnotMem : v ∉ cs) (hnotPath : ∀ c ∈ cs, ¬ Path h c v) :
    (dropList bound h cs) v = h v := by
  match cs with
  | [] => simp [dropList]
  | c :: rest =>
      have hvc : v ≠ c := fun heq => hnotMem (heq ▸ List.mem_cons_self)
      have hnotMemR : v ∉ rest := fun hm => hnotMem (List.mem_cons_of_mem c hm)
      have hnotPathC : ¬ Path h c v := hnotPath c List.mem_cons_self
      have hnotPathR : ∀ r ∈ rest, ¬ Path h r v := fun r hr => hnotPath r (List.mem_cons_of_mem c hr)
      rw [dropList]
      by_cases hlt : c < bound
      · simp only [hlt, ↓reduceDIte]
        cases hc : h c with
        | none => exact dropList_noninterference_not_reach bound h rest v hnotMemR hnotPathR
        | some ndC =>
            by_cases hrc : ndC.rc ≤ 1
            · simp only [hrc, ↓reduceIte]
              have hvNotCh : v ∉ ndC.children := fun hm => hnotPathC (Path.edge c v ndC hc hm)
              have hnp0 : ∀ d ∈ ndC.children, ¬ Path (setHeap h c none) d v :=
                fun d hd hp0 => hnotPathC (Path.step c d v ndC hc hd (path_of_setHeap_none hp0))
              have hnp1 : ∀ r ∈ rest, ¬ Path (dropList c (setHeap h c none) ndC.children) r v :=
                fun r hr hp1 => hnotPathR r hr (path_of_setHeap_none (dropList_path_reflects c _ _ hp1))
              rw [dropList_noninterference_not_reach bound _ rest v hnotMemR hnp1,
                  dropList_noninterference_not_reach c _ ndC.children v hvNotCh hnp0, setHeap_ne h hvc]
            · simp only [hrc, ↓reduceIte]
              have hnp1 : ∀ r ∈ rest, ¬ Path (setHeap h c (some { ndC with rc := ndC.rc - 1 })) r v :=
                fun r hr hp1 => hnotPathR r hr (path_of_setHeap_rc hc hp1)
              rw [dropList_noninterference_not_reach bound _ rest v hnotMemR hnp1, setHeap_ne h hvc]
      · simp only [hlt, ↓reduceDIte]
        exact dropList_noninterference_not_reach bound h rest v hnotMemR hnotPathR
termination_by (bound, cs.length)
decreasing_by all_goals first | exact Prod.Lex.left _ _ ‹_› | exact Prod.Lex.right _ (Nat.lt_succ_self _)
theorem liveCount_le_of_none_imp {h1 h2 : Heap}
    (himp : ∀ v, h2 v = none → h1 v = none) : ∀ n, liveCount h1 n ≤ liveCount h2 n
  | 0 => Nat.le_refl 0
  | n + 1 => by
      simp only [liveCount]; have ih := liveCount_le_of_none_imp himp n
      cases h2n : h2 n with
      | none => rw [himp n h2n]; exact ih
      | some _ => cases h1 n <;> simp <;> omega
/-- Theorem 15 (Heap Cardinality Monotonicity): Drop cascades never increase live node count. -/
theorem dropList_liveCount_le (bound : Nat) (h : Heap) (cs : List Nat) (n : Nat) :
    liveCount (dropList bound h cs) n ≤ liveCount h n :=
  liveCount_le_of_none_imp (fun v hv => dropList_monotone_none bound h cs v hv) n
/-- Theorem 16 (Drop Cascade Invariant Preservation): `dropList` preserves `DropInv`
    and discharges all pending decrements cleanly. -/
theorem dropList_preserves_DropInv (roots : List Nat) (nextId : Nat) (bound : Nat) (h : Heap)
    (cs : List Nat) (hinv : DropInv roots nextId bound h cs) :
    DropInv roots nextId bound (dropList bound h cs) [] := by
  match cs with
  | [] => simpa [dropList] using hinv
  | c :: rest =>
      have hlt : c < bound := hinv.pendingLt c List.mem_cons_self
      have hsomeC : (h c).isSome := hinv.noDanglingPend c List.mem_cons_self
      cases hc : h c with
      | none => rw [hc] at hsomeC; cases hsomeC
      | some ndC =>
          rw [dropList]; simp only [hlt, ↓reduceDIte, hc]
          have hrcEq := hinv.rcExact c ndC hc
          simp only [countId, beq_self_eq_true, ↓reduceIte] at hrcEq
          by_cases hrc : ndC.rc ≤ 1
          · simp only [hrc, ↓reduceIte]
            have hcNotRoots : c ∉ roots := (countId_eq_zero_iff_not_mem c roots).mp (by omega)
            have hcNotRest : c ∉ rest := (countId_eq_zero_iff_not_mem c rest).mp (by omega)
            have hinv0 : DropInv (roots ++ rest) nextId c (setHeap h c none) ndC.children := {
              bounded := fun u hu => if huc : u = c then by subst huc; exact setHeap_eq h u none
                else by rw [setHeap_ne h huc]; exact hinv.bounded u hu
              boundLe := Nat.le_trans (Nat.le_of_lt hlt) hinv.boundLe
              acyclic := fun u nd d hu hd => hinv.acyclic u nd d (setHeap_none_some hu).2 hd
              pendingLt := fun d hd => hinv.acyclic c ndC d hc hd
              noDanglingRoots := fun r hr => by
                rcases List.mem_append.mp hr with hrr | hrm
                · have hne : r ≠ c := fun heq => hcNotRoots (heq ▸ hrr)
                  rw [setHeap_ne h hne]; exact hinv.noDanglingRoots r hrr
                · have hne : r ≠ c := fun heq => hcNotRest (heq ▸ hrm)
                  rw [setHeap_ne h hne]; exact hinv.noDanglingPend r (List.mem_cons_of_mem c hrm)
              noDanglingPend := fun d hd => by
                rw [setHeap_ne h (Nat.ne_of_lt (hinv.acyclic c ndC d hc hd))]
                exact hinv.noDanglingEdges c ndC d hc hd
              noDanglingEdges := fun u nd d hu hd => by
                have hu' := (setHeap_none_some hu).2
                have hdc : d ≠ c := fun heq => by
                  subst heq; have := (heapIncoming_pos_iff h d nextId).mpr ⟨u, bounded_lt hinv.bounded hu', nd, hu', hd⟩; omega
                rw [setHeap_ne h hdc]; exact hinv.noDanglingEdges u nd d hu' hd
              rcExact := fun u nd hu => by
                rcases setHeap_none_some hu with ⟨huc, hu'⟩
                have hex := hinv.rcExact u nd hu'; have hcu : c ≠ u := Ne.symm huc
                simp only [countId, beq_iff_eq, hcu, ↓reduceIte, Nat.zero_add] at hex
                have := heapIncoming_free_node h c ndC hc u nextId (Nat.lt_of_lt_of_le hlt hinv.boundLe)
                rw [countId_append]; omega
              rcPositive := fun u nd hu => hinv.rcPositive u nd (setHeap_none_some hu).2
            }
            have hinv1 := dropList_preserves_DropInv (roots ++ rest) nextId c (setHeap h c none) ndC.children hinv0
            exact dropList_preserves_DropInv roots nextId bound _ rest {
              bounded := hinv1.bounded, boundLe := hinv.boundLe, acyclic := hinv1.acyclic
              pendingLt := fun r hr => hinv.pendingLt r (List.mem_cons_of_mem c hr)
              noDanglingRoots := fun r hr => hinv1.noDanglingRoots r (List.mem_append_left rest hr)
              noDanglingPend := fun r hr => hinv1.noDanglingRoots r (List.mem_append_right roots hr)
              noDanglingEdges := hinv1.noDanglingEdges
              rcExact := fun u nd hu => by
                have hex := hinv1.rcExact u nd hu; simp only [countId_append, countId, Nat.add_zero] at hex; omega
              rcPositive := hinv1.rcPositive
            }
          · simp only [hrc, ↓reduceIte]
            exact dropList_preserves_DropInv roots nextId bound (setHeap h c (some { ndC with rc := ndC.rc - 1 })) rest {
              bounded := fun u hu => by
                have huc : u ≠ c := by have := Nat.lt_of_lt_of_le hlt hinv.boundLe; omega
                rw [setHeap_ne h huc]; exact hinv.bounded u hu
              boundLe := hinv.boundLe
              acyclic := fun u nd d hu hd => by
                by_cases huc : u = c
                · subst huc; rw [setHeap_eq] at hu; cases hu; exact hinv.acyclic u ndC d hc hd
                · rw [setHeap_ne h huc] at hu; exact hinv.acyclic u nd d hu hd
              pendingLt := fun r hr => hinv.pendingLt r (List.mem_cons_of_mem c hr)
              noDanglingRoots := fun r hr => setHeap_some_isSome (hinv.noDanglingRoots r hr)
              noDanglingPend := fun r hr => setHeap_some_isSome (hinv.noDanglingPend r (List.mem_cons_of_mem c hr))
              noDanglingEdges := fun u nd d hu hd => setHeap_some_isSome (by
                by_cases huc : u = c
                · subst huc; rw [setHeap_eq] at hu; cases hu; exact hinv.noDanglingEdges u ndC d hc hd
                · rw [setHeap_ne h huc] at hu; exact hinv.noDanglingEdges u nd d hu hd)
              rcExact := fun u nd hu => by
                rw [heapIncoming_update_rc h c ndC hc (ndC.rc - 1) u nextId]
                by_cases huc : u = c
                · subst huc; rw [setHeap_eq] at hu; cases hu; dsimp only; omega
                · rw [setHeap_ne h huc] at hu
                  have hex := hinv.rcExact u nd hu; have hcu : c ≠ u := Ne.symm huc
                  simp only [countId, beq_iff_eq, hcu, ↓reduceIte, Nat.zero_add] at hex; exact hex
              rcPositive := fun u nd hu => by
                by_cases huc : u = c
                · subst huc; rw [setHeap_eq] at hu; cases hu; dsimp only; omega
                · rw [setHeap_ne h huc] at hu; exact hinv.rcPositive u nd hu
            }
termination_by (bound, cs.length)
decreasing_by all_goals first | exact Prod.Lex.left _ _ ‹_› | exact Prod.Lex.right _ (Nat.lt_succ_self _)
/-- Theorem 17 (Immediate Last-Drop Deallocation): Dropping a unique (`rc = 1`) node frees it immediately. -/
theorem dropList_last_drop_frees_immediately (bound : Nat) (h : Heap) (c : Nat) (cs : List Nat)
    (nd : Node) (hlt : c < bound) (hc : h c = some nd) (hrc : nd.rc ≤ 1) :
    (dropList bound h (c :: cs)) c = none := by
  rw [dropList]; simp only [hlt, ↓reduceDIte, hc, hrc, ↓reduceIte]
  exact dropList_monotone_none bound _ cs c (dropList_monotone_none c _ nd.children c (setHeap_eq h c none))
/-- Theorem 18 (Shared Node Survival): Dropping a shared (`rc ≥ 2`) node once decrements `rc`
    and never frees it prematurely. -/
theorem dropList_shared_survives (bound : Nat) (h : Heap) (c : Nat) (nd : Node)
    (hlt : c < bound) (hc : h c = some nd) (hrc : nd.rc ≥ 2) :
    (dropList bound h [c]) c = some { nd with rc := nd.rc - 1 } := by
  rw [dropList]; have hnotle : ¬ (nd.rc ≤ 1) := by omega
  simp [hlt, hc, hnotle, dropList]

/-! ## Section 5: Perceus Operational Semantics — Preservation, Progress & Termination -/
def incList : List Nat → Heap → Heap
  | [], h => h
  | c :: cs, h => incList cs (setHeap h c (h c |>.map fun nd => { nd with rc := nd.rc + 1 }))
inductive Op where | alloc (children : List Nat) | dup (r : Nat) | drop (r : Nat)
  deriving DecidableEq, Repr
def ValidOp (st : State) : Op → Prop
  | .alloc cs => ∀ c ∈ cs, (st.heap c).isSome
  | .dup r    => r ∈ st.roots
  | .drop r   => r ∈ st.roots
def opAlloc (st : State) (cs : List Nat) : State :=
  { roots := st.nextId :: st.roots
    heap := setHeap (incList cs st.heap) st.nextId (some { rc := 1, children := cs })
    nextId := st.nextId + 1 }
def opDup (st : State) (r : Nat) : State :=
  { roots := r :: st.roots
    heap := setHeap st.heap r (st.heap r |>.map fun nd => { nd with rc := nd.rc + 1 })
    nextId := st.nextId }
def opDrop (st : State) (r : Nat) : State :=
  { roots := removeOne r st.roots, heap := dropList st.nextId st.heap [r], nextId := st.nextId }
def step (st : State) : Op → State
  | .alloc cs => opAlloc st cs | .dup r => opDup st r | .drop r => opDrop st r
def exec (st : State) : List Op → State | [] => st | op :: ops => exec (step st op) ops
def ValidTrace (st : State) : List Op → Prop
  | [] => True | op :: ops => ValidOp st op ∧ ValidTrace (step st op) ops
def emptyState : State := { roots := [], heap := fun _ => none, nextId := 0 }
theorem incList_spec : ∀ (cs : List Nat) (h : Heap) (v : Nat),
    (h v = none → (incList cs h) v = none) ∧
    (∀ nd, h v = some nd → (incList cs h) v = some { nd with rc := nd.rc + countId v cs })
  | [], h, v => by simp [incList, countId]
  | c :: rest, h, v => by
      simp only [incList, countId]
      have ih := incList_spec rest (setHeap h c (h c |>.map fun nd => { nd with rc := nd.rc + 1 })) v
      refine ⟨fun hv => ih.1 ?_, fun nd hv => ?_⟩
      · by_cases hvc : v = c
        · subst hvc; simp [hv]
        · rw [setHeap_ne h hvc, hv]
      · by_cases hvc : v = c
        · subst hvc; have hres := ih.2 { nd with rc := nd.rc + 1 } (by simp [hv])
          simp only [beq_self_eq_true, ↓reduceIte]; rw [hres]; congr 1; simp; omega
        · have hcv : c ≠ v := Ne.symm hvc
          simp only [beq_iff_eq, hcv, ↓reduceIte, Nat.zero_add]
          exact ih.2 nd (by rw [setHeap_ne h hvc, hv])
theorem heapIncoming_incList (cs : List Nat) (h : Heap) (x : Nat) :
    ∀ n : Nat, heapIncoming (incList cs h) n x = heapIncoming h n x
  | 0 => rfl
  | n + 1 => by
      simp only [heapIncoming]; rw [heapIncoming_incList cs h x n]
      cases hn : h n with
      | none => rw [(incList_spec cs h n).1 hn]
      | some nd => rw [(incList_spec cs h n).2 nd hn]
/-- Theorem 20: The initial empty state is well-formed. -/
theorem emptyState_wellFormed : WellFormed emptyState :=
  { bounded := fun _ _ => rfl
    acyclic := fun _ _ _ h => nomatch h
    noDanglingRoots := fun _ h => nomatch h
    noDanglingEdges := fun _ _ _ h => nomatch h
    rcExact := fun _ _ h => nomatch h
    rcPositive := fun _ _ h => nomatch h }
/-- Theorem 21 (Allocation Preservation): `opAlloc` preserves `WellFormed`. -/
theorem alloc_preserves_wellFormed {st : State} (hwf : WellFormed st) {cs : List Nat}
    (hvalid : ∀ c ∈ cs, (st.heap c).isSome) : WellFormed (opAlloc st cs) := by
  have hIncNone : ∀ v, st.heap v = none → (incList cs st.heap) v = none :=
    fun v hv => (incList_spec cs st.heap v).1 hv
  have hIncSome : ∀ v nd, st.heap v = some nd →
      (incList cs st.heap) v = some { nd with rc := nd.rc + countId v cs } :=
    fun v nd hv => (incList_spec cs st.heap v).2 nd hv
  have hIncIsSome : ∀ v, (st.heap v).isSome → ((incList cs st.heap) v).isSome := fun v hv => by
    cases hvv : st.heap v with | none => rw [hvv] at hv; cases hv | some nd => rw [hIncSome v nd hvv]; rfl
  have hcsLt : ∀ c ∈ cs, c < st.nextId := fun c hc => bounded_isSome_lt hwf.bounded (hvalid c hc)
  refine {
    bounded := fun v hv => by
      dsimp only [opAlloc] at hv ⊢; rw [setHeap_ne _ (by omega : v ≠ st.nextId)]
      exact hIncNone v (hwf.bounded v (by omega))
    acyclic := fun v nd d hv hd => by
      dsimp only [opAlloc] at hv
      by_cases hvu : v = st.nextId
      · subst hvu; rw [setHeap_eq] at hv; cases hv; exact hcsLt d hd
      · rw [setHeap_ne _ hvu] at hv
        cases hvv : st.heap v with
        | none => rw [hIncNone v hvv] at hv; cases hv
        | some ndOld => rw [hIncSome v ndOld hvv] at hv; cases hv; exact hwf.acyclic v ndOld d hvv hd
    noDanglingRoots := fun r hr => by
      dsimp only [opAlloc] at hr ⊢
      rcases List.mem_cons.mp hr with rfl | hrm
      · rw [setHeap_eq]; rfl
      · exact setHeap_some_isSome (hIncIsSome r (hwf.noDanglingRoots r hrm))
    noDanglingEdges := fun v nd d hv hd => by
      dsimp only [opAlloc] at hv ⊢
      by_cases hvu : v = st.nextId
      · subst hvu; rw [setHeap_eq] at hv; cases hv; exact setHeap_some_isSome (hIncIsSome d (hvalid d hd))
      · rw [setHeap_ne _ hvu] at hv
        cases hvv : st.heap v with
        | none => rw [hIncNone v hvv] at hv; cases hv
        | some ndOld => rw [hIncSome v ndOld hvv] at hv; cases hv; exact setHeap_some_isSome (hIncIsSome d (hwf.noDanglingEdges v ndOld d hvv hd))
    rcExact := fun v nd hv => by
      dsimp only [opAlloc, expectedRC] at hv ⊢
      rw [heapIncoming_alloc_node _ st.nextId cs 1 v, heapIncoming_incList cs st.heap v st.nextId]
      by_cases hvu : v = st.nextId
      · subst hvu; rw [setHeap_eq] at hv; cases hv
        have hrc0 : countId st.nextId st.roots = 0 := (countId_eq_zero_iff_not_mem st.nextId st.roots).mpr
          (fun hm => by have := bounded_isSome_lt hwf.bounded (hwf.noDanglingRoots st.nextId hm); omega)
        have hcs0 : countId st.nextId cs = 0 := (countId_eq_zero_iff_not_mem st.nextId cs).mpr
          (fun hm => Nat.lt_irrefl st.nextId (hcsLt st.nextId hm))
        have hin0 : heapIncoming st.heap st.nextId st.nextId = 0 := by
          cases hval : heapIncoming st.heap st.nextId st.nextId with
          | zero => rfl
          | succ _ =>
              rcases (heapIncoming_pos_iff st.heap st.nextId st.nextId).mp (by omega) with ⟨w, hwLt, ndW, hndW, hmemW⟩
              have := hwf.acyclic w ndW st.nextId hndW hmemW; omega
        simp [countId, hrc0, hcs0, hin0]
      · rw [setHeap_ne _ hvu] at hv
        cases hvv : st.heap v with
        | none => rw [hIncNone v hvv] at hv; cases hv
        | some ndOld =>
            rw [hIncSome v ndOld hvv] at hv; cases hv
            have hex := hwf.rcExact v ndOld hvv; simp only [expectedRC] at hex
            have huv : st.nextId ≠ v := Ne.symm hvu
            dsimp only; simp only [countId, beq_iff_eq, huv, ↓reduceIte, Nat.zero_add]; omega
    rcPositive := fun v nd hv => by
      dsimp only [opAlloc] at hv
      by_cases hvu : v = st.nextId
      · subst hvu; rw [setHeap_eq] at hv; cases hv; exact Nat.le_refl 1
      · rw [setHeap_ne _ hvu] at hv
        cases hvv : st.heap v with
        | none => rw [hIncNone v hvv] at hv; cases hv
        | some ndOld => rw [hIncSome v ndOld hvv] at hv; cases hv; have := hwf.rcPositive v ndOld hvv; dsimp only; omega
  }
/-- Theorem 22 (Dup Preservation): `opDup` preserves `WellFormed`. -/
theorem dup_preserves_wellFormed {st : State} (hwf : WellFormed st) {r : Nat}
    (hr : r ∈ st.roots) : WellFormed (opDup st r) := by
  have hsomeR := hwf.noDanglingRoots r hr
  cases hrNode : st.heap r with
  | none => rw [hrNode] at hsomeR; cases hsomeR
  | some ndR =>
      have hdupEq : (opDup st r).heap = setHeap st.heap r (some { ndR with rc := ndR.rc + 1 }) := by
        simp [opDup, hrNode]
      have hinEq : ∀ x, heapIncoming (opDup st r).heap st.nextId x = heapIncoming st.heap st.nextId x :=
        fun x => by rw [hdupEq]; exact heapIncoming_update_rc st.heap r ndR hrNode (ndR.rc + 1) x st.nextId
      refine {
        bounded := fun u hu => by
          dsimp only [opDup] at hu; rw [hdupEq]
          rw [setHeap_ne st.heap (by have := bounded_lt hwf.bounded hrNode; omega : u ≠ r)]
          exact hwf.bounded u hu
        acyclic := fun u nd c hu hc => by
          rw [hdupEq] at hu
          by_cases hur : u = r
          · subst hur; rw [setHeap_eq] at hu; cases hu; exact hwf.acyclic u ndR c hrNode hc
          · rw [setHeap_ne st.heap hur] at hu; exact hwf.acyclic u nd c hu hc
        noDanglingRoots := fun x hx => by
          rw [hdupEq]; rcases List.mem_cons.mp hx with rfl | hxm
          · rw [setHeap_eq]; rfl
          · exact setHeap_some_isSome (hwf.noDanglingRoots x hxm)
        noDanglingEdges := fun u nd c hu hc => by
          rw [hdupEq] at hu ⊢
          exact setHeap_some_isSome (by
            by_cases hur : u = r
            · subst hur; rw [setHeap_eq] at hu; cases hu; exact hwf.noDanglingEdges u ndR c hrNode hc
            · rw [setHeap_ne st.heap hur] at hu; exact hwf.noDanglingEdges u nd c hu hc)
        rcExact := fun u nd hu => by
          unfold expectedRC
          have h1 : (opDup st r).roots = r :: st.roots := rfl
          have h2 : (opDup st r).nextId = st.nextId := rfl
          rw [h1, h2, hinEq u]; rw [hdupEq] at hu
          by_cases hur : u = r
          · subst hur; rw [setHeap_eq] at hu; cases hu
            have hex := hwf.rcExact u ndR hrNode; simp only [expectedRC] at hex
            dsimp only; simp only [countId, beq_self_eq_true, ↓reduceIte]; omega
          · rw [setHeap_ne st.heap hur] at hu
            have hex := hwf.rcExact u nd hu; have hru : r ≠ u := Ne.symm hur
            simp only [expectedRC] at hex
            simp only [countId, beq_iff_eq, hru, ↓reduceIte, Nat.zero_add]; exact hex
        rcPositive := fun u nd hu => by
          rw [hdupEq] at hu
          by_cases hur : u = r
          · subst hur; rw [setHeap_eq] at hu; cases hu; dsimp only; omega
          · rw [setHeap_ne st.heap hur] at hu; exact hwf.rcPositive u nd hu
      }
/-- Theorem 23 (Drop Cascade Preservation): `opDrop` preserves `WellFormed`. -/
theorem drop_preserves_wellFormed {st : State} (hwf : WellFormed st) {r : Nat}
    (hr : r ∈ st.roots) : WellFormed (opDrop st r) := by
  have hrLt : r < st.nextId := bounded_isSome_lt hwf.bounded (hwf.noDanglingRoots r hr)
  have hinvFinal := dropList_preserves_DropInv (removeOne r st.roots) st.nextId st.nextId st.heap [r] {
    bounded := hwf.bounded, boundLe := Nat.le_refl st.nextId, acyclic := hwf.acyclic
    pendingLt := fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact hrLt
    noDanglingRoots := fun x hx => hwf.noDanglingRoots x (mem_removeOne_imp hx)
    noDanglingPend := fun c hc => by rcases List.mem_singleton.mp hc with rfl; exact hwf.noDanglingRoots c hr
    noDanglingEdges := hwf.noDanglingEdges
    rcExact := fun u nd hu => by
      have hex := hwf.rcExact u nd hu; simp only [expectedRC] at hex
      by_cases hur : u = r
      · subst hur; have := countId_removeOne_eq u st.roots hr
        simp only [countId, beq_self_eq_true, ↓reduceIte, Nat.add_zero]; omega
      · have hru : r ≠ u := Ne.symm hur; have := countId_removeOne_ne hur st.roots
        simp only [countId, beq_iff_eq, hru, ↓reduceIte, Nat.add_zero]; omega
    rcPositive := hwf.rcPositive
  }
  exact {
    bounded := hinvFinal.bounded, acyclic := hinvFinal.acyclic
    noDanglingRoots := hinvFinal.noDanglingRoots, noDanglingEdges := hinvFinal.noDanglingEdges
    rcExact := fun u nd hu => by have hex := hinvFinal.rcExact u nd hu; simp only [countId, Nat.add_zero] at hex; exact hex
    rcPositive := hinvFinal.rcPositive
  }
/-- Theorem 24 (Single-Step Preservation): Every valid Perceus operation preserves `WellFormed`. -/
theorem step_preserves_wellFormed {st : State} (hwf : WellFormed st) {op : Op}
    (hvalid : ValidOp st op) : WellFormed (step st op) := by
  cases op with
  | alloc _ => exact alloc_preserves_wellFormed hwf hvalid
  | dup _   => exact dup_preserves_wellFormed hwf hvalid
  | drop _  => exact drop_preserves_wellFormed hwf hvalid
/-- Theorem 25 (Multi-Step Preservation): Any valid trace preserves `WellFormed`. -/
theorem exec_preserves_wellFormed {st : State} (hwf : WellFormed st) :
    ∀ {ops : List Op}, ValidTrace st ops → WellFormed (exec st ops)
  | [], _ => hwf
  | _ :: _, ⟨hv, hrest⟩ => exec_preserves_wellFormed (step_preserves_wellFormed hwf hv) hrest
/-- Theorem 26 (Progress): Any well-formed state with a non-empty root list can step via `drop`,
    strictly decreasing `roots.length` while preserving `WellFormed`. -/
theorem progress_valid_drop {st : State} (hwf : WellFormed st) {r : Nat} {rs : List Nat}
    (hroots : st.roots = r :: rs) :
    ValidOp st (.drop r) ∧ WellFormed (step st (.drop r)) ∧
      (step st (.drop r)).roots.length + 1 = st.roots.length := by
  have hmem : r ∈ st.roots := by rw [hroots]; exact List.mem_cons_self
  exact ⟨hmem, drop_preserves_wellFormed hwf hmem, length_removeOne_of_mem hmem⟩
def drainRoots (st : State) : State :=
  match st with
  | ⟨[], h, n⟩ => ⟨[], h, n⟩
  | ⟨r :: rs, h, n⟩ => drainRoots (opDrop ⟨r :: rs, h, n⟩ r)
termination_by st.roots.length
decreasing_by simp [opDrop, removeOne]
/-- Theorem 27 (Global Termination & Zero-Leak Drain): Draining all roots from any well-formed
    state terminates with `roots = []`, a completely empty heap, and `liveCount = 0`. -/
theorem drain_terminates_empty_heap (st : State) (hwf : WellFormed st) :
    (drainRoots st).roots = [] ∧ (∀ x, (drainRoots st).heap x = none) ∧
      liveCount (drainRoots st).heap (drainRoots st).nextId = 0 := by
  match st with
  | ⟨[], h, n⟩ =>
      rw [drainRoots]
      have hempty : ∀ x, h x = none := empty_roots_empty_heap hwf rfl
      have hcnt : ∀ m, liveCount h m = 0 := fun m => by
        induction m with | zero => rfl | succ k ih => simp [liveCount, hempty k, ih]
      exact ⟨rfl, hempty, hcnt n⟩
  | ⟨r :: rs, h, n⟩ =>
      rw [drainRoots]
      exact drain_terminates_empty_heap (opDrop ⟨r :: rs, h, n⟩ r)
        (drop_preserves_wellFormed hwf List.mem_cons_self)
termination_by st.roots.length
decreasing_by simp [opDrop, removeOne]
/-- Theorem 28 (End-to-End Beyond-Perceus Exact Deallocation Theorem):
    Every state reachable from `emptyState` via any valid trace has zero leaks,
    zero dangling pointers, exact parity with tracing GC, and no cycles. -/
theorem exec_exact_gc_parity {ops : List Op} (hvalid : ValidTrace emptyState ops) :
    let st' := exec emptyState ops
    (∀ x, (st'.heap x).isSome ↔ Reachable st'.heap st'.roots x) ∧ (∀ u, ¬ Path st'.heap u u) := by
  have hwf := exec_preserves_wellFormed emptyState_wellFormed hvalid
  exact ⟨exact_gc_parity hwf, acyclic_no_cycle hwf.acyclic⟩

/-! ## Section 6: Exact Operational Equivalence with Tracing GC -/
/-- Theorem 29 (Exact Step-by-Step Equivalence with Stop-the-World Tracing GC):
    Dropping root `r` via Perceus RC retains node `x` if and only if `x` was reachable
    in the pre-drop heap from the remaining roots `removeOne r st.roots`. -/
theorem perceus_drop_eq_tracing_gc {st : State} (hwf : WellFormed st) {r : Nat}
    (hr : r ∈ st.roots) (x : Nat) :
    ((opDrop st r).heap x).isSome ↔ Reachable st.heap (removeOne r st.roots) x := by
  have hwf' := drop_preserves_wellFormed hwf hr
  constructor
  · intro hlive
    have hreach' := (exact_gc_parity hwf' x).mp hlive; clear hlive
    induction hreach' with
    | root y hy => exact Reachable.root y hy
    | step u y nd' _ hnode hchild ih =>
        rcases dropList_surviving_spec st.nextId st.heap [r] u nd' hnode with ⟨nd, hnd, hch, _⟩
        rw [hch] at hchild; exact Reachable.step u y nd ih hnd hchild
  · intro hreach
    induction hreach with
    | root y hy => exact hwf'.noDanglingRoots y hy
    | step u y nd _ hnode hchild ih =>
        cases hu' : (opDrop st r).heap u with
        | none => rw [hu'] at ih; cases ih
        | some nd' =>
            rcases dropList_surviving_spec st.nextId st.heap [r] u nd' hu' with ⟨ndOld, hndOld, hch, _⟩
            rw [hnode] at hndOld; cases hndOld; rw [← hch] at hchild
            exact hwf'.noDanglingEdges u nd' y hu' hchild
/-- Theorem 30 (Exact Deallocation Completeness on Drop):
    Every node rendered unreachable from `removeOne r st.roots` is immediately freed by `opDrop`. -/
theorem perceus_drop_frees_all_newly_unreachable {st : State} (hwf : WellFormed st) {r : Nat}
    (hr : r ∈ st.roots) {x : Nat} (hunreach : ¬ Reachable st.heap (removeOne r st.roots) x) :
    (opDrop st r).heap x = none := by
  cases hx : (opDrop st r).heap x with
  | none => rfl
  | some _ => exact False.elim (hunreach ((perceus_drop_eq_tracing_gc hwf hr x).mp (by rw [hx]; rfl)))
/-- Theorem 19 (Cascading Child & Subtree Deallocation): When dropping root `r` removes the
    last path to any descendant `c` (including direct children of `r`), `opDrop` frees both `r`
    and `c` in the same Perceus drop cascade. -/
theorem opDrop_cascades_unreachable_descendant {st : State} (hwf : WellFormed st) {r c : Nat}
    (hr : r ∈ st.roots) (hnoR : ¬ Reachable st.heap (removeOne r st.roots) r)
    (hnoC : ¬ Reachable st.heap (removeOne r st.roots) c) :
    (opDrop st r).heap r = none ∧ (opDrop st r).heap c = none :=
  ⟨perceus_drop_frees_all_newly_unreachable hwf hr hnoR,
   perceus_drop_frees_all_newly_unreachable hwf hr hnoC⟩

/-! ## Section 7: Fail-Closed Negative Control (Why Acyclicity Is Necessary) -/
def cyclicHeap : Heap
  | 0 => some { rc := 1, children := [1] }
  | 1 => some { rc := 1, children := [0] }
  | _ => none
def cyclicState : State := { roots := [], heap := cyclicHeap, nextId := 2 }
/-- Theorem 31 (Fail-Closed Negative Control — Cycles Leak Under Exact RC):
    Without `Acyclic`, a 2-node cyclic heap satisfies `Bounded`, `noDanglingRoots`,
    `noDanglingEdges`, `rcExact`, and `rcPositive`, yet permanently leaks both unreachable nodes. -/
theorem neg_cycle_leaks_under_rc :
    Bounded cyclicState.heap cyclicState.nextId ∧
    (∀ r ∈ cyclicState.roots, (cyclicState.heap r).isSome) ∧
    (∀ u nd c, cyclicState.heap u = some nd → c ∈ nd.children → (cyclicState.heap c).isSome) ∧
    (∀ u nd, cyclicState.heap u = some nd → nd.rc = expectedRC cyclicState u) ∧
    (∀ u nd, cyclicState.heap u = some nd → nd.rc ≥ 1) ∧
    Path cyclicState.heap 0 0 ∧
    ((cyclicState.heap 0).isSome ∧ ¬ Reachable cyclicState.heap cyclicState.roots 0) ∧
    ((cyclicState.heap 1).isSome ∧ ¬ Reachable cyclicState.heap cyclicState.roots 1) := by
  have hnoReach : ∀ x, ¬ Reachable cyclicState.heap cyclicState.roots x := fun x hr => by
    induction hr with | root _ hy => cases hy | step _ _ _ _ _ _ ih => exact ih
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro u hu; simp only [cyclicState] at hu ⊢; match u with | 0 => omega | 1 => omega | _ + 2 => rfl
  · intro _ hr; cases hr
  · intro u nd c hu hc
    match u with
    | 0 => cases hu; rcases List.mem_singleton.mp hc with rfl; rfl
    | 1 => cases hu; rcases List.mem_singleton.mp hc with rfl; rfl
    | _ + 2 => cases hu
  · intro u nd hu; match u with | 0 => cases hu; decide | 1 => cases hu; decide | _ + 2 => cases hu
  · intro u nd hu; match u with | 0 => cases hu; exact Nat.le_refl 1 | 1 => cases hu; exact Nat.le_refl 1 | _ + 2 => cases hu
  · exact Path.step 0 1 0 { rc := 1, children := [1] } rfl List.mem_cons_self
      (Path.edge 1 0 { rc := 1, children := [0] } rfl List.mem_cons_self)
  · exact ⟨rfl, hnoReach 0⟩
  · exact ⟨rfl, hnoReach 1⟩

end ZedVerify.BeyondPerceusNoCycleExactDeallocSound
