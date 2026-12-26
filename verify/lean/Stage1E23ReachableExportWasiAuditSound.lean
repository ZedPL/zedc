/-
  Wave 60 — Stage 1 E23 Call-Graph Reachability Filtering, Collision-Free
  `zed_fn_<i>` Export Name Allocation, and WASI Preview 1 Container Import
  Auditing Soundness (`verify/lean/Stage1E23ReachableExportWasiAuditSound.lean`).

  IMPORTANT SCOPE STATEMENT:
  This file is a formal soundness proof about a self-contained Lean 4 model of
  the Zed compiler invariant and pass implementing `CLAUDE_AUDIT E23` across:
    - `zed/selfhost/zedc_full/target_emit_common.zed`
      (`is_i64_in_bounds`, `compute_reachable_funcs`, `next_synthetic_fn_name`,
       `resolve_unique_fn_names`, `is_target_blocker_msg`)
    - `zed/selfhost/zedc_full/target_container_audit.zed`
      (`audit_wasm_core`, `audit_wasi_p1`, `verify_object_bytes`,
       `verify_linked_bytes`, `verify_container_bytes`)
    - `zed/backend/wasm_full/wasip1.zed`
      (`wasip1_module_name`, `wasip1_import_name`, `wasip1_import_params`,
       `wasip1_import_results`, `check_wasip1_import_section`,
       `validate_wasip1_module`)

  Zero external dependencies (pure Lean 4 `Init` only), zero classical choice,
  verified with `lean --trust=0 -DwarningAsError=true` and `leanchecker --fresh`.

  Structure of the formalization:
  1. Constructive list, membership, `Nodup`, and Pigeonhole primitives.
  2. Pillar 1 (E23-2): ZIR call-graph operational model, relational transitive
     reachability from `entry_fid`, fuel-bounded BFS worklist
     `computeReachableFuncs`, full soundness/completeness/bijection proofs,
     and dead-code immunity for reachable lowering.
  3. Pillar 2 (E23-3): Unified `ExportName` model (supporting user-declared
     `"zed_fn_<i>"` names alongside plain names), constructive pigeonhole
     freshness of `nextSyntheticFnName`, and collision-freedom, non-emptiness,
     reserved-set disjointness, and user-name preservation of
     `resolveUniqueFnNames` (plus refutation of the pre-E23 buggy allocator).
  4. Pillar 3 (E23-4): WASI Preview 1 canonical ABI import table, fail-closed
     import/memory/export validation (`auditWasiP1`), strict containment over
     core Wasm validation (`auditWasmCore`), target-dispatched container
     auditing (`verifyContainerBytes`), and `TargetBlocker:` error
     classification.
  5. End-to-End Composition: Master E23 soundness theorem composing all three
     pillars into a verified WASI Preview 1 build-and-audit pipeline.
  6. Executable `decide` positive witnesses and pre-E23 bug refutations.
-/

namespace ZedVerify.Stage1E23ReachableExportWasiAuditSound

/-! ## 1. Constructive List, Membership, `Nodup`, and Pigeonhole Primitives -/

/-- Constructive boolean equality on `Nat`. -/
def natEq : Nat → Nat → Bool
  | 0,     0     => true
  | 0,     _ + 1 => false
  | _ + 1, 0     => false
  | a + 1, b + 1 => natEq a b

theorem natEq_true_iff (a b : Nat) : natEq a b = true ↔ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [natEq]
    | succ b' => simp [natEq]
  | succ a' ih =>
    cases b with
    | zero => simp [natEq]
    | succ b' => simp [natEq, ih]

theorem natEq_refl (a : Nat) : natEq a a = true :=
  (natEq_true_iff a a).2 rfl

/-- Constructive membership predicate on `List α` using `DecidableEq`. -/
def memB {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | []      => false
  | y :: ys => if x = y then true else memB x ys

theorem memB_true_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memB x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [memB]
  | cons y ys ih =>
    simp only [memB, List.mem_cons]
    split
    · rename_i h
      subst h
      simp
    · rename_i h
      simp [ih, h]

theorem memB_false_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    memB x xs = false ↔ x ∉ xs := by
  constructor
  · intro hf hmem
    have ht : memB x xs = true := (memB_true_iff x xs).2 hmem
    rw [hf] at ht
    cases ht
  · intro hnot
    cases h : memB x xs with
    | false => rfl
    | true => exact False.elim (hnot ((memB_true_iff x xs).1 h))

/-- Constructive index witness for list membership (zero classical choice). -/
theorem exists_getElem?_of_mem {α : Type} {x : α} {xs : List α} (h : x ∈ xs) :
    ∃ idx, idx < xs.length ∧ xs[idx]? = some x := by
  induction xs with
  | nil => cases h
  | cons y ys ih =>
    cases List.mem_cons.1 h with
    | inl heq => subst heq; exact ⟨0, Nat.zero_lt_succ _, rfl⟩
    | inr hmem =>
      rcases ih hmem with ⟨idx, hlt, hget⟩
      exact ⟨idx + 1, Nat.succ_lt_succ hlt, hget⟩

theorem memB_append {α : Type} [DecidableEq α] (x : α) (xs ys : List α) :
    memB x (xs ++ ys) = (memB x xs || memB x ys) := by
  induction xs with
  | nil => simp [memB]
  | cons z zs ih =>
    simp only [List.cons_append, memB]
    split
    · simp
    · exact ih

/-- Constructive duplicate-free predicate on `List α`. -/
inductive Nodup {α : Type} : List α → Prop where
  | nil : Nodup []
  | cons {x : α} {xs : List α} : x ∉ xs → Nodup xs → Nodup (x :: xs)

theorem nodup_append_singleton {α : Type} {xs : List α} {x : α}
    (hnd : Nodup xs) (hnot : x ∉ xs) : Nodup (xs ++ [x]) := by
  induction hnd with
  | nil =>
    exact Nodup.cons (by simp) Nodup.nil
  | cons hy hrest ih =>
    simp only [List.cons_append]
    apply Nodup.cons
    · intro hmem
      simp only [List.mem_append, List.mem_singleton] at hmem
      cases hmem with
      | inl h1 => exact hy h1
      | inr h2 =>
        apply hnot
        simp [h2]
    · apply ih
      intro hmem
      exact hnot (List.mem_cons_of_mem _ hmem)

theorem nodup_getElem_inj {α : Type} {xs : List α} (hnd : Nodup xs)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length)
    (heq : xs[i] = xs[j]) : i = j := by
  induction hnd generalizing i j with
  | nil => exact absurd hi (Nat.not_lt_zero i)
  | @cons hd tl hx hrest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => rfl
      | succ j' =>
        have hmem : tl[j']'(Nat.lt_of_succ_lt_succ hj) ∈ tl := List.getElem_mem _
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        rw [← heq] at hmem
        exact absurd hmem hx
    | succ i' =>
      cases j with
      | zero =>
        have hmem : tl[i']'(Nat.lt_of_succ_lt_succ hi) ∈ tl := List.getElem_mem _
        simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
        rw [heq] at hmem
        exact absurd hmem hx
      | succ j' =>
        simp only [List.getElem_cons_succ] at heq
        have := ih (Nat.lt_of_succ_lt_succ hi) (Nat.lt_of_succ_lt_succ hj) heq
        omega

/-- Constructive removal of the first occurrence of `x` from `xs`. -/
def eraseFirst {α : Type} [DecidableEq α] (x : α) : List α → List α
  | []      => []
  | y :: ys => if x = y then ys else y :: eraseFirst x ys

theorem mem_eraseFirst_of_ne {α : Type} [DecidableEq α] {x z : α} {xs : List α}
    (hne : z ≠ x) (hmem : z ∈ xs) : z ∈ eraseFirst x xs := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [eraseFirst]
    split
    · rename_i hxy
      cases List.mem_cons.1 hmem with
      | inl hzy => exact absurd (hzy.trans hxy.symm) hne
      | inr hzys => exact hzys
    · cases List.mem_cons.1 hmem with
      | inl hzy => exact List.mem_cons.2 (Or.inl hzy)
      | inr hzys => exact List.mem_cons.2 (Or.inr (ih hzys))

theorem length_eraseFirst_of_mem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hmem : x ∈ xs) : (eraseFirst x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hmem
  | cons y ys ih =>
    simp only [eraseFirst]
    split
    · simp
    · rename_i hne
      cases List.mem_cons.1 hmem with
      | inl hxy => exact absurd hxy hne
      | inr hxys =>
        have := ih hxys
        simp [List.length_cons, this]

/-- Constructive Pigeonhole Principle on `List`: if `xs` has no duplicates and
    every element of `xs` lies in `ys`, then `xs.length ≤ ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] {xs ys : List α}
    (hnd : Nodup xs) (hsub : ∀ z, z ∈ xs → z ∈ ys) : xs.length ≤ ys.length := by
  induction hnd generalizing ys with
  | nil => exact Nat.zero_le _
  | @cons hd tl hx hrest ih =>
    have hx_in : hd ∈ ys := hsub hd (List.mem_cons.2 (Or.inl rfl))
    have hlen : (eraseFirst hd ys).length + 1 = ys.length := length_eraseFirst_of_mem hx_in
    have hsub' : ∀ z, z ∈ tl → z ∈ eraseFirst hd ys := by
      intro z hz
      have hne : z ≠ hd := by
        intro heq
        subst heq
        exact hx hz
      exact mem_eraseFirst_of_ne hne (hsub z (List.mem_cons.2 (Or.inr hz)))
    have hle := ih hsub'
    simp only [List.length_cons]
    omega

/-- Range list `[0, 1, ..., n - 1]`. -/
def natRange : Nat → List Nat
  | 0     => []
  | n + 1 => natRange n ++ [n]

theorem length_natRange (n : Nat) : (natRange n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [natRange, ih]

theorem mem_natRange_iff (k n : Nat) : k ∈ natRange n ↔ k < n := by
  induction n with
  | zero => exact ⟨(fun h => by cases h), (fun h => absurd h (Nat.not_lt_zero _))⟩
  | succ m ih =>
    simp only [natRange, List.mem_append, List.mem_singleton, ih]
    constructor
    · intro h
      cases h with
      | inl hlt => exact Nat.lt_succ_of_lt hlt
      | inr heq => subst heq; exact Nat.lt_succ_self _
    · intro hlt
      cases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ hlt) with
      | inl heq => exact Or.inr heq
      | inr hlt' => exact Or.inl hlt'

/-- Any duplicate-free list of naturals all `< bound` has length `≤ bound`. -/
theorem nodup_nat_bounded_length_le {xs : List Nat} {bound : Nat}
    (hnd : Nodup xs) (hb : ∀ x, x ∈ xs → x < bound) : xs.length ≤ bound := by
  have hsub : ∀ x, x ∈ xs → x ∈ natRange bound := fun x hx =>
    (mem_natRange_iff x bound).2 (hb x hx)
  have hle := nodup_length_le_of_subset hnd hsub
  rw [length_natRange] at hle
  exact hle

/-! ## 2. Pillar 1 (E23-2): Call-Graph Reachability Filtering from Entry Roots -/

abbrev FuncId := Nat

/-- Canonical export name domain unifying plain user names and synthetic
    `"zed_fn_<n>"` names. Crucially, user functions may declare `.zedFn n`
    directly (matching `test_e23_export_name_collision_guard` in E23-3). -/
inductive ExportName where
  | zedFn (idx : Nat)
  | plain (raw : String)
  deriving DecidableEq, Repr

/-- Returns `true` iff the export name is empty (`""`). -/
def ExportName.isEmpty : ExportName → Bool
  | .zedFn _  => false
  | .plain "" => true
  | .plain _  => false

/-- Renders an `ExportName` to its concrete UTF-8 symbol string. -/
def ExportName.render : ExportName → String
  | .zedFn n => "zed_fn_" ++ toString n
  | .plain s => s

theorem exportName_zedFn_nonempty (n : Nat) : (ExportName.zedFn n).isEmpty = false := rfl

/-- Minimum signed 64-bit two's-complement integer (`-2^63`). -/
def I64_MIN : Int := -9223372036854775808

/-- Maximum signed 64-bit two's-complement integer (`2^63 - 1`). -/
def I64_MAX : Int := 9223372036854775807

/-- Signed 64-bit constant bounds predicate matching `is_i64_in_bounds` in
    `target_emit_common.zed`. -/
def isI64InBounds (k : Int) : Bool :=
  decide (I64_MIN ≤ k ∧ k ≤ I64_MAX)

/-- Abstract ZIR instruction subset relevant to E23 reachability and lowering. -/
inductive ZirOp where
  | constI64 (k : Int)
  | add
  | sub
  | mul
  | sdiv
  | srem
  | unsupportedEq
  | callDirect (callee : FuncId)
  | ret
  deriving DecidableEq, Repr

/-- ZIR function with an interned export name and instruction body. -/
structure ZirFunc where
  name : ExportName
  ops  : List ZirOp
  deriving DecidableEq, Repr

/-- ZIR module containing an indexed table of functions. -/
structure ZirModule where
  funcs : List ZirFunc
  deriving DecidableEq, Repr

/-- Valid function identifier check (`fid < m.funcs.length`). -/
def validFid (m : ZirModule) (fid : FuncId) : Bool :=
  decide (fid < m.funcs.length)

theorem validFid_true_iff (m : ZirModule) (fid : FuncId) :
    validFid m fid = true ↔ fid < m.funcs.length := by
  simp [validFid]

/-- Extracts direct callee function IDs from a function's instruction list. -/
def opsDirectCallees : List ZirOp → List FuncId
  | []                        => []
  | .callDirect callee :: rest => callee :: opsDirectCallees rest
  | _ :: rest                  => opsDirectCallees rest

/-- Direct callees of function `fid` in module `m` (empty if `fid` out of range). -/
def funcCallees (m : ZirModule) (fid : FuncId) : List FuncId :=
  match m.funcs[fid]? with
  | none   => []
  | some f => opsDirectCallees f.ops

/-- Valid direct call edge `u → v` in module `m`. -/
def DirectEdge (m : ZirModule) (u v : FuncId) : Prop :=
  validFid m u = true ∧ validFid m v = true ∧ v ∈ funcCallees m u

/-- Relational reflexive-transitive call-graph reachability from `root`. -/
inductive Reachable (m : ZirModule) (root : FuncId) : FuncId → Prop where
  | refl : validFid m root = true → Reachable m root root
  | step {u v : FuncId} : Reachable m root u → DirectEdge m u v → Reachable m root v

theorem reachable_valid {m : ZirModule} {root target : FuncId}
    (hr : Reachable m root target) : validFid m target = true := by
  induction hr with
  | refl hv => exact hv
  | step _ hedge _ => exact hedge.2.1

/-- Association-list lookup modeling `Map(int, int)` in `ReachablePlan.id_map`. -/
def lookupIdMap (idMap : List (FuncId × Nat)) (fid : FuncId) : Option Nat :=
  match idMap with
  | []              => none
  | (k, v) :: rest  => if k = fid then some v else lookupIdMap rest fid

theorem lookupIdMap_append_new {idMap : List (FuncId × Nat)} {fid k : FuncId} {v : Nat}
    (hnone : lookupIdMap idMap k = none) :
    lookupIdMap (idMap ++ [(k, v)]) fid =
      if k = fid then some v else lookupIdMap idMap fid := by
  induction idMap with
  | nil => simp [lookupIdMap]
  | cons p rest ih =>
    rcases p with ⟨k0, v0⟩
    simp only [List.cons_append, lookupIdMap]
    by_cases h1 : k0 = k
    · subst h1
      simp [lookupIdMap] at hnone
    · simp only [lookupIdMap, h1, ↓reduceIte] at hnone
      by_cases h2 : k0 = fid
      · subst h2
        have hne : k ≠ k0 := fun h => h1 h.symm
        simp [hne]
      · simp [h2, ih hnone]

/-- Compacted reachability plan matching `struct ReachablePlan` in
    `target_emit_common.zed`. -/
structure ReachablePlan where
  order : List FuncId
  idMap : List (FuncId × Nat)
  deriving DecidableEq, Repr

/-- BFS worklist state matching the `loop` state in `compute_reachable_funcs`. -/
structure BfsState where
  order : List FuncId
  idMap : List (FuncId × Nat)
  head  : Nat
  deriving DecidableEq, Repr

/-- Inner callee-discovery fold matching the inner `loop ni` in
    `compute_reachable_funcs`. -/
def bfsEnqueueCallees (m : ZirModule) : List FuncId → List FuncId × List (FuncId × Nat) →
    List FuncId × List (FuncId × Nat)
  | [], st => st
  | callee :: rest, (ord, imap) =>
    let st' :=
      if validFid m callee && !memB callee ord then
        (ord ++ [callee], imap ++ [(callee, ord.length)])
      else
        (ord, imap)
    bfsEnqueueCallees m rest st'

/-- One outer BFS expansion step (processes `order[head]`). -/
def bfsStep (m : ZirModule) (st : BfsState) : BfsState :=
  match st.order[st.head]? with
  | none => st
  | some fid =>
    let (ord', imap') := bfsEnqueueCallees m (funcCallees m fid) (st.order, st.idMap)
    { order := ord', idMap := imap', head := st.head + 1 }

/-- Fuel-bounded BFS loop; with `fuel = m.funcs.length + 1`, always reaches
    fixed point `head = order.length`. -/
def bfsRun (m : ZirModule) : Nat → BfsState → BfsState
  | 0, st => st
  | fuel + 1, st =>
    if st.head < st.order.length then
      bfsRun m fuel (bfsStep m st)
    else
      st

/-- Executable `compute_reachable_funcs` matching `target_emit_common.zed`. -/
def computeReachableFuncs (m : ZirModule) (entryFid : FuncId) : Option ReachablePlan :=
  if validFid m entryFid then
    let st0 : BfsState := { order := [entryFid], idMap := [(entryFid, 0)], head := 0 }
    let stF := bfsRun m (m.funcs.length + 1) st0
    some { order := stF.order, idMap := stF.idMap }
  else
    none

/-- Exact `idMap` / `order` bijection invariant. -/
def IdMapConsistent (order : List FuncId) (idMap : List (FuncId × Nat)) : Prop :=
  ∀ fid idx, lookupIdMap idMap fid = some idx ↔ order[idx]? = some fid

theorem lookupIdMap_none_of_not_mem {order : List FuncId} {idMap : List (FuncId × Nat)}
    (hcons : IdMapConsistent order idMap) {fid : FuncId} (hnot : fid ∉ order) :
    lookupIdMap idMap fid = none := by
  cases h : lookupIdMap idMap fid with
  | none => rfl
  | some idx =>
    have hget : order[idx]? = some fid := (hcons fid idx).1 h
    have hmem : fid ∈ order := List.mem_of_getElem? hget
    exact absurd hmem hnot

theorem idMapConsistent_snoc {order : List FuncId} {idMap : List (FuncId × Nat)}
    {c : FuncId} (hcons : IdMapConsistent order idMap) (hnot : c ∉ order) :
    IdMapConsistent (order ++ [c]) (idMap ++ [(c, order.length)]) := by
  intro fid idx
  have hnone : lookupIdMap idMap c = none := lookupIdMap_none_of_not_mem hcons hnot
  rw [lookupIdMap_append_new hnone]
  by_cases hcf : c = fid
  · subst hcf
    simp only [↓reduceIte, Option.some.injEq]
    constructor
    · intro hlen
      subst hlen
      simp
    · intro hget
      by_cases hlt : idx < order.length
      · rw [List.getElem?_append_left hlt] at hget
        have hmem : c ∈ order := List.mem_of_getElem? hget
        exact absurd hmem hnot
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
        have hsub : idx - order.length = 0 := by
          cases hd : idx - order.length with
          | zero => rfl
          | succ k =>
            rw [hd] at hget
            simp at hget
        omega
  · simp only [hcf, ↓reduceIte]
    rw [hcons fid idx]
    constructor
    · intro hget
      cases Nat.lt_or_ge idx order.length with
      | inl hlt =>
        rw [List.getElem?_append_left hlt]
        exact hget
      | inr hge =>
        rw [List.getElem?_eq_none hge] at hget
        cases hget
    · intro hget
      by_cases hlt : idx < order.length
      · rw [List.getElem?_append_left hlt] at hget
        exact hget
      · rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)] at hget
        cases hd : idx - order.length with
        | zero =>
          rw [hd] at hget
          simp at hget
          exact absurd hget hcf
        | succ k =>
          rw [hd] at hget
          simp at hget

/-- Prefix preservation helper: `bfsEnqueueCallees` only appends to `order`. -/
structure BfsEnqueueInv (m : ZirModule) (root u : FuncId)
    (ord0 : List FuncId) (ord : List FuncId) (imap : List (FuncId × Nat)) : Prop where
  nodup       : Nodup ord
  idMapOk     : IdMapConsistent ord imap
  allReach    : ∀ fid, fid ∈ ord → Reachable m root fid
  prefixPres  : ∀ i, i < ord0.length → ord[i]? = ord0[i]?
  lenGe       : ord0.length ≤ ord.length

theorem bfsEnqueueCallees_preserves (m : ZirModule) (root u : FuncId)
    (huReach : Reachable m root u)
    (cs : List FuncId) (hcs : ∀ c, c ∈ cs → c ∈ funcCallees m u)
    (ord0 ord : List FuncId) (imap : List (FuncId × Nat))
    (hinv : BfsEnqueueInv m root u ord0 ord imap) :
    let res := bfsEnqueueCallees m cs (ord, imap)
    BfsEnqueueInv m root u ord0 res.1 res.2 ∧
    (∀ c, c ∈ cs → validFid m c = true → c ∈ res.1) ∧
    (∀ x, x ∈ ord → x ∈ res.1) := by
  induction cs generalizing ord imap with
  | nil =>
    exact ⟨hinv, fun _ hc => absurd hc (by simp), fun _ hx => hx⟩
  | cons c rest ih =>
    simp only [bfsEnqueueCallees]
    have hc_in_callees : c ∈ funcCallees m u := hcs c (List.mem_cons.2 (Or.inl rfl))
    have hrest_callees : ∀ c', c' ∈ rest → c' ∈ funcCallees m u :=
      fun c' hc' => hcs c' (List.mem_cons.2 (Or.inr hc'))
    by_cases hcond : (validFid m c && !memB c ord) = true
    · simp only [hcond, ↓reduceIte]
      have hcond' : validFid m c = true ∧ (!memB c ord) = true := by
        simpa [Bool.and_eq_true] using hcond
      have hvc : validFid m c = true := hcond'.1
      have hnb : memB c ord = false := by
        have h2 := hcond'.2
        cases hm : memB c ord with
        | false => rfl
        | true => rw [hm] at h2; cases h2
      have hnot : c ∉ ord := (memB_false_iff c ord).1 hnb
      have hcReach : Reachable m root c :=
        Reachable.step huReach ⟨reachable_valid huReach, hvc, hc_in_callees⟩
      have hinv' : BfsEnqueueInv m root u ord0 (ord ++ [c]) (imap ++ [(c, ord.length)]) :=
        { nodup := nodup_append_singleton hinv.nodup hnot
          idMapOk := idMapConsistent_snoc hinv.idMapOk hnot
          allReach := fun fid hfid => by
            simp only [List.mem_append, List.mem_singleton] at hfid
            cases hfid with
            | inl h1 => exact hinv.allReach fid h1
            | inr h2 => subst h2; exact hcReach
          prefixPres := fun i hi => by
            have hlt : i < ord.length := Nat.lt_of_lt_of_le hi hinv.lenGe
            rw [List.getElem?_append_left hlt]
            exact hinv.prefixPres i hi
          lenGe := by
            have hge0 := hinv.lenGe
            simp only [List.length_append, List.length_singleton]
            omega }
      have ⟨hinvF, hrestIn, holdIn⟩ := ih hrest_callees (ord ++ [c]) (imap ++ [(c, ord.length)]) hinv'
      refine ⟨hinvF, ?_, ?_⟩
      · intro c' hc' hvc'
        cases List.mem_cons.1 hc' with
        | inl heq =>
          subst heq
          exact holdIn c' (List.mem_append.2 (Or.inr (List.mem_singleton.2 rfl)))
        | inr hmem => exact hrestIn c' hmem hvc'
      · intro x hx
        exact holdIn x (List.mem_append.2 (Or.inl hx))
    · have hcondF : (validFid m c && !memB c ord) = false := by
        cases h : (validFid m c && !memB c ord) with
        | false => rfl
        | true => exact absurd h hcond
      simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
      have ⟨hinvF, hrestIn, holdIn⟩ := ih hrest_callees ord imap hinv
      refine ⟨hinvF, ?_, holdIn⟩
      · intro c' hc' hvc'
        cases List.mem_cons.1 hc' with
        | inl heq =>
          subst heq
          rw [hvc'] at hcondF
          simp only [Bool.true_and, Bool.not_eq_false'] at hcondF
          exact holdIn c' ((memB_true_iff c' ord).1 hcondF)
        | inr hmem => exact hrestIn c' hmem hvc'

/-- Full BFS loop invariant for `computeReachableFuncs`. -/
structure BfsInv (m : ZirModule) (root : FuncId) (st : BfsState) : Prop where
  headLe    : st.head ≤ st.order.length
  rootFirst : st.order[0]? = some root
  nodup     : Nodup st.order
  idMapOk   : IdMapConsistent st.order st.idMap
  allReach  : ∀ fid, fid ∈ st.order → Reachable m root fid
  closed    : ∀ idx u v, idx < st.head → st.order[idx]? = some u →
                DirectEdge m u v → v ∈ st.order

theorem bfsInv_init (m : ZirModule) (root : FuncId) (hv : validFid m root = true) :
    BfsInv m root { order := [root], idMap := [(root, 0)], head := 0 } where
  headLe := Nat.zero_le _
  rootFirst := rfl
  nodup := Nodup.cons (fun h => nomatch h) Nodup.nil
  idMapOk := by
    intro fid idx
    dsimp only [lookupIdMap]
    cases decEq root fid with
    | isTrue h =>
      subst h
      simp only [↓reduceIte]
      cases idx with
      | zero => exact ⟨fun _ => rfl, fun _ => rfl⟩
      | succ k => exact ⟨(fun h0 => by cases h0), (fun h0 => by cases h0)⟩
    | isFalse h =>
      simp only [h, ↓reduceIte]
      cases idx with
      | zero => exact ⟨(fun h0 => by cases h0), (fun h0 => False.elim (h (Option.some.inj h0)))⟩
      | succ k => exact ⟨(fun h0 => by cases h0), (fun h0 => by cases h0)⟩
  allReach := fun fid hfid => by
    cases hfid with
    | head => exact Reachable.refl hv
    | tail _ h0 => cases h0
  closed := fun _ _ _ hlt => absurd hlt (Nat.not_lt_zero _)

theorem bfsStep_preserves (m : ZirModule) (root : FuncId) (st : BfsState)
    (hinv : BfsInv m root st) (hlt : st.head < st.order.length) :
    BfsInv m root (bfsStep m st) ∧ (bfsStep m st).head = st.head + 1 := by
  have hget : ∃ u, st.order[st.head]? = some u :=
    ⟨st.order[st.head]'hlt, List.getElem?_eq_getElem hlt⟩
  rcases hget with ⟨u, hu⟩
  have huMem : u ∈ st.order := List.mem_of_getElem? hu
  have huReach : Reachable m root u := hinv.allReach u huMem
  have henq0 : BfsEnqueueInv m root u st.order st.order st.idMap :=
    { nodup := hinv.nodup
      idMapOk := hinv.idMapOk
      allReach := hinv.allReach
      prefixPres := fun _ _ => rfl
      lenGe := Nat.le_refl _ }
  have hres := bfsEnqueueCallees_preserves m root u huReach (funcCallees m u)
    (fun _ hc => hc) st.order st.order st.idMap henq0
  rcases hres with ⟨henqF, hcalleesIn, holdIn⟩
  simp only [bfsStep, hu]
  refine ⟨?_, trivial⟩
  refine
    { headLe := Nat.le_trans (Nat.succ_le_of_lt hlt) henqF.lenGe
      rootFirst := by
        have hpos : 0 < st.order.length := Nat.lt_of_le_of_lt (Nat.zero_le _) hlt
        rw [henqF.prefixPres 0 hpos]
        exact hinv.rootFirst
      nodup := henqF.nodup
      idMapOk := henqF.idMapOk
      allReach := henqF.allReach
      closed := ?_ }
  intro idx x v hidx hx hedge
  dsimp only at hidx
  by_cases heq : idx = st.head
  · subst heq
    rw [henqF.prefixPres st.head hlt, hu] at hx
    have hux : u = x := Option.some.inj hx
    subst hux
    exact hcalleesIn v hedge.2.2 hedge.2.1
  · have hlt' : idx < st.head := by omega
    have hltOrd : idx < st.order.length := Nat.lt_trans hlt' hlt
    rw [henqF.prefixPres idx hltOrd] at hx
    exact holdIn v (hinv.closed idx x v hlt' hx hedge)

theorem bfsInv_order_length_le (m : ZirModule) (root : FuncId) (st : BfsState)
    (hinv : BfsInv m root st) : st.order.length ≤ m.funcs.length :=
  nodup_nat_bounded_length_le hinv.nodup fun fid hfid =>
    (validFid_true_iff m fid).1 (reachable_valid (hinv.allReach fid hfid))

theorem bfsRun_terminates_and_preserves (m : ZirModule) (root : FuncId) :
    ∀ fuel st, BfsInv m root st →
      m.funcs.length - st.head < fuel →
      BfsInv m root (bfsRun m fuel st) ∧
      (bfsRun m fuel st).head = (bfsRun m fuel st).order.length := by
  intro fuel
  induction fuel with
  | zero => intro _ _ hlt; exact absurd hlt (Nat.not_lt_zero _)
  | succ k ih =>
    intro st hinv hfuel
    simp only [bfsRun]
    cases Nat.decLt st.head st.order.length with
    | isTrue hlt =>
      simp only [hlt, ↓reduceIte]
      have ⟨hinv', hhead'⟩ := bfsStep_preserves m root st hinv hlt
      have hlenLe := bfsInv_order_length_le m root st hinv
      have hltM : st.head < m.funcs.length := Nat.lt_of_lt_of_le hlt hlenLe
      have hfuel' : m.funcs.length - (bfsStep m st).head < k := by
        rw [hhead']
        have hstep : m.funcs.length - (st.head + 1) + 1 = m.funcs.length - st.head := by
          rw [Nat.sub_succ]
          exact Nat.succ_pred_eq_of_pos (Nat.sub_pos_of_lt hltM)
        rw [← hstep] at hfuel
        exact Nat.lt_of_succ_lt_succ hfuel
      exact ih (bfsStep m st) hinv' hfuel'
    | isFalse hlt =>
      simp only [hlt, ↓reduceIte]
      have heq : st.head = st.order.length := Nat.le_antisymm hinv.headLe (Nat.le_of_not_lt hlt)
      exact ⟨hinv, heq⟩

/-- Theorem (E23-2 Invalid Entry Rejection): `computeReachableFuncs` returns
    `none` iff `entryFid` is out of bounds. -/
theorem computeReachableFuncs_none_iff (m : ZirModule) (entryFid : FuncId) :
    computeReachableFuncs m entryFid = none ↔ m.funcs.length ≤ entryFid := by
  simp only [computeReachableFuncs]
  by_cases hv : validFid m entryFid = true
  · simp [hv, (validFid_true_iff m entryFid).1 hv]
  · have hge : m.funcs.length ≤ entryFid := by
      cases Nat.lt_or_ge entryFid m.funcs.length with
      | inl hlt => exact absurd ((validFid_true_iff m entryFid).2 hlt) hv
      | inr h => exact h
    simp [hv, hge]

/-- Theorem (E23-2 Complete BFS Reachability Specification): whenever `entryFid`
    is valid, `computeReachableFuncs m entryFid` succeeds with a plan `plan`
    whose `order` is root-first, duplicate-free, index-consistent with `idMap`,
    and contains **exact** transitive reachability (`fid ∈ plan.order ↔ Reachable m entryFid fid`). -/
theorem computeReachableFuncs_spec (m : ZirModule) (entryFid : FuncId)
    (hv : validFid m entryFid = true) :
    ∃ plan, computeReachableFuncs m entryFid = some plan ∧
      plan.order[0]? = some entryFid ∧
      lookupIdMap plan.idMap entryFid = some 0 ∧
      Nodup plan.order ∧
      IdMapConsistent plan.order plan.idMap ∧
      (∀ fid, fid ∈ plan.order ↔ Reachable m entryFid fid) := by
  let st0 : BfsState := { order := [entryFid], idMap := [(entryFid, 0)], head := 0 }
  have hinv0 : BfsInv m entryFid st0 := bfsInv_init m entryFid hv
  have hfuel : m.funcs.length - st0.head < m.funcs.length + 1 := by simp [st0]
  have ⟨hinvF, hdone⟩ := bfsRun_terminates_and_preserves m entryFid (m.funcs.length + 1) st0 hinv0 hfuel
  let stF := bfsRun m (m.funcs.length + 1) st0
  refine ⟨{ order := stF.order, idMap := stF.idMap }, ?_, hinvF.rootFirst,
    (hinvF.idMapOk entryFid 0).2 hinvF.rootFirst, hinvF.nodup, hinvF.idMapOk, ?_⟩
  · simp [computeReachableFuncs, hv, stF, st0]
  · intro fid
    constructor
    · exact hinvF.allReach fid
    · intro hreach
      induction hreach with
      | refl _ => exact List.mem_of_getElem? hinvF.rootFirst
      | step _ hedge ih =>
        rename_i u v _
        have ⟨idx, hlt, hget⟩ := exists_getElem?_of_mem ih
        have hidxHead : idx < stF.head := by rw [hdone]; exact hlt
        exact hinvF.closed idx u v hidxHead hget hedge

/-- Function-level lowerability predicate (all constants in signed 64-bit bounds,
    no unsupported ops like `#eq`, and all direct calls target valid functions). -/
def opLowerable (m : ZirModule) : ZirOp → Bool
  | .constI64 k        => isI64InBounds k
  | .add | .sub | .mul | .sdiv | .srem | .ret => true
  | .unsupportedEq     => false
  | .callDirect callee => validFid m callee

def funcLowerable (m : ZirModule) (f : ZirFunc) : Bool :=
  f.ops.all (opLowerable m)

/-- Compacted lowered call target remapping via `plan.idMap`. -/
def remapOp (idMap : List (FuncId × Nat)) : ZirOp → Option ZirOp
  | .callDirect callee => (lookupIdMap idMap callee).map ZirOp.callDirect
  | op                 => some op

def lowerReachableFunc (m : ZirModule) (plan : ReachablePlan) (fid : FuncId) : Option (List ZirOp) :=
  match m.funcs[fid]? with
  | none => none
  | some f =>
    if funcLowerable m f then
      f.ops.mapM (remapOp plan.idMap)
    else
      none

/-- Reachability-filtered lowering pipeline: only lowers functions in `plan.order`. -/
def lowerReachableModule (m : ZirModule) (entryFid : FuncId) :
    Option (ReachablePlan × List (List ZirOp)) :=
  match computeReachableFuncs m entryFid with
  | none => none
  | some plan =>
    match plan.order.mapM (lowerReachableFunc m plan) with
    | none => none
    | some bodies => some (plan, bodies)

theorem mem_opsDirectCallees_of_mem_callDirect (ops : List ZirOp) (callee : FuncId)
    (h : ZirOp.callDirect callee ∈ ops) : callee ∈ opsDirectCallees ops := by
  induction ops with
  | nil => cases h
  | cons x xs ih =>
    cases List.mem_cons.1 h with
    | inl heq => subst heq; simp [opsDirectCallees]
    | inr hxs =>
      cases x with
      | callDirect c => exact List.mem_cons.2 (Or.inr (ih hxs))
      | _ => exact ih hxs

/-- Helper: every direct callee of a reachable function has a valid compacted index in `idMap`. -/
theorem remapOp_some_of_reachable (m : ZirModule) (entryFid u : FuncId)
    (plan : ReachablePlan)
    (hcons : IdMapConsistent plan.order plan.idMap)
    (hspec : ∀ fid, fid ∈ plan.order ↔ Reachable m entryFid fid)
    (hu : Reachable m entryFid u) (f : ZirFunc) (hf : m.funcs[u]? = some f)
    (op : ZirOp) (hop : op ∈ f.ops) (hl : opLowerable m op = true) :
    ∃ op', remapOp plan.idMap op = some op' := by
  cases op with
  | callDirect callee =>
    have hvc : validFid m callee = true := hl
    have hmemCallee : callee ∈ funcCallees m u := by
      simp only [funcCallees, hf]
      exact mem_opsDirectCallees_of_mem_callDirect f.ops callee hop
    have hreachC : Reachable m entryFid callee :=
      Reachable.step hu ⟨reachable_valid hu, hvc, hmemCallee⟩
    have hin : callee ∈ plan.order := (hspec callee).2 hreachC
    have ⟨idx, _, hget⟩ := exists_getElem?_of_mem hin
    have hmap : lookupIdMap plan.idMap callee = some idx :=
      (hcons callee idx).2 hget
    exact ⟨.callDirect idx, by simp [remapOp, hmap]⟩
  | constI64 k => exact ⟨.constI64 k, rfl⟩
  | add => exact ⟨.add, rfl⟩
  | sub => exact ⟨.sub, rfl⟩
  | mul => exact ⟨.mul, rfl⟩
  | sdiv => exact ⟨.sdiv, rfl⟩
  | srem => exact ⟨.srem, rfl⟩
  | unsupportedEq => cases hl
  | ret => exact ⟨.ret, rfl⟩

/-- Helper: `List.mapM` succeeds whenever every element maps to `some`,
    preserving list length. -/
theorem list_mapM_some_of_forall {α β : Type} (g : α → Option β) (xs : List α)
    (h : ∀ x, x ∈ xs → ∃ y, g x = some y) :
    ∃ ys, xs.mapM g = some ys ∧ ys.length = xs.length := by
  induction xs with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons x rest ih =>
    have ⟨y, hy⟩ := h x (List.mem_cons.2 (Or.inl rfl))
    have ⟨ys, hys, hlen⟩ := ih (fun z hz => h z (List.mem_cons.2 (Or.inr hz)))
    refine ⟨y :: ys, ?_, by simp [hlen]⟩
    simp [List.mapM_cons, hy, hys]

/-- Theorem (E23-2 Dead-Code Immunity): if every function reachable from
    `entryFid` is lowerable (`funcLowerable`), then `lowerReachableModule`
    succeeds regardless of any unreachable functions containing unsupported ops
    (such as `#eq`) or out-of-bounds constants (such as `I64_MAX + 99`). -/
theorem lowerReachableModule_succeeds_ignoring_dead_code (m : ZirModule) (entryFid : FuncId)
    (hv : validFid m entryFid = true)
    (hreachOk : ∀ fid f, Reachable m entryFid fid → m.funcs[fid]? = some f →
      funcLowerable m f = true) :
    ∃ plan bodies, lowerReachableModule m entryFid = some (plan, bodies) ∧
      bodies.length = plan.order.length := by
  have ⟨plan, hcomp, _, _, _, hcons, hspec⟩ := computeReachableFuncs_spec m entryFid hv
  have hall : ∀ fid, fid ∈ plan.order → ∃ body, lowerReachableFunc m plan fid = some body := by
    intro fid hfid
    have hr : Reachable m entryFid fid := (hspec fid).1 hfid
    have hlt : fid < m.funcs.length := (validFid_true_iff m fid).1 (reachable_valid hr)
    have hf : m.funcs[fid]? = some (m.funcs[fid]'hlt) := List.getElem?_eq_getElem hlt
    have hfl : funcLowerable m (m.funcs[fid]'hlt) = true := hreachOk fid _ hr hf
    have hopsOk : ∀ op, op ∈ (m.funcs[fid]'hlt).ops → ∃ op', remapOp plan.idMap op = some op' := by
      intro op hop
      have hopl : opLowerable m op = true := List.all_eq_true.1 hfl op hop
      exact remapOp_some_of_reachable m entryFid fid plan hcons hspec hr _ hf op hop hopl
    have ⟨body, hbody, _⟩ := list_mapM_some_of_forall (remapOp plan.idMap) (m.funcs[fid]'hlt).ops hopsOk
    exact ⟨body, by simp [lowerReachableFunc, hf, hfl, hbody]⟩
  have ⟨bodies, hbodies, hlen⟩ := list_mapM_some_of_forall (lowerReachableFunc m plan) plan.order hall
  exact ⟨plan, bodies, by simp [lowerReachableModule, hcomp, hbodies], hlen⟩

/-! ## 3. Pillar 2 (E23-3): Collision-Free `zed_fn_<i>` Export Name Allocation -/

/-- Effective entry export name: empty string falls back to `"main"`. -/
def effectiveEntryName (exportName : ExportName) : ExportName :=
  if exportName.isEmpty then .plain "main" else exportName

theorem effectiveEntryName_nonempty (exportName : ExportName) :
    (effectiveEntryName exportName).isEmpty = false := by
  unfold effectiveEntryName
  cases h : exportName.isEmpty with
  | true => rfl
  | false => simpa using h

/-- Constructive candidate list `[.zedFn baseId, ..., .zedFn (baseId + n - 1)]`. -/
def zedFnCandidates (baseId : Nat) : Nat → List ExportName
  | 0     => []
  | n + 1 => zedFnCandidates baseId n ++ [.zedFn (baseId + n)]

theorem length_zedFnCandidates (baseId n : Nat) :
    (zedFnCandidates baseId n).length = n := by
  induction n with
  | zero => rfl
  | succ k ih => simp [zedFnCandidates, ih]

theorem mem_zedFnCandidates_iff (baseId n : Nat) (nm : ExportName) :
    nm ∈ zedFnCandidates baseId n ↔ ∃ k, k < n ∧ nm = .zedFn (baseId + k) := by
  induction n with
  | zero => simp [zedFnCandidates]
  | succ m ih =>
    simp only [zedFnCandidates, List.mem_append, List.mem_singleton, ih]
    constructor
    · intro h
      cases h with
      | inl h1 =>
        rcases h1 with ⟨k, hk, heq⟩
        exact ⟨k, Nat.lt_succ_of_lt hk, heq⟩
      | inr h2 =>
        exact ⟨m, Nat.lt_succ_self m, h2⟩
    · intro ⟨k, hk, heq⟩
      by_cases hlt : k < m
      · exact Or.inl ⟨k, hlt, heq⟩
      · have hkm : k = m := by omega
        subst hkm
        exact Or.inr heq

theorem nodup_zedFnCandidates (baseId n : Nat) : Nodup (zedFnCandidates baseId n) := by
  induction n with
  | zero => exact Nodup.nil
  | succ m ih =>
    apply nodup_append_singleton ih
    intro hmem
    rcases (mem_zedFnCandidates_iff baseId m (.zedFn (baseId + m))).1 hmem with ⟨k, hk, heq⟩
    have := ExportName.zedFn.inj heq
    omega

/-- Constructive decidable dichotomy: either some `k < n` yields a fresh
    `.zedFn (baseId + k) ∉ forbidden`, or all `k < n` lie in `forbidden`. -/
theorem decidable_exists_fresh_lt (baseId : Nat) (forbidden : List ExportName) :
    ∀ n, (∃ k, k < n ∧ ExportName.zedFn (baseId + k) ∉ forbidden) ∨
         (∀ k, k < n → ExportName.zedFn (baseId + k) ∈ forbidden) := by
  intro n
  induction n with
  | zero => exact Or.inr (fun _ hk => absurd hk (Nat.not_lt_zero _))
  | succ m ih =>
    cases ih with
    | inl hex =>
      rcases hex with ⟨k, hk, hnot⟩
      exact Or.inl ⟨k, Nat.lt_succ_of_lt hk, hnot⟩
    | inr hall =>
      cases hm : memB (.zedFn (baseId + m)) forbidden with
      | false =>
        exact Or.inl ⟨m, Nat.lt_succ_self m, (memB_false_iff _ _).1 hm⟩
      | true =>
        refine Or.inr (fun k hk => ?_)
        by_cases hlt : k < m
        · exact hall k hlt
        · have hkm : k = m := by omega
          subst hkm
          exact (memB_true_iff _ _).1 hm

/-- Constructive Pigeonhole Corollary (zero classical logic): among the
    `forbidden.length + 1` distinct synthetic names
    `.zedFn (baseId + 0) .. .zedFn (baseId + forbidden.length)`,
    at least one is NOT in `forbidden`. -/
theorem exists_fresh_zedFn_within_bound (baseId : Nat) (forbidden : List ExportName) :
    ∃ k, k ≤ forbidden.length ∧ ExportName.zedFn (baseId + k) ∉ forbidden := by
  cases decidable_exists_fresh_lt baseId forbidden (forbidden.length + 1) with
  | inl hex =>
    rcases hex with ⟨k, hk, hnot⟩
    exact ⟨k, Nat.le_of_lt_succ hk, hnot⟩
  | inr hall =>
    have hsub : ∀ nm, nm ∈ zedFnCandidates baseId (forbidden.length + 1) → nm ∈ forbidden := by
      intro nm hnm
      rcases (mem_zedFnCandidates_iff baseId (forbidden.length + 1) nm).1 hnm with ⟨k, hk, heq⟩
      subst heq
      exact hall k hk
    have hle := nodup_length_le_of_subset (nodup_zedFnCandidates baseId (forbidden.length + 1)) hsub
    rw [length_zedFnCandidates] at hle
    omega

/-- Bounded search matching `next_synthetic_fn_name` in `target_emit_common.zed`. -/
def nextSyntheticAux (baseId step : Nat) : Nat → List ExportName → ExportName
  | 0, _ => .zedFn (baseId + step)
  | fuel + 1, forbidden =>
    let cand := ExportName.zedFn (baseId + step)
    if !memB cand forbidden then
      cand
    else
      nextSyntheticAux baseId (step + 1) fuel forbidden

/-- Picks the first synthetic `"zed_fn_<n>"` starting at `baseId` that collides
    with neither `used` nor `userNames`. -/
def nextSyntheticFnName (baseId : Nat) (used userNames : List ExportName) : ExportName :=
  let forbidden := used ++ userNames
  nextSyntheticAux baseId 0 (forbidden.length + 1) forbidden

theorem nextSyntheticAux_is_zedFn (baseId step fuel : Nat) (forbidden : List ExportName) :
    ∃ k, nextSyntheticAux baseId step fuel forbidden = .zedFn (baseId + k) := by
  induction fuel generalizing step with
  | zero => exact ⟨step, rfl⟩
  | succ f ih =>
    simp only [nextSyntheticAux]
    split
    · exact ⟨step, rfl⟩
    · exact ih (step + 1)

theorem nextSyntheticAux_fresh_of_exists (baseId : Nat) :
    ∀ fuel step (forbidden : List ExportName),
      (∃ k, step ≤ k ∧ k < step + fuel ∧ ExportName.zedFn (baseId + k) ∉ forbidden) →
      nextSyntheticAux baseId step fuel forbidden ∉ forbidden := by
  intro fuel
  induction fuel with
  | zero =>
    intro step _ ⟨k, hge, hlt, _⟩
    omega
  | succ f ih =>
    intro step forbidden ⟨k, hge, hlt, hnot⟩
    simp only [nextSyntheticAux]
    cases hm : memB (.zedFn (baseId + step)) forbidden with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      exact (memB_false_iff _ _).1 hm
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      have hne : k ≠ step := by
        intro heq
        subst heq
        exact hnot ((memB_true_iff _ _).1 hm)
      exact ih (step + 1) forbidden ⟨k, by omega, by omega, hnot⟩

/-- Theorem (E23-3 Synthetic Name Freshness): `nextSyntheticFnName` ALWAYS
    returns a non-empty `.zedFn` name absent from both `used` and `userNames`. -/
theorem nextSyntheticFnName_fresh (baseId : Nat) (used userNames : List ExportName) :
    let nm := nextSyntheticFnName baseId used userNames
    nm ∉ used ∧ nm ∉ userNames ∧ nm.isEmpty = false := by
  let forbidden := used ++ userNames
  have ⟨k, hle, hnot⟩ := exists_fresh_zedFn_within_bound baseId forbidden
  have hfresh : nextSyntheticAux baseId 0 (forbidden.length + 1) forbidden ∉ forbidden :=
    nextSyntheticAux_fresh_of_exists baseId (forbidden.length + 1) 0 forbidden
      ⟨k, Nat.zero_le k, by omega, hnot⟩
  have ⟨m, hm⟩ := nextSyntheticAux_is_zedFn baseId 0 (forbidden.length + 1) forbidden
  refine ⟨?_, ?_, ?_⟩
  · intro hin
    exact hfresh (List.mem_append.2 (Or.inl hin))
  · intro hin
    exact hfresh (List.mem_append.2 (Or.inr hin))
  · simp only [nextSyntheticFnName]
    rw [hm]
    rfl

/-- Looks up the raw interned name of `fid` in `m` (empty if out of bounds). -/
def funcNameAt (m : ZirModule) (fid : FuncId) : ExportName :=
  match m.funcs[fid]? with
  | none   => .plain ""
  | some f => f.name

/-- Collects all non-empty user-declared names for functions in `order`. -/
def collectUserNames (m : ZirModule) : List FuncId → List ExportName
  | [] => []
  | fid :: rest =>
    let raw := funcNameAt m fid
    if raw.isEmpty then collectUserNames m rest else raw :: collectUserNames m rest

theorem mem_collectUserNames_of_mem (m : ZirModule) (order : List FuncId)
    {fid : FuncId} (hfid : fid ∈ order) (hne : (funcNameAt m fid).isEmpty = false) :
    funcNameAt m fid ∈ collectUserNames m order := by
  induction order with
  | nil => cases hfid
  | cons x xs ih =>
    simp only [collectUserNames]
    cases List.mem_cons.1 hfid with
    | inl heq =>
      subst heq
      simp [hne]
    | inr hmem =>
      split
      · exact ih hmem
      · exact List.mem_cons.2 (Or.inr (ih hmem))

/-- Inner resolution loop for non-entry functions `order[1..]`. -/
def resolveTailNames (m : ZirModule) (userNames : List ExportName) :
    List FuncId → List ExportName → List ExportName
  | [], _ => []
  | fid :: rest, used =>
    let raw := funcNameAt m fid
    let cand :=
      if !raw.isEmpty && !memB raw used then
        raw
      else
        nextSyntheticFnName fid used userNames
    cand :: resolveTailNames m userNames rest (cand :: used)

/-- Full export-name resolver matching `resolve_unique_fn_names` in
    `target_emit_common.zed`. -/
def resolveUniqueFnNames (m : ZirModule) (order : List FuncId)
    (exportName : ExportName) (reserved : List ExportName) : List ExportName :=
  let eNm := effectiveEntryName exportName
  let used0 := eNm :: reserved
  let userNames := used0 ++ collectUserNames m order
  match order with
  | [] => []
  | _ :: rest => eNm :: resolveTailNames m userNames rest used0

theorem resolveTailNames_length (m : ZirModule) (userNames : List ExportName)
    (fids : List FuncId) (used : List ExportName) :
    (resolveTailNames m userNames fids used).length = fids.length := by
  induction fids generalizing used with
  | nil => rfl
  | cons fid rest ih =>
    simp [resolveTailNames, ih]

/-- Theorem (E23-3 Length Preservation): `resolveUniqueFnNames` emits exactly
    one export name per function in `order`. -/
theorem resolveUniqueFnNames_length (m : ZirModule) (order : List FuncId)
    (exportName : ExportName) (reserved : List ExportName) :
    (resolveUniqueFnNames m order exportName reserved).length = order.length := by
  cases order with
  | nil => rfl
  | cons _ rest =>
    simp [resolveUniqueFnNames, resolveTailNames_length]

theorem resolveTailNames_invariants (m : ZirModule) (userNames : List ExportName)
    (fids : List FuncId) (used : List ExportName) :
    let out := resolveTailNames m userNames fids used
    Nodup out ∧
    (∀ nm, nm ∈ out → nm ∉ used) ∧
    (∀ nm, nm ∈ out → nm.isEmpty = false) := by
  induction fids generalizing used with
  | nil =>
    simp only [resolveTailNames]
    refine ⟨Nodup.nil, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ h; cases h
  | cons fid rest ih =>
    simp only [resolveTailNames]
    let raw := funcNameAt m fid
    let cand :=
      if !raw.isEmpty && !memB raw used then raw
      else nextSyntheticFnName fid used userNames
    have hcand : cand ∉ used ∧ cand.isEmpty = false := by
      dsimp only [cand]
      by_cases hcond : (!raw.isEmpty && !memB raw used) = true
      · simp only [hcond, ↓reduceIte]
        have hcond' : (!raw.isEmpty) = true ∧ (!memB raw used) = true := by
          simpa [Bool.and_eq_true] using hcond
        have hne : raw.isEmpty = false := by
          have h1 := hcond'.1
          cases hr : raw.isEmpty with
          | false => rfl
          | true => rw [hr] at h1; cases h1
        have hnu : memB raw used = false := by
          have h2 := hcond'.2
          cases hm : memB raw used with
          | false => rfl
          | true => rw [hm] at h2; cases h2
        exact ⟨(memB_false_iff raw used).1 hnu, hne⟩
      · have hcondF : (!raw.isEmpty && !memB raw used) = false := by
          cases h : (!raw.isEmpty && !memB raw used) with
          | false => rfl
          | true => exact absurd h hcond
        simp only [hcondF, Bool.false_eq_true, ↓reduceIte]
        have ⟨hnu, _, hne⟩ := nextSyntheticFnName_fresh fid used userNames
        exact ⟨hnu, hne⟩
    have ⟨hndRest, hdisjRest, hneRest⟩ := ih (cand :: used)
    refine ⟨?_, ?_, ?_⟩
    · apply Nodup.cons _ hndRest
      intro hmem
      exact hdisjRest cand hmem (List.mem_cons.2 (Or.inl rfl))
    · intro nm hnm
      cases List.mem_cons.1 hnm with
      | inl heq => subst heq; exact hcand.1
      | inr hmem =>
        intro hin
        exact hdisjRest nm hmem (List.mem_cons.2 (Or.inr hin))
    · intro nm hnm
      cases List.mem_cons.1 hnm with
      | inl heq => subst heq; exact hcand.2
      | inr hmem => exact hneRest nm hmem

/-- Theorem (E23-3 Collision-Freedom & Non-Emptiness): `resolveUniqueFnNames`
    ALWAYS produces a duplicate-free list of non-empty export names, with
    `order[0]` receiving `effectiveEntryName exportName`, and every non-entry
    name disjoint from `reserved`. -/
theorem resolveUniqueFnNames_sound (m : ZirModule) (order : List FuncId)
    (exportName : ExportName) (reserved : List ExportName) :
    let out := resolveUniqueFnNames m order exportName reserved
    Nodup out ∧
    (∀ nm, nm ∈ out → nm.isEmpty = false) ∧
    (∀ fid0 rest, order = fid0 :: rest →
      out.head? = some (effectiveEntryName exportName) ∧
      ∀ nm, nm ∈ out.tail → nm ∉ reserved) := by
  cases order with
  | nil =>
    simp only [resolveUniqueFnNames]
    refine ⟨Nodup.nil, ?_, ?_⟩
    · intro _ h; cases h
    · intro _ _ h; cases h
  | cons fid0 rest =>
    simp only [resolveUniqueFnNames]
    let eNm := effectiveEntryName exportName
    let used0 := eNm :: reserved
    let userNames := used0 ++ collectUserNames m (fid0 :: rest)
    have ⟨hndRest, hdisjRest, hneRest⟩ := resolveTailNames_invariants m userNames rest used0
    refine ⟨?_, ?_, ?_⟩
    · apply Nodup.cons _ hndRest
      intro hmem
      exact hdisjRest eNm hmem (List.mem_cons.2 (Or.inl rfl))
    · intro nm hnm
      cases List.mem_cons.1 hnm with
      | inl heq => subst heq; exact effectiveEntryName_nonempty exportName
      | inr hmem => exact hneRest nm hmem
    · intro _ _ heq
      cases heq
      refine ⟨rfl, ?_⟩
      intro nm hnm hin
      exact hdisjRest nm hnm (List.mem_cons.2 (Or.inr hin))

/-- Lemma: if a name `target` is in `userNames`, not yet in `used`, and none of
    the prefix functions `pref` has raw name `target`, then `resolveTailNames`
    over `pref` NEVER emits `target` (no synthetic fallback can steal it!). -/
theorem resolveTailNames_never_steals_user_name (m : ZirModule)
    (userNames : List ExportName) (target : ExportName)
    (htInUser : target ∈ userNames) :
    ∀ pref used, target ∉ used →
      (∀ fid, fid ∈ pref → funcNameAt m fid ≠ target) →
      target ∉ resolveTailNames m userNames pref used := by
  intro pref
  induction pref with
  | nil => intro _ _ _; simp [resolveTailNames]
  | cons fid rest ih =>
    intro used hnotUsed hnoRaw
    simp only [resolveTailNames, List.mem_cons]
    have hrawNe : funcNameAt m fid ≠ target :=
      hnoRaw fid (List.mem_cons.2 (Or.inl rfl))
    let raw := funcNameAt m fid
    let cand :=
      if !raw.isEmpty && !memB raw used then raw
      else nextSyntheticFnName fid used userNames
    have hcandNe : cand ≠ target := by
      dsimp only [cand]
      split
      · exact hrawNe
      · intro heq
        have ⟨_, hnotUser, _⟩ := nextSyntheticFnName_fresh fid used userNames
        rw [heq] at hnotUser
        exact hnotUser htInUser
    intro hmem
    cases hmem with
    | inl heq => exact hcandNe heq.symm
    | inr hrest =>
      have hnotUsed' : target ∉ cand :: used := by
        intro hin
        cases List.mem_cons.1 hin with
        | inl heq => exact hcandNe heq.symm
        | inr hin' => exact hnotUsed hin'
      have hnoRaw' : ∀ fid', fid' ∈ rest → funcNameAt m fid' ≠ target :=
        fun fid' hf' => hnoRaw fid' (List.mem_cons.2 (Or.inr hf'))
      exact ih (cand :: used) hnotUsed' hnoRaw' hrest

/-- Theorem (E23-3 User `zed_fn_<i>` Preservation): if a reachable non-entry
    function `fid` at split `order = fid0 :: (pref ++ fid :: suf)` has a
    non-empty user name `nm` (such as `.zedFn 1` = `"zed_fn_1"`) that is neither
    the entry name nor reserved nor declared by any earlier function in `pref`,
    then `resolveUniqueFnNames` preserves `nm` at exact position `pref.length + 1`! -/
theorem resolveUniqueFnNames_preserves_user_name (m : ZirModule)
    (fid0 fid : FuncId) (pref suf : List FuncId)
    (exportName : ExportName) (reserved : List ExportName)
    (hnmNonempty : (funcNameAt m fid).isEmpty = false)
    (hnotEntry : funcNameAt m fid ≠ effectiveEntryName exportName)
    (hnotReserved : funcNameAt m fid ∉ reserved)
    (hnoEarlier : ∀ pf, pf ∈ pref → funcNameAt m pf ≠ funcNameAt m fid) :
    (resolveUniqueFnNames m (fid0 :: (pref ++ fid :: suf)) exportName reserved)[pref.length + 1]? =
      some (funcNameAt m fid) := by
  let eNm := effectiveEntryName exportName
  let used0 := eNm :: reserved
  let order := fid0 :: (pref ++ fid :: suf)
  let userNames := used0 ++ collectUserNames m order
  have hfidIn : fid ∈ order := by
    simp [order]
  have hnmInUser : funcNameAt m fid ∈ userNames :=
    List.mem_append.2 (Or.inr (mem_collectUserNames_of_mem m order hfidIn hnmNonempty))
  have hnotUsed0 : funcNameAt m fid ∉ used0 := by
    intro hin
    cases List.mem_cons.1 hin with
    | inl heq => exact hnotEntry heq
    | inr hres => exact hnotReserved hres
  have hstep : ∀ p u,
      funcNameAt m fid ∉ u →
      (∀ pf, pf ∈ p → funcNameAt m pf ≠ funcNameAt m fid) →
      (resolveTailNames m userNames (p ++ fid :: suf) u)[p.length]? = some (funcNameAt m fid) := by
    intro p
    induction p with
    | nil =>
      intro u hnu _
      simp only [List.nil_append, List.length_nil, resolveTailNames, List.getElem?_cons_zero]
      have hnb : memB (funcNameAt m fid) u = false := (memB_false_iff _ _).2 hnu
      simp [hnmNonempty, hnb]
    | cons pf rest ih =>
      intro u hnu hnoE
      simp only [List.cons_append, List.length_cons, resolveTailNames, List.getElem?_cons_succ]
      let raw := funcNameAt m pf
      let cand :=
        if !raw.isEmpty && !memB raw u then raw
        else nextSyntheticFnName pf u userNames
      have hcandNe : cand ≠ funcNameAt m fid := by
        dsimp only [cand]
        split
        · exact hnoE pf (List.mem_cons.2 (Or.inl rfl))
        · intro heq
          have ⟨_, hnotU, _⟩ := nextSyntheticFnName_fresh pf u userNames
          rw [heq] at hnotU
          exact hnotU hnmInUser
      have hnu' : funcNameAt m fid ∉ cand :: u := by
        intro hin
        cases List.mem_cons.1 hin with
        | inl heq => exact hcandNe heq.symm
        | inr hin' => exact hnu hin'
      exact ih (cand :: u) hnu' (fun q hq => hnoE q (List.mem_cons.2 (Or.inr hq)))
  simp only [resolveUniqueFnNames, List.getElem?_cons_succ]
  exact hstep pref used0 hnotUsed0 hnoEarlier

/-- Pre-E23 buggy synthetic name allocator that only checks `used` and ignores
    upcoming `userNames`, allowing anonymous functions to steal `"zed_fn_<i>"`. -/
def nextSyntheticBuggy (baseId : Nat) (used : List ExportName) : ExportName :=
  nextSyntheticAux baseId 0 (used.length + 1) used

def resolveTailNamesBuggy (m : ZirModule) :
    List FuncId → List ExportName → List ExportName
  | [], _ => []
  | fid :: rest, used =>
    let raw := funcNameAt m fid
    let cand :=
      if !raw.isEmpty && !memB raw used then raw
      else nextSyntheticBuggy fid used
    cand :: resolveTailNamesBuggy m rest (cand :: used)

def resolveNamesBuggy (m : ZirModule) (order : List FuncId)
    (exportName : ExportName) (reserved : List ExportName) : List ExportName :=
  let eNm := effectiveEntryName exportName
  let used0 := eNm :: reserved
  match order with
  | [] => []
  | _ :: rest => eNm :: resolveTailNamesBuggy m rest used0

/-! ## 4. Pillar 3 (E23-4): WASI Preview 1 Container Import Auditing -/

/-- WebAssembly core value types matching `WASM_VAL` in `wasm_full/consts.zed`. -/
inductive WasmValType where
  | i32
  | i64
  | f32
  | f64
  deriving DecidableEq, Repr

/-- Core WebAssembly function type (`0x60 params results`). -/
structure WasmFuncType where
  params  : List WasmValType
  results : List WasmValType
  deriving DecidableEq, Repr

/-- Canonical WASI Preview 1 host imports matching `WasiP1Import` in `wasip1.zed`. -/
inductive WasiP1Import where
  | fdWrite
  | argsSizesGet
  | argsGet
  | clockTimeGet
  | randomGet
  | procExit
  deriving DecidableEq, Repr

/-- Canonical WASI Preview 1 import module name (`"wasi_snapshot_preview1"`). -/
def wasip1ModuleName : String := "wasi_snapshot_preview1"

/-- Canonical WASI Preview 1 import field name matching `wasip1_import_name`. -/
def wasip1ImportName : WasiP1Import → String
  | .fdWrite      => "fd_write"
  | .argsSizesGet => "args_sizes_get"
  | .argsGet      => "args_get"
  | .clockTimeGet => "clock_time_get"
  | .randomGet    => "random_get"
  | .procExit     => "proc_exit"

/-- Canonical WASI Preview 1 function signature matching `wasip1_import_params`
    and `wasip1_import_results` in `wasip1.zed`. -/
def wasip1ImportSig : WasiP1Import → WasmFuncType
  | .fdWrite      => { params := [.i32, .i32, .i32, .i32], results := [.i32] }
  | .argsSizesGet => { params := [.i32, .i32], results := [.i32] }
  | .argsGet      => { params := [.i32, .i32], results := [.i32] }
  | .clockTimeGet => { params := [.i32, .i64, .i32], results := [.i32] }
  | .randomGet    => { params := [.i32, .i32], results := [.i32] }
  | .procExit     => { params := [.i32], results := [] }

/-- Lookup of a WASI Preview 1 field name matching `lookup_wasip1_field_slice`. -/
def lookupWasiP1Field (field : String) : Option WasiP1Import :=
  if field = "fd_write" then some .fdWrite
  else if field = "args_sizes_get" then some .argsSizesGet
  else if field = "args_get" then some .argsGet
  else if field = "clock_time_get" then some .clockTimeGet
  else if field = "random_get" then some .randomGet
  else if field = "proc_exit" then some .procExit
  else none

/-- Bijection between `WasiP1Import` and canonical WASI Preview 1 field names. -/
theorem lookupWasiP1Field_roundtrip (imp : WasiP1Import) :
    lookupWasiP1Field (wasip1ImportName imp) = some imp := by
  cases imp <;> rfl

theorem lookupWasiP1Field_some_iff (field : String) (imp : WasiP1Import) :
    lookupWasiP1Field field = some imp ↔ field = wasip1ImportName imp := by
  cases imp <;> simp [lookupWasiP1Field, wasip1ImportName] <;> grind

/-- WebAssembly external import descriptor kind matching `WASM_EXT`. -/
inductive WasmImportKind where
  | func (typeIdx : Nat)
  | table
  | mem
  | global
  deriving DecidableEq, Repr

/-- Single entry in a WebAssembly Import section (`sid = 2`). -/
structure WasmImportEntry where
  modName   : String
  fieldName : String
  kind      : WasmImportKind
  deriving DecidableEq, Repr

/-- WebAssembly export descriptor kind. -/
inductive WasmExportKind where
  | func
  | mem
  | table
  | global
  deriving DecidableEq, Repr

/-- Single entry in a WebAssembly Export section (`sid = 7`). -/
structure WasmExportEntry where
  name : String
  kind : WasmExportKind
  deriving DecidableEq, Repr

/-- Decoded WebAssembly core module container image for auditing. -/
structure WasmModuleImage where
  coreValid : Bool
  types     : List WasmFuncType
  imports   : List WasmImportEntry
  memCount  : Nat
  exports   : List WasmExportEntry
  deriving DecidableEq, Repr

/-- Fail-closed WASI Preview 1 audit result. -/
inductive WasiP1AuditResult where
  | ok
  | errCoreInvalid
  | errMissingMemory
  | errUnknownImport
  | errBadSignature
  | errMissingStartOrMemory
  deriving DecidableEq, Repr

/-- Validates a single import entry against WASI Preview 1 rules matching
    `check_wasip1_import_section` in `wasip1.zed`. -/
def checkWasiImportEntry (types : List WasmFuncType) (e : WasmImportEntry) : WasiP1AuditResult :=
  if e.modName = wasip1ModuleName then
    match e.kind with
    | .func tidx =>
      match lookupWasiP1Field e.fieldName with
      | none => .errUnknownImport
      | some imp =>
        if types[tidx]? = some (wasip1ImportSig imp) then
          .ok
        else
          .errBadSignature
    | _ => .errBadSignature
  else
    .ok

/-- Scans the entire Import section fail-closed. -/
def checkWasiImportSection (types : List WasmFuncType) :
    List WasmImportEntry → WasiP1AuditResult
  | [] => .ok
  | e :: rest =>
    match checkWasiImportEntry types e with
    | .ok => checkWasiImportSection types rest
    | err => err

/-- Checks that `validate_wasip1_module` passes (core valid, `memCount ≥ 1`,
    and every `wasi_snapshot_preview1` import matches its canonical ABI). -/
def validateWasiP1Module (img : WasmModuleImage) : WasiP1AuditResult :=
  if !img.coreValid then
    .errCoreInvalid
  else if img.memCount < 1 then
    .errMissingMemory
  else
    checkWasiImportSection img.types img.imports

/-- Checks for required WASI Preview 1 command exports (`_start` func and
    `memory` mem), matching `wasi_has_start_and_memory_exports`. -/
def hasExport (exports : List WasmExportEntry) (nm : String) (k : WasmExportKind) : Bool :=
  exports.any (fun e => decide (e.name = nm ∧ e.kind = k))

def wasiHasStartAndMemoryExports (img : WasmModuleImage) : Bool :=
  hasExport img.exports "_start" .func && hasExport img.exports "memory" .mem

/-- Core Wasm audit matching `audit_wasm_core` in `target_container_audit.zed`. -/
def auditWasmCore (img : WasmModuleImage) : WasiP1AuditResult :=
  if img.coreValid then .ok else .errCoreInvalid

/-- Strict WASI Preview 1 command binary audit matching `audit_wasi_p1` in
    `target_container_audit.zed`. -/
def auditWasiP1 (img : WasmModuleImage) : WasiP1AuditResult :=
  match validateWasiP1Module img with
  | .ok =>
    if wasiHasStartAndMemoryExports img then .ok else .errMissingStartOrMemory
  | err => err

/-- Declarative semantic predicate for a valid WASI Preview 1 import entry. -/
def ValidWasiImportEntry (types : List WasmFuncType) (e : WasmImportEntry) : Prop :=
  e.modName = wasip1ModuleName →
    ∃ tidx imp,
      e.kind = .func tidx ∧
      lookupWasiP1Field e.fieldName = some imp ∧
      types[tidx]? = some (wasip1ImportSig imp)

theorem checkWasiImportEntry_ok_iff (types : List WasmFuncType) (e : WasmImportEntry) :
    checkWasiImportEntry types e = .ok ↔ ValidWasiImportEntry types e := by
  simp only [checkWasiImportEntry, ValidWasiImportEntry]
  by_cases hmod : e.modName = wasip1ModuleName
  · simp only [hmod, ↓reduceIte, forall_const]
    cases hk : e.kind with
    | func tidx =>
      cases hfld : lookupWasiP1Field e.fieldName with
      | none =>
        simp
      | some imp =>
        simp only [Option.some.injEq]
        by_cases hsig : types[tidx]? = some (wasip1ImportSig imp)
        · simp [hsig]
        · simp only [hsig, ↓reduceIte, reduceCtorEq, false_iff]
          rintro ⟨t', imp', ⟨rfl⟩, ⟨rfl⟩, hts⟩
          exact hsig hts
    | table => simp
    | mem => simp
    | global => simp
  · simp [hmod]

theorem checkWasiImportSection_ok_iff (types : List WasmFuncType)
    (imports : List WasmImportEntry) :
    checkWasiImportSection types imports = .ok ↔
      ∀ e, e ∈ imports → ValidWasiImportEntry types e := by
  induction imports with
  | nil => simp [checkWasiImportSection]
  | cons e rest ih =>
    simp only [checkWasiImportSection]
    cases hc : checkWasiImportEntry types e with
    | ok =>
      rw [ih]
      have hv : ValidWasiImportEntry types e := (checkWasiImportEntry_ok_iff types e).1 hc
      constructor
      · intro hrest x hx
        cases List.mem_cons.1 hx with
        | inl heq => subst heq; exact hv
        | inr hmem => exact hrest x hmem
      · intro hall x hx
        exact hall x (List.mem_cons.2 (Or.inr hx))
    | errCoreInvalid | errMissingMemory | errUnknownImport | errBadSignature | errMissingStartOrMemory =>
      constructor
      · intro h; cases h
      · intro hall
        have hv := hall e (List.mem_cons.2 (Or.inl rfl))
        have hok := (checkWasiImportEntry_ok_iff types e).2 hv
        rw [hc] at hok
        cases hok

/-- Theorem (E23-4 Exact WASI Preview 1 Audit Soundness & Completeness):
    `auditWasiP1 img = .ok` holds iff `img` is core-valid, declares linear
    memory (`memCount ≥ 1`), every `wasi_snapshot_preview1` import is a known
    canonical WASI function with exact ABI signature, and exports include both
    `_start` (func) and `memory` (mem). -/
theorem auditWasiP1_ok_iff (img : WasmModuleImage) :
    auditWasiP1 img = .ok ↔
      img.coreValid = true ∧
      1 ≤ img.memCount ∧
      (∀ e, e ∈ img.imports → ValidWasiImportEntry img.types e) ∧
      hasExport img.exports "_start" .func = true ∧
      hasExport img.exports "memory" .mem = true := by
  simp only [auditWasiP1, validateWasiP1Module, wasiHasStartAndMemoryExports]
  cases hc : img.coreValid with
  | false =>
    simp
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte, true_and]
    by_cases hmem : img.memCount < 1
    · simp only [hmem, ↓reduceIte, reduceCtorEq, false_iff]
      intro ⟨hge, _⟩
      omega
    · have hge : 1 ≤ img.memCount := Nat.le_of_not_lt hmem
      simp only [hmem, ↓reduceIte, hge, true_and]
      cases hi : checkWasiImportSection img.types img.imports with
      | ok =>
        dsimp only
        have himports := (checkWasiImportSection_ok_iff img.types img.imports).1 hi
        by_cases hs : hasExport img.exports "_start" .func = true
        · by_cases hm : hasExport img.exports "memory" .mem = true
          · simp [hs, hm]
            exact himports
          · simp [hs, hm]
        · simp [hs]
      | errCoreInvalid | errMissingMemory | errUnknownImport | errBadSignature | errMissingStartOrMemory =>
        constructor
        · intro h; cases h
        · intro ⟨hall, _⟩
          have hok := (checkWasiImportSection_ok_iff img.types img.imports).2 hall
          rw [hi] at hok
          cases hok

/-- Corollary: `auditWasiP1` is strictly stronger than `auditWasmCore`. -/
theorem auditWasiP1_implies_auditWasmCore (img : WasmModuleImage)
    (h : auditWasiP1 img = .ok) : auditWasmCore img = .ok := by
  have ⟨hc, _⟩ := (auditWasiP1_ok_iff img).1 h
  simp [auditWasmCore, hc]

/-- Corollary: any unknown `wasi_snapshot_preview1` function import fails closed. -/
theorem auditWasiP1_rejects_unknown_import (img : WasmModuleImage)
    (e : WasmImportEntry) (he : e ∈ img.imports)
    (hmod : e.modName = wasip1ModuleName)
    (hunk : lookupWasiP1Field e.fieldName = none) :
    auditWasiP1 img ≠ .ok := by
  intro hok
  have ⟨_, _, hall, _⟩ := (auditWasiP1_ok_iff img).1 hok
  rcases hall e he hmod with ⟨_, imp, _, hfld, _⟩
  rw [hunk] at hfld
  cases hfld

/-- Corollary: any `wasi_snapshot_preview1` import with a mismatched signature
    fails closed. -/
theorem auditWasiP1_rejects_bad_signature (img : WasmModuleImage)
    (e : WasmImportEntry) (he : e ∈ img.imports)
    (hmod : e.modName = wasip1ModuleName) (tidx : Nat) (imp : WasiP1Import)
    (hk : e.kind = .func tidx) (hfld : lookupWasiP1Field e.fieldName = some imp)
    (hbad : img.types[tidx]? ≠ some (wasip1ImportSig imp)) :
    auditWasiP1 img ≠ .ok := by
  intro hok
  have ⟨_, _, hall, _⟩ := (auditWasiP1_ok_iff img).1 hok
  rcases hall e he hmod with ⟨t', imp', hk', hfld', hsig⟩
  rw [hk] at hk'
  cases hk'
  rw [hfld] at hfld'
  cases hfld'
  exact hbad hsig

/-- Corollary: any non-function import from `wasi_snapshot_preview1` fails closed. -/
theorem auditWasiP1_rejects_non_func_import (img : WasmModuleImage)
    (e : WasmImportEntry) (he : e ∈ img.imports)
    (hmod : e.modName = wasip1ModuleName)
    (hnonfunc : ∀ tidx, e.kind ≠ .func tidx) :
    auditWasiP1 img ≠ .ok := by
  intro hok
  have ⟨_, _, hall, _⟩ := (auditWasiP1_ok_iff img).1 hok
  rcases hall e he hmod with ⟨tidx, _, hk, _⟩
  exact hnonfunc tidx hk

/-- Target family for container byte verification (`target_container_audit.zed`). -/
inductive WasmTarget where
  | wasm32Wasi
  | wasm32Standalone
  | unsupported
  deriving DecidableEq, Repr

/-- Container verification error matching `TargetDispatchError` in E23-4. -/
inductive TargetDispatchError where
  | verifyFailed (reason : WasiP1AuditResult)
  | linkFailed (reason : WasiP1AuditResult)
  | unsupportedCombination
  | targetUnavailable (msg : String)
  | lowerFailed (msg : String)
  deriving DecidableEq, Repr

/-- Decidable container verification outcome (`#ok | #err(TargetDispatchError)`). -/
inductive AuditOutcome where
  | ok
  | err (e : TargetDispatchError)
  deriving DecidableEq, Repr

/-- Models `verify_container_bytes` for Wasm targets in `target_container_audit.zed`. -/
def verifyContainerBytes (t : WasmTarget) (obj linked : WasmModuleImage) : AuditOutcome :=
  match t with
  | .wasm32Wasi =>
    match auditWasiP1 obj with
    | .ok =>
      match auditWasiP1 linked with
      | .ok => .ok
      | err => .err (.verifyFailed err)
    | err => .err (.verifyFailed err)
  | .wasm32Standalone =>
    match auditWasmCore obj with
    | .ok =>
      match auditWasmCore linked with
      | .ok => .ok
      | err => .err (.verifyFailed err)
    | err => .err (.verifyFailed err)
  | .unsupported => .err .unsupportedCombination

/-- Theorem (E23-4 Container Verification Soundness): `#wasm32Wasi` container
    verification succeeds iff BOTH `obj` and `linked` pass strict `auditWasiP1`. -/
theorem verifyContainerBytes_wasi_ok_iff (obj linked : WasmModuleImage) :
    verifyContainerBytes .wasm32Wasi obj linked = .ok ↔
      auditWasiP1 obj = .ok ∧ auditWasiP1 linked = .ok := by
  simp only [verifyContainerBytes]
  cases ho : auditWasiP1 obj <;> cases hl : auditWasiP1 linked <;> simp

/-- Constructive prefix check on `List Char` for kernel-reducible `decide`. -/
def listStartsWith {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, s :: ss => if p = s then listStartsWith ps ss else false

/-- TargetBlocker ASCII prefix bytes (`"TargetBlocker:"`). -/
def targetBlockerPrefix : List Char :=
  ['T', 'a', 'r', 'g', 'e', 't', 'B', 'l', 'o', 'c', 'k', 'e', 'r', ':']

/-- Models `is_target_blocker_msg` and `#hdlFull`/`#mcuFull` error routing in
    E23-4 (`target_emit_common.zed` + `target_dispatch.zed`). -/
def isTargetBlockerMsg (msg : List Char) : Bool :=
  listStartsWith targetBlockerPrefix msg

def classifyTargetError (msg : List Char) : TargetDispatchError :=
  if isTargetBlockerMsg msg then .targetUnavailable (String.ofList msg) else .lowerFailed (String.ofList msg)

theorem classifyTargetError_blocker (msg : List Char) (h : isTargetBlockerMsg msg = true) :
    classifyTargetError msg = .targetUnavailable (String.ofList msg) := by
  simp [classifyTargetError, h]

theorem classifyTargetError_lower (msg : List Char) (h : isTargetBlockerMsg msg = false) :
    classifyTargetError msg = .lowerFailed (String.ofList msg) := by
  simp [classifyTargetError, h]

/-! ## 5. End-to-End E23 Composition: Reachability + Export Naming + WASI Audit -/

/-- Canonical reserved WASI command export names. -/
def wasiReservedExports : List ExportName :=
  [.plain "_start", .plain "memory"]

/-- Synthesized WASI Preview 1 module image built from E23 reachability +
    collision-free export names, importing only canonical
    `wasi_snapshot_preview1.proc_exit` and exporting `_start`, `memory`, plus
    all reachable function export names. -/
def synthesizeWasiImage (exportNames : List ExportName) : WasmModuleImage :=
  { coreValid := true
    types := [wasip1ImportSig .procExit]
    imports := [{ modName := wasip1ModuleName, fieldName := "proc_exit", kind := .func 0 }]
    memCount := 1
    exports :=
      { name := "_start", kind := .func } ::
      { name := "memory", kind := .mem } ::
      exportNames.map (fun nm => { name := nm.render, kind := .func }) }

/-- Complete E23 WASI build-and-audit pipeline combining:
    1. Reachability filtering & lowering (`lowerReachableModule`),
    2. Collision-free `zed_fn_<i>` export naming (`resolveUniqueFnNames`), and
    3. Strict WASI Preview 1 container auditing (`verifyContainerBytes .wasm32Wasi`). -/
def e23BuildAndAuditWasi (m : ZirModule) (entryFid : FuncId) (exportName : ExportName) :
    Option (ReachablePlan × List ExportName × WasmModuleImage) :=
  match lowerReachableModule m entryFid with
  | none => none
  | some (plan, _) =>
    let names := resolveUniqueFnNames m plan.order exportName wasiReservedExports
    let img := synthesizeWasiImage names
    match verifyContainerBytes .wasm32Wasi img img with
    | .ok => some (plan, names, img)
    | .err _ => none

theorem synthesizeWasiImage_passes_audit (exportNames : List ExportName) :
    auditWasiP1 (synthesizeWasiImage exportNames) = .ok := by
  apply (auditWasiP1_ok_iff (synthesizeWasiImage exportNames)).2
  refine ⟨rfl, Nat.le_refl 1, ?_, rfl, rfl⟩
  intro e he _
  cases he with
  | head => exact ⟨0, .procExit, rfl, rfl, rfl⟩
  | tail _ h0 => cases h0

/-- MASTER E23 SOUNDNESS THEOREM:
    For any ZIR module `m` with a valid entry `entryFid` whose reachable
    functions are all lowerable (regardless of arbitrary unreachable dead code
    containing `#eq` or out-of-bounds `I64_MAX + 99` constants), the end-to-end
    E23 pipeline `e23BuildAndAuditWasi` succeeds and guarantees:
    1. `plan.order` is root-first, duplicate-free, and exact wrt `Reachable`,
    2. `names` has exact length `plan.order.length`, is duplicate-free, has no
       empty names, assigns `effectiveEntryName exportName` to `entryFid`, and
       keeps every non-entry export disjoint from `_start` and `memory`,
    3. The emitted WASI Preview 1 container image passes strict
       `verifyContainerBytes .wasm32Wasi` (and therefore `auditWasiP1` and
       `auditWasmCore`). -/
theorem e23_master_soundness (m : ZirModule) (entryFid : FuncId) (exportName : ExportName)
    (hv : validFid m entryFid = true)
    (hreachOk : ∀ fid f, Reachable m entryFid fid → m.funcs[fid]? = some f →
      funcLowerable m f = true) :
    ∃ plan names img,
      e23BuildAndAuditWasi m entryFid exportName = some (plan, names, img) ∧
      plan.order[0]? = some entryFid ∧
      Nodup plan.order ∧
      (∀ fid, fid ∈ plan.order ↔ Reachable m entryFid fid) ∧
      names.length = plan.order.length ∧
      Nodup names ∧
      (∀ nm, nm ∈ names → nm.isEmpty = false) ∧
      (∀ nm, nm ∈ names.tail → nm ∉ wasiReservedExports) ∧
      verifyContainerBytes .wasm32Wasi img img = .ok ∧
      auditWasiP1 img = .ok := by
  have ⟨plan, bodies, hlow, _⟩ :=
    lowerReachableModule_succeeds_ignoring_dead_code m entryFid hv hreachOk
  have ⟨plan', hcomp, hroot, _, hndPlan, _, hspec⟩ :=
    computeReachableFuncs_spec m entryFid hv
  have hplanEq : plan = plan' := by
    simp only [lowerReachableModule, hcomp] at hlow
    cases hbm : plan'.order.mapM (lowerReachableFunc m plan') with
    | none => rw [hbm] at hlow; cases hlow
    | some bs =>
      rw [hbm] at hlow
      have := Option.some.inj hlow
      exact (Prod.mk.inj this).1.symm
  subst hplanEq
  let names := resolveUniqueFnNames m plan.order exportName wasiReservedExports
  let img := synthesizeWasiImage names
  have haudit : auditWasiP1 img = .ok := synthesizeWasiImage_passes_audit names
  have hcont : verifyContainerBytes .wasm32Wasi img img = .ok :=
    (verifyContainerBytes_wasi_ok_iff img img).2 ⟨haudit, haudit⟩
  have ⟨hndNames, hneNames, htail⟩ :=
    resolveUniqueFnNames_sound m plan.order exportName wasiReservedExports
  have htailDisj : ∀ nm, nm ∈ names.tail → nm ∉ wasiReservedExports := by
    cases hord : plan.order with
    | nil => rw [hord] at hroot; cases hroot
    | cons fid0 rest => exact (htail fid0 rest hord).2
  refine ⟨plan, names, img, ?_, hroot, hndPlan, hspec,
    resolveUniqueFnNames_length m plan.order exportName wasiReservedExports,
    hndNames, hneNames, htailDisj, hcont, haudit⟩
  simp [e23BuildAndAuditWasi, hlow, names, img, hcont]

/-! ## 6. Executable `decide` Witnesses and Pre-E23 Bug Refutations -/

/-- Sample module matching `test_e23_reachability_filtering` (E23-2):
    - `fid 0`: unreachable `dead_bad` with `I64_MAX + 99` and `#eq`
    - `fid 1`: reachable `helper`
    - `fid 2`: entry `main` calling `helper` -/
def sampleModE23_2 : ZirModule :=
  { funcs := [
      { name := .plain "dead_bad", ops := [.constI64 (I64_MAX + 99), .unsupportedEq, .ret] },
      { name := .plain "helper",   ops := [.add, .ret] },
      { name := .plain "main",     ops := [.constI64 40, .constI64 2, .callDirect 1, .ret] }
    ] }

/-- Positive Witness 1 (E23-2 Reachability Filtering):
    `computeReachableFuncs` visits `[2, 1]` (skipping `dead_bad` at `fid 0`),
    remaps `callDirect 1` → `callDirect 1` cleanly, and `e23BuildAndAuditWasi`
    succeeds with exports `[main, helper]`. -/
theorem witness_e23_2_reachability_ignores_dead_bad :
    (computeReachableFuncs sampleModE23_2 2).map (fun p => p.order) = some [2, 1] ∧
    (e23BuildAndAuditWasi sampleModE23_2 2 (.plain "main")).map (fun r => r.2.1) =
      some [.plain "main", .plain "helper"] := by
  decide

/-- Sample module matching `test_e23_export_name_collision_guard` (E23-3):
    - `fid 0`: entry `main` calling `fid 1`, `fid 2`, `fid 3`
    - `fid 1`: anonymous (`""`)
    - `fid 2`: user-declared `"zed_fn_1"`
    - `fid 3`: duplicate `"main"` -/
def sampleModE23_3 : ZirModule :=
  { funcs := [
      { name := .plain "main", ops := [.callDirect 1, .callDirect 2, .callDirect 3, .ret] },
      { name := .plain "",     ops := [.constI64 1, .ret] },
      { name := .zedFn 1,      ops := [.constI64 2, .ret] },
      { name := .plain "main", ops := [.constI64 3, .ret] }
    ] }

/-- Positive Witness 2 (E23-3 Collision-Free Export Allocation):
    Anonymous `fid 1` skips `"zed_fn_1"` (claimed by `fid 2`) and receives
    `"zed_fn_2"`, `fid 2` keeps its user-declared `"zed_fn_1"`, and duplicate
    `"main"` (`fid 3`) receives `"zed_fn_3"` — all 4 names distinct. -/
theorem witness_e23_3_collision_free_user_zed_fn_1 :
    resolveUniqueFnNames sampleModE23_3 [0, 1, 2, 3] (.plain "main") wasiReservedExports =
      [.plain "main", .zedFn 2, .zedFn 1, .zedFn 3] := by
  decide

/-- Counterexample 1 (Pre-E23 Buggy Synthetic Allocator Steals User Name):
    Without `userNames` lookahead, anonymous `fid 1` steals `"zed_fn_1"`,
    forcing user-declared `"zed_fn_1"` (`fid 2`) to be renamed to `"zed_fn_2"`. -/
theorem refutation_pre_e23_buggy_allocator_steals_zed_fn_1 :
    resolveNamesBuggy sampleModE23_3 [0, 1, 2, 3] (.plain "main") wasiReservedExports =
      [.plain "main", .zedFn 1, .zedFn 2, .zedFn 3] := by
  decide

/-- Sample core-valid standalone Wasm image (no `_start` export) vs valid WASI
    Preview 1 image vs malicious/corrupt WASI images (E23-4). -/
def sampleStandaloneCoreImg : WasmModuleImage :=
  { coreValid := true
    types := []
    imports := []
    memCount := 1
    exports := [{ name := "memory", kind := .mem }, { name := "main", kind := .func }] }

def sampleValidWasiImg : WasmModuleImage :=
  synthesizeWasiImage [.plain "main"]

def sampleUnknownWasiImportImg : WasmModuleImage :=
  { coreValid := true
    types := [{ params := [.i32], results := [.i32] }]
    imports := [{ modName := wasip1ModuleName, fieldName := "evil_host_call", kind := .func 0 }]
    memCount := 1
    exports := [{ name := "_start", kind := .func }, { name := "memory", kind := .mem }] }

def sampleBadSigWasiImg : WasmModuleImage :=
  { coreValid := true
    types := [{ params := [.i64], results := [.i32] }]
    imports := [{ modName := wasip1ModuleName, fieldName := "proc_exit", kind := .func 0 }]
    memCount := 1
    exports := [{ name := "_start", kind := .func }, { name := "memory", kind := .mem }] }

/-- Positive Witness 3 & Counterexample 2 (E23-4 Strict WASI Container Audit):
    1. Standalone core image passes `.wasm32Standalone` but FAILS `.wasm32Wasi`
       with `.errMissingStartOrMemory`.
    2. Valid WASI image passes `.wasm32Wasi`.
    3. Unknown WASI import fails closed with `.errUnknownImport`.
    4. Wrong `proc_exit` signature fails closed with `.errBadSignature`. -/
theorem witness_and_refutation_e23_4_wasi_container_audit :
    verifyContainerBytes .wasm32Standalone sampleStandaloneCoreImg sampleStandaloneCoreImg = .ok ∧
    verifyContainerBytes .wasm32Wasi sampleStandaloneCoreImg sampleStandaloneCoreImg =
      .err (.verifyFailed .errMissingStartOrMemory) ∧
    verifyContainerBytes .wasm32Wasi sampleValidWasiImg sampleValidWasiImg = .ok ∧
    verifyContainerBytes .wasm32Wasi sampleUnknownWasiImportImg sampleUnknownWasiImportImg =
      .err (.verifyFailed .errUnknownImport) ∧
    verifyContainerBytes .wasm32Wasi sampleBadSigWasiImg sampleBadSigWasiImg =
      .err (.verifyFailed .errBadSignature) := by
  decide

/-- Positive Witness 4 (E23-4 TargetBlocker vs LowerFailed Routing):
    `"TargetBlocker: ..."` routes to `.targetUnavailable`, while non-blocker
    lowering errors route to `.lowerFailed`. -/
theorem witness_e23_4_target_blocker_routing :
    isTargetBlockerMsg (targetBlockerPrefix ++ [' ', 'H', 'D', 'L']) = true ∧
    isTargetBlockerMsg ['i', 'n', 'v', 'a', 'l', 'i', 'd'] = false ∧
    classifyTargetError (targetBlockerPrefix ++ [' ', 'H', 'D', 'L']) =
      .targetUnavailable (String.ofList (targetBlockerPrefix ++ [' ', 'H', 'D', 'L'])) ∧
    classifyTargetError ['i', 'n', 'v', 'a', 'l', 'i', 'd'] =
      .lowerFailed (String.ofList ['i', 'n', 'v', 'a', 'l', 'i', 'd']) := by
  decide

end ZedVerify.Stage1E23ReachableExportWasiAuditSound
