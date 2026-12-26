/-
  Stage 1 — CLAUDE_AUDIT E23 Formal Verification:
  Entry-Point Call-Graph Reachability Filtering, Collision-Free Export Naming,
  and WASI Preview 1 Container Audit Soundness.

  Models & Formally Verifies (`zed/selfhost/zedc_full/target_emit_common.zed`,
  `zed/selfhost/zedc_full/target_container_audit.zed`):
  1. Entry-point call-graph reachability filtering (`compute_reachable_funcs`):
     - Signed 64-bit bounds `[I64_MIN, I64_MAX]` and lowerability of ZIR expressions.
     - Concrete inductive ZIR AST, direct-call graph, and operational evaluator.
     - Executable BFS worklist reachability with compacted `id_map` bijection.
     - Soundness (every selected function is transitively reachable from entry),
       completeness (every transitively reachable function is selected),
       duplicate-freedom, bounds preservation, lowerability isolation (ignoring
       unreachable functions with unsupported ops or OOB constants), and exact
       entry-point evaluation semantic preservation.
  2. Collision-free export naming (`resolve_unique_fn_names`, `next_synthetic_fn_name`):
     - Total, pigeonhole-verified synthetic `zed_fn_<i>` generation avoiding both
       already-used names and all user-declared names.
     - Exact length, entry-name assignment (`export_name` or `"main"`), non-emptiness,
       pairwise distinctness (`Nodup`), reserved-name avoidance, and preservation of
       distinct user-declared names (including user functions named `"zed_fn_<i>"`).
  3. WASI Preview 1 container audit & TargetBlocker classification (`audit_wasi_p1`,
     `audit_wasm_core`, `verify_container_bytes`, `is_target_blocker_msg`):
     - Strict WASI P1 requirement (`validate_wasip1_module` + `_start` func export +
       `memory` memory export) for both object and linked containers with no weak
       fallthrough to core Wasm validation.
     - Fail-closed rejection of unsupported targets and exact `TargetBlocker:` prefix
       routing between `targetUnavailable` and `lowerFailed`.
  4. End-to-end E23 pipeline composition theorem and executable counterexample /
     refutation witnesses checked by `decide`.

  Standalone zero-trust Lean 4.36 proof (zero imports, zero `sorry`, zero `axiom`,
  zero `Classical.choice`, zero `native_decide`, zero `partial`).
-/

namespace ZedVerify.Stage1E23ReachabilityWasiAuditSound

/-! ============================================================================
    PART 0: CONSTRUCTIVE LIST & PIGEONHOLE UTILITIES
    ============================================================================ -/

/-- Removes the first occurrence of `x` from `xs`. -/
def listEraseOne {α : Type} [DecidableEq α] (x : α) : List α → List α
  | [] => []
  | y :: ys => if x = y then ys else y :: listEraseOne x ys

theorem mem_listEraseOne_of_ne {α : Type} [DecidableEq α] {x y : α} {xs : List α}
    (hy : y ∈ xs) (hne : y ≠ x) : y ∈ listEraseOne x xs := by
  induction xs with
  | nil => cases hy
  | cons z zs ih =>
    simp only [listEraseOne]
    by_cases hxz : x = z
    · subst hxz
      simp only [↓reduceIte]
      cases hy with
      | head => exact absurd rfl hne
      | tail _ hmem => exact hmem
    · simp only [hxz, ↓reduceIte]
      cases hy with
      | head => exact List.Mem.head _
      | tail _ hmem => exact List.Mem.tail _ (ih hmem)

theorem length_listEraseOne_of_mem {α : Type} [DecidableEq α] {x : α} {xs : List α}
    (hx : x ∈ xs) : (listEraseOne x xs).length + 1 = xs.length := by
  induction xs with
  | nil => cases hx
  | cons z zs ih =>
    simp only [listEraseOne]
    by_cases hxz : x = z
    · simp [hxz]
    · simp only [hxz, ↓reduceIte, List.length_cons]
      cases hx with
      | head => exact absurd rfl hxz
      | tail _ hmem =>
        have h := ih hmem
        omega

/-- Constructive finite pigeonhole bound: a duplicate-free list contained in `ys`
    has length at most `ys.length`. -/
theorem nodup_length_le_of_subset {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), xs.Nodup → (∀ x, x ∈ xs → x ∈ ys) → xs.length ≤ ys.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, ys, hnd, hsub => by
    have hx_not_mem : x ∉ xs := (List.nodup_cons.mp hnd).1
    have hxs_nd : xs.Nodup := (List.nodup_cons.mp hnd).2
    have hx_ys : x ∈ ys := hsub x (List.Mem.head _)
    have hsub' : ∀ y, y ∈ xs → y ∈ listEraseOne x ys := by
      intro y hy
      have hne : y ≠ x := fun heq => hx_not_mem (heq ▸ hy)
      exact mem_listEraseOne_of_ne (hsub y (List.Mem.tail _ hy)) hne
    have ih := nodup_length_le_of_subset xs (listEraseOne x ys) hxs_nd hsub'
    have hlen := length_listEraseOne_of_mem hx_ys
    simp only [List.length_cons]
    omega

/-- Any `Nodup` list of natural numbers all strictly less than `bound` has length `≤ bound`. -/
theorem nodup_lt_length_le (xs : List Nat) (bound : Nat)
    (hnd : xs.Nodup) (hb : ∀ x, x ∈ xs → x < bound) : xs.length ≤ bound := by
  have hsub : ∀ x, x ∈ xs → x ∈ List.range bound := by
    intro x hx
    exact List.mem_range.mpr (hb x hx)
  have hle := nodup_length_le_of_subset xs (List.range bound) hnd hsub
  rw [List.length_range] at hle
  exact hle

/-- Constructive extraction of an element in `xs` not in `ys` whenever `xs.Nodup`
    and `ys.length < xs.length`. -/
theorem exists_mem_not_mem_of_nodup_gt {α : Type} [DecidableEq α]
    (xs ys : List α) (hnd : xs.Nodup) (hgt : ys.length < xs.length) :
    ∃ x, x ∈ xs ∧ x ∉ ys := by
  induction xs generalizing ys with
  | nil => simp at hgt
  | cons a as ih =>
    by_cases ha : a ∈ ys
    · have ha_not_as : a ∉ as := (List.nodup_cons.mp hnd).1
      have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
      have hlen : (listEraseOne a ys).length + 1 = ys.length := length_listEraseOne_of_mem ha
      have hgt' : (listEraseOne a ys).length < as.length := by
        simp only [List.length_cons] at hgt
        omega
      rcases ih (listEraseOne a ys) has_nd hgt' with ⟨x, hx_as, hx_not_erase⟩
      have hne : x ≠ a := fun heq => ha_not_as (heq ▸ hx_as)
      have hx_not_ys : x ∉ ys := fun hx_ys => hx_not_erase (mem_listEraseOne_of_ne hx_ys hne)
      exact ⟨x, List.Mem.tail _ hx_as, hx_not_ys⟩
    · exact ⟨a, List.Mem.head _, ha⟩

theorem nodup_map_of_inj {α β : Type} (f : α → β)
    (hinj : ∀ a b, f a = f b → a = b) : ∀ {xs : List α}, xs.Nodup → (xs.map f).Nodup
  | [], _ => List.nodup_nil
  | x :: xs, hnd => by
    rw [List.map_cons, List.nodup_cons]
    have h1 := (List.nodup_cons.mp hnd).1
    have h2 := (List.nodup_cons.mp hnd).2
    refine ⟨?_, nodup_map_of_inj f hinj h2⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨y, hy, hfy⟩
    exact h1 (hinj y x hfy ▸ hy)

theorem nodup_singleton_list {α : Type} (x : α) : ([x] : List α).Nodup := by
  simp

/-- Constructive `[start, start + 1, ..., start + len - 1]` with zero `Classical.choice` `Nodup`. -/
def natSeq (start : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => start :: natSeq (start + 1) n

theorem natSeq_length (start n : Nat) : (natSeq start n).length = n := by
  induction n generalizing start with
  | zero => rfl
  | succ k ih => simp [natSeq, ih]

theorem mem_natSeq_ge (start n x : Nat) (hx : x ∈ natSeq start n) : start ≤ x ∧ x < start + n := by
  induction n generalizing start with
  | zero => cases hx
  | succ k ih =>
    simp only [natSeq, List.mem_cons] at hx
    rcases hx with rfl | htl
    · exact ⟨Nat.le_refl _, by omega⟩
    · have h := ih (start + 1) htl
      exact ⟨by omega, by omega⟩

theorem natSeq_nodup (start n : Nat) : (natSeq start n).Nodup := by
  induction n generalizing start with
  | zero => exact List.nodup_nil
  | succ k ih =>
    rw [natSeq, List.nodup_cons]
    refine ⟨?_, ih (start + 1)⟩
    intro hmem
    have h := (mem_natSeq_ge (start + 1) k start hmem).1
    omega

/-- Kernel-reducible prefix check on lists using `DecidableEq` (zero `Classical.choice`). -/
def listStartsWith {α : Type} [DecidableEq α] : List α → List α → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, s :: ss => decide (p = s) && listStartsWith ps ss

/-- Constructive boolean membership test using `DecidableEq` (avoids `LawfulBEq`/`Classical.choice`). -/
def listMemB {α : Type} [DecidableEq α] (x : α) : List α → Bool
  | [] => false
  | y :: ys => decide (x = y) || listMemB x ys

theorem listMemB_true_iff {α : Type} [DecidableEq α] (x : α) (xs : List α) :
    listMemB x xs = true ↔ x ∈ xs := by
  induction xs with
  | nil => simp [listMemB]
  | cons y ys ih =>
    simp only [listMemB, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    exact ⟨fun h => h.imp id ih.mp, fun h => h.imp id ih.mpr⟩

/-! ============================================================================
    PART 1: ZIR AST, OPERATIONAL SEMANTICS & REACHABILITY FILTERING (E23-2)
    ============================================================================ -/

/-- Minimum signed 64-bit two's-complement integer (`-2^63`). -/
def I64_MIN : Int := -(2 ^ 63)

/-- Maximum signed 64-bit two's-complement integer (`2^63 - 1`). -/
def I64_MAX : Int := 2 ^ 63 - 1

/-- Boolean check matching `target_emit_common.zed::is_i64_in_bounds`. -/
def isI64InBounds (k : Int) : Bool :=
  decide (I64_MIN ≤ k) && decide (k ≤ I64_MAX)

theorem isI64InBounds_iff (k : Int) :
    isI64InBounds k = true ↔ I64_MIN ≤ k ∧ k ≤ I64_MAX := by
  simp [isI64InBounds]

/-- Primitive operations in the ZIR subset modeled for RV64/WASI target emission. -/
inductive ZirPrimOp where
  | add
  | sub
  | mul
  | eq
  | unsupportedOp
  deriving DecidableEq, Repr

/-- Operations supported by the checked RV64/WASI backend (`#eq` and `#unsupportedOp` are rejected). -/
def ZirPrimOp.isSupported : ZirPrimOp → Bool
  | .add => true
  | .sub => true
  | .mul => true
  | .eq => false
  | .unsupportedOp => false

/-- Concrete inductive ZIR expression AST with constants, parameters, primitives, and direct calls. -/
inductive ZirExpr where
  | constInt (v : Int)
  | param (idx : Nat)
  | prim (op : ZirPrimOp) (lhs rhs : ZirExpr)
  | directCall (callee : Nat) (args : List ZirExpr)

/-- Extracts all direct `FuncId` callees referenced inside a ZIR expression. -/
def ZirExpr.directCallees : ZirExpr → List Nat
  | .constInt _ => []
  | .param _ => []
  | .prim _ lhs rhs => lhs.directCallees ++ rhs.directCallees
  | .directCall callee args => callee :: directCalleesList args
where
  directCalleesList : List ZirExpr → List Nat
    | [] => []
    | e :: es => e.directCallees ++ directCalleesList es

/-- Lowerability predicate: every integer literal fits in signed 64-bit bounds and every primitive op is supported. -/
def ZirExpr.isLowerable : ZirExpr → Bool
  | .constInt v => isI64InBounds v
  | .param _ => true
  | .prim op lhs rhs => op.isSupported && lhs.isLowerable && rhs.isLowerable
  | .directCall _ args => isLowerableList args
where
  isLowerableList : List ZirExpr → Bool
    | [] => true
    | e :: es => e.isLowerable && isLowerableList es

/-- Export name representation capturing both arbitrary user names and synthetic `zed_fn_<n>` names
    so that a user function named `"zed_fn_1"` is identically `ExportName.zedFn 1`. -/
inductive ExportName where
  | custom (s : String)
  | zedFn (n : Nat)
  deriving DecidableEq, Repr

def ExportName.isEmpty : ExportName → Bool
  | .custom s => decide (s = "")
  | .zedFn _ => false

def ExportName.main : ExportName := .custom "main"

/-- A single ZIR function in a module. -/
structure ZirFunc where
  name : ExportName
  arity : Nat
  body : ZirExpr

def ZirFunc.isLowerable (f : ZirFunc) : Bool := f.body.isLowerable

/-- A ZIR module consisting of an indexed function table and a designated entry `FuncId`. -/
structure ZirModule where
  funcs : List ZirFunc
  entry : Nat

/-- Checks whether every function in a module is lowerable (naive unfiltered check). -/
def ZirModule.allLowerable (m : ZirModule) : Bool :=
  m.funcs.all ZirFunc.isLowerable

/-- One-step direct call edge `u -> v` in module `m`. -/
def DirectEdge (m : ZirModule) (u v : Nat) : Prop :=
  u < m.funcs.length ∧ v < m.funcs.length ∧
    ∃ f, m.funcs[u]? = some f ∧ v ∈ f.body.directCallees

/-- Reflexive-transitive reachability in the ZIR direct-call graph. -/
inductive Reachable (m : ZirModule) : Nat → Nat → Prop where
  | refl {u : Nat} (hu : u < m.funcs.length) : Reachable m u u
  | step {u v w : Nat} : Reachable m u v → DirectEdge m v w → Reachable m u w

theorem Reachable.in_bounds {m : ZirModule} {u v : Nat} (h : Reachable m u v) :
    u < m.funcs.length ∧ v < m.funcs.length := by
  induction h with
  | refl hu => exact ⟨hu, hu⟩
  | step _ hedge ih => exact ⟨ih.1, hedge.2.1⟩

theorem Reachable.trans {m : ZirModule} {u v w : Nat}
    (h1 : Reachable m u v) (h2 : Reachable m v w) : Reachable m u w := by
  induction h2 with
  | refl _ => exact h1
  | step _ hedge ih => exact Reachable.step ih hedge

/-! ### Executable BFS Reachability (`computeReachableFuncs`) -/

/-- Appends in-bounds, unseen callees to the BFS order list in deterministic left-to-right order. -/
def appendUnseen (bound : Nat) (order : List Nat) : List Nat → List Nat
  | [] => order
  | c :: cs =>
    let order' := if c < bound && !(listMemB c order) then order ++ [c] else order
    appendUnseen bound order' cs

theorem mem_appendUnseen_of_mem (bound : Nat) (order cands : List Nat) (x : Nat)
    (hx : x ∈ order) : x ∈ appendUnseen bound order cands := by
  induction cands generalizing order with
  | nil => exact hx
  | cons c cs ih =>
    simp only [appendUnseen]
    apply ih
    split
    · exact List.mem_append_left _ hx
    · exact hx

theorem mem_appendUnseen_of_cand (bound : Nat) (order cands : List Nat) (c : Nat)
    (hc_mem : c ∈ cands) (hc_lt : c < bound) : c ∈ appendUnseen bound order cands := by
  induction cands generalizing order with
  | nil => cases hc_mem
  | cons a as ih =>
    simp only [appendUnseen]
    cases hc_mem with
    | head =>
      apply mem_appendUnseen_of_mem
      by_cases hcont : listMemB c order = true
      · simp only [hc_lt, decide_true, hcont, Bool.not_true, Bool.and_false, Bool.false_eq_true,
          ↓reduceIte]
        exact (listMemB_true_iff _ _).mp hcont
      · simp only [hc_lt, decide_true, Bool.eq_false_iff.mpr hcont, Bool.not_false, Bool.and_true,
          ↓reduceIte]
        exact List.mem_append_right _ (List.Mem.head _)
    | tail _ htail =>
      exact ih _ htail

theorem appendUnseen_nodup (bound : Nat) (order cands : List Nat)
    (hnd : order.Nodup) : (appendUnseen bound order cands).Nodup := by
  induction cands generalizing order with
  | nil => exact hnd
  | cons c cs ih =>
    simp only [appendUnseen]
    apply ih
    by_cases hcond : (decide (c < bound) && !listMemB c order) = true
    · rw [ite_eq_left hcond]
      have h2 : !listMemB c order = true := ((Bool.and_eq_true _ _).mp hcond).2
      have hnot : c ∉ order := by
        intro hmem
        have hc : listMemB c order = true := (listMemB_true_iff _ _).mpr hmem
        rw [hc] at h2
        cases h2
      rw [List.nodup_append]
      refine ⟨hnd, nodup_singleton_list c, ?_⟩
      intro a ha b hb heq
      rw [List.mem_singleton] at hb
      subst hb
      subst heq
      exact hnot ha
    · rw [ite_eq_right hcond]
      exact hnd

theorem appendUnseen_in_bounds (bound : Nat) (order cands : List Nat)
    (hb : ∀ x, x ∈ order → x < bound) : ∀ x, x ∈ appendUnseen bound order cands → x < bound := by
  induction cands generalizing order with
  | nil => exact hb
  | cons c cs ih =>
    simp only [appendUnseen]
    apply ih
    intro x hx
    by_cases hcond : (decide (c < bound) && !listMemB c order) = true
    · rw [ite_eq_left hcond] at hx
      rcases List.mem_append.mp hx with hx1 | hx2
      · exact hb x hx1
      · rw [List.mem_singleton] at hx2
        rcases hx2 with rfl
        exact of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1
    · rw [ite_eq_right hcond] at hx
      exact hb x hx

theorem appendUnseen_prefix_eq (bound : Nat) (order cands : List Nat) (i : Nat)
    (hi : i < order.length) :
    (appendUnseen bound order cands)[i]? = order[i]? := by
  induction cands generalizing order with
  | nil => rfl
  | cons c cs ih =>
    simp only [appendUnseen]
    by_cases hcond : (decide (c < bound) && !listMemB c order) = true
    · rw [ite_eq_left hcond]
      have hi' : i < (order ++ [c]).length := by simp; omega
      rw [ih (order ++ [c]) hi']
      rw [List.getElem?_append_left hi]
    · rw [ite_eq_right hcond]
      exact ih order hi

theorem appendUnseen_length_ge (bound : Nat) (order cands : List Nat) :
    order.length ≤ (appendUnseen bound order cands).length := by
  induction cands generalizing order with
  | nil => exact Nat.le_refl _
  | cons c cs ih =>
    simp only [appendUnseen]
    by_cases hcond : (decide (c < bound) && !listMemB c order) = true
    · rw [ite_eq_left hcond]
      have h1 : order.length ≤ (order ++ [c]).length := by simp
      exact Nat.le_trans h1 (ih (order ++ [c]))
    · rw [ite_eq_right hcond]
      exact ih order

theorem appendUnseen_reachable (m : ZirModule) (entry u : Nat) (order cands : List Nat)
    (hu : Reachable m entry u)
    (hf : ∃ f, m.funcs[u]? = some f ∧ ∀ c, c ∈ cands → c ∈ f.body.directCallees)
    (hord : ∀ x, x ∈ order → Reachable m entry x) :
    ∀ x, x ∈ appendUnseen m.funcs.length order cands → Reachable m entry x := by
  induction cands generalizing order with
  | nil => exact hord
  | cons c cs ih =>
    simp only [appendUnseen]
    rcases hf with ⟨f, hfu, hcands⟩
    apply ih
    · exact ⟨f, hfu, fun y hy => hcands y (List.Mem.tail _ hy)⟩
    · intro x hx
      by_cases hcond : (decide (c < m.funcs.length) && !listMemB c order) = true
      · rw [ite_eq_left hcond] at hx
        rcases List.mem_append.mp hx with hx1 | hx2
        · exact hord x hx1
        · rw [List.mem_singleton] at hx2
          rcases hx2 with rfl
          have hc_lt : x < m.funcs.length :=
            of_decide_eq_true ((Bool.and_eq_true _ _).mp hcond).1
          have hedge : DirectEdge m u x :=
            ⟨(Reachable.in_bounds hu).2, hc_lt, f, hfu, hcands x (List.Mem.head _)⟩
          exact Reachable.step hu hedge
      · rw [ite_eq_right hcond] at hx
        exact hord x hx

/-- One BFS queue step: expands `order[head]?` if `head < order.length`. -/
def bfsStep (m : ZirModule) (order : List Nat) (head : Nat) : List Nat :=
  match order[head]? with
  | none => order
  | some fid =>
    match m.funcs[fid]? with
    | none => order
    | some f => appendUnseen m.funcs.length order f.body.directCallees

/-- Fuel-bounded BFS loop advancing `head` from `0` up to `fuel`. -/
def bfsLoop : Nat → ZirModule → List Nat → Nat → List Nat
  | 0, _, order, _ => order
  | fuel + 1, m, order, head =>
    if head < order.length then
      let order' := bfsStep m order head
      bfsLoop fuel m order' (head + 1)
    else
      order

/-- Builds the compacted `id_map : List (Nat × Nat)` mapping `order[i]` to `i`. -/
def buildIdMapAux (idx : Nat) : List Nat → List (Nat × Nat)
  | [] => []
  | fid :: rest => (fid, idx) :: buildIdMapAux (idx + 1) rest

def buildIdMap (order : List Nat) : List (Nat × Nat) :=
  buildIdMapAux 0 order

def lookupIdMap (idMap : List (Nat × Nat)) (fid : Nat) : Option Nat :=
  match idMap with
  | [] => none
  | (k, v) :: rest => if decide (k = fid) then some v else lookupIdMap rest fid

/-- Reachability plan matching `target_emit_common.zed::ReachablePlan`. -/
structure ReachablePlan where
  order : List Nat
  idMap : List (Nat × Nat)
  deriving DecidableEq, Repr

/-- Executable entry-point reachability planner matching `compute_reachable_funcs`. -/
def computeReachableFuncs (m : ZirModule) (entry : Nat) : Option ReachablePlan :=
  if entry < m.funcs.length then
    let order := bfsLoop m.funcs.length m [entry] 0
    some { order := order, idMap := buildIdMap order }
  else
    none

/-! ### Invariants of `bfsStep`, `bfsLoop`, `buildIdMap`, and `computeReachableFuncs` -/

theorem bfsStep_nodup (m : ZirModule) (order : List Nat) (head : Nat)
    (hnd : order.Nodup) : (bfsStep m order head).Nodup := by
  unfold bfsStep
  cases hget : order[head]? with
  | none => exact hnd
  | some fid =>
    dsimp only
    cases hf : m.funcs[fid]? with
    | none => exact hnd
    | some f => exact appendUnseen_nodup m.funcs.length order f.body.directCallees hnd

theorem bfsStep_in_bounds (m : ZirModule) (order : List Nat) (head : Nat)
    (hb : ∀ x, x ∈ order → x < m.funcs.length) :
    ∀ x, x ∈ bfsStep m order head → x < m.funcs.length := by
  unfold bfsStep
  cases hget : order[head]? with
  | none => exact hb
  | some fid =>
    dsimp only
    cases hf : m.funcs[fid]? with
    | none => exact hb
    | some f => exact appendUnseen_in_bounds m.funcs.length order f.body.directCallees hb

theorem bfsStep_mem_mono (m : ZirModule) (order : List Nat) (head x : Nat)
    (hx : x ∈ order) : x ∈ bfsStep m order head := by
  unfold bfsStep
  cases hget : order[head]? with
  | none => exact hx
  | some fid =>
    dsimp only
    cases hf : m.funcs[fid]? with
    | none => exact hx
    | some f => exact mem_appendUnseen_of_mem m.funcs.length order f.body.directCallees x hx

theorem bfsStep_prefix_eq (m : ZirModule) (order : List Nat) (head i : Nat)
    (hi : i < order.length) : (bfsStep m order head)[i]? = order[i]? := by
  unfold bfsStep
  cases hget : order[head]? with
  | none => rfl
  | some fid =>
    dsimp only
    cases hf : m.funcs[fid]? with
    | none => rfl
    | some f => exact appendUnseen_prefix_eq m.funcs.length order f.body.directCallees i hi

theorem bfsStep_length_ge (m : ZirModule) (order : List Nat) (head : Nat) :
    order.length ≤ (bfsStep m order head).length := by
  unfold bfsStep
  cases hget : order[head]? with
  | none => exact Nat.le_refl _
  | some fid =>
    dsimp only
    cases hf : m.funcs[fid]? with
    | none => exact Nat.le_refl _
    | some f => exact appendUnseen_length_ge m.funcs.length order f.body.directCallees

theorem bfsStep_reachable (m : ZirModule) (entry : Nat) (order : List Nat) (head : Nat)
    (hord : ∀ x, x ∈ order → Reachable m entry x) :
    ∀ x, x ∈ bfsStep m order head → Reachable m entry x := by
  unfold bfsStep
  cases hget : order[head]? with
  | none => exact hord
  | some fid =>
    dsimp only
    have hfid_mem : fid ∈ order := List.mem_of_getElem? hget
    have hfid_reach : Reachable m entry fid := hord fid hfid_mem
    cases hf : m.funcs[fid]? with
    | none => exact hord
    | some f =>
      exact appendUnseen_reachable m entry fid order f.body.directCallees hfid_reach
        ⟨f, hf, fun _ hc => hc⟩ hord

theorem bfsLoop_nodup (fuel : Nat) (m : ZirModule) (order : List Nat) (head : Nat)
    (hnd : order.Nodup) : (bfsLoop fuel m order head).Nodup := by
  induction fuel generalizing order head with
  | zero => exact hnd
  | succ f ih =>
    simp only [bfsLoop]
    split
    · exact ih (bfsStep m order head) (head + 1) (bfsStep_nodup m order head hnd)
    · exact hnd

theorem bfsLoop_in_bounds (fuel : Nat) (m : ZirModule) (order : List Nat) (head : Nat)
    (hb : ∀ x, x ∈ order → x < m.funcs.length) :
    ∀ x, x ∈ bfsLoop fuel m order head → x < m.funcs.length := by
  induction fuel generalizing order head with
  | zero => exact hb
  | succ f ih =>
    simp only [bfsLoop]
    split
    · exact ih (bfsStep m order head) (head + 1) (bfsStep_in_bounds m order head hb)
    · exact hb

theorem bfsLoop_mem_mono (fuel : Nat) (m : ZirModule) (order : List Nat) (head x : Nat)
    (hx : x ∈ order) : x ∈ bfsLoop fuel m order head := by
  induction fuel generalizing order head with
  | zero => exact hx
  | succ f ih =>
    simp only [bfsLoop]
    split
    · exact ih (bfsStep m order head) (head + 1) (bfsStep_mem_mono m order head x hx)
    · exact hx

theorem bfsLoop_prefix_eq (fuel : Nat) (m : ZirModule) (order : List Nat) (head i : Nat)
    (hi : i < order.length) : (bfsLoop fuel m order head)[i]? = order[i]? := by
  induction fuel generalizing order head with
  | zero => rfl
  | succ f ih =>
    simp only [bfsLoop]
    split
    · have hi' : i < (bfsStep m order head).length :=
        Nat.lt_of_lt_of_le hi (bfsStep_length_ge m order head)
      rw [ih (bfsStep m order head) (head + 1) hi']
      exact bfsStep_prefix_eq m order head i hi
    · rfl

theorem bfsLoop_reachable (fuel : Nat) (m : ZirModule) (entry : Nat) (order : List Nat) (head : Nat)
    (hord : ∀ x, x ∈ order → Reachable m entry x) :
    ∀ x, x ∈ bfsLoop fuel m order head → Reachable m entry x := by
  induction fuel generalizing order head with
  | zero => exact hord
  | succ f ih =>
    simp only [bfsLoop]
    split
    · exact ih (bfsStep m order head) (head + 1) (bfsStep_reachable m entry order head hord)
    · exact hord

/-- Key BFS closure invariant: if every node at index `< head` already has all its
    direct callees in `order`, and `head + fuel ≥ m.funcs.length`, then the resulting
    BFS list is closed under `DirectEdge m`. -/
theorem bfsLoop_closed (fuel : Nat) (m : ZirModule) (order : List Nat) (head : Nat)
    (hnd : order.Nodup)
    (hb : ∀ x, x ∈ order → x < m.funcs.length)
    (hfuel : m.funcs.length ≤ head + fuel)
    (hclosed : ∀ i u v, i < head → order[i]? = some u → DirectEdge m u v → v ∈ order) :
    ∀ u v, u ∈ bfsLoop fuel m order head → DirectEdge m u v →
      v ∈ bfsLoop fuel m order head := by
  induction fuel generalizing order head with
  | zero =>
    simp only [bfsLoop]
    have hlen : order.length ≤ m.funcs.length := nodup_lt_length_le order m.funcs.length hnd hb
    intro u v hu hedge
    rcases List.getElem_of_mem hu with ⟨i, hi, heq⟩
    have hi_head : i < head := by omega
    have hget : order[i]? = some u := by
      rw [List.getElem?_eq_getElem hi, heq]
    exact hclosed i u v hi_head hget hedge
  | succ f ih =>
    simp only [bfsLoop]
    by_cases hlt : head < order.length
    · rw [ite_eq_left hlt]
      let order' := bfsStep m order head
      have hnd' : order'.Nodup := bfsStep_nodup m order head hnd
      have hb' : ∀ x, x ∈ order' → x < m.funcs.length := bfsStep_in_bounds m order head hb
      have hfuel' : m.funcs.length ≤ (head + 1) + f := by omega
      have hclosed' : ∀ i u v, i < head + 1 → order'[i]? = some u → DirectEdge m u v → v ∈ order' := by
        intro i u v hi hget hedge
        by_cases hilt : i < head
        · have hi_ord : i < order.length := Nat.lt_trans hilt hlt
          have hpre : order'[i]? = order[i]? := bfsStep_prefix_eq m order head i hi_ord
          rw [hpre] at hget
          exact bfsStep_mem_mono m order head v (hclosed i u v hilt hget hedge)
        · have hi_eq : i = head := by omega
          rw [hi_eq] at hget
          have hpre : order'[head]? = order[head]? := bfsStep_prefix_eq m order head head hlt
          rw [hpre] at hget
          rcases hedge with ⟨_, hv_lt, fn, hfn, hv_callees⟩
          change v ∈ bfsStep m order head
          unfold bfsStep
          rw [hget]
          dsimp only
          rw [hfn]
          dsimp only
          exact mem_appendUnseen_of_cand m.funcs.length order fn.body.directCallees v hv_callees hv_lt
      exact ih order' (head + 1) hnd' hb' hfuel' hclosed'
    · rw [ite_eq_right hlt]
      intro u v hu hedge
      rcases List.getElem_of_mem hu with ⟨i, hi, heq⟩
      have hi_head : i < head := by omega
      have hget : order[i]? = some u := by
        rw [List.getElem?_eq_getElem hi, heq]
      exact hclosed i u v hi_head hget hedge

/-! ### Core Theorems for `computeReachableFuncs` -/

theorem computeReachableFuncs_none_of_oob (m : ZirModule) (entry : Nat)
    (hoob : m.funcs.length ≤ entry) : computeReachableFuncs m entry = none := by
  unfold computeReachableFuncs
  have hnot : ¬ (entry < m.funcs.length) := by omega
  simp [hnot]

theorem computeReachableFuncs_entry_first (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (h : computeReachableFuncs m entry = some plan) :
    plan.order[0]? = some entry ∧ entry ∈ plan.order := by
  unfold computeReachableFuncs at h
  split at h
  · injection h with hplan
    subst hplan
    have h0 : (bfsLoop m.funcs.length m [entry] 0)[0]? = ([entry] : List Nat)[0]? :=
      bfsLoop_prefix_eq m.funcs.length m [entry] 0 0 (by simp)
    simp only [List.getElem?_cons_zero] at h0
    exact ⟨h0, bfsLoop_mem_mono m.funcs.length m [entry] 0 entry (List.Mem.head _)⟩
  · cases h

theorem computeReachableFuncs_nodup (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (h : computeReachableFuncs m entry = some plan) : plan.order.Nodup := by
  unfold computeReachableFuncs at h
  split at h
  · injection h with hplan
    subst hplan
    exact bfsLoop_nodup m.funcs.length m [entry] 0 (nodup_singleton_list entry)
  · cases h

theorem computeReachableFuncs_in_bounds (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (h : computeReachableFuncs m entry = some plan) :
    ∀ fid, fid ∈ plan.order → fid < m.funcs.length := by
  unfold computeReachableFuncs at h
  split at h
  · rename_i hentry
    injection h with hplan
    subst hplan
    apply bfsLoop_in_bounds
    intro x hx
    rw [List.mem_singleton] at hx
    exact hx ▸ hentry
  · cases h

/-- Soundness: every function included in `plan.order` is transitively reachable from `entry`. -/
theorem computeReachableFuncs_sound (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (h : computeReachableFuncs m entry = some plan) :
    ∀ fid, fid ∈ plan.order → Reachable m entry fid := by
  unfold computeReachableFuncs at h
  split at h
  · rename_i hentry
    injection h with hplan
    subst hplan
    apply bfsLoop_reachable
    intro x hx
    rw [List.mem_singleton] at hx
    subst hx
    exact Reachable.refl hentry
  · cases h

/-- Closure under direct edges: if `u ∈ plan.order` and `DirectEdge m u v`, then `v ∈ plan.order`. -/
theorem computeReachableFuncs_closed (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (h : computeReachableFuncs m entry = some plan) :
    ∀ u v, u ∈ plan.order → DirectEdge m u v → v ∈ plan.order := by
  unfold computeReachableFuncs at h
  split at h
  · rename_i hentry
    injection h with hplan
    subst hplan
    apply bfsLoop_closed m.funcs.length m [entry] 0 (nodup_singleton_list entry)
    · intro x hx; rw [List.mem_singleton] at hx; exact hx ▸ hentry
    · omega
    · intro i _ _ hi; exact False.elim (Nat.not_lt_zero i hi)
  · cases h

/-- Completeness: every function transitively reachable from `entry` is included in `plan.order`. -/
theorem computeReachableFuncs_complete (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (h : computeReachableFuncs m entry = some plan) :
    ∀ fid, Reachable m entry fid → fid ∈ plan.order := by
  intro fid hreach
  have hentry_mem : entry ∈ plan.order := (computeReachableFuncs_entry_first m entry plan h).2
  have hclosed := computeReachableFuncs_closed m entry plan h
  induction hreach with
  | refl _ => exact hentry_mem
  | step _ hedge ih => exact hclosed _ _ ih hedge

/-- Exact characterization: `fid ∈ plan.order ↔ Reachable m entry fid`. -/
theorem computeReachableFuncs_iff (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (h : computeReachableFuncs m entry = some plan) (fid : Nat) :
    fid ∈ plan.order ↔ Reachable m entry fid :=
  ⟨computeReachableFuncs_sound m entry plan h fid, computeReachableFuncs_complete m entry plan h fid⟩

/-! ### `idMap` Bijection Theorem -/

theorem lookupIdMap_buildIdMapAux (order : List Nat) (hnd : order.Nodup) (base fid idx : Nat) :
    lookupIdMap (buildIdMapAux base order) fid = some idx ↔
      ∃ k, order[k]? = some fid ∧ idx = base + k := by
  induction order generalizing base with
  | nil =>
    simp [buildIdMapAux, lookupIdMap]
  | cons a as ih =>
    have ha_not : a ∉ as := (List.nodup_cons.mp hnd).1
    have has_nd : as.Nodup := (List.nodup_cons.mp hnd).2
    simp only [buildIdMapAux, lookupIdMap]
    by_cases heq : a = fid
    · subst heq
      simp only [decide_true, ↓reduceIte, Option.some.injEq]
      constructor
      · intro hidx
        exact ⟨0, by simp, by omega⟩
      · rintro ⟨k, hget, hidx⟩
        cases k with
        | zero => omega
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          exact absurd (List.mem_of_getElem? hget) ha_not
    · have hbeq : decide (a = fid) = false := decide_eq_false heq
      simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      rw [ih has_nd (base + 1)]
      constructor
      · rintro ⟨k, hget, hidx⟩
        exact ⟨k + 1, by simpa using hget, by omega⟩
      · rintro ⟨k, hget, hidx⟩
        cases k with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget
          exact absurd hget heq
        | succ k' =>
          simp only [List.getElem?_cons_succ] at hget
          exact ⟨k', hget, by omega⟩

/-- Bijection between reachable original `FuncId`s and compacted indices `0..<plan.order.length`. -/
theorem computeReachableFuncs_idMap_bijection (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (h : computeReachableFuncs m entry = some plan) (fid idx : Nat) :
    lookupIdMap plan.idMap fid = some idx ↔ plan.order[idx]? = some fid := by
  have hnd : plan.order.Nodup := computeReachableFuncs_nodup m entry plan h
  have hid : plan.idMap = buildIdMap plan.order := by
    unfold computeReachableFuncs at h
    split at h
    · injection h with hplan; subst hplan; rfl
    · cases h
  rw [hid, buildIdMap, lookupIdMap_buildIdMapAux plan.order hnd 0 fid idx]
  constructor
  · rintro ⟨k, hget, hidx⟩
    simp only [Nat.zero_add] at hidx
    subst hidx
    exact hget
  · intro hget
    exact ⟨idx, hget, by simp⟩

/-! ### Operational Semantics & Semantic Preservation under Reachability Filtering -/

inductive EvalVal where
  | vInt (n : Int)
  | vErr
  deriving DecidableEq, Repr

def evalPrimOp : ZirPrimOp → Int → Int → EvalVal
  | .add, a, b => .vInt (a + b)
  | .sub, a, b => .vInt (a - b)
  | .mul, a, b => .vInt (a * b)
  | .eq, a, b => .vInt (if decide (a = b) then 1 else 0)
  | .unsupportedOp, _, _ => .vErr

/-- Evaluates a list of argument expressions given a single-expression evaluator. -/
def evalArgList (evalOne : ZirExpr → EvalVal) : List ZirExpr → Option (List Int)
  | [] => some []
  | a :: as =>
    match evalOne a, evalArgList evalOne as with
    | .vInt v, some vs => some (v :: vs)
    | _, _ => none

/-- Fuel-bounded big-step operational semantics for ZIR expressions and direct calls
    (pure structural recursion on `fuel` for instant kernel reduction under `decide`). -/
def evalExpr (fuel : Nat) (m : ZirModule) (env : List Int) (e : ZirExpr) : EvalVal :=
  match fuel with
  | 0 => .vErr
  | f + 1 =>
    match e with
    | .constInt v => .vInt v
    | .param idx =>
      match env[idx]? with
      | some v => .vInt v
      | none => .vErr
    | .prim op lhs rhs =>
      match evalExpr f m env lhs, evalExpr f m env rhs with
      | .vInt a, .vInt b => evalPrimOp op a b
      | _, _ => .vErr
    | .directCall callee args =>
      match evalArgList (evalExpr f m env) args with
      | none => .vErr
      | some vals =>
        match m.funcs[callee]? with
        | none => .vErr
        | some fn => evalExpr f m vals fn.body

/-- Entry-point evaluation of function `fid` with argument vector `args`. -/
def evalFunc (fuel : Nat) (m : ZirModule) (fid : Nat) (args : List Int) : EvalVal :=
  match m.funcs[fid]? with
  | none => .vErr
  | some fn => evalExpr fuel m args fn.body

/-- Compacts direct call targets inside a ZIR expression using `idMap`. -/
def compactExpr (idMap : List (Nat × Nat)) : ZirExpr → ZirExpr
  | .constInt v => .constInt v
  | .param idx => .param idx
  | .prim op lhs rhs => .prim op (compactExpr idMap lhs) (compactExpr idMap rhs)
  | .directCall callee args =>
    let newCallee := (lookupIdMap idMap callee).getD callee
    .directCall newCallee (compactExprList idMap args)
where
  compactExprList (idMap : List (Nat × Nat)) : List ZirExpr → List ZirExpr
    | [] => []
    | e :: es => compactExpr idMap e :: compactExprList idMap es

/-- Filters and compacts a ZIR module to contain ONLY functions in `plan.order`, rooted at `entry = 0`. -/
def filterReachableModule (m : ZirModule) (plan : ReachablePlan) : ZirModule :=
  let compactedFuncs := plan.order.map (fun fid =>
    match m.funcs[fid]? with
    | some f => { f with body := compactExpr plan.idMap f.body }
    | none => { name := .custom "", arity := 0, body := .constInt 0 })
  { funcs := compactedFuncs, entry := 0 }

theorem compactExpr_preserves_isLowerable (idMap : List (Nat × Nat)) (e : ZirExpr) :
    (compactExpr idMap e).isLowerable = e.isLowerable := by
  match e with
  | .constInt _ => rfl
  | .param _ => rfl
  | .prim op lhs rhs =>
    simp only [compactExpr, ZirExpr.isLowerable]
    rw [compactExpr_preserves_isLowerable idMap lhs, compactExpr_preserves_isLowerable idMap rhs]
  | .directCall callee args =>
    simp only [compactExpr, ZirExpr.isLowerable]
    exact go args
where
  go : ∀ (es : List ZirExpr),
      ZirExpr.isLowerable.isLowerableList (compactExpr.compactExprList idMap es) =
        ZirExpr.isLowerable.isLowerableList es
    | [] => rfl
    | e :: es => by
      simp only [compactExpr.compactExprList, ZirExpr.isLowerable.isLowerableList]
      rw [compactExpr_preserves_isLowerable idMap e, go es]

/-- Reachability lowerability isolation: if every reachable function is lowerable, then the
    entire filtered module is lowerable, regardless of unsupported ops or OOB constants in dead functions. -/
theorem filterReachable_allLowerable (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (hplan : computeReachableFuncs m entry = some plan)
    (hreach_low : ∀ fid f, Reachable m entry fid → m.funcs[fid]? = some f → f.isLowerable = true) :
    (filterReachableModule m plan).allLowerable = true := by
  unfold ZirModule.allLowerable filterReachableModule
  rw [List.all_eq_true]
  intro fn hfn
  rcases List.mem_map.mp hfn with ⟨fid, hfid_mem, rfl⟩
  have hfid_reach : Reachable m entry fid := computeReachableFuncs_sound m entry plan hplan fid hfid_mem
  have hfid_lt : fid < m.funcs.length := (Reachable.in_bounds hfid_reach).2
  cases hget : m.funcs[fid]? with
  | none =>
    rw [List.getElem?_eq_getElem hfid_lt] at hget
    cases hget
  | some f =>
    simp only [ZirFunc.isLowerable]
    rw [compactExpr_preserves_isLowerable]
    exact hreach_low fid f hfid_reach hget

/-- Helper: looking up compacted index `idx` in `filterReachableModule` recovers the compacted original function. -/
theorem filterReachable_getElem (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (hplan : computeReachableFuncs m entry = some plan) (fid idx : Nat) (f : ZirFunc)
    (hmap : lookupIdMap plan.idMap fid = some idx)
    (hf : m.funcs[fid]? = some f) :
    (filterReachableModule m plan).funcs[idx]? = some { f with body := compactExpr plan.idMap f.body } := by
  have hord : plan.order[idx]? = some fid :=
    (computeReachableFuncs_idMap_bijection m entry plan hplan fid idx).mp hmap
  unfold filterReachableModule
  simp only [List.getElem?_map, hord, Option.map_some, hf]

/-- Helper: evaluating an argument list under `compactExpr` matches evaluating the original list. -/
theorem evalExprList_compact_equiv (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (f : Nat) (env : List Int)
    (ih : ∀ (env : List Int) (e : ZirExpr),
      (∀ c, c ∈ e.directCallees → c < m.funcs.length → c ∈ plan.order) →
      evalExpr f (filterReachableModule m plan) env (compactExpr plan.idMap e) = evalExpr f m env e) :
    ∀ (es : List ZirExpr),
      (∀ c, c ∈ ZirExpr.directCallees.directCalleesList es → c < m.funcs.length → c ∈ plan.order) →
      evalArgList (evalExpr f (filterReachableModule m plan) env)
        (compactExpr.compactExprList plan.idMap es) =
      evalArgList (evalExpr f m env) es
  | [], _ => rfl
  | e :: es, hcallees => by
    simp only [compactExpr.compactExprList, evalArgList]
    have he := ih env e (fun c hc hlt => hcallees c (List.mem_append_left _ hc) hlt)
    have hes := evalExprList_compact_equiv m entry plan f env ih es (fun c hc hlt =>
      hcallees c (List.mem_append_right _ hc) hlt)
    rw [he, hes]

/-- Mutual semantic preservation: evaluating any expression whose direct callees are all
    closed in `plan.order` produces the exact same `EvalVal` in `m` and `filterReachableModule m plan`. -/
theorem evalExpr_compact_equiv (m : ZirModule) (entry : Nat) (plan : ReachablePlan)
    (hplan : computeReachableFuncs m entry = some plan) :
    ∀ (fuel : Nat) (env : List Int) (e : ZirExpr),
      (∀ c, c ∈ e.directCallees → c < m.funcs.length → c ∈ plan.order) →
      evalExpr fuel (filterReachableModule m plan) env (compactExpr plan.idMap e) =
        evalExpr fuel m env e := by
  intro fuel
  induction fuel with
  | zero =>
    intro env e _
    rfl
  | succ f ih =>
    intro env e hcallees
    cases e with
    | constInt v => rfl
    | param idx => rfl
    | prim op lhs rhs =>
      simp only [compactExpr, evalExpr]
      have hl : ∀ c, c ∈ lhs.directCallees → c < m.funcs.length → c ∈ plan.order :=
        fun c hc hlt => hcallees c (List.mem_append_left _ hc) hlt
      have hr : ∀ c, c ∈ rhs.directCallees → c < m.funcs.length → c ∈ plan.order :=
        fun c hc hlt => hcallees c (List.mem_append_right _ hc) hlt
      rw [ih env lhs hl, ih env rhs hr]
    | directCall callee args =>
      simp only [compactExpr, evalExpr]
      have hargs_eq := evalExprList_compact_equiv m entry plan f env ih args
        (fun c hc hlt => hcallees c (List.Mem.tail _ hc) hlt)
      rw [hargs_eq]
      cases hvals : evalArgList (evalExpr f m env) args with
      | none => rfl
      | some vals =>
        by_cases hlt : callee < m.funcs.length
        · have hmem : callee ∈ plan.order := hcallees callee (List.Mem.head _) hlt
          rcases List.getElem_of_mem hmem with ⟨idx, hidx_lt, hord_eq⟩
          have hord_get : plan.order[idx]? = some callee := by
            rw [List.getElem?_eq_getElem hidx_lt, hord_eq]
          have hmap : lookupIdMap plan.idMap callee = some idx :=
            (computeReachableFuncs_idMap_bijection m entry plan hplan callee idx).mpr hord_get
          simp only [hmap, Option.getD_some]
          cases hfn : m.funcs[callee]? with
          | none =>
            rw [List.getElem?_eq_getElem hlt] at hfn
            cases hfn
          | some fn =>
            have hfilt := filterReachable_getElem m entry plan hplan callee idx fn hmap hfn
            rw [hfilt]
            apply ih vals fn.body
            intro c hc hc_lt
            have hedge : DirectEdge m callee c := ⟨hlt, hc_lt, fn, hfn, hc⟩
            exact computeReachableFuncs_closed m entry plan hplan callee c hmem hedge
        · have hnone : m.funcs[callee]? = none := List.getElem?_eq_none (Nat.le_of_not_lt hlt)
          rw [hnone]
          have hnot_mem : callee ∉ plan.order := fun hm =>
            hlt (computeReachableFuncs_in_bounds m entry plan hplan callee hm)
          have hmap_none : lookupIdMap plan.idMap callee = none := by
            cases hlk : lookupIdMap plan.idMap callee with
            | none => rfl
            | some idx =>
              have hord := (computeReachableFuncs_idMap_bijection m entry plan hplan callee idx).mp hlk
              exact absurd (List.mem_of_getElem? hord) hnot_mem
          simp only [hmap_none, Option.getD_none]
          have hlen_le : plan.order.length ≤ m.funcs.length :=
            nodup_lt_length_le plan.order m.funcs.length
              (computeReachableFuncs_nodup m entry plan hplan)
              (computeReachableFuncs_in_bounds m entry plan hplan)
          have hfilt_len : (filterReachableModule m plan).funcs.length = plan.order.length := by
            simp [filterReachableModule]
          have hfilt_none : (filterReachableModule m plan).funcs[callee]? = none :=
            List.getElem?_eq_none (by omega)
          rw [hfilt_none]

/-- Main E23-2 Semantic Preservation Theorem: entry-point execution of the reachability-filtered
    module produces the exact same `EvalVal` as the original module for all fuel bounds and inputs. -/
theorem filterReachable_entry_semantic_equiv (m : ZirModule) (plan : ReachablePlan)
    (hplan : computeReachableFuncs m m.entry = some plan) (fuel : Nat) (args : List Int) :
    evalFunc fuel (filterReachableModule m plan) 0 args = evalFunc fuel m m.entry args := by
  have hfirst := computeReachableFuncs_entry_first m m.entry plan hplan
  have hmap0 : lookupIdMap plan.idMap m.entry = some 0 :=
    (computeReachableFuncs_idMap_bijection m m.entry plan hplan m.entry 0).mpr hfirst.1
  have hentry_lt : m.entry < m.funcs.length :=
    computeReachableFuncs_in_bounds m m.entry plan hplan m.entry hfirst.2
  unfold evalFunc
  cases hf : m.funcs[m.entry]? with
  | none =>
    rw [List.getElem?_eq_getElem hentry_lt] at hf
    cases hf
  | some fn =>
    have hfilt := filterReachable_getElem m m.entry plan hplan m.entry 0 fn hmap0 hf
    rw [hfilt]
    apply evalExpr_compact_equiv m m.entry plan hplan fuel args fn.body
    intro c hc hc_lt
    have hedge : DirectEdge m m.entry c := ⟨hentry_lt, hc_lt, fn, hf, hc⟩
    exact computeReachableFuncs_closed m m.entry plan hplan m.entry c hfirst.2 hedge

/-! ============================================================================
    PART 2: COLLISION-FREE EXPORT NAMING (E23-3)
    ============================================================================ -/

/-- Searches `step, step+1, ...` for the first `zed_fn_(base + step)` not in `forbidden`. -/
def nextSyntheticAux (base : Nat) (forbidden : List ExportName) (step : Nat) : Nat → ExportName
  | 0 => .zedFn (base + step)
  | fuel + 1 =>
    let cand := ExportName.zedFn (base + step)
    if !(listMemB cand forbidden) then
      cand
    else
      nextSyntheticAux base forbidden (step + 1) fuel

/-- Total collision-free synthetic name generator matching `target_emit_common.zed::next_synthetic_fn_name`. -/
def nextSyntheticName (base : Nat) (forbidden : List ExportName) : ExportName :=
  nextSyntheticAux base forbidden 0 (forbidden.length + 1)

theorem nextSyntheticAux_is_zedFn (base : Nat) (forbidden : List ExportName) (step fuel : Nat) :
    ∃ n, nextSyntheticAux base forbidden step fuel = ExportName.zedFn n := by
  induction fuel generalizing step with
  | zero => exact ⟨base + step, rfl⟩
  | succ f ih =>
    simp only [nextSyntheticAux]
    split
    · exact ⟨base + step, rfl⟩
    · exact ih (step + 1)

theorem nextSyntheticName_nonempty (base : Nat) (forbidden : List ExportName) :
    (nextSyntheticName base forbidden).isEmpty = false := by
  rcases nextSyntheticAux_is_zedFn base forbidden 0 (forbidden.length + 1) with ⟨n, hn⟩
  rw [nextSyntheticName, hn]
  rfl

/-- If there is at least one fresh candidate within `[step, step + fuel)`, `nextSyntheticAux` returns
    a name not in `forbidden`. -/
theorem nextSyntheticAux_not_mem (base : Nat) (forbidden : List ExportName) (step fuel : Nat)
    (hex : ∃ k, k < fuel ∧ ExportName.zedFn (base + step + k) ∉ forbidden) :
    nextSyntheticAux base forbidden step fuel ∉ forbidden := by
  induction fuel generalizing step with
  | zero =>
    rcases hex with ⟨k, hk, _⟩
    omega
  | succ f ih =>
    simp only [nextSyntheticAux]
    by_cases hcont : listMemB (ExportName.zedFn (base + step)) forbidden = true
    · simp only [hcont, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply ih (step + 1)
      rcases hex with ⟨k, hk, hnot⟩
      cases k with
      | zero =>
        simp only [Nat.add_zero] at hnot
        exact absurd ((listMemB_true_iff _ _).mp hcont) hnot
      | succ k' =>
        refine ⟨k', by omega, ?_⟩
        have heq : base + (step + 1) + k' = base + step + (k' + 1) := by omega
        rw [heq]
        exact hnot
    · simp only [Bool.eq_false_iff.mpr hcont, Bool.not_false, ↓reduceIte]
      intro hmem
      exact hcont ((listMemB_true_iff _ _).mpr hmem)

/-- Pigeonhole totality theorem: `nextSyntheticName base forbidden` is ALWAYS outside `forbidden`. -/
theorem nextSyntheticName_not_mem (base : Nat) (forbidden : List ExportName) :
    nextSyntheticName base forbidden ∉ forbidden := by
  unfold nextSyntheticName
  apply nextSyntheticAux_not_mem
  let cands := (natSeq 0 (forbidden.length + 1)).map (fun k => ExportName.zedFn (base + k))
  have hcands_nd : cands.Nodup := by
    apply nodup_map_of_inj (fun k => ExportName.zedFn (base + k))
    · intro a b hab
      injection hab with hadd
      omega
    · exact natSeq_nodup 0 (forbidden.length + 1)
  have hcands_len : forbidden.length < cands.length := by
    simp only [cands, List.length_map, natSeq_length]
    omega
  rcases exists_mem_not_mem_of_nodup_gt cands forbidden hcands_nd hcands_len with ⟨x, hx_cands, hx_not⟩
  rcases List.mem_map.mp hx_cands with ⟨k, hk_range, rfl⟩
  have hk_lt : k < forbidden.length + 1 := by
    have h := (mem_natSeq_ge 0 (forbidden.length + 1) k hk_range).2
    omega
  exact ⟨k, hk_lt, by simpa only [Nat.add_zero] using hx_not⟩

/-- Looks up the raw user-declared name for `fid` in module `m`, defaulting to empty. -/
def rawFuncName (m : ZirModule) (fid : Nat) : ExportName :=
  match m.funcs[fid]? with
  | some f => f.name
  | none => .custom ""

/-- Collects all non-empty user-declared names across `order` (starting from `used0`). -/
def collectUserNames (m : ZirModule) (used0 : List ExportName) (order : List Nat) : List ExportName :=
  used0 ++ (order.map (rawFuncName m)).filter (fun nm => !nm.isEmpty)

/-- Resolves names for the tail `order[1..]` threading the `used` set. -/
def resolveTailNames (m : ZirModule) (userNames : List ExportName)
    (used : List ExportName) : List Nat → List ExportName
  | [] => []
  | fid :: rest =>
    let raw := rawFuncName m fid
    let cand :=
      if !raw.isEmpty && !(listMemB raw used) then
        raw
      else
        nextSyntheticName fid (used ++ userNames)
    cand :: resolveTailNames m userNames (cand :: used) rest

/-- Full export-name resolver matching `target_emit_common.zed::resolve_unique_fn_names`. -/
def resolveUniqueFnNames (m : ZirModule) (order : List Nat)
    (exportName : ExportName) (reserved : List ExportName) : List ExportName :=
  match order with
  | [] => []
  | _ :: rest =>
    let eNm := if exportName.isEmpty then ExportName.main else exportName
    let used0 := eNm :: reserved
    let userNames := collectUserNames m used0 order
    eNm :: resolveTailNames m userNames used0 rest

/-! ### Soundness & Collision-Freedom Theorems for `resolveUniqueFnNames` -/

theorem resolveTailNames_length (m : ZirModule) (userNames used : List ExportName) (fids : List Nat) :
    (resolveTailNames m userNames used fids).length = fids.length := by
  induction fids generalizing used with
  | nil => rfl
  | cons fid rest ih =>
    simp only [resolveTailNames, List.length_cons]
    rw [ih]

theorem resolveUniqueFnNames_length (m : ZirModule) (order : List Nat)
    (exportName : ExportName) (reserved : List ExportName) :
    (resolveUniqueFnNames m order exportName reserved).length = order.length := by
  cases order with
  | nil => rfl
  | cons hd tl =>
    simp only [resolveUniqueFnNames, List.length_cons]
    rw [resolveTailNames_length]

theorem resolveTailNames_nonempty (m : ZirModule) (userNames used : List ExportName) (fids : List Nat) :
    ∀ nm, nm ∈ resolveTailNames m userNames used fids → nm.isEmpty = false := by
  induction fids generalizing used with
  | nil => intro nm h; cases h
  | cons fid rest ih =>
    intro nm h
    simp only [resolveTailNames] at h
    cases h with
    | head =>
      by_cases hcond : (!(rawFuncName m fid).isEmpty && !listMemB (rawFuncName m fid) used) = true
      · rw [ite_eq_left hcond]
        have h1 : !(rawFuncName m fid).isEmpty = true := ((Bool.and_eq_true _ _).mp hcond).1
        cases he : (rawFuncName m fid).isEmpty <;> simp [he] at h1 ⊢
      · rw [ite_eq_right hcond]
        exact nextSyntheticName_nonempty fid (used ++ userNames)
    | tail _ htl => exact ih _ nm htl

theorem resolveUniqueFnNames_nonempty (m : ZirModule) (order : List Nat)
    (exportName : ExportName) (reserved : List ExportName) :
    ∀ nm, nm ∈ resolveUniqueFnNames m order exportName reserved → nm.isEmpty = false := by
  cases order with
  | nil => intro nm h; cases h
  | cons hd tl =>
    intro nm h
    simp only [resolveUniqueFnNames] at h
    cases h with
    | head =>
      by_cases hemp : exportName.isEmpty = true
      · rw [ite_eq_left hemp]
        rfl
      · rw [ite_eq_right hemp]
        exact Bool.eq_false_iff.mpr hemp
    | tail _ htl => exact resolveTailNames_nonempty m _ _ tl nm htl

theorem resolveTailNames_disjoint_used (m : ZirModule) (userNames used : List ExportName) (fids : List Nat) :
    ∀ nm, nm ∈ resolveTailNames m userNames used fids → nm ∉ used := by
  induction fids generalizing used with
  | nil => intro nm h; cases h
  | cons fid rest ih =>
    intro nm h
    simp only [resolveTailNames] at h
    cases h with
    | head =>
      by_cases hcond : (!(rawFuncName m fid).isEmpty && !listMemB (rawFuncName m fid) used) = true
      · rw [ite_eq_left hcond]
        have h2 : !listMemB (rawFuncName m fid) used = true := ((Bool.and_eq_true _ _).mp hcond).2
        intro hmem
        have hc : listMemB (rawFuncName m fid) used = true := (listMemB_true_iff _ _).mpr hmem
        rw [hc] at h2
        cases h2
      · rw [ite_eq_right hcond]
        intro hmem
        exact nextSyntheticName_not_mem fid (used ++ userNames) (List.mem_append_left _ hmem)
    | tail _ htl =>
      have hnot := ih _ nm htl
      intro hmem
      exact hnot (List.Mem.tail _ hmem)

theorem resolveTailNames_nodup (m : ZirModule) (userNames used : List ExportName) (fids : List Nat) :
    (resolveTailNames m userNames used fids).Nodup := by
  induction fids generalizing used with
  | nil => exact List.nodup_nil
  | cons fid rest ih =>
    simp only [resolveTailNames]
    rw [List.nodup_cons]
    refine ⟨?_, ih _⟩
    intro hmem
    have hdisj := resolveTailNames_disjoint_used m userNames _ rest _ hmem
    exact hdisj (List.Mem.head _)

/-- Main E23-3 Collision-Freedom Theorem: all resolved export names are pairwise distinct. -/
theorem resolveUniqueFnNames_nodup (m : ZirModule) (order : List Nat)
    (exportName : ExportName) (reserved : List ExportName) :
    (resolveUniqueFnNames m order exportName reserved).Nodup := by
  cases order with
  | nil => exact List.nodup_nil
  | cons hd tl =>
    simp only [resolveUniqueFnNames]
    rw [List.nodup_cons]
    refine ⟨?_, resolveTailNames_nodup m _ _ tl⟩
    intro hmem
    have hdisj := resolveTailNames_disjoint_used m _ _ tl _ hmem
    exact hdisj (List.Mem.head _)

/-- Reserved-name avoidance: no non-entry function is ever assigned a reserved name. -/
theorem resolveUniqueFnNames_tail_avoids_reserved (m : ZirModule) (hd : Nat) (tl : List Nat)
    (exportName : ExportName) (reserved : List ExportName) :
    ∀ nm, nm ∈ (resolveUniqueFnNames m (hd :: tl) exportName reserved).tail → nm ∉ reserved := by
  intro nm hmem hres
  simp only [resolveUniqueFnNames, List.tail_cons] at hmem
  have hdisj := resolveTailNames_disjoint_used m _ _ tl nm hmem
  exact hdisj (List.Mem.tail _ hres)

/-- No synthetic fallback name can ever steal a name in `userNames`. -/
theorem resolveTailNames_preserves_distinct_user_name (m : ZirModule)
    (userNames used : List ExportName) (fids : List Nat) (target : ExportName)
    (ht_nonempty : target.isEmpty = false)
    (ht_user : target ∈ userNames)
    (ht_not_used : target ∉ used)
    (k : Nat) (fid : Nat)
    (hfid : fids[k]? = some fid)
    (hraw : rawFuncName m fid = target)
    (hno_earlier : ∀ j fj, j < k → fids[j]? = some fj → rawFuncName m fj ≠ target) :
    (resolveTailNames m userNames used fids)[k]? = some target := by
  induction fids generalizing used k with
  | nil => simp at hfid
  | cons a as ih =>
    cases k with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at hfid
      subst hfid
      simp only [resolveTailNames, List.getElem?_cons_zero, hraw]
      have hnot_cont : listMemB target used = false := by
        cases hc : listMemB target used with
        | false => rfl
        | true => exact absurd ((listMemB_true_iff _ _).mp hc) ht_not_used
      have hcond : (!target.isEmpty && !listMemB target used) = true := by
        rw [ht_nonempty, hnot_cont]
        rfl
      rw [ite_eq_left hcond]
    | succ k' =>
      simp only [List.getElem?_cons_succ] at hfid
      simp only [resolveTailNames, List.getElem?_cons_succ]
      have ha_ne : rawFuncName m a ≠ target := hno_earlier 0 a (Nat.zero_lt_succ k') (by simp)
      let cand :=
        if !(rawFuncName m a).isEmpty && !listMemB (rawFuncName m a) used then
          rawFuncName m a
        else
          nextSyntheticName a (used ++ userNames)
      have hcand_ne : cand ≠ target := by
        dsimp only [cand]
        split
        · exact ha_ne
        · intro heq
          have hnot := nextSyntheticName_not_mem a (used ++ userNames)
          rw [heq] at hnot
          exact hnot (List.mem_append_right _ ht_user)
      have ht_not_used' : target ∉ (cand :: used) := by
        intro hm
        rcases List.mem_cons.mp hm with heq | htl
        · exact hcand_ne heq.symm
        · exact ht_not_used htl
      exact ih (cand :: used) ht_not_used' k' hfid (fun j fj hj hget =>
        hno_earlier (j + 1) fj (Nat.succ_lt_succ hj) (by simpa using hget))

/-! ============================================================================
    PART 3: WASI PREVIEW 1 CONTAINER AUDIT & TARGET DISPATCH (E23-4)
    ============================================================================ -/

/-- Target families modeled after `target_types.zed::FullTarget`. -/
inductive FullTarget where
  | x64LinuxElf
  | arm64LinuxElf
  | riscv64LinuxElf
  | wasm32Wasi
  | wasm32Standalone
  | hdlSystemVerilog
  | mcuCortexM0
  deriving DecidableEq, Repr

def FullTarget.slug : FullTarget → String
  | .x64LinuxElf => "x64-linux-elf"
  | .arm64LinuxElf => "arm64-linux-elf"
  | .riscv64LinuxElf => "riscv64-linux-elf"
  | .wasm32Wasi => "wasm32-wasi"
  | .wasm32Standalone => "wasm32-standalone"
  | .hdlSystemVerilog => "hdl-systemverilog"
  | .mcuCortexM0 => "mcu-cortex-m0"

/-- WebAssembly export descriptor kind. -/
inductive WasmExportKind where
  | func
  | memory
  | table
  | global
  deriving DecidableEq, Repr

/-- A single WebAssembly export entry. -/
structure WasmExport where
  name : String
  kind : WasmExportKind
  deriving DecidableEq, Repr

/-- Structured WebAssembly binary container view audited by `target_container_audit.zed`. -/
structure WasmContainer where
  magicValid : Bool
  versionValid : Bool
  coreSectionsValid : Bool
  wasiImportsValid : Bool
  exports : List WasmExport
  deriving DecidableEq, Repr

def validateCoreModule (c : WasmContainer) : Bool :=
  c.magicValid && c.versionValid && c.coreSectionsValid

def validateWasiP1Module (c : WasmContainer) : Bool :=
  validateCoreModule c && c.wasiImportsValid

def wasiHasStartExport (c : WasmContainer) : Bool :=
  c.exports.any (fun e => decide (e.name = "_start") && decide (e.kind = .func))

def wasiHasMemoryExport (c : WasmContainer) : Bool :=
  c.exports.any (fun e => decide (e.name = "memory") && decide (e.kind = .memory))

def wasiHasStartAndMemoryExports (c : WasmContainer) : Bool :=
  wasiHasStartExport c && wasiHasMemoryExport c

/-- Target dispatch / container audit error taxonomy matching `TargetDispatchError`. -/
inductive AuditError where
  | verifyFailed (msg : String)
  | linkFailed (msg : String)
  | targetUnavailable (msg : String)
  | lowerFailed (msg : String)
  | unsupportedCombination (target stage : String)
  deriving DecidableEq, Repr

inductive AuditResult where
  | ok
  | err (e : AuditError)
  deriving DecidableEq, Repr

def auditWasmCore (c : WasmContainer) : AuditResult :=
  if validateCoreModule c then
    .ok
  else
    .err (.verifyFailed "Wasm32 core binary validation failed")

def auditWasiP1 (c : WasmContainer) : AuditResult :=
  if !(validateWasiP1Module c) then
    .err (.verifyFailed "WASI Preview 1 binary validation failed")
  else if !(wasiHasStartAndMemoryExports c) then
    .err (.verifyFailed "WASI Preview 1 binary missing required `_start` or `memory` export")
  else
    .ok

def liftLinkErr : AuditResult → AuditResult
  | .ok => .ok
  | .err (.verifyFailed m) => .err (.linkFailed m)
  | .err e => .err e

/-- Target-specific fail-closed object validator (`verify_object_bytes`). -/
def verifyObjectBytes (t : FullTarget) (obj : WasmContainer) : AuditResult :=
  match t with
  | .wasm32Wasi => auditWasiP1 obj
  | .wasm32Standalone => auditWasmCore obj
  | _ => .err (.unsupportedCombination t.slug "object-verify")

/-- Target-specific fail-closed linked validator (`verify_linked_bytes`). -/
def verifyLinkedBytes (t : FullTarget) (linked : WasmContainer) : AuditResult :=
  match t with
  | .wasm32Wasi => liftLinkErr (auditWasiP1 linked)
  | _ => .err (.unsupportedCombination t.slug "link-verify")

/-- Target-specific fail-closed `(obj, linked)` validator (`verify_container_bytes`). -/
def verifyContainerBytes (t : FullTarget) (obj linked : WasmContainer) : AuditResult :=
  match t with
  | .wasm32Wasi =>
    match auditWasiP1 obj with
    | .err e => .err e
    | .ok => auditWasiP1 linked
  | .wasm32Standalone =>
    match auditWasmCore obj with
    | .err e => .err e
    | .ok => auditWasmCore linked
  | _ => .err (.unsupportedCombination t.slug "container-verify")

/-- Exact ASCII character prefix `"TargetBlocker:"` matching `target_emit_common.zed`. -/
def targetBlockerPrefix : List Char :=
  ['T', 'a', 'r', 'g', 'e', 't', 'B', 'l', 'o', 'c', 'k', 'e', 'r', ':']

/-- `TargetBlocker:` prefix classifier over character sequences matching `is_target_blocker_msg`. -/
def isTargetBlockerMsg (msg : List Char) : Bool :=
  listStartsWith targetBlockerPrefix msg

/-- Preserves `lowerFailed` for non-TargetBlocker lowering errors while routing `TargetBlocker:`
    to `targetUnavailable` (E23-4 `#hdlFull`/`#mcuFull` contract). -/
def classifyLowerError (msg : List Char) : AuditError :=
  if isTargetBlockerMsg msg then .targetUnavailable (String.ofList msg) else .lowerFailed (String.ofList msg)

/-! ### WASI P1 Audit & Error Classification Theorems -/

theorem auditWasmCore_ok_iff (c : WasmContainer) :
    auditWasmCore c = .ok ↔ validateCoreModule c = true := by
  unfold auditWasmCore
  cases h : validateCoreModule c <;> simp

theorem auditWasiP1_ok_iff (c : WasmContainer) :
    auditWasiP1 c = .ok ↔
      validateWasiP1Module c = true ∧ wasiHasStartAndMemoryExports c = true := by
  unfold auditWasiP1
  cases h1 : validateWasiP1Module c <;> cases h2 : wasiHasStartAndMemoryExports c <;> simp

/-- WASI Preview 1 compliance strictly implies core WebAssembly validity. -/
theorem auditWasiP1_implies_auditWasmCore (c : WasmContainer)
    (h : auditWasiP1 c = .ok) : auditWasmCore c = .ok := by
  rw [auditWasiP1_ok_iff] at h
  rw [auditWasmCore_ok_iff]
  unfold validateWasiP1Module at h
  exact ((Bool.and_eq_true _ _).mp h.1).1

theorem verifyContainerBytes_wasi_ok_iff (obj linked : WasmContainer) :
    verifyContainerBytes .wasm32Wasi obj linked = .ok ↔
      auditWasiP1 obj = .ok ∧ auditWasiP1 linked = .ok := by
  unfold verifyContainerBytes
  cases hobj : auditWasiP1 obj with
  | ok => simp
  | err e => simp

theorem verifyContainerBytes_standalone_ok_iff (obj linked : WasmContainer) :
    verifyContainerBytes .wasm32Standalone obj linked = .ok ↔
      auditWasmCore obj = .ok ∧ auditWasmCore linked = .ok := by
  unfold verifyContainerBytes
  cases hobj : auditWasmCore obj with
  | ok => simp
  | err e => simp

/-- Missing `_start` function export causes fail-closed `verifyFailed` rejection under `#wasm32Wasi`. -/
theorem verifyContainerBytes_wasi_rejects_missing_start (obj linked : WasmContainer)
    (hmiss : wasiHasStartExport obj = false) :
    ∃ msg, verifyContainerBytes .wasm32Wasi obj linked = .err (.verifyFailed msg) := by
  unfold verifyContainerBytes auditWasiP1 wasiHasStartAndMemoryExports
  rw [hmiss]
  cases hval : validateWasiP1Module obj <;> simp

/-- Missing `memory` export causes fail-closed `verifyFailed` rejection under `#wasm32Wasi`. -/
theorem verifyContainerBytes_wasi_rejects_missing_memory (obj linked : WasmContainer)
    (hmiss : wasiHasMemoryExport obj = false) :
    ∃ msg, verifyContainerBytes .wasm32Wasi obj linked = .err (.verifyFailed msg) := by
  unfold verifyContainerBytes auditWasiP1 wasiHasStartAndMemoryExports
  rw [hmiss]
  cases hval : validateWasiP1Module obj <;> cases hst : wasiHasStartExport obj <;> simp

/-- Fail-closed separation: core-only Wasm modules do NOT pass WASI P1 container audit. -/
theorem verifyContainerBytes_wasi_strictly_stronger_than_core :
    ∃ c : WasmContainer,
      verifyContainerBytes .wasm32Standalone c c = .ok ∧
      verifyContainerBytes .wasm32Wasi c c ≠ .ok := by
  refine ⟨{ magicValid := true, versionValid := true, coreSectionsValid := true,
            wasiImportsValid := true, exports := [{ name := "main", kind := .func }] }, ?_, ?_⟩
  · decide
  · decide

theorem classifyLowerError_blocker_iff (msg : List Char) :
    classifyLowerError msg = .targetUnavailable (String.ofList msg) ↔ isTargetBlockerMsg msg = true := by
  unfold classifyLowerError
  cases h : isTargetBlockerMsg msg <;> simp

theorem classifyLowerError_nonblocker_iff (msg : List Char) :
    classifyLowerError msg = .lowerFailed (String.ofList msg) ↔ isTargetBlockerMsg msg = false := by
  unfold classifyLowerError
  cases h : isTargetBlockerMsg msg <;> simp

/-! ============================================================================
    PART 4: END-TO-END E23 PIPELINE COMPOSITION THEOREM
    ============================================================================ -/

/-- Outcome of the combined E23 reachability + export naming + WASI P1 audit pipeline. -/
structure E23WasiArtifact where
  plan : ReachablePlan
  filtered : ZirModule
  exportNames : List ExportName
  objContainer : WasmContainer
  linkedContainer : WasmContainer

/-- Composed E23 pipeline executing reachability filtering, lowerability verification,
    collision-free export naming, and strict WASI P1 container audit. -/
def runE23WasiPipeline (m : ZirModule) (exportName : ExportName) (reserved : List ExportName)
    (obj linked : WasmContainer) : Option E23WasiArtifact :=
  match computeReachableFuncs m m.entry with
  | none => none
  | some plan =>
    let filtered := filterReachableModule m plan
    if !filtered.allLowerable then
      none
    else
      let names := resolveUniqueFnNames m plan.order exportName reserved
      match verifyContainerBytes .wasm32Wasi obj linked with
      | .ok => some { plan, filtered, exportNames := names, objContainer := obj, linkedContainer := linked }
      | .err _ => none

/-- End-to-End E23 Composition Soundness Theorem:
    Whenever `runE23WasiPipeline` succeeds, all four invariants hold simultaneously:
    1. Every emitted function is transitively reachable from `m.entry` and the filtered module is lowerable.
    2. Entry-point operational semantics is preserved identically for all fuel bounds and inputs.
    3. Export names match `plan.order.length`, are non-empty, and are pairwise collision-free (`Nodup`).
    4. Both object and linked binaries satisfy full WASI P1 validation including `_start` and `memory` exports. -/
theorem runE23WasiPipeline_sound (m : ZirModule) (exportName : ExportName)
    (reserved : List ExportName) (obj linked : WasmContainer) (art : E23WasiArtifact)
    (h : runE23WasiPipeline m exportName reserved obj linked = some art) :
    (∀ fid, fid ∈ art.plan.order ↔ Reachable m m.entry fid) ∧
    art.filtered.allLowerable = true ∧
    (∀ fuel args, evalFunc fuel art.filtered 0 args = evalFunc fuel m m.entry args) ∧
    art.exportNames.length = art.plan.order.length ∧
    art.exportNames.Nodup ∧
    (∀ nm, nm ∈ art.exportNames → nm.isEmpty = false) ∧
    (validateWasiP1Module art.objContainer = true ∧ wasiHasStartAndMemoryExports art.objContainer = true) ∧
    (validateWasiP1Module art.linkedContainer = true ∧ wasiHasStartAndMemoryExports art.linkedContainer = true) := by
  unfold runE23WasiPipeline at h
  cases hplan : computeReachableFuncs m m.entry with
  | none => rw [hplan] at h; cases h
  | some plan =>
    rw [hplan] at h
    dsimp only at h
    cases hlow : (filterReachableModule m plan).allLowerable with
    | false => rw [hlow] at h; simp at h
    | true =>
      rw [hlow] at h
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte] at h
      cases hva : verifyContainerBytes .wasm32Wasi obj linked with
      | err e => rw [hva] at h; cases h
      | ok =>
        rw [hva] at h
        injection h with hart
        subst hart
        have hpair := (verifyContainerBytes_wasi_ok_iff obj linked).mp hva
        refine ⟨?_, hlow, ?_, ?_, ?_, ?_, ?_, ?_⟩
        · exact computeReachableFuncs_iff m m.entry plan hplan
        · intro fuel args
          exact filterReachable_entry_semantic_equiv m plan hplan fuel args
        · exact resolveUniqueFnNames_length m plan.order exportName reserved
        · exact resolveUniqueFnNames_nodup m plan.order exportName reserved
        · exact resolveUniqueFnNames_nonempty m plan.order exportName reserved
        · exact (auditWasiP1_ok_iff obj).mp hpair.1
        · exact (auditWasiP1_ok_iff linked).mp hpair.2

/-! ============================================================================
    PART 5: EXECUTABLE COUNTEREXAMPLES & REFUTATION WITNESSES (`decide`)
    ============================================================================ -/

/-- E23-2 Concrete Witness Module:
    - fid 0 (`dead_bad`): unreachable, uses OOB constant `I64_MAX + 99` and unsupported `#eq`.
    - fid 1 (`helper`): reachable, returns `param 0 + param 1`.
    - fid 2 (`main`, entry): calls `helper(40, 2)`. -/
def e23ReachModule : ZirModule := {
  funcs := [
    { name := .custom "dead_bad", arity := 0,
      body := .prim .eq (.constInt (I64_MAX + 99)) (.constInt (I64_MAX + 99)) },
    { name := .custom "helper", arity := 2,
      body := .prim .add (.param 0) (.param 1) },
    { name := .custom "main", arity := 0,
      body := .directCall 1 [.constInt 40, .constInt 2] }
  ],
  entry := 2
}

/-- Expected compacted reachability plan for `e23ReachModule`. -/
def e23ExpectedPlan : ReachablePlan :=
  { order := [2, 1], idMap := [(2, 0), (1, 1)] }

/-- Refutation of naive unfiltered lowering: `e23ReachModule.allLowerable = false` due to dead `dead_bad`. -/
theorem e23_refute_unfiltered_lowering :
    e23ReachModule.allLowerable = false := by
  decide

/-- Positive E23-2 witness: reachability filtering computes `[2, 1]`, drops `0`, passes lowerability,
    and preserves `main() = 42` in both original and compacted modules. -/
theorem e23_reachability_witness :
    computeReachableFuncs e23ReachModule 2 = some e23ExpectedPlan ∧
    (filterReachableModule e23ReachModule e23ExpectedPlan).allLowerable = true ∧
    evalFunc 4 e23ReachModule 2 [] = .vInt 42 ∧
    evalFunc 4 (filterReachableModule e23ReachModule e23ExpectedPlan) 0 [] = .vInt 42 := by
  decide

/-- E23-3 Concrete Witness Module:
    - fid 0: entry `main` calls fid 1 (empty), fid 2 (`zed_fn_1`), fid 3 (duplicate `main`). -/
def e23CollisionModule : ZirModule := {
  funcs := [
    { name := .custom "main", arity := 0,
      body := .prim .add (.directCall 1 [])
                (.prim .add (.directCall 2 []) (.directCall 3 [])) },
    { name := .custom "", arity := 0, body := .constInt 1 },
    { name := .zedFn 1, arity := 0, body := .constInt 2 },
    { name := .custom "main", arity := 0, body := .constInt 3 }
  ],
  entry := 0
}

/-- Naive synthetic naming without `userNames` lookahead collides on `zed_fn_1` when fid 1 is unnamed
    and fid 2 is user-declared `"zed_fn_1"`. -/
def naiveResolveWithoutUserLookahead (m : ZirModule) (order : List Nat) : List ExportName :=
  match order with
  | [] => []
  | _ :: rest =>
    let used0 := [ExportName.main]
    ExportName.main :: resolveTailNames m [] used0 rest

/-- Refutation of naive naming: without `userNames` lookahead, fid 1 steals `zed_fn_1` from user fid 2. -/
theorem e23_refute_naive_export_naming :
    (naiveResolveWithoutUserLookahead e23CollisionModule [0, 1, 2, 3])[2]? ≠ some (.zedFn 1) := by
  decide

/-- Positive E23-3 witness: `resolveUniqueFnNames` skips `zed_fn_1` for unnamed fid 1 (picking `zed_fn_2`),
    preserves user `zed_fn_1` for fid 2, assigns `zed_fn_3` for duplicate `main` fid 3, and is `Nodup`. -/
theorem e23_export_collision_guard_witness :
    let names := resolveUniqueFnNames e23CollisionModule [0, 1, 2, 3] (.custom "main") []
    names = [.custom "main", .zedFn 2, .zedFn 1, .zedFn 3] ∧ names.Nodup := by
  decide

/-- E23-4 Concrete Containers: core-only Wasm vs compliant WASI Preview 1 command binary. -/
def e23CoreOnlyWasm : WasmContainer := {
  magicValid := true,
  versionValid := true,
  coreSectionsValid := true,
  wasiImportsValid := true,
  exports := [{ name := "main", kind := .func }]
}

def e23ValidWasiP1 : WasmContainer := {
  magicValid := true,
  versionValid := true,
  coreSectionsValid := true,
  wasiImportsValid := true,
  exports := [{ name := "_start", kind := .func }, { name := "memory", kind := .memory }]
}

/-- Refutation of weak core-Wasm fallthrough: `e23CoreOnlyWasm` passes standalone core audit
    but is rejected with `verifyFailed` under `#wasm32Wasi`, while `e23ValidWasiP1` passes. -/
theorem e23_wasi_audit_refutation_and_witness :
    verifyContainerBytes .wasm32Standalone e23CoreOnlyWasm e23CoreOnlyWasm = .ok ∧
    verifyContainerBytes .wasm32Wasi e23CoreOnlyWasm e23CoreOnlyWasm =
      .err (.verifyFailed "WASI Preview 1 binary missing required `_start` or `memory` export") ∧
    verifyContainerBytes .wasm32Wasi e23ValidWasiP1 e23ValidWasiP1 = .ok ∧
    verifyContainerBytes .hdlSystemVerilog e23ValidWasiP1 e23ValidWasiP1 =
      .err (.unsupportedCombination "hdl-systemverilog" "container-verify") := by
  decide

/-- E23-4 TargetBlocker routing witness: `"TargetBlocker:..."` -> `targetUnavailable`, else `lowerFailed`. -/
theorem e23_target_blocker_classification_witness :
    let blockerMsg : List Char := targetBlockerPrefix ++ [' ', 'H', 'D', 'L']
    let lowerMsg : List Char := ['e', 'm', 'p', 't', 'y']
    classifyLowerError blockerMsg = .targetUnavailable (String.ofList blockerMsg) ∧
    classifyLowerError lowerMsg = .lowerFailed (String.ofList lowerMsg) := by
  decide

/-- Full end-to-end E23 pipeline witness checked by `decide`. -/
theorem e23_full_pipeline_witness :
    (runE23WasiPipeline e23ReachModule (.custom "main") [] e23ValidWasiP1 e23ValidWasiP1).isSome = true ∧
    (runE23WasiPipeline e23ReachModule (.custom "main") [] e23CoreOnlyWasm e23CoreOnlyWasm).isNone = true := by
  decide

end ZedVerify.Stage1E23ReachabilityWasiAuditSound
