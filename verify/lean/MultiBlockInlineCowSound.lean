/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Multi-Block Hot-Helper Inlining with COW-Mutation Budget Gating
  (CFG Alpha-Renaming, Block-Param/PHI Rewiring, Exact Perceus RC Ownership
   Preservation at Call/Return Boundaries, and Monotonic Bounded Code-Size Growth)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/MultiBlockInlineCowSound.lean
  Mirrors:
    - zed/selfhost/stage1_driver/ir_opt_inline_multi.zed
      (`inline_multi_block_call`, `inline_callee_targets_blk0`, `emit_mapped_inst`)
    - zed/selfhost/stage1_driver/ir_opt_pgo_inline.zed
      (`InlineBudgetConfig`, `score_callsite_pgo`, `compute_callee_meta`, `rc_caller`,
       `plan_workspace_inlines_with_exts`)

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `admit`, zero custom `axiom`,
  zero `unsafe`, zero `implemented_by`, zero `extern`, zero `partial`,
  zero `native_decide`, zero `Lean.ofReduceBool`) covering:

    Part 1 — Perceus RC Heap, Values, COW Array Semantics & Exact Ownership Conservation
      - `Val`, `HeapObj`, `Heap`, `heapDup`, `heapDrop`, `heapAlloc`, `heapCowPush`
      - Exact RC conservation laws: `heapDup_totalRc`, `heapDrop_totalRc`,
        `heapAlloc_totalRc`, `heapCowPush_totalRc`
      - Unique in-place COW (`heapCowPush_unique_in_place`) vs. shared clone
        (`heapCowPush_shared_clones`)
      - Perceus dup/drop cancellation (`heapDup_then_drop_cancel`) and commutation

    Part 2 — Low-ZIR Multi-Block SSA IR, Parallel Edge-PHIs & Inductive Operational Semantics
      - `PhiMove`, `Inst`, `Term`, `Block`, `IrFunc`, `Program`
      - Parallel-copy edge-PHI semantics (`evalPhiMoves`) vs. buggy sequential (`evalPhiMovesSeq`)
      - Mutually inductive operational semantics (`EvalInsts`, `EvalCFG`)
      - Determinism (`evalInsts_det`, `evalCFG_det`) and instruction-list append/split laws
      - Structurally recursive fuel-bounded evaluator (`execCFG`) proved sound w.r.t. `EvalCFG`

    Part 3 — Multi-Block CFG Alpha-Renaming & Block-Param / PHI Rewiring
      - `calleeTargetsBlk0`, `mapCallerBlk`, `mapCalleeBlk`, `renameInst`, `renameCalleeTerm`,
        `renameCalleeBlock`, `inlineMultiBlock`
      - Block-index injectivity and pairwise disjointness (`mapCallerBlk_injective`,
        `mapCalleeBlk_injective`, `caller_callee_blocks_disjoint`, `contBlk_disjoint_*`)
      - Exact block-lookup lemmas (`inlineMultiBlock_get_pre`, `inlineMultiBlock_get_prefix`,
        `inlineMultiBlock_get_callee`, `inlineMultiBlock_get_cont`, `inlineMultiBlock_get_post`)
      - Exact block-count and instruction-count formulas

    Part 4 — Semantic Soundness & Exact Perceus RC Ownership Preservation at Call/Return Boundaries
      - Simulation invariants `EnvAgreesBelow` and `EnvRefinesShifted`
      - `stepLocalInst_rename_sim`, `evalPhiMoves_rename_sim`, `evalInsts_rename_sim`
      - `callee_cfg_inline_simulation` (arbitrary multi-block/looping callee CFG)
      - Master Theorem `multiBlock_inline_sound`: full caller+callee semantic equivalence
        across arbitrary caller loops, branches, and multi-exit callees
      - Exact Perceus RC conservation at call/return boundaries (`perceus_call_boundary_rc_conserved`)
        and cancelling boundary `rcDup`/`rcDrop` elision (`perceus_dup_drop_boundary_elision_sound`)

    Part 5 — COW-Mutation Budget Gating & Monotonic Bounded Code-Size Growth
      - `cowOpCount`, `callsiteCount`, `cowDeny` (exact mirror of `ir_opt_pgo_inline.zed`)
      - `cowDeny_false_bounds_cow_sites`: `cowDeny = false` implies `cowOpCount g * callsiteCount f fid ≤ 1`
      - Fail-closed PGO cost model (`InlineBudgetConfig`, `CallsiteTier`, `InlineDecision`,
        `scoreCallsite`) and denial theorems (`@cryptosafe`, recursive, cold, COW, host features, budget)
      - Greedy workspace planner (`planInlines`): monotonicity (`planInlinesAux_monotone`) and
        strict per-caller code-size growth bound (`planInlines_bounded_growth`)

    Part 6 — Adversarial Negative-Control Counterexample Theorems (`¬ ...`)
      - Missing alpha-renaming causes caller variable capture
      - Sequential instead of parallel PHI evaluation corrupts swap moves
      - Unsplit block-0 back-edge re-executes caller prefix and corrupts RC balance
      - Unbalanced RC boundary (double-drop fault and missing-drop leak)
      - Removing `cowDeny` allows arbitrary COW site multiplication
      - Removing `maxCallerGrowthOps` allows exponential `2^n` code-size blowup

    Part 7 — Executable Kernel-Checked Positive Witnesses & Zero-Trust Axiom Audit (`#guard_msgs`)

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/MultiBlockInlineCowSound.lean
-/

namespace ZedVerify.MultiBlockInlineCowSound

/-! ============================================================================
    Part 1: Perceus RC Heap, Values, COW Array Semantics & Ownership Conservation
    ============================================================================ -/

/-- Runtime values in the Low-ZIR multi-block inliner model. -/
inductive Val where
  | i64 (n : Int)
  | rcPtr (addr : Nat)
  | unit
  deriving DecidableEq, Repr

/-- Heap-allocated Perceus RC-managed array object. `rc = 0` denotes a freed slot. -/
structure HeapObj where
  rc : Nat
  elems : List Int
  deriving DecidableEq, Repr

/-- Finite address-indexed heap; fresh allocations append at index `h.length`. -/
abbrev Heap := List HeapObj

/-- Total live reference count across all heap slots. -/
def heapTotalRc (h : Heap) : Nat :=
  (h.map (·.rc)).sum

/-- Perceus `rc_dup`: increments `rc` of a live (`rc > 0`) object; faults (`none`) if freed or OOB. -/
def heapDup (h : Heap) (a : Nat) : Option Heap :=
  match h[a]? with
  | some obj =>
    if obj.rc > 0 then
      some (h.set a { obj with rc := obj.rc + 1 })
    else
      none
  | none => none

/-- Perceus `rc_drop`: decrements `rc` of a live (`rc > 0`) object; faults (`none`) on double-free or OOB. -/
def heapDrop (h : Heap) (a : Nat) : Option Heap :=
  match h[a]? with
  | some obj =>
    if obj.rc > 0 then
      some (h.set a { obj with rc := obj.rc - 1 })
    else
      none
  | none => none

/-- Fresh Perceus array allocation with initial reference count `1`. -/
def heapAlloc (h : Heap) (xs : List Int) : Heap × Nat :=
  (h ++ [{ rc := 1, elems := xs }], h.length)

/-- Perceus Copy-on-Write array push (`s1_arr_push`):
    - If `rc = 1` (uniquely owned): mutates in place with zero allocation (`a' = a`, `rc = 1`).
    - If `rc > 1` (shared): decrements old `rc` by 1 and allocates a unique clone (`rc = 1`).
    - If `rc = 0` or OOB: faults (`none`). -/
def heapCowPush (h : Heap) (a : Nat) (x : Int) : Option (Heap × Nat) :=
  match h[a]? with
  | some obj =>
    if obj.rc == 0 then
      none
    else if obj.rc == 1 then
      some (h.set a { rc := 1, elems := obj.elems ++ [x] }, a)
    else
      let h1 := h.set a { obj with rc := obj.rc - 1 }
      some (h1 ++ [{ rc := 1, elems := obj.elems ++ [x] }], h1.length)
  | none => none

private theorem list_sum_append (l₁ l₂ : List Nat) :
    (l₁ ++ l₂).sum = l₁.sum + l₂.sum := by
  induction l₁ with
  | nil => simp
  | cons x xs ih => simp [ih, Nat.add_assoc]

private theorem list_map_set {α β : Type} (f : α → β) (l : List α) (i : Nat) (x : α) :
    (l.set i x).map f = (l.map f).set i (f x) := by
  induction l generalizing i with
  | nil => simp
  | cons y ys ih =>
    cases i with
    | zero => simp
    | succ k => simp [ih]

private theorem list_set_eq_self {α : Type} (l : List α) (i : Nat) (x : α)
    (hget : l[i]? = some x) : l.set i x = l := by
  induction l generalizing i with
  | nil => simp at hget
  | cons y ys ih =>
    cases i with
    | zero =>
      simp at hget
      subst hget
      rfl
    | succ k =>
      simp at hget
      simp [ih k hget]

private theorem list_getElem?_some_lt {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : i < l.length := by
  by_cases hlt : i < l.length
  · exact hlt
  · have hge : l.length ≤ i := Nat.le_of_not_lt hlt
    rw [List.getElem?_eq_none hge] at h
    cases h

private theorem list_split_at_getElem? {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) :
    l = l.take i ++ [x] ++ l.drop (i + 1) := by
  induction l generalizing i with
  | nil => simp at h
  | cons y ys ih =>
    cases i with
    | zero =>
      simp at h
      subst h
      rfl
    | succ k =>
      simp at h
      have hrec := ih h
      simp only [List.take_succ_cons, List.drop_succ_cons, List.cons_append]
      exact congrArg (y :: ·) hrec

private theorem list_sum_set (l : List Nat) (i : Nat) (v old : Nat)
    (hget : l[i]? = some old) :
    (l.set i v).sum + old = l.sum + v := by
  induction l generalizing i with
  | nil => simp at hget
  | cons y ys ih =>
    cases i with
    | zero =>
      simp at hget
      subst hget
      simp
      omega
    | succ k =>
      simp at hget
      have hrec := ih k hget
      simp
      omega

private theorem heapTotalRc_set (h : Heap) (a : Nat) (old newObj : HeapObj)
    (hget : h[a]? = some old) :
    heapTotalRc (h.set a newObj) + old.rc = heapTotalRc h + newObj.rc := by
  unfold heapTotalRc
  rw [list_map_set]
  have hget' : (h.map (·.rc))[a]? = some old.rc := by
    simp [hget]
  exact list_sum_set (h.map (·.rc)) a newObj.rc old.rc hget'

private theorem heapTotalRc_append (h₁ h₂ : Heap) :
    heapTotalRc (h₁ ++ h₂) = heapTotalRc h₁ + heapTotalRc h₂ := by
  unfold heapTotalRc
  rw [List.map_append, list_sum_append]

/-- `heapDup` increases total heap RC by exactly `1`. -/
theorem heapDup_totalRc {h h' : Heap} {a : Nat}
    (hdup : heapDup h a = some h') :
    heapTotalRc h' = heapTotalRc h + 1 := by
  unfold heapDup at hdup
  cases hget : h[a]? with
  | none => simp [hget] at hdup
  | some obj =>
    simp [hget] at hdup
    rcases hdup with ⟨hpos, rfl⟩
    have hset := heapTotalRc_set h a obj { obj with rc := obj.rc + 1 } hget
    simp at hset
    omega

/-- `heapDrop` decreases total heap RC by exactly `1`. -/
theorem heapDrop_totalRc {h h' : Heap} {a : Nat}
    (hdrop : heapDrop h a = some h') :
    heapTotalRc h' + 1 = heapTotalRc h := by
  unfold heapDrop at hdrop
  cases hget : h[a]? with
  | none => simp [hget] at hdrop
  | some obj =>
    simp [hget] at hdrop
    rcases hdrop with ⟨hpos, rfl⟩
    have hset := heapTotalRc_set h a obj { obj with rc := obj.rc - 1 } hget
    simp at hset
    omega

/-- `heapAlloc` increases total heap RC by exactly `1`. -/
theorem heapAlloc_totalRc (h : Heap) (xs : List Int) :
    heapTotalRc (heapAlloc h xs).1 = heapTotalRc h + 1 := by
  unfold heapAlloc
  rw [heapTotalRc_append]
  simp [heapTotalRc]

/-- Exact Perceus RC conservation for COW array push: whether mutating in place (`rc = 1`)
    or cloning on share (`rc > 1`), total live heap RC is strictly invariant. -/
theorem heapCowPush_totalRc {h h' : Heap} {a a' : Nat} {x : Int}
    (hcow : heapCowPush h a x = some (h', a')) :
    heapTotalRc h' = heapTotalRc h := by
  unfold heapCowPush at hcow
  cases hget : h[a]? with
  | none => simp [hget] at hcow
  | some obj =>
    simp [hget] at hcow
    by_cases h0 : obj.rc = 0
    · simp [h0] at hcow
    · by_cases h1 : obj.rc = 1
      · simp [h1] at hcow
        rcases hcow with ⟨rfl, rfl⟩
        have hset := heapTotalRc_set h a obj { rc := 1, elems := obj.elems ++ [x] } hget
        simp [h1] at hset
        omega
      · simp [h0, h1] at hcow
        rcases hcow with ⟨rfl, rfl⟩
        rw [heapTotalRc_append]
        have hset := heapTotalRc_set h a obj { obj with rc := obj.rc - 1 } hget
        simp [heapTotalRc] at hset ⊢
        omega

/-- Unique-owner COW fast path (`rc = 1`) mutates in place with zero allocation. -/
theorem heapCowPush_unique_in_place {h : Heap} {a : Nat} {obj : HeapObj} {x : Int}
    (hget : h[a]? = some obj) (hrc : obj.rc = 1) :
    ∃ h', heapCowPush h a x = some (h', a) ∧
          h'.length = h.length ∧
          h'[a]? = some { rc := 1, elems := obj.elems ++ [x] } := by
  have hlt : a < h.length := list_getElem?_some_lt hget
  refine ⟨h.set a { rc := 1, elems := obj.elems ++ [x] }, ?_, ?_, ?_⟩
  · simp [heapCowPush, hget, hrc]
  · simp
  · simp [hlt]

/-- Shared-owner COW slow path (`rc > 1`) decrements the old slot and allocates a fresh `rc = 1` clone. -/
theorem heapCowPush_shared_clones {h : Heap} {a : Nat} {obj : HeapObj} {x : Int}
    (hget : h[a]? = some obj) (hrc : obj.rc > 1) :
    ∃ h', heapCowPush h a x = some (h', h.length) ∧
          h'.length = h.length + 1 ∧
          h'[a]? = some { obj with rc := obj.rc - 1 } ∧
          h'[h.length]? = some { rc := 1, elems := obj.elems ++ [x] } := by
  have h0 : obj.rc ≠ 0 := by omega
  have h1 : obj.rc ≠ 1 := by omega
  have hlt : a < h.length := list_getElem?_some_lt hget
  let h1Heap := h.set a { obj with rc := obj.rc - 1 }
  refine ⟨h1Heap ++ [{ rc := 1, elems := obj.elems ++ [x] }], ?_, ?_, ?_, ?_⟩
  · simp [heapCowPush, hget, h0, h1, h1Heap]
  · simp [h1Heap]
  · have hlt1 : a < h1Heap.length := by simp [h1Heap, hlt]
    rw [List.getElem?_append_left hlt1]
    simp [h1Heap, hlt]
  · have hlen : h1Heap.length = h.length := by simp [h1Heap]
    rw [← hlen, List.getElem?_append_right (Nat.le_refl _)]
    simp

/-- Exact Perceus `rc_dup` followed by `rc_drop` on the same live address cancels identically. -/
theorem heapDup_then_drop_cancel {h : Heap} {a : Nat} {obj : HeapObj}
    (hget : h[a]? = some obj) (hpos : obj.rc > 0) :
    (heapDup h a).bind (fun h1 => heapDrop h1 a) = some h := by
  have hlt : a < h.length := list_getElem?_some_lt hget
  simp only [heapDup, hget, hpos, ↓reduceIte, Option.bind, heapDrop]
  have hget1 : (h.set a { obj with rc := obj.rc + 1 })[a]? = some { obj with rc := obj.rc + 1 } := by
    simp [hlt]
  rw [hget1]
  have hpos1 : obj.rc + 1 > 0 := by omega
  simp only [hpos1, ↓reduceIte, Nat.add_sub_cancel]
  rw [List.set_set]
  have hobj_eq : ({ rc := obj.rc, elems := obj.elems } : HeapObj) = obj := by
    cases obj; rfl
  rw [hobj_eq, list_set_eq_self h a obj hget]

/-- `heapDup` and `heapDrop` on distinct addresses commute. -/
theorem heapDup_drop_commute {h : Heap} {a b : Nat} (hne : a ≠ b) :
    (heapDup h a).bind (fun h1 => heapDrop h1 b) =
    (heapDrop h b).bind (fun h1 => heapDup h1 a) := by
  unfold heapDup heapDrop
  cases ha : h[a]? with
  | none =>
    cases hb : h[b]? with
    | none => rfl
    | some ob =>
      by_cases hpb : ob.rc > 0
      · simp [hpb, List.getElem?_set_ne hne.symm, ha]
      · simp [hpb]
  | some oa =>
    cases hb : h[b]? with
    | none =>
      by_cases hpa : oa.rc > 0
      · simp [hpa, List.getElem?_set_ne hne, hb]
      · simp [hpa]
    | some ob =>
      by_cases hpa : oa.rc > 0 <;> by_cases hpb : ob.rc > 0
      · simp only [hpa, hpb, ↓reduceIte, Option.bind,
                   List.getElem?_set_ne hne, List.getElem?_set_ne hne.symm, ha, hb]
        rw [List.set_comm _ _ hne]
      · simp [hpa, hpb, List.getElem?_set_ne hne, hb]
      · simp [hpa, hpb, List.getElem?_set_ne hne.symm, ha]
      · simp [hpa, hpb]


/-! ============================================================================
    Part 2: Low-ZIR Multi-Block SSA IR, Parallel Edge-PHIs & Operational Semantics
    ============================================================================ -/

/-- One parallel block-parameter / PHI move attached to a `jmp` edge (`phi_dsts` / `phi_srcs`). -/
structure PhiMove where
  dst : Nat
  src : Nat
  deriving DecidableEq, Repr

/-- Low-ZIR instructions covering arithmetic, Perceus RC ops, COW array push, and direct calls. -/
inductive Inst where
  | constI64 (dst : Nat) (k : Int)
  | addI64 (dst : Nat) (lhs rhs : Nat)
  | subI64 (dst : Nat) (lhs rhs : Nat)
  | allocArr (dst : Nat) (init : List Int)
  | rcDup (src : Nat)
  | rcDrop (src : Nat)
  | cowPush (dst : Nat) (arr val : Nat)
  | call (dst : Nat) (callee : Nat) (args : List Nat)
  deriving DecidableEq, Repr

/-- Low-ZIR basic-block terminators (`IR[#jmp]` with parallel PHIs, `IR[#br_if]`, `IR[#ret]`). -/
inductive Term where
  | jmp (target : Nat) (phis : List PhiMove)
  | brIf (cond : Nat) (thenBlk elseBlk : Nat)
  | ret (val : Nat)
  deriving DecidableEq, Repr

/-- A single SSA basic block with optional block parameters, body instructions, and terminator. -/
structure Block where
  params : List Nat
  insts : List Inst
  term : Term
  deriving DecidableEq, Repr

/-- A Low-ZIR function with entry parameters, CFG basic blocks, `@cryptosafe`, and host-feature mask. -/
structure IrFunc where
  params : List Nat
  blocks : List Block
  cryptosafe : Bool := false
  hostFeatures : Nat := 0
  deriving DecidableEq, Repr

/-- Workspace function table mapping function IDs to `IrFunc`. -/
abbrev Program := Nat → Option IrFunc

/-- SSA variable environment mapping variable IDs to runtime `Val`. -/
abbrev Env := Nat → Option Val

/-- Empty SSA environment. -/
def emptyEnv : Env := fun _ => none

/-- Functional environment update. -/
def envSet (env : Env) (x : Nat) (v : Val) : Env :=
  fun y => if y == x then some v else env y

theorem envSet_same (env : Env) (x : Nat) (v : Val) :
    envSet env x v x = some v := by
  simp [envSet]

theorem envSet_ne (env : Env) (x y : Nat) (v : Val) (hne : y ≠ x) :
    envSet env x v y = env y := by
  have hbeq : (y == x) = false := beq_false_of_ne hne
  simp [envSet, hbeq]

/-- Looks up a list of variables simultaneously in `env`. -/
def lookupAll (env : Env) : List Nat → Option (List Val)
  | [] => some []
  | x :: xs =>
    match env x, lookupAll env xs with
    | some v, some vs => some (v :: vs)
    | _, _ => none

theorem lookupAll_length {env : Env} {xs : List Nat} {vs : List Val}
    (h : lookupAll env xs = some vs) : vs.length = xs.length := by
  induction xs generalizing vs with
  | nil =>
    simp [lookupAll] at h
    subst h
    rfl
  | cons x xs ih =>
    simp only [lookupAll] at h
    cases hx : env x with
    | none => simp [hx] at h
    | some v =>
      cases hxs : lookupAll env xs with
      | none => simp [hx, hxs] at h
      | some rest =>
        simp [hx, hxs] at h
        subst h
        simp [ih hxs]

/-- Writes a list of `(var, val)` pairs into `env`. -/
def writeAll (env : Env) (pairs : List (Nat × Val)) : Env :=
  pairs.foldl (fun acc kv => envSet acc kv.1 kv.2) env

/-- Parallel (simultaneous) PHI edge-move evaluation: reads ALL `src` variables from `env`
    before writing ANY `dst` variable, preserving SSA block-parameter swap semantics. -/
def evalPhiMoves (env : Env) (phis : List PhiMove) : Option Env :=
  match lookupAll env (phis.map (·.src)) with
  | none => none
  | some vals => some (writeAll env ((phis.map (·.dst)).zip vals))

/-- Buggy sequential PHI evaluation (used in Negative Control #2 to prove parallel semantics
    is mandatory for swap-bearing PHI edges). -/
def evalPhiMovesSeq (env : Env) : List PhiMove → Option Env
  | [] => some env
  | m :: ms =>
    match env m.src with
    | none => none
    | some v => evalPhiMovesSeq (envSet env m.dst v) ms

/-- Single-step operational semantics for all non-`call` Low-ZIR instructions. -/
def stepLocalInst (h : Heap) (env : Env) : Inst → Option (Heap × Env)
  | .constI64 dst k =>
    some (h, envSet env dst (.i64 k))
  | .addI64 dst lhs rhs =>
    match env lhs, env rhs with
    | some (.i64 a), some (.i64 b) => some (h, envSet env dst (.i64 (a + b)))
    | _, _ => none
  | .subI64 dst lhs rhs =>
    match env lhs, env rhs with
    | some (.i64 a), some (.i64 b) => some (h, envSet env dst (.i64 (a - b)))
    | _, _ => none
  | .allocArr dst init =>
    let (h', addr) := heapAlloc h init
    some (h', envSet env dst (.rcPtr addr))
  | .rcDup src =>
    match env src with
    | some (.rcPtr addr) =>
      match heapDup h addr with
      | some h' => some (h', env)
      | none => none
    | _ => none
  | .rcDrop src =>
    match env src with
    | some (.rcPtr addr) =>
      match heapDrop h addr with
      | some h' => some (h', env)
      | none => none
    | _ => none
  | .cowPush dst arr val =>
    match env arr, env val with
    | some (.rcPtr addr), some (.i64 x) =>
      match heapCowPush h addr x with
      | some (h', addr') => some (h', envSet env dst (.rcPtr addr'))
      | none => none
    | _, _ => none
  | .call _ _ _ => none

mutual
  /-- Inductive operational semantics for executing an instruction sequence within a block. -/
  inductive EvalInsts (P : Program) : Heap → Env → List Inst → Heap → Env → Prop where
    | nil (h : Heap) (env : Env) :
        EvalInsts P h env [] h env
    | localStep {h h1 h2 : Heap} {env env1 env2 : Env} {inst : Inst} {rest : List Inst}
        (hstep : stepLocalInst h env inst = some (h1, env1))
        (hrest : EvalInsts P h1 env1 rest h2 env2) :
        EvalInsts P h env (inst :: rest) h2 env2
    | callStep {h h1 h2 : Heap} {env env2 : Env} {dst : Nat} {fid : Nat}
        {args : List Nat} {rest : List Inst} {g : IrFunc} {argVals : List Val} {rv : Val}
        (hfn : P fid = some g)
        (hlen : g.params.length = args.length)
        (hargs : lookupAll env args = some argVals)
        (hcall : EvalCFG P g 0 h (writeAll emptyEnv (g.params.zip argVals)) h1 rv)
        (hrest : EvalInsts P h1 (envSet env dst rv) rest h2 env2) :
        EvalInsts P h env (.call dst fid args :: rest) h2 env2

  /-- Inductive operational semantics for multi-block CFG execution from block `b` to `ret`. -/
  inductive EvalCFG (P : Program) : IrFunc → Nat → Heap → Env → Heap → Val → Prop where
    | retStep {f : IrFunc} {b : Nat} {blk : Block} {h h1 : Heap} {env env1 : Env}
        {rvVar : Nat} {rv : Val}
        (hblk : f.blocks[b]? = some blk)
        (hinsts : EvalInsts P h env blk.insts h1 env1)
        (hterm : blk.term = .ret rvVar)
        (hval : env1 rvVar = some rv) :
        EvalCFG P f b h env h1 rv
    | jmpStep {f : IrFunc} {b tgt : Nat} {blk : Block} {phis : List PhiMove}
        {h h1 h2 : Heap} {env env1 env2 : Env} {rv : Val}
        (hblk : f.blocks[b]? = some blk)
        (hinsts : EvalInsts P h env blk.insts h1 env1)
        (hterm : blk.term = .jmp tgt phis)
        (hphi : evalPhiMoves env1 phis = some env2)
        (hnext : EvalCFG P f tgt h1 env2 h2 rv) :
        EvalCFG P f b h env h2 rv
    | brTrue {f : IrFunc} {b tb eb : Nat} {blk : Block} {cond : Nat} {k : Int}
        {h h1 h2 : Heap} {env env1 : Env} {rv : Val}
        (hblk : f.blocks[b]? = some blk)
        (hinsts : EvalInsts P h env blk.insts h1 env1)
        (hterm : blk.term = .brIf cond tb eb)
        (hcond : env1 cond = some (.i64 k))
        (hne : k ≠ 0)
        (hnext : EvalCFG P f tb h1 env1 h2 rv) :
        EvalCFG P f b h env h2 rv
    | brFalse {f : IrFunc} {b tb eb : Nat} {blk : Block} {cond : Nat}
        {h h1 h2 : Heap} {env env1 : Env} {rv : Val}
        (hblk : f.blocks[b]? = some blk)
        (hinsts : EvalInsts P h env blk.insts h1 env1)
        (hterm : blk.term = .brIf cond tb eb)
        (hcond : env1 cond = some (.i64 0))
        (hnext : EvalCFG P f eb h1 env1 h2 rv) :
        EvalCFG P f b h env h2 rv
end

/-- Composing `EvalInsts` across list append. -/
theorem evalInsts_append {P : Program} {h0 h1 h2 : Heap} {e0 e1 e2 : Env}
    {is1 is2 : List Inst}
    (hfirst : EvalInsts P h0 e0 is1 h1 e1)
    (hsecond : EvalInsts P h1 e1 is2 h2 e2) :
    EvalInsts P h0 e0 (is1 ++ is2) h2 e2 := by
  match hfirst with
  | .nil _ _ => exact hsecond
  | .localStep hstep hrest =>
    exact .localStep hstep (evalInsts_append hrest hsecond)
  | .callStep hfn hlen hargs hcall hrest =>
    exact .callStep hfn hlen hargs hcall (evalInsts_append hrest hsecond)

/-- Splitting `EvalInsts` across list append. -/
theorem evalInsts_split {P : Program} {h0 h2 : Heap} {e0 e2 : Env}
    {is1 is2 : List Inst}
    (h : EvalInsts P h0 e0 (is1 ++ is2) h2 e2) :
    ∃ h1 e1, EvalInsts P h0 e0 is1 h1 e1 ∧ EvalInsts P h1 e1 is2 h2 e2 := by
  induction is1 generalizing h0 e0 with
  | nil => exact ⟨h0, e0, .nil h0 e0, h⟩
  | cons inst rest ih =>
    cases h with
    | localStep hstep hrest =>
      rcases ih hrest with ⟨h1, e1, hr1, hr2⟩
      exact ⟨h1, e1, .localStep hstep hr1, hr2⟩
    | callStep hfn hlen hargs hcall hrest =>
      rcases ih hrest with ⟨h1, e1, hr1, hr2⟩
      exact ⟨h1, e1, .callStep hfn hlen hargs hcall hr1, hr2⟩

mutual
  /-- Determinism of `EvalInsts`. -/
  theorem evalInsts_det {P : Program} {h h1 h2 : Heap} {e e1 e2 : Env} {is : List Inst}
      (d1 : EvalInsts P h e is h1 e1) (d2 : EvalInsts P h e is h2 e2) :
      h1 = h2 ∧ e1 = e2 := by
    match d1, d2 with
    | .nil _ _, .nil _ _ => exact ⟨rfl, rfl⟩
    | .localStep hs1 hr1, .localStep hs2 hr2 =>
      rw [hs1] at hs2
      injection hs2 with hp
      injection hp with hh he
      subst hh; subst he
      exact evalInsts_det hr1 hr2
    | .localStep hs1 _, .callStep _ _ _ _ _ =>
      simp [stepLocalInst] at hs1
    | .callStep _ _ _ _ _, .localStep hs2 _ =>
      simp [stepLocalInst] at hs2
    | .callStep hf1 _ ha1 hc1 hr1, .callStep hf2 _ ha2 hc2 hr2 =>
      rw [hf1] at hf2; injection hf2 with hg; subst hg
      rw [ha1] at ha2; injection ha2 with hav; subst hav
      have ⟨hh, hv⟩ := evalCFG_det hc1 hc2
      subst hh; subst hv
      exact evalInsts_det hr1 hr2

  /-- Determinism of `EvalCFG`. -/
  theorem evalCFG_det {P : Program} {f : IrFunc} {b : Nat} {h h1 h2 : Heap} {e : Env} {v1 v2 : Val}
      (d1 : EvalCFG P f b h e h1 v1) (d2 : EvalCFG P f b h e h2 v2) :
      h1 = h2 ∧ v1 = v2 := by
    match d1, d2 with
    | .retStep hb1 hi1 ht1 hv1, .retStep hb2 hi2 ht2 hv2 =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk
      rw [ht1] at ht2; injection ht2 with hrv; subst hrv
      have ⟨hh, he⟩ := evalInsts_det hi1 hi2
      subst hh; subst he
      rw [hv1] at hv2; injection hv2 with hv
      exact ⟨rfl, hv⟩
    | .jmpStep hb1 hi1 ht1 hp1 hn1, .jmpStep hb2 hi2 ht2 hp2 hn2 =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk
      rw [ht1] at ht2; injection ht2 with htgt hph; subst htgt; subst hph
      have ⟨hh, he⟩ := evalInsts_det hi1 hi2
      subst hh; subst he
      rw [hp1] at hp2; injection hp2 with he2; subst he2
      exact evalCFG_det hn1 hn2
    | .brTrue hb1 hi1 ht1 hc1 _ hn1, .brTrue hb2 hi2 ht2 hc2 _ hn2 =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk
      rw [ht1] at ht2; injection ht2 with hc htb heb; subst hc; subst htb; subst heb
      have ⟨hh, he⟩ := evalInsts_det hi1 hi2
      subst hh; subst he
      exact evalCFG_det hn1 hn2
    | .brFalse hb1 hi1 ht1 hc1 hn1, .brFalse hb2 hi2 ht2 hc2 hn2 =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk
      rw [ht1] at ht2; injection ht2 with hc htb heb; subst hc; subst htb; subst heb
      have ⟨hh, he⟩ := evalInsts_det hi1 hi2
      subst hh; subst he
      exact evalCFG_det hn1 hn2
    | .brTrue hb1 hi1 ht1 hc1 hne _, .brFalse hb2 hi2 ht2 hc2 _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk
      rw [ht1] at ht2; injection ht2 with hc _ _; subst hc
      have ⟨hh, he⟩ := evalInsts_det hi1 hi2
      subst hh; subst he
      rw [hc1] at hc2; injection hc2 with hv; injection hv with hk
      exact False.elim (hne hk)
    | .brFalse hb1 hi1 ht1 hc1 _, .brTrue hb2 hi2 ht2 hc2 hne _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk
      rw [ht1] at ht2; injection ht2 with hc _ _; subst hc
      have ⟨hh, he⟩ := evalInsts_det hi1 hi2
      subst hh; subst he
      rw [hc1] at hc2; injection hc2 with hv; injection hv with hk
      exact False.elim (hne hk.symm)
    | .retStep hb1 _ ht1 _, .jmpStep hb2 _ ht2 _ _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
    | .retStep hb1 _ ht1 _, .brTrue hb2 _ ht2 _ _ _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
    | .retStep hb1 _ ht1 _, .brFalse hb2 _ ht2 _ _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
    | .jmpStep hb1 _ ht1 _ _, .retStep hb2 _ ht2 _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
    | .jmpStep hb1 _ ht1 _ _, .brTrue hb2 _ ht2 _ _ _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
    | .jmpStep hb1 _ ht1 _ _, .brFalse hb2 _ ht2 _ _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
    | .brTrue hb1 _ ht1 _ _ _, .retStep hb2 _ ht2 _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
    | .brTrue hb1 _ ht1 _ _ _, .jmpStep hb2 _ ht2 _ _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
    | .brFalse hb1 _ ht1 _ _, .retStep hb2 _ ht2 _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
    | .brFalse hb1 _ ht1 _ _, .jmpStep hb2 _ ht2 _ _ =>
      rw [hb1] at hb2; injection hb2 with hbk; subst hbk; rw [ht1] at ht2; cases ht2
end

/-- Structurally recursive block-instruction evaluator parameterized by call handler. -/
def execBlockInsts (execCall : Nat → Heap → List Val → Option (Heap × Val))
    (h : Heap) (env : Env) : List Inst → Option (Heap × Env)
  | [] => some (h, env)
  | .call dst fid args :: rest =>
    match lookupAll env args with
    | none => none
    | some argVals =>
      match execCall fid h argVals with
      | none => none
      | some (h1, rv) => execBlockInsts execCall h1 (envSet env dst rv) rest
  | inst :: rest =>
    match stepLocalInst h env inst with
    | none => none
    | some (h1, env1) => execBlockInsts execCall h1 env1 rest

/-- Structurally recursive fuel-bounded CFG interpreter (reduces directly in the kernel). -/
def execCFG (P : Program) : Nat → IrFunc → Nat → Heap → Env → Option (Heap × Val)
  | 0, _, _, _, _ => none
  | fuel + 1, f, b, h, env =>
    let execCall (fid : Nat) (h0 : Heap) (argVals : List Val) : Option (Heap × Val) :=
      match P fid with
      | none => none
      | some g =>
        if g.params.length == argVals.length then
          execCFG P fuel g 0 h0 (writeAll emptyEnv (g.params.zip argVals))
        else
          none
    match f.blocks[b]? with
    | none => none
    | some blk =>
      match execBlockInsts execCall h env blk.insts with
      | none => none
      | some (h1, env1) =>
        match blk.term with
        | .ret rvVar =>
          match env1 rvVar with
          | some rv => some (h1, rv)
          | none => none
        | .jmp tgt phis =>
          match evalPhiMoves env1 phis with
          | none => none
          | some env2 => execCFG P fuel f tgt h1 env2
        | .brIf cond tb eb =>
          match env1 cond with
          | some (.i64 k) =>
            if k == 0 then execCFG P fuel f eb h1 env1
            else execCFG P fuel f tb h1 env1
          | _ => none

/-- Soundness of the computable `execBlockInsts` relative to `EvalInsts`. -/
theorem execBlockInsts_sound {P : Program}
    {execCall : Nat → Heap → List Val → Option (Heap × Val)}
    (hcallSound : ∀ fid h0 argVals h1 rv,
      execCall fid h0 argVals = some (h1, rv) →
      ∃ g, P fid = some g ∧ g.params.length = argVals.length ∧
           EvalCFG P g 0 h0 (writeAll emptyEnv (g.params.zip argVals)) h1 rv)
    {h h' : Heap} {env env' : Env} {is : List Inst}
    (heval : execBlockInsts execCall h env is = some (h', env')) :
    EvalInsts P h env is h' env' := by
  induction is generalizing h env with
  | nil =>
    simp [execBlockInsts] at heval
    rcases heval with ⟨rfl, rfl⟩
    exact .nil h env
  | cons inst rest ih =>
    cases inst with
    | call dst fid args =>
      simp only [execBlockInsts] at heval
      cases hlook : lookupAll env args with
      | none => simp [hlook] at heval
      | some argVals =>
        simp only [hlook] at heval
        cases hc : execCall fid h argVals with
        | none => simp [hc] at heval
        | some res =>
          simp only [hc] at heval
          rcases hcallSound fid h argVals res.1 res.2 hc with ⟨g, hfn, hlen, hcfg⟩
          have hlen' : g.params.length = args.length := hlen.trans (lookupAll_length hlook)
          exact .callStep hfn hlen' hlook hcfg (ih heval)
    | constI64 dst k =>
      simp only [execBlockInsts] at heval
      cases hs : stepLocalInst h env (.constI64 dst k) with
      | none => simp [hs] at heval
      | some p => simp only [hs] at heval; exact .localStep hs (ih heval)
    | addI64 dst l r =>
      simp only [execBlockInsts] at heval
      cases hs : stepLocalInst h env (.addI64 dst l r) with
      | none => simp [hs] at heval
      | some p => simp only [hs] at heval; exact .localStep hs (ih heval)
    | subI64 dst l r =>
      simp only [execBlockInsts] at heval
      cases hs : stepLocalInst h env (.subI64 dst l r) with
      | none => simp [hs] at heval
      | some p => simp only [hs] at heval; exact .localStep hs (ih heval)
    | allocArr dst init =>
      simp only [execBlockInsts] at heval
      cases hs : stepLocalInst h env (.allocArr dst init) with
      | none => simp [hs] at heval
      | some p => simp only [hs] at heval; exact .localStep hs (ih heval)
    | rcDup src =>
      simp only [execBlockInsts] at heval
      cases hs : stepLocalInst h env (.rcDup src) with
      | none => simp [hs] at heval
      | some p => simp only [hs] at heval; exact .localStep hs (ih heval)
    | rcDrop src =>
      simp only [execBlockInsts] at heval
      cases hs : stepLocalInst h env (.rcDrop src) with
      | none => simp [hs] at heval
      | some p => simp only [hs] at heval; exact .localStep hs (ih heval)
    | cowPush dst a v =>
      simp only [execBlockInsts] at heval
      cases hs : stepLocalInst h env (.cowPush dst a v) with
      | none => simp [hs] at heval
      | some p => simp only [hs] at heval; exact .localStep hs (ih heval)

/-- Soundness of the computable `execCFG` interpreter w.r.t. inductive `EvalCFG`. -/
theorem execCFG_sound {P : Program} {fuel : Nat} {f : IrFunc} {b : Nat}
    {h h' : Heap} {env : Env} {rv : Val}
    (heval : execCFG P fuel f b h env = some (h', rv)) :
    EvalCFG P f b h env h' rv := by
  induction fuel generalizing f b h env h' rv with
  | zero => simp [execCFG] at heval
  | succ fuel ih =>
    simp only [execCFG] at heval
    cases hblk : f.blocks[b]? with
    | none => simp [hblk] at heval
    | some blk =>
      simp only [hblk] at heval
      let execCall : Nat → Heap → List Val → Option (Heap × Val) := fun fid h0 argVals =>
        match P fid with
        | none => none
        | some g =>
          if g.params.length == argVals.length then
            execCFG P fuel g 0 h0 (writeAll emptyEnv (g.params.zip argVals))
          else none
      have hcallSound : ∀ fid h0 argVals h1 rv1,
          execCall fid h0 argVals = some (h1, rv1) →
          ∃ g, P fid = some g ∧ g.params.length = argVals.length ∧
               EvalCFG P g 0 h0 (writeAll emptyEnv (g.params.zip argVals)) h1 rv1 := by
        intro fid h0 argVals h1 rv1 hc
        dsimp only [execCall] at hc
        cases hfn : P fid with
        | none => simp [hfn] at hc
        | some g =>
          simp only [hfn] at hc
          cases hlen : (g.params.length == argVals.length) with
          | false => simp [hlen] at hc
          | true =>
            simp only [hlen, ↓reduceIte] at hc
            exact ⟨g, rfl, beq_iff_eq.mp hlen, ih hc⟩
      change (match execBlockInsts execCall h env blk.insts with
        | none => none
        | some (h1, env1) =>
          match blk.term with
          | .ret rvVar =>
            match env1 rvVar with
            | some rv => some (h1, rv)
            | none => none
          | .jmp tgt phis =>
            match evalPhiMoves env1 phis with
            | none => none
            | some env2 => execCFG P fuel f tgt h1 env2
          | .brIf cond tb eb =>
            match env1 cond with
            | some (.i64 k) =>
              if k == 0 then execCFG P fuel f eb h1 env1
              else execCFG P fuel f tb h1 env1
            | _ => none) = some (h', rv) at heval
      cases hbi : execBlockInsts execCall h env blk.insts with
      | none => simp [hbi] at heval
      | some p =>
        simp only [hbi] at heval
        have hinsts : EvalInsts P h env blk.insts p.1 p.2 := execBlockInsts_sound hcallSound hbi
        cases hterm : blk.term with
        | ret rvVar =>
          simp only [hterm] at heval
          cases hv : p.2 rvVar with
          | none => simp [hv] at heval
          | some v =>
            simp only [hv] at heval
            injection heval with hp
            injection hp with hh hveq
            subst hh; subst hveq
            exact .retStep hblk hinsts hterm hv
        | jmp tgt phis =>
          simp only [hterm] at heval
          cases hp : evalPhiMoves p.2 phis with
          | none => simp [hp] at heval
          | some env2 =>
            simp only [hp] at heval
            exact .jmpStep hblk hinsts hterm hp (ih heval)
        | brIf cond tb eb =>
          simp only [hterm] at heval
          cases hc : p.2 cond with
          | none => simp [hc] at heval
          | some vc =>
            cases vc with
            | i64 k =>
              simp only [hc] at heval
              by_cases hk : k = 0
              · subst hk
                simp only [beq_self_eq_true, ↓reduceIte] at heval
                exact .brFalse hblk hinsts hterm hc (ih heval)
              · have hbeq : (k == 0) = false := beq_false_of_ne hk
                simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at heval
                exact .brTrue hblk hinsts hterm hc hk (ih heval)
            | _ => simp [hc] at heval


/-! ============================================================================
    Part 3: Multi-Block CFG Alpha-Renaming & Block-Param / PHI Rewiring
    ============================================================================ -/

/-- Returns `true` iff any terminator in `g` branches or jumps back to entry block `0`.
    Mirrors `inline_callee_targets_blk0` in `ir_opt_inline_multi.zed`. -/
def calleeTargetsBlk0 (g : IrFunc) : Bool :=
  g.blocks.any fun blk =>
    match blk.term with
    | .jmp tgt _ => tgt == 0
    | .brIf _ tb eb => tb == 0 || eb == 0
    | .ret _ => false

/-- Remaps caller block IDs after inserting `shift` blocks immediately after split block `cb`.
    Mirrors `map_blk` in `ir_opt_inline_multi.zed`. -/
def mapCallerBlk (cb shift : Nat) (b : Nat) : Nat :=
  if b ≤ cb then b else b + shift

/-- Remaps callee block ID `b` into the spliced range `[cb + 1, cb + g.blocks.length]`. -/
def mapCalleeBlk (cb : Nat) (b : Nat) : Nat :=
  cb + 1 + b

/-- Alpha-renames a callee variable ID by shifting above `freshBase`. -/
def shiftVar (freshBase : Nat) (v : Nat) : Nat :=
  freshBase + v

/-- Alpha-renames a single callee instruction by shifting all variable IDs by `freshBase`. -/
def renameInst (freshBase : Nat) : Inst → Inst
  | .constI64 dst k => .constI64 (shiftVar freshBase dst) k
  | .addI64 dst lhs rhs => .addI64 (shiftVar freshBase dst) (shiftVar freshBase lhs) (shiftVar freshBase rhs)
  | .subI64 dst lhs rhs => .subI64 (shiftVar freshBase dst) (shiftVar freshBase lhs) (shiftVar freshBase rhs)
  | .allocArr dst init => .allocArr (shiftVar freshBase dst) init
  | .rcDup src => .rcDup (shiftVar freshBase src)
  | .rcDrop src => .rcDrop (shiftVar freshBase src)
  | .cowPush dst arr val => .cowPush (shiftVar freshBase dst) (shiftVar freshBase arr) (shiftVar freshBase val)
  | .call dst fid args => .call (shiftVar freshBase dst) fid (args.map (shiftVar freshBase))

/-- Alpha-renames a list of parallel PHI moves. -/
def renamePhis (freshBase : Nat) (phis : List PhiMove) : List PhiMove :=
  phis.map fun m => { dst := shiftVar freshBase m.dst, src := shiftVar freshBase m.src }

/-- Rewrites a callee terminator:
    - `jmp tgt phis` → `jmp (mapCalleeBlk cb tgt) (renamePhis freshBase phis)`
    - `brIf c tb eb` → `brIf (shiftVar freshBase c) (mapCalleeBlk cb tb) (mapCalleeBlk cb eb)`
    - `ret rv` → `jmp contBlk [{ dst := callDst, src := shiftVar freshBase rv }]`
    Mirrors the `IR[#ret]` → `IR[#jmp] cont_blk (cont_bp <- rv)` rewiring in `ir_opt_inline_multi.zed`. -/
def renameCalleeTerm (cb contBlk : Nat) (callDst freshBase : Nat) : Term → Term
  | .jmp tgt phis => .jmp (mapCalleeBlk cb tgt) (renamePhis freshBase phis)
  | .brIf c tb eb => .brIf (shiftVar freshBase c) (mapCalleeBlk cb tb) (mapCalleeBlk cb eb)
  | .ret rv => .jmp contBlk [{ dst := callDst, src := shiftVar freshBase rv }]

/-- Alpha-renames one callee basic block and rewires its terminator into the caller's CFG. -/
def renameCalleeBlock (cb contBlk : Nat) (callDst freshBase : Nat) (blk : Block) : Block :=
  { params := blk.params.map (shiftVar freshBase)
    insts := blk.insts.map (renameInst freshBase)
    term := renameCalleeTerm cb contBlk callDst freshBase blk.term }

/-- Remaps block targets in a caller terminator after splitting block `cb` with `shift` new blocks. -/
def remapCallerTerm (cb shift : Nat) : Term → Term
  | .jmp tgt phis => .jmp (mapCallerBlk cb shift tgt) phis
  | .brIf c tb eb => .brIf c (mapCallerBlk cb shift tb) (mapCallerBlk cb shift eb)
  | .ret rv => .ret rv

/-- Remaps block targets in an unsplit caller basic block. -/
def remapCallerBlock (cb shift : Nat) (blk : Block) : Block :=
  { blk with term := remapCallerTerm cb shift blk.term }

/-- Parallel PHI edge binding callee entry parameters `g.params` to caller `args`. -/
def makeEntryPhis (freshBase : Nat) (gParams : List Nat) (args : List Nat) : List PhiMove :=
  List.zipWith (fun p a => { dst := shiftVar freshBase p, src := a }) gParams args

/-- Multi-block CFG callsite inliner (`inlineMultiBlock`):
    Splices multi-block callee `g` into caller `f` at block `cb`, instruction index `ci`
    where `f.blocks[cb].insts[ci] = Inst.call dst fid args`:
      - Blocks `0 .. cb - 1`: caller blocks with targets remapped by `shift = g.blocks.length + 1`
      - Block `cb`: caller prefix (`insts.take ci`) + `jmp (cb + 1) (makeEntryPhis ...)`
      - Blocks `cb + 1 .. cb + g.blocks.length`: alpha-renamed callee blocks with `ret` → `jmp contBlk`
      - Block `contBlk = cb + g.blocks.length + 1`: block param `[dst]`, caller suffix (`insts.drop (ci + 1)`),
        remapped caller terminator
      - Blocks `cb + g.blocks.length + 2 ..`: remaining caller blocks with targets remapped. -/
def inlineMultiBlock (f : IrFunc) (cb ci : Nat) (g : IrFunc) (freshBase : Nat) : IrFunc :=
  match f.blocks[cb]? with
  | none => f
  | some blk =>
    match blk.insts[ci]? with
    | some (.call callDst _ args) =>
      let k := g.blocks.length
      let shift := k + 1
      let contBlk := cb + k + 1
      let preBlocks := (f.blocks.take cb).map (remapCallerBlock cb shift)
      let prefixBlk : Block :=
        { params := blk.params
          insts := blk.insts.take ci
          term := .jmp (cb + 1) (makeEntryPhis freshBase g.params args) }
      let calleeBlocks := g.blocks.map (renameCalleeBlock cb contBlk callDst freshBase)
      let contBlock : Block :=
        { params := [callDst]
          insts := blk.insts.drop (ci + 1)
          term := remapCallerTerm cb shift blk.term }
      let postBlocks := (f.blocks.drop (cb + 1)).map (remapCallerBlock cb shift)
      { f with blocks := preBlocks ++ prefixBlk :: (calleeBlocks ++ contBlock :: postBlocks) }
    | _ => f

/-- Total instruction count across all basic blocks of a function. -/
def funcInstCount (f : IrFunc) : Nat :=
  (f.blocks.map (fun b => b.insts.length)).sum

/-- Caller block remapping is injective. -/
theorem mapCallerBlk_injective (cb shift : Nat) {b₁ b₂ : Nat}
    (h : mapCallerBlk cb shift b₁ = mapCallerBlk cb shift b₂) : b₁ = b₂ := by
  unfold mapCallerBlk at h
  split at h <;> split at h <;> omega

/-- Callee block remapping is injective. -/
theorem mapCalleeBlk_injective (cb : Nat) {b₁ b₂ : Nat}
    (h : mapCalleeBlk cb b₁ = mapCalleeBlk cb b₂) : b₁ = b₂ := by
  unfold mapCalleeBlk at h
  omega

/-- Variable alpha-renaming `shiftVar` is strictly injective. -/
theorem shiftVar_injective (freshBase : Nat) {v₁ v₂ : Nat}
    (h : shiftVar freshBase v₁ = shiftVar freshBase v₂) : v₁ = v₂ := by
  unfold shiftVar at h
  omega

/-- Every alpha-renamed callee variable is strictly disjoint from caller variables `< freshBase`. -/
theorem shiftVar_disjoint_caller (freshBase vCaller vCallee : Nat)
    (hlt : vCaller < freshBase) :
    shiftVar freshBase vCallee ≠ vCaller := by
  unfold shiftVar
  omega

/-- Remapped caller blocks and remapped callee blocks are pairwise disjoint. -/
theorem caller_callee_blocks_disjoint (cb k : Nat) (bCaller bCallee : Nat)
    (hCallee : bCallee < k) :
    mapCallerBlk cb (k + 1) bCaller ≠ mapCalleeBlk cb bCallee := by
  unfold mapCallerBlk mapCalleeBlk
  split <;> omega

/-- Continuation block `cb + k + 1` is disjoint from all remapped caller blocks. -/
theorem contBlk_disjoint_caller (cb k : Nat) (bCaller : Nat) :
    mapCallerBlk cb (k + 1) bCaller ≠ cb + k + 1 := by
  unfold mapCallerBlk
  split <;> omega

/-- Continuation block `cb + k + 1` is disjoint from all remapped callee blocks. -/
theorem contBlk_disjoint_callee (cb k : Nat) (bCallee : Nat) (hCallee : bCallee < k) :
    mapCalleeBlk cb bCallee ≠ cb + k + 1 := by
  unfold mapCalleeBlk
  omega

/-- Exact block-count growth formula for `inlineMultiBlock`: adds `g.blocks.length + 1` blocks. -/
theorem inlineMultiBlock_block_count {f g : IrFunc} {cb ci callDst fid freshBase : Nat}
    {args : List Nat} {blk : Block}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args)) :
    (inlineMultiBlock f cb ci g freshBase).blocks.length =
    f.blocks.length + g.blocks.length + 1 := by
  have hcb : cb < f.blocks.length := list_getElem?_some_lt hblk
  unfold inlineMultiBlock
  simp only [hblk, hinst]
  simp only [List.length_append, List.length_map, List.length_take, List.length_drop,
             List.length_cons]
  omega

/-- Exact instruction-count formula for `inlineMultiBlock`:
    removes 1 `call` instruction and adds `funcInstCount g` instructions. -/
theorem inlineMultiBlock_inst_count {f g : IrFunc} {cb ci callDst fid freshBase : Nat}
    {args : List Nat} {blk : Block}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args)) :
    funcInstCount (inlineMultiBlock f cb ci g freshBase) + 1 =
    funcInstCount f + funcInstCount g := by
  have hci : ci < blk.insts.length := list_getElem?_some_lt hinst
  have hsplit : f.blocks = f.blocks.take cb ++ [blk] ++ f.blocks.drop (cb + 1) :=
    list_split_at_getElem? hblk
  have hsum_f : funcInstCount f =
      ((f.blocks.take cb).map (·.insts.length)).sum +
      blk.insts.length +
      ((f.blocks.drop (cb + 1)).map (·.insts.length)).sum := by
    have h1 := congrArg (fun bs => (bs.map (fun b : Block => b.insts.length)).sum) hsplit
    simpa [funcInstCount, List.map_append, list_sum_append, Nat.add_assoc] using h1
  have hmap_remap : ∀ (bs : List Block) (sh : Nat),
      ((bs.map (remapCallerBlock cb sh)).map (·.insts.length)) = bs.map (·.insts.length) := by
    intro bs sh
    induction bs with
    | nil => rfl
    | cons x xs ih => simp [remapCallerBlock, ih]
  have hmap_callee : ∀ (bs : List Block) (contBlk : Nat),
      ((bs.map (renameCalleeBlock cb contBlk callDst freshBase)).map (·.insts.length)) =
      bs.map (·.insts.length) := by
    intro bs contBlk
    induction bs with
    | nil => rfl
    | cons x xs ih => simp [renameCalleeBlock, ih]
  rw [hsum_f]
  unfold inlineMultiBlock
  simp only [hblk, hinst]
  unfold funcInstCount
  simp only [List.map_append, list_sum_append, List.map_cons,
             List.sum_cons, hmap_remap, hmap_callee, List.length_take, List.length_drop]
  omega

/-- Block lookup in `inlineMultiBlock` for caller blocks strictly before `cb`. -/
theorem inlineMultiBlock_get_pre {f g : IrFunc} {cb ci callDst fid freshBase b : Nat}
    {args : List Nat} {blk blkB : Block}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args))
    (hlt : b < cb)
    (hgetB : f.blocks[b]? = some blkB) :
    (inlineMultiBlock f cb ci g freshBase).blocks[b]? =
    some (remapCallerBlock cb (g.blocks.length + 1) blkB) := by
  have hcb : cb < f.blocks.length := list_getElem?_some_lt hblk
  unfold inlineMultiBlock
  simp only [hblk, hinst]
  have hlen : ((f.blocks.take cb).map (remapCallerBlock cb (g.blocks.length + 1))).length = cb := by
    simp [Nat.min_eq_left (Nat.le_of_lt hcb)]
  rw [List.getElem?_append_left (by omega)]
  simp [hlt, hgetB]

/-- Block lookup in `inlineMultiBlock` for the split prefix block `cb`. -/
theorem inlineMultiBlock_get_prefix {f g : IrFunc} {cb ci callDst fid freshBase : Nat}
    {args : List Nat} {blk : Block}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args)) :
    (inlineMultiBlock f cb ci g freshBase).blocks[cb]? =
    some { params := blk.params
           insts := blk.insts.take ci
           term := .jmp (cb + 1) (makeEntryPhis freshBase g.params args) } := by
  have hcb : cb < f.blocks.length := list_getElem?_some_lt hblk
  unfold inlineMultiBlock
  simp only [hblk, hinst]
  have hlen : ((f.blocks.take cb).map (remapCallerBlock cb (g.blocks.length + 1))).length = cb := by
    simp [Nat.min_eq_left (Nat.le_of_lt hcb)]
  rw [List.getElem?_append_right (by omega)]
  rw [hlen, Nat.sub_self]
  rfl

/-- Block lookup in `inlineMultiBlock` for spliced callee block `b < g.blocks.length`. -/
theorem inlineMultiBlock_get_callee {f g : IrFunc} {cb ci callDst fid freshBase b : Nat}
    {args : List Nat} {blk gblk : Block}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args))
    (hgblk : g.blocks[b]? = some gblk) :
    (inlineMultiBlock f cb ci g freshBase).blocks[mapCalleeBlk cb b]? =
    some (renameCalleeBlock cb (cb + g.blocks.length + 1) callDst freshBase gblk) := by
  have hcb : cb < f.blocks.length := list_getElem?_some_lt hblk
  have hb : b < g.blocks.length := list_getElem?_some_lt hgblk
  unfold inlineMultiBlock mapCalleeBlk
  simp only [hblk, hinst]
  have hlen1 : ((f.blocks.take cb).map (remapCallerBlock cb (g.blocks.length + 1))).length = cb := by
    simp [Nat.min_eq_left (Nat.le_of_lt hcb)]
  rw [List.getElem?_append_right (by omega)]
  have hsub : cb + 1 + b - cb = b + 1 := by omega
  rw [hlen1, hsub, List.getElem?_cons_succ]
  rw [List.getElem?_append_left (by simp [hb])]
  simp [hgblk]

/-- Block lookup in `inlineMultiBlock` for the continuation block `cb + g.blocks.length + 1`. -/
theorem inlineMultiBlock_get_cont {f g : IrFunc} {cb ci callDst fid freshBase : Nat}
    {args : List Nat} {blk : Block}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args)) :
    (inlineMultiBlock f cb ci g freshBase).blocks[cb + g.blocks.length + 1]? =
    some { params := [callDst]
           insts := blk.insts.drop (ci + 1)
           term := remapCallerTerm cb (g.blocks.length + 1) blk.term } := by
  have hcb : cb < f.blocks.length := list_getElem?_some_lt hblk
  unfold inlineMultiBlock
  simp only [hblk, hinst]
  have hlen1 : ((f.blocks.take cb).map (remapCallerBlock cb (g.blocks.length + 1))).length = cb := by
    simp [Nat.min_eq_left (Nat.le_of_lt hcb)]
  rw [List.getElem?_append_right (by omega)]
  have hidx1 : cb + g.blocks.length + 1 - cb = g.blocks.length + 1 := by omega
  rw [hlen1, hidx1, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  simp

/-- Block lookup in `inlineMultiBlock` for caller blocks strictly after `cb`. -/
theorem inlineMultiBlock_get_post {f g : IrFunc} {cb ci callDst fid freshBase b : Nat}
    {args : List Nat} {blk blkB : Block}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args))
    (hgt : cb < b)
    (hgetB : f.blocks[b]? = some blkB) :
    (inlineMultiBlock f cb ci g freshBase).blocks[mapCallerBlk cb (g.blocks.length + 1) b]? =
    some (remapCallerBlock cb (g.blocks.length + 1) blkB) := by
  have hcb : cb < f.blocks.length := list_getElem?_some_lt hblk
  have hnotle : ¬ (b ≤ cb) := by omega
  unfold inlineMultiBlock mapCallerBlk
  simp only [hblk, hinst, hnotle, ↓reduceIte]
  have hlen1 : ((f.blocks.take cb).map (remapCallerBlock cb (g.blocks.length + 1))).length = cb := by
    simp [Nat.min_eq_left (Nat.le_of_lt hcb)]
  rw [List.getElem?_append_right (by omega)]
  have hidx1 : b + (g.blocks.length + 1) - cb = (b - cb + g.blocks.length) + 1 := by omega
  rw [hlen1, hidx1, List.getElem?_cons_succ]
  rw [List.getElem?_append_right (by simp)]
  have hidx2 : b - cb + g.blocks.length - g.blocks.length = (b - (cb + 1)) + 1 := by omega
  simp only [List.length_map, hidx2, List.getElem?_cons_succ]
  rw [List.getElem?_map, List.getElem?_drop]
  have hsum : cb + 1 + (b - (cb + 1)) = b := by omega
  rw [hsum, hgetB]
  rfl


/-! ============================================================================
    Part 4: Semantic Soundness & Perceus RC Ownership Preservation at Boundaries
    ============================================================================ -/

/-- All SSA variables read or written by `inst` are strictly below `bound`. -/
def instVarsLt (bound : Nat) : Inst → Prop
  | .constI64 d _ => d < bound
  | .addI64 d l r => d < bound ∧ l < bound ∧ r < bound
  | .subI64 d l r => d < bound ∧ l < bound ∧ r < bound
  | .allocArr d _ => d < bound
  | .rcDup s => s < bound
  | .rcDrop s => s < bound
  | .cowPush d a v => d < bound ∧ a < bound ∧ v < bound
  | .call d _ args => d < bound ∧ ∀ a ∈ args, a < bound

/-- All SSA variables read or written by `term` are strictly below `bound`. -/
def termVarsLt (bound : Nat) : Term → Prop
  | .jmp _ phis => ∀ m ∈ phis, m.dst < bound ∧ m.src < bound
  | .brIf c _ _ => c < bound
  | .ret v => v < bound

/-- All SSA variables in `blk` are strictly below `bound`. -/
def blockVarsLt (bound : Nat) (blk : Block) : Prop :=
  (∀ i ∈ blk.insts, instVarsLt bound i) ∧ termVarsLt bound blk.term

/-- All SSA variables in `f` are strictly below `bound` (so `freshBase ≥ bound` is fresh). -/
def funcVarsLt (bound : Nat) (f : IrFunc) : Prop :=
  ∀ blk ∈ f.blocks, blockVarsLt bound blk

/-- Two environments agree on all caller variables strictly below `bound`. -/
def EnvAgreesBelow (bound : Nat) (e₁ e₂ : Env) : Prop :=
  ∀ v, v < bound → e₁ v = e₂ v

/-- Inlined environment `eInlined` refines callee environment `eCallee` at shifted slots `freshBase + v`. -/
def EnvRefinesShifted (freshBase : Nat) (eCallee eInlined : Env) : Prop :=
  ∀ v val, eCallee v = some val → eInlined (shiftVar freshBase v) = some val

theorem envAgreesBelow_refl (bound : Nat) (e : Env) : EnvAgreesBelow bound e e :=
  fun _ _ => rfl

theorem envAgreesBelow_envSet_below {bound : Nat} {e₁ e₂ : Env} {x : Nat} {v : Val}
    (hag : EnvAgreesBelow bound e₁ e₂) :
    EnvAgreesBelow bound (envSet e₁ x v) (envSet e₂ x v) := by
  intro y hy
  by_cases hxy : y = x
  · subst hxy; simp [envSet]
  · rw [envSet_ne _ _ _ _ hxy, envSet_ne _ _ _ _ hxy]
    exact hag y hy

theorem envAgreesBelow_envSet_above {bound : Nat} {e₁ e₂ : Env} {x : Nat} {v : Val}
    (hag : EnvAgreesBelow bound e₁ e₂) (hge : bound ≤ x) :
    EnvAgreesBelow bound e₁ (envSet e₂ x v) := by
  intro y hy
  have hne : y ≠ x := by omega
  rw [envSet_ne _ _ _ _ hne]
  exact hag y hy

theorem envRefinesShifted_empty (freshBase : Nat) (e : Env) :
    EnvRefinesShifted freshBase emptyEnv e := by
  intro v val h
  simp [emptyEnv] at h

theorem envRefinesShifted_envSet {freshBase : Nat} {eC eI : Env} {x : Nat} {v : Val}
    (href : EnvRefinesShifted freshBase eC eI) :
    EnvRefinesShifted freshBase (envSet eC x v) (envSet eI (shiftVar freshBase x) v) := by
  intro y val hy
  by_cases hxy : y = x
  · subst hxy
    simp [envSet] at hy ⊢
    exact hy
  · rw [envSet_ne _ _ _ _ hxy] at hy
    have hne : shiftVar freshBase y ≠ shiftVar freshBase x := by
      intro heq
      exact hxy (shiftVar_injective freshBase heq)
    rw [envSet_ne _ _ _ _ hne]
    exact href y val hy

theorem lookupAll_agreesBelow {bound : Nat} {e₁ e₂ : Env} {xs : List Nat}
    (hag : EnvAgreesBelow bound e₁ e₂) (hxs : ∀ x ∈ xs, x < bound) :
    lookupAll e₂ xs = lookupAll e₁ xs := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [lookupAll]
    have hx : x < bound := hxs x (by simp)
    have hrest : ∀ y ∈ rest, y < bound := fun y hy => hxs y (by simp [hy])
    rw [← hag x hx, ih hrest]

theorem lookupAll_refinesShifted {freshBase : Nat} {eC eI : Env} {xs : List Nat} {vs : List Val}
    (href : EnvRefinesShifted freshBase eC eI)
    (hlook : lookupAll eC xs = some vs) :
    lookupAll eI (xs.map (shiftVar freshBase)) = some vs := by
  induction xs generalizing vs with
  | nil =>
    simp [lookupAll] at hlook ⊢
    exact hlook
  | cons x rest ih =>
    simp only [lookupAll] at hlook
    cases hx : eC x with
    | none => simp [hx] at hlook
    | some v =>
      cases hrest : lookupAll eC rest with
      | none => simp [hx, hrest] at hlook
      | some vrest =>
        simp [hx, hrest] at hlook
        subst hlook
        simp only [List.map_cons, lookupAll]
        rw [href x v hx, ih hrest]

theorem writeAll_agreesBelow_both {bound : Nat} {e₁ e₂ : Env} (pairs : List (Nat × Val))
    (hag : EnvAgreesBelow bound e₁ e₂) :
    EnvAgreesBelow bound (writeAll e₁ pairs) (writeAll e₂ pairs) := by
  induction pairs generalizing e₁ e₂ with
  | nil => exact hag
  | cons kv rest ih =>
    exact ih (envAgreesBelow_envSet_below hag)

theorem writeAll_agreesBelow_shifted {freshBase : Nat} {eCaller eI : Env}
    (ks : List Nat) (vs : List Val)
    (hag : EnvAgreesBelow freshBase eCaller eI) :
    EnvAgreesBelow freshBase eCaller (writeAll eI ((ks.map (shiftVar freshBase)).zip vs)) := by
  induction ks generalizing vs eI with
  | nil => exact hag
  | cons k rest ih =>
    cases vs with
    | nil => exact hag
    | cons v vrest =>
      simp only [List.map_cons, List.zip_cons_cons, writeAll, List.foldl_cons]
      have hge : freshBase ≤ shiftVar freshBase k := by unfold shiftVar; omega
      exact ih vrest (envAgreesBelow_envSet_above hag hge)

theorem writeAll_refinesShifted {freshBase : Nat} {eC eI : Env}
    (ks : List Nat) (vs : List Val)
    (href : EnvRefinesShifted freshBase eC eI) :
    EnvRefinesShifted freshBase (writeAll eC (ks.zip vs))
      (writeAll eI ((ks.map (shiftVar freshBase)).zip vs)) := by
  induction ks generalizing vs eC eI with
  | nil => exact href
  | cons k rest ih =>
    cases vs with
    | nil => exact href
    | cons v vrest =>
      simp only [List.map_cons, List.zip_cons_cons, writeAll, List.foldl_cons]
      exact ih vrest (envRefinesShifted_envSet href)

theorem makeEntryPhis_map_src (freshBase : Nat) (gParams args : List Nat)
    (hlen : gParams.length = args.length) :
    (makeEntryPhis freshBase gParams args).map (·.src) = args := by
  induction gParams generalizing args with
  | nil =>
    cases args with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases args with
    | nil => simp at hlen
    | cons a as =>
      simp only [makeEntryPhis, List.zipWith_cons_cons, List.map_cons]
      exact congrArg (a :: ·) (ih as (by simpa using hlen))

theorem makeEntryPhis_map_dst (freshBase : Nat) (gParams args : List Nat)
    (hlen : gParams.length = args.length) :
    (makeEntryPhis freshBase gParams args).map (·.dst) = gParams.map (shiftVar freshBase) := by
  induction gParams generalizing args with
  | nil =>
    cases args with
    | nil => rfl
    | cons _ _ => simp at hlen
  | cons p ps ih =>
    cases args with
    | nil => simp at hlen
    | cons a as =>
      simp only [makeEntryPhis, List.zipWith_cons_cons, List.map_cons]
      exact congrArg (shiftVar freshBase p :: ·) (ih as (by simpa using hlen))

/-- Executing `makeEntryPhis` binds callee parameters into shifted slots while leaving all
    caller variables `< freshBase` completely untouched. -/
theorem evalPhiMoves_makeEntryPhis {freshBase : Nat} {gParams args : List Nat}
    {eCaller eInlined : Env} {argVals : List Val}
    (hlen : gParams.length = args.length)
    (hargsLt : ∀ a ∈ args, a < freshBase)
    (hag : EnvAgreesBelow freshBase eCaller eInlined)
    (hlook : lookupAll eCaller args = some argVals) :
    ∃ eAfter,
      evalPhiMoves eInlined (makeEntryPhis freshBase gParams args) = some eAfter ∧
      EnvAgreesBelow freshBase eCaller eAfter ∧
      EnvRefinesShifted freshBase (writeAll emptyEnv (gParams.zip argVals)) eAfter := by
  unfold evalPhiMoves
  rw [makeEntryPhis_map_src freshBase gParams args hlen]
  rw [makeEntryPhis_map_dst freshBase gParams args hlen]
  rw [lookupAll_agreesBelow hag hargsLt, hlook]
  refine ⟨writeAll eInlined ((gParams.map (shiftVar freshBase)).zip argVals), rfl, ?_, ?_⟩
  · exact writeAll_agreesBelow_shifted gParams argVals hag
  · exact writeAll_refinesShifted gParams argVals (envRefinesShifted_empty freshBase eInlined)

/-- Single local instruction simulation for alpha-renamed callee instructions. -/
theorem stepLocalInst_rename_sim {freshBase : Nat} {h h' : Heap} {eCaller eC eC' eI : Env}
    {inst : Inst}
    (hag : EnvAgreesBelow freshBase eCaller eI)
    (href : EnvRefinesShifted freshBase eC eI)
    (hstep : stepLocalInst h eC inst = some (h', eC')) :
    ∃ eI',
      stepLocalInst h eI (renameInst freshBase inst) = some (h', eI') ∧
      EnvAgreesBelow freshBase eCaller eI' ∧
      EnvRefinesShifted freshBase eC' eI' := by
  cases inst with
  | constI64 dst k =>
    simp only [stepLocalInst] at hstep
    injection hstep with hp; injection hp with hh he; subst hh; subst he
    refine ⟨envSet eI (shiftVar freshBase dst) (.i64 k), rfl, ?_, ?_⟩
    · exact envAgreesBelow_envSet_above hag (by unfold shiftVar; omega)
    · exact envRefinesShifted_envSet href
  | addI64 dst lhs rhs =>
    simp only [stepLocalInst] at hstep
    cases hl : eC lhs with
    | none => simp [hl] at hstep
    | some vl =>
      cases vl with
      | i64 a =>
        cases hr : eC rhs with
        | none => simp [hl, hr] at hstep
        | some vr =>
          cases vr with
          | i64 b =>
            simp [hl, hr] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            refine ⟨envSet eI (shiftVar freshBase dst) (.i64 (a + b)), ?_, ?_, ?_⟩
            · simp [renameInst, stepLocalInst, href lhs _ hl, href rhs _ hr]
            · exact envAgreesBelow_envSet_above hag (by unfold shiftVar; omega)
            · exact envRefinesShifted_envSet href
          | _ => simp [hl, hr] at hstep
      | _ => simp [hl] at hstep
  | subI64 dst lhs rhs =>
    simp only [stepLocalInst] at hstep
    cases hl : eC lhs with
    | none => simp [hl] at hstep
    | some vl =>
      cases vl with
      | i64 a =>
        cases hr : eC rhs with
        | none => simp [hl, hr] at hstep
        | some vr =>
          cases vr with
          | i64 b =>
            simp [hl, hr] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            refine ⟨envSet eI (shiftVar freshBase dst) (.i64 (a - b)), ?_, ?_, ?_⟩
            · simp [renameInst, stepLocalInst, href lhs _ hl, href rhs _ hr]
            · exact envAgreesBelow_envSet_above hag (by unfold shiftVar; omega)
            · exact envRefinesShifted_envSet href
          | _ => simp [hl, hr] at hstep
      | _ => simp [hl] at hstep
  | allocArr dst init =>
    simp only [stepLocalInst] at hstep
    injection hstep with hp; injection hp with hh he; subst hh; subst he
    refine ⟨envSet eI (shiftVar freshBase dst) (.rcPtr (heapAlloc h init).2), rfl, ?_, ?_⟩
    · exact envAgreesBelow_envSet_above hag (by unfold shiftVar; omega)
    · exact envRefinesShifted_envSet href
  | rcDup src =>
    simp only [stepLocalInst] at hstep
    cases hs : eC src with
    | none => simp [hs] at hstep
    | some vs =>
      cases vs with
      | rcPtr addr =>
        cases hd : heapDup h addr with
        | none => simp [hs, hd] at hstep
        | some h1 =>
          simp [hs, hd] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          refine ⟨eI, ?_, hag, href⟩
          simp [renameInst, stepLocalInst, href src _ hs, hd]
      | _ => simp [hs] at hstep
  | rcDrop src =>
    simp only [stepLocalInst] at hstep
    cases hs : eC src with
    | none => simp [hs] at hstep
    | some vs =>
      cases vs with
      | rcPtr addr =>
        cases hd : heapDrop h addr with
        | none => simp [hs, hd] at hstep
        | some h1 =>
          simp [hs, hd] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          refine ⟨eI, ?_, hag, href⟩
          simp [renameInst, stepLocalInst, href src _ hs, hd]
      | _ => simp [hs] at hstep
  | cowPush dst arr val =>
    simp only [stepLocalInst] at hstep
    cases ha : eC arr with
    | none => simp [ha] at hstep
    | some va =>
      cases va with
      | rcPtr addr =>
        cases hv : eC val with
        | none => simp [ha, hv] at hstep
        | some vv =>
          cases vv with
          | i64 x =>
            cases hc : heapCowPush h addr x with
            | none => simp [ha, hv, hc] at hstep
            | some p =>
              simp [ha, hv, hc] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              refine ⟨envSet eI (shiftVar freshBase dst) (.rcPtr p.2), ?_, ?_, ?_⟩
              · simp [renameInst, stepLocalInst, href arr _ ha, href val _ hv, hc]
              · exact envAgreesBelow_envSet_above hag (by unfold shiftVar; omega)
              · exact envRefinesShifted_envSet href
          | _ => simp [ha, hv] at hstep
      | _ => simp [ha] at hstep
  | call _ _ _ =>
    simp [stepLocalInst] at hstep

/-- Parallel PHI move simulation for alpha-renamed callee PHI edges. -/
theorem evalPhiMoves_rename_sim {freshBase : Nat} {eCaller eC eC' eI : Env} {phis : List PhiMove}
    (hag : EnvAgreesBelow freshBase eCaller eI)
    (href : EnvRefinesShifted freshBase eC eI)
    (hphi : evalPhiMoves eC phis = some eC') :
    ∃ eI',
      evalPhiMoves eI (renamePhis freshBase phis) = some eI' ∧
      EnvAgreesBelow freshBase eCaller eI' ∧
      EnvRefinesShifted freshBase eC' eI' := by
  unfold evalPhiMoves at hphi ⊢
  cases hlook : lookupAll eC (phis.map (·.src)) with
  | none => simp [hlook] at hphi
  | some vals =>
    simp [hlook] at hphi
    subst hphi
    have hsrc : (renamePhis freshBase phis).map (·.src) = (phis.map (·.src)).map (shiftVar freshBase) := by
      unfold renamePhis; simp [List.map_map]
    have hdst : (renamePhis freshBase phis).map (·.dst) = (phis.map (·.dst)).map (shiftVar freshBase) := by
      unfold renamePhis; simp [List.map_map]
    rw [hsrc, hdst, lookupAll_refinesShifted href hlook]
    refine ⟨writeAll eI (((phis.map (·.dst)).map (shiftVar freshBase)).zip vals), rfl, ?_, ?_⟩
    · exact writeAll_agreesBelow_shifted (phis.map (·.dst)) vals hag
    · exact writeAll_refinesShifted (phis.map (·.dst)) vals href

/-- Instruction-sequence simulation for alpha-renamed callee instructions (including nested calls!). -/
theorem evalInsts_rename_sim {P : Program} {freshBase : Nat} {h h' : Heap}
    {eCaller eC eC' eI : Env} {is : List Inst}
    (hag : EnvAgreesBelow freshBase eCaller eI)
    (href : EnvRefinesShifted freshBase eC eI)
    (heval : EvalInsts P h eC is h' eC') :
    ∃ eI',
      EvalInsts P h eI (is.map (renameInst freshBase)) h' eI' ∧
      EnvAgreesBelow freshBase eCaller eI' ∧
      EnvRefinesShifted freshBase eC' eI' := by
  match heval with
  | .nil _ _ =>
    exact ⟨eI, .nil h eI, hag, href⟩
  | .localStep hstep hrest =>
    rcases stepLocalInst_rename_sim hag href hstep with ⟨eI1, hstep', hag1, href1⟩
    rcases evalInsts_rename_sim hag1 href1 hrest with ⟨eI2, hrest', hag2, href2⟩
    exact ⟨eI2, .localStep hstep' hrest', hag2, href2⟩
  | @EvalInsts.callStep _ _ _ _ _ _ dst fid args rest g argVals rv hfn hlen hargs hcall hrest =>
    have hargs' : lookupAll eI (args.map (shiftVar freshBase)) = some argVals :=
      lookupAll_refinesShifted href hargs
    have hlen' : g.params.length = (args.map (shiftVar freshBase)).length := by
      simp [hlen]
    have hag1 : EnvAgreesBelow freshBase eCaller (envSet eI (shiftVar freshBase dst) rv) :=
      envAgreesBelow_envSet_above hag (by unfold shiftVar; omega)
    have href1 : EnvRefinesShifted freshBase (envSet eC dst rv) (envSet eI (shiftVar freshBase dst) rv) :=
      envRefinesShifted_envSet href
    rcases evalInsts_rename_sim hag1 href1 hrest with ⟨eI2, hrest', hag2, href2⟩
    exact ⟨eI2, .callStep hfn hlen' hargs' hcall hrest', hag2, href2⟩

/-- Single local instruction simulation for caller instructions whose variables are `< bound`. -/
theorem stepLocalInst_agreesBelow {bound : Nat} {h h' : Heap} {e₁ e₁' e₂ : Env} {inst : Inst}
    (hvars : instVarsLt bound inst)
    (hag : EnvAgreesBelow bound e₁ e₂)
    (hstep : stepLocalInst h e₁ inst = some (h', e₁')) :
    ∃ e₂',
      stepLocalInst h e₂ inst = some (h', e₂') ∧
      EnvAgreesBelow bound e₁' e₂' := by
  cases inst with
  | constI64 dst k =>
    simp only [stepLocalInst] at hstep
    injection hstep with hp; injection hp with hh he; subst hh; subst he
    exact ⟨envSet e₂ dst (.i64 k), rfl, envAgreesBelow_envSet_below hag⟩
  | addI64 dst lhs rhs =>
    rcases hvars with ⟨_, hl, hr⟩
    simp only [stepLocalInst] at hstep ⊢
    rw [← hag lhs hl, ← hag rhs hr]
    cases h1 : e₁ lhs with
    | none => simp [h1] at hstep
    | some vl =>
      cases vl with
      | i64 a =>
        cases h2 : e₁ rhs with
        | none => simp [h1, h2] at hstep
        | some vr =>
          cases vr with
          | i64 b =>
            simp [h1, h2] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            exact ⟨envSet e₂ dst (.i64 (a + b)), rfl, envAgreesBelow_envSet_below hag⟩
          | _ => simp [h1, h2] at hstep
      | _ => simp [h1] at hstep
  | subI64 dst lhs rhs =>
    rcases hvars with ⟨_, hl, hr⟩
    simp only [stepLocalInst] at hstep ⊢
    rw [← hag lhs hl, ← hag rhs hr]
    cases h1 : e₁ lhs with
    | none => simp [h1] at hstep
    | some vl =>
      cases vl with
      | i64 a =>
        cases h2 : e₁ rhs with
        | none => simp [h1, h2] at hstep
        | some vr =>
          cases vr with
          | i64 b =>
            simp [h1, h2] at hstep
            rcases hstep with ⟨rfl, rfl⟩
            exact ⟨envSet e₂ dst (.i64 (a - b)), rfl, envAgreesBelow_envSet_below hag⟩
          | _ => simp [h1, h2] at hstep
      | _ => simp [h1] at hstep
  | allocArr dst init =>
    simp only [stepLocalInst] at hstep
    injection hstep with hp; injection hp with hh he; subst hh; subst he
    exact ⟨envSet e₂ dst (.rcPtr (heapAlloc h init).2), rfl, envAgreesBelow_envSet_below hag⟩
  | rcDup src =>
    simp only [stepLocalInst] at hstep ⊢
    rw [← hag src hvars]
    cases hs : e₁ src with
    | none => simp [hs] at hstep
    | some vs =>
      cases vs with
      | rcPtr addr =>
        cases hd : heapDup h addr with
        | none => simp [hs, hd] at hstep
        | some h1 =>
          simp [hs, hd] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          exact ⟨e₂, by simp [hd], hag⟩
      | _ => simp [hs] at hstep
  | rcDrop src =>
    simp only [stepLocalInst] at hstep ⊢
    rw [← hag src hvars]
    cases hs : e₁ src with
    | none => simp [hs] at hstep
    | some vs =>
      cases vs with
      | rcPtr addr =>
        cases hd : heapDrop h addr with
        | none => simp [hs, hd] at hstep
        | some h1 =>
          simp [hs, hd] at hstep
          rcases hstep with ⟨rfl, rfl⟩
          exact ⟨e₂, by simp [hd], hag⟩
      | _ => simp [hs] at hstep
  | cowPush dst arr val =>
    rcases hvars with ⟨_, haLt, hvLt⟩
    simp only [stepLocalInst] at hstep ⊢
    rw [← hag arr haLt, ← hag val hvLt]
    cases ha : e₁ arr with
    | none => simp [ha] at hstep
    | some va =>
      cases va with
      | rcPtr addr =>
        cases hv : e₁ val with
        | none => simp [ha, hv] at hstep
        | some vv =>
          cases vv with
          | i64 x =>
            cases hc : heapCowPush h addr x with
            | none => simp [ha, hv, hc] at hstep
            | some p =>
              simp [ha, hv, hc] at hstep
              rcases hstep with ⟨rfl, rfl⟩
              exact ⟨envSet e₂ dst (.rcPtr p.2), by simp [hc], envAgreesBelow_envSet_below hag⟩
          | _ => simp [ha, hv] at hstep
      | _ => simp [ha] at hstep
  | call _ _ _ =>
    simp [stepLocalInst] at hstep

/-- Instruction-sequence simulation for caller instructions whose variables are `< bound`. -/
theorem evalInsts_agreesBelow {P : Program} {bound : Nat} {h h' : Heap} {e₁ e₁' e₂ : Env}
    {is : List Inst}
    (hvars : ∀ i ∈ is, instVarsLt bound i)
    (hag : EnvAgreesBelow bound e₁ e₂)
    (heval : EvalInsts P h e₁ is h' e₁') :
    ∃ e₂',
      EvalInsts P h e₂ is h' e₂' ∧
      EnvAgreesBelow bound e₁' e₂' := by
  match heval with
  | .nil _ _ => exact ⟨e₂, .nil h e₂, hag⟩
  | @EvalInsts.localStep _ _ _ _ _ _ _ inst rest hstep hrest =>
    have hv0 : instVarsLt bound inst := hvars inst (by simp)
    have hvr : ∀ i ∈ rest, instVarsLt bound i := fun i hi => hvars i (by simp [hi])
    rcases stepLocalInst_agreesBelow hv0 hag hstep with ⟨e2_1, hstep', hag1⟩
    rcases evalInsts_agreesBelow hvr hag1 hrest with ⟨e2_2, hrest', hag2⟩
    exact ⟨e2_2, .localStep hstep' hrest', hag2⟩
  | @EvalInsts.callStep _ _ _ _ _ _ dst fid args rest g argVals rv hfn hlen hargs hcall hrest =>
    have hv0 : instVarsLt bound (.call dst fid args) := hvars (.call dst fid args) (by simp)
    have hvr : ∀ i ∈ rest, instVarsLt bound i := fun i hi => hvars i (by simp [hi])
    have hargs' : lookupAll e₂ args = some argVals := by
      rw [lookupAll_agreesBelow hag hv0.2, hargs]
    rcases evalInsts_agreesBelow hvr (envAgreesBelow_envSet_below hag) hrest with ⟨e2_2, hrest', hag2⟩
    exact ⟨e2_2, .callStep hfn hlen hargs' hcall hrest', hag2⟩

/-- Callee CFG simulation: any multi-block (even looping!) execution of `g` from block `b`
    returning `retVal` with heap `hCallee` simulates directly in `inlineMultiBlock f cb ci g freshBase`
    starting at `mapCalleeBlk cb b`, jumping to `contBlk = cb + g.blocks.length + 1` with
    `callDst ↦ retVal` and all caller variables `< freshBase` preserved! -/
theorem callee_cfg_inline_simulation {P : Program} {f g : IrFunc}
    {cb ci callDst fid freshBase b : Nat} {args : List Nat} {blk : Block}
    {h hCallee hFin : Heap} {eCaller eC eI : Env} {retVal finalVal : Val}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args))
    (hag : EnvAgreesBelow freshBase eCaller eI)
    (href : EnvRefinesShifted freshBase eC eI)
    (hcallee : EvalCFG P g b h eC hCallee retVal)
    (hcont : ∀ eCont,
      EnvAgreesBelow freshBase (envSet eCaller callDst retVal) eCont →
      EvalCFG P (inlineMultiBlock f cb ci g freshBase) (cb + g.blocks.length + 1) hCallee eCont hFin finalVal) :
    EvalCFG P (inlineMultiBlock f cb ci g freshBase) (mapCalleeBlk cb b) h eI hFin finalVal := by
  match hcallee with
  | @EvalCFG.retStep _ _ _ gblk _ _ _ _ rvVar _ hgblk hinsts hterm hval =>
    have hfblk := inlineMultiBlock_get_callee (freshBase := freshBase) hblk hinst hgblk
    rcases evalInsts_rename_sim hag href hinsts with ⟨eI1, hinsts', hag1, href1⟩
    have hval' : eI1 (shiftVar freshBase rvVar) = some retVal := href1 rvVar retVal hval
    have hphi : evalPhiMoves eI1 [{ dst := callDst, src := shiftVar freshBase rvVar }] =
                some (envSet eI1 callDst retVal) := by
      simp [evalPhiMoves, lookupAll, writeAll, hval']
    have hagCont : EnvAgreesBelow freshBase (envSet eCaller callDst retVal) (envSet eI1 callDst retVal) :=
      envAgreesBelow_envSet_below hag1
    exact .jmpStep hfblk hinsts' (by simp [renameCalleeBlock, renameCalleeTerm, hterm]) hphi
      (hcont (envSet eI1 callDst retVal) hagCont)
  | @EvalCFG.jmpStep _ _ _ tgt gblk phis _ _ _ _ _ _ _ hgblk hinsts hterm hphi hnext =>
    have hfblk := inlineMultiBlock_get_callee (freshBase := freshBase) hblk hinst hgblk
    rcases evalInsts_rename_sim hag href hinsts with ⟨eI1, hinsts', hag1, href1⟩
    rcases evalPhiMoves_rename_sim hag1 href1 hphi with ⟨eI2, hphi', hag2, href2⟩
    exact .jmpStep hfblk hinsts' (by simp [renameCalleeBlock, renameCalleeTerm, hterm]) hphi'
      (callee_cfg_inline_simulation hblk hinst hag2 href2 hnext hcont)
  | @EvalCFG.brTrue _ _ _ tb eb gblk cond k _ _ _ _ _ _ hgblk hinsts hterm hcond hne hnext =>
    have hfblk := inlineMultiBlock_get_callee (freshBase := freshBase) hblk hinst hgblk
    rcases evalInsts_rename_sim hag href hinsts with ⟨eI1, hinsts', hag1, href1⟩
    have hcond' : eI1 (shiftVar freshBase cond) = some (.i64 k) := href1 cond (.i64 k) hcond
    exact .brTrue (eb := mapCalleeBlk cb eb) hfblk hinsts' (by simp [renameCalleeBlock, renameCalleeTerm, hterm]) hcond' hne
      (callee_cfg_inline_simulation hblk hinst hag1 href1 hnext hcont)
  | @EvalCFG.brFalse _ _ _ tb eb gblk cond _ _ _ _ _ _ hgblk hinsts hterm hcond hnext =>
    have hfblk := inlineMultiBlock_get_callee (freshBase := freshBase) hblk hinst hgblk
    rcases evalInsts_rename_sim hag href hinsts with ⟨eI1, hinsts', hag1, href1⟩
    have hcond' : eI1 (shiftVar freshBase cond) = some (.i64 0) := href1 cond (.i64 0) hcond
    exact .brFalse (tb := mapCalleeBlk cb tb) hfblk hinsts' (by simp [renameCalleeBlock, renameCalleeTerm, hterm]) hcond'
      (callee_cfg_inline_simulation hblk hinst hag1 href1 hnext hcont)

private theorem block_insts_split_call {blk : Block} {ci callDst fid : Nat} {args : List Nat}
    (hinst : blk.insts[ci]? = some (.call callDst fid args)) :
    blk.insts = blk.insts.take ci ++ (.call callDst fid args :: blk.insts.drop (ci + 1)) := by
  simpa [List.append_assoc] using list_split_at_getElem? hinst

private theorem mem_of_mem_take {α : Type} {l : List α} {n : Nat} {x : α}
    (h : x ∈ l.take n) : x ∈ l := by
  have hsplit := List.take_append_drop n l
  rw [← hsplit]
  exact List.mem_append_left _ h

private theorem mem_of_mem_drop {α : Type} {l : List α} {n : Nat} {x : α}
    (h : x ∈ l.drop n) : x ∈ l := by
  have hsplit := List.take_append_drop n l
  rw [← hsplit]
  exact List.mem_append_right _ h

private theorem mem_of_getElem? {α : Type} {l : List α} {i : Nat} {x : α}
    (h : l[i]? = some x) : x ∈ l := by
  have hsplit := list_split_at_getElem? h
  rw [hsplit]
  simp

private theorem evalPhiMoves_agreesBelow {bound : Nat} {e₁ e₁' e₂ : Env} {phis : List PhiMove}
    (hvars : ∀ m ∈ phis, m.dst < bound ∧ m.src < bound)
    (hag : EnvAgreesBelow bound e₁ e₂)
    (hphi : evalPhiMoves e₁ phis = some e₁') :
    ∃ e₂',
      evalPhiMoves e₂ phis = some e₂' ∧
      EnvAgreesBelow bound e₁' e₂' := by
  unfold evalPhiMoves at hphi ⊢
  have hsrcs : ∀ x ∈ phis.map (·.src), x < bound := by
    intro x hx
    rw [List.mem_map] at hx
    rcases hx with ⟨m, hm, rfl⟩
    exact (hvars m hm).2
  rw [lookupAll_agreesBelow hag hsrcs]
  cases hlook : lookupAll e₁ (phis.map (·.src)) with
  | none => simp [hlook] at hphi
  | some vals =>
    simp [hlook] at hphi
    subst hphi
    exact ⟨writeAll e₂ ((phis.map (·.dst)).zip vals), rfl, writeAll_agreesBelow_both _ hag⟩

/-- Master Semantic Soundness Theorem (`multiBlock_inline_sound`):
    For ANY caller `f`, ANY callsite `(cb, ci)` calling `fid` with `P fid = some g`,
    ANY fresh variable base `freshBase` strictly above all caller variables (`funcVarsLt freshBase f`),
    and ANY multi-block execution of `f` from block `b` (including caller loops that execute `cb`
    0, 1, or arbitrarily many times, and multi-block / looping / multi-exit callees `g`):
    the inlined function `inlineMultiBlock f cb ci g freshBase` produces the **exact same final
    heap `hFin`** (including every Perceus reference count and array payload) and **exact same
    return value `rv`**! -/
theorem multiBlock_inline_sound {P : Program} {f g : IrFunc}
    {cb ci callDst fid freshBase b : Nat} {args : List Nat} {blk : Block}
    {h hFin : Heap} {eCaller eInlined : Env} {rv : Val}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args))
    (hfn : P fid = some g)
    (hvars : funcVarsLt freshBase f)
    (hag : EnvAgreesBelow freshBase eCaller eInlined)
    (heval : EvalCFG P f b h eCaller hFin rv) :
    EvalCFG P (inlineMultiBlock f cb ci g freshBase)
      (mapCallerBlk cb (g.blocks.length + 1) b) h eInlined hFin rv := by
  by_cases hcbEq : b = cb
  · -- Case 1: executing the split callsite block `cb`
    subst hcbEq
    have hmapCb : mapCallerBlk b (g.blocks.length + 1) b = b := by simp [mapCallerBlk]
    rw [hmapCb]
    have hblkVars : blockVarsLt freshBase blk := hvars blk (mem_of_getElem? hblk)
    have hcallVars : instVarsLt freshBase (.call callDst fid args) :=
      hblkVars.1 (.call callDst fid args) (mem_of_getElem? hinst)
    have hsplitInsts := block_insts_split_call hinst
    have hpreVars : ∀ i ∈ blk.insts.take ci, instVarsLt freshBase i :=
      fun i hi => hblkVars.1 i (mem_of_mem_take hi)
    have hpostVars : ∀ i ∈ blk.insts.drop (ci + 1), instVarsLt freshBase i :=
      fun i hi => hblkVars.1 i (mem_of_mem_drop hi)
    have hfPrefix := inlineMultiBlock_get_prefix (g := g) (freshBase := freshBase) hblk hinst
    have hfCont := inlineMultiBlock_get_cont (g := g) (freshBase := freshBase) hblk hinst
    match heval with
    | @EvalCFG.retStep _ _ _ blk' _ _ _ _ rvVar _ hblk' hinstsAll hterm hval =>
      rw [hblk] at hblk'; injection hblk' with hbk; subst hbk
      rw [hsplitInsts] at hinstsAll
      rcases evalInsts_split hinstsAll with ⟨h1, e1, hPre, hCallAndPost⟩
      cases hCallAndPost with
      | localStep hs => simp [stepLocalInst] at hs
      | callStep hfn' hlen hargs hcall hPost =>
        rw [hfn] at hfn'; injection hfn' with hgEq; subst hgEq
        rcases evalInsts_agreesBelow hpreVars hag hPre with ⟨eI1, hPre', hag1⟩
        rcases evalPhiMoves_makeEntryPhis (freshBase := freshBase) hlen hcallVars.2 hag1 hargs with
          ⟨eI2, hEntryPhi, hag2, href2⟩
        refine .jmpStep hfPrefix hPre' rfl hEntryPhi ?_
        have hmap0 : b + 1 = mapCalleeBlk b 0 := by unfold mapCalleeBlk; omega
        rw [hmap0]
        exact callee_cfg_inline_simulation hblk hinst hag2 href2 hcall (fun eCont hagCont => by
          rcases evalInsts_agreesBelow hpostVars hagCont hPost with ⟨eI3, hPost', hag3⟩
          have hrvLt : rvVar < freshBase := by have htv := hblkVars.2; rw [hterm] at htv; exact htv
          have hval' : eI3 rvVar = some rv := by rw [← hag3 rvVar hrvLt, hval]
          exact .retStep hfCont hPost' (by simp [remapCallerTerm, hterm]) hval')
    | @EvalCFG.jmpStep _ _ _ tgt blk' phis _ _ _ _ _ _ _ hblk' hinstsAll hterm hphi hnext =>
      rw [hblk] at hblk'; injection hblk' with hbk; subst hbk
      rw [hsplitInsts] at hinstsAll
      rcases evalInsts_split hinstsAll with ⟨h1, e1, hPre, hCallAndPost⟩
      cases hCallAndPost with
      | localStep hs => simp [stepLocalInst] at hs
      | callStep hfn' hlen hargs hcall hPost =>
        rw [hfn] at hfn'; injection hfn' with hgEq; subst hgEq
        rcases evalInsts_agreesBelow hpreVars hag hPre with ⟨eI1, hPre', hag1⟩
        rcases evalPhiMoves_makeEntryPhis (freshBase := freshBase) hlen hcallVars.2 hag1 hargs with
          ⟨eI2, hEntryPhi, hag2, href2⟩
        refine .jmpStep hfPrefix hPre' rfl hEntryPhi ?_
        have hmap0 : b + 1 = mapCalleeBlk b 0 := by unfold mapCalleeBlk; omega
        rw [hmap0]
        exact callee_cfg_inline_simulation hblk hinst hag2 href2 hcall (fun eCont hagCont => by
          rcases evalInsts_agreesBelow hpostVars hagCont hPost with ⟨eI3, hPost', hag3⟩
          have hphiVars : ∀ m ∈ phis, m.dst < freshBase ∧ m.src < freshBase := by
            have htv := hblkVars.2; rw [hterm] at htv; exact htv
          rcases evalPhiMoves_agreesBelow hphiVars hag3 hphi with ⟨eI4, hphi', hag4⟩
          exact .jmpStep hfCont hPost' (by simp [remapCallerTerm, hterm]) hphi'
            (multiBlock_inline_sound hblk hinst hfn hvars hag4 hnext))
    | @EvalCFG.brTrue _ _ _ tb eb blk' cond k _ _ _ _ _ _ hblk' hinstsAll hterm hcond hne hnext =>
      rw [hblk] at hblk'; injection hblk' with hbk; subst hbk
      rw [hsplitInsts] at hinstsAll
      rcases evalInsts_split hinstsAll with ⟨h1, e1, hPre, hCallAndPost⟩
      cases hCallAndPost with
      | localStep hs => simp [stepLocalInst] at hs
      | callStep hfn' hlen hargs hcall hPost =>
        rw [hfn] at hfn'; injection hfn' with hgEq; subst hgEq
        rcases evalInsts_agreesBelow hpreVars hag hPre with ⟨eI1, hPre', hag1⟩
        rcases evalPhiMoves_makeEntryPhis (freshBase := freshBase) hlen hcallVars.2 hag1 hargs with
          ⟨eI2, hEntryPhi, hag2, href2⟩
        refine .jmpStep hfPrefix hPre' rfl hEntryPhi ?_
        have hmap0 : b + 1 = mapCalleeBlk b 0 := by unfold mapCalleeBlk; omega
        rw [hmap0]
        exact callee_cfg_inline_simulation hblk hinst hag2 href2 hcall (fun eCont hagCont => by
          rcases evalInsts_agreesBelow hpostVars hagCont hPost with ⟨eI3, hPost', hag3⟩
          have hcLt : cond < freshBase := by have htv := hblkVars.2; rw [hterm] at htv; exact htv
          have hcond' : eI3 cond = some (.i64 k) := by rw [← hag3 cond hcLt, hcond]
          exact .brTrue (eb := mapCallerBlk b (g.blocks.length + 1) eb) hfCont hPost' (by simp [remapCallerTerm, hterm]) hcond' hne
            (multiBlock_inline_sound hblk hinst hfn hvars hag3 hnext))
    | @EvalCFG.brFalse _ _ _ tb eb blk' cond _ _ _ _ _ _ hblk' hinstsAll hterm hcond hnext =>
      rw [hblk] at hblk'; injection hblk' with hbk; subst hbk
      rw [hsplitInsts] at hinstsAll
      rcases evalInsts_split hinstsAll with ⟨h1, e1, hPre, hCallAndPost⟩
      cases hCallAndPost with
      | localStep hs => simp [stepLocalInst] at hs
      | callStep hfn' hlen hargs hcall hPost =>
        rw [hfn] at hfn'; injection hfn' with hgEq; subst hgEq
        rcases evalInsts_agreesBelow hpreVars hag hPre with ⟨eI1, hPre', hag1⟩
        rcases evalPhiMoves_makeEntryPhis (freshBase := freshBase) hlen hcallVars.2 hag1 hargs with
          ⟨eI2, hEntryPhi, hag2, href2⟩
        refine .jmpStep hfPrefix hPre' rfl hEntryPhi ?_
        have hmap0 : b + 1 = mapCalleeBlk b 0 := by unfold mapCalleeBlk; omega
        rw [hmap0]
        exact callee_cfg_inline_simulation hblk hinst hag2 href2 hcall (fun eCont hagCont => by
          rcases evalInsts_agreesBelow hpostVars hagCont hPost with ⟨eI3, hPost', hag3⟩
          have hcLt : cond < freshBase := by have htv := hblkVars.2; rw [hterm] at htv; exact htv
          have hcond' : eI3 cond = some (.i64 0) := by rw [← hag3 cond hcLt, hcond]
          exact .brFalse (tb := mapCallerBlk b (g.blocks.length + 1) tb) hfCont hPost' (by simp [remapCallerTerm, hterm]) hcond'
            (multiBlock_inline_sound hblk hinst hfn hvars hag3 hnext))
  · -- Case 2: executing an unsplit caller block `b ≠ cb` (`b < cb` or `cb < b`)
    have getUnsplit : ∀ {blkB : Block}, f.blocks[b]? = some blkB →
        (inlineMultiBlock f cb ci g freshBase).blocks[mapCallerBlk cb (g.blocks.length + 1) b]? =
        some (remapCallerBlock cb (g.blocks.length + 1) blkB) := by
      intro blkB hgetB
      by_cases hlt : b < cb
      · have hle : b ≤ cb := Nat.le_of_lt hlt
        have hmap : mapCallerBlk cb (g.blocks.length + 1) b = b := by simp [mapCallerBlk, hle]
        rw [hmap]
        exact inlineMultiBlock_get_pre hblk hinst hlt hgetB
      · have hgt : cb < b := by omega
        exact inlineMultiBlock_get_post hblk hinst hgt hgetB
    match heval with
    | @EvalCFG.retStep _ _ _ blkB _ _ _ _ rvVar _ hgetB hinsts hterm hval =>
      have hblkVars := hvars blkB (mem_of_getElem? hgetB)
      rcases evalInsts_agreesBelow hblkVars.1 hag hinsts with ⟨eI1, hinsts', hag1⟩
      have hrvLt : rvVar < freshBase := by have htv := hblkVars.2; rw [hterm] at htv; exact htv
      have hval' : eI1 rvVar = some rv := by rw [← hag1 rvVar hrvLt, hval]
      exact .retStep (getUnsplit hgetB) hinsts' (by simp [remapCallerBlock, remapCallerTerm, hterm]) hval'
    | @EvalCFG.jmpStep _ _ _ tgt blkB phis _ _ _ _ _ _ _ hgetB hinsts hterm hphi hnext =>
      have hblkVars := hvars blkB (mem_of_getElem? hgetB)
      rcases evalInsts_agreesBelow hblkVars.1 hag hinsts with ⟨eI1, hinsts', hag1⟩
      have hphiVars : ∀ m ∈ phis, m.dst < freshBase ∧ m.src < freshBase := by
        have htv := hblkVars.2; rw [hterm] at htv; exact htv
      rcases evalPhiMoves_agreesBelow hphiVars hag1 hphi with ⟨eI2, hphi', hag2⟩
      exact .jmpStep (getUnsplit hgetB) hinsts' (by simp [remapCallerBlock, remapCallerTerm, hterm]) hphi'
        (multiBlock_inline_sound hblk hinst hfn hvars hag2 hnext)
    | @EvalCFG.brTrue _ _ _ tb eb blkB cond k _ _ _ _ _ _ hgetB hinsts hterm hcond hne hnext =>
      have hblkVars := hvars blkB (mem_of_getElem? hgetB)
      rcases evalInsts_agreesBelow hblkVars.1 hag hinsts with ⟨eI1, hinsts', hag1⟩
      have hcLt : cond < freshBase := by have htv := hblkVars.2; rw [hterm] at htv; exact htv
      have hcond' : eI1 cond = some (.i64 k) := by rw [← hag1 cond hcLt, hcond]
      exact .brTrue (eb := mapCallerBlk cb (g.blocks.length + 1) eb) (getUnsplit hgetB) hinsts' (by simp [remapCallerBlock, remapCallerTerm, hterm]) hcond' hne
        (multiBlock_inline_sound hblk hinst hfn hvars hag1 hnext)
    | @EvalCFG.brFalse _ _ _ tb eb blkB cond _ _ _ _ _ _ hgetB hinsts hterm hcond hnext =>
      have hblkVars := hvars blkB (mem_of_getElem? hgetB)
      rcases evalInsts_agreesBelow hblkVars.1 hag hinsts with ⟨eI1, hinsts', hag1⟩
      have hcLt : cond < freshBase := by have htv := hblkVars.2; rw [hterm] at htv; exact htv
      have hcond' : eI1 cond = some (.i64 0) := by rw [← hag1 cond hcLt, hcond]
      exact .brFalse (tb := mapCallerBlk cb (g.blocks.length + 1) tb) (getUnsplit hgetB) hinsts' (by simp [remapCallerBlock, remapCallerTerm, hterm]) hcond'
        (multiBlock_inline_sound hblk hinst hfn hvars hag1 hnext)

/-- Exact Perceus RC Ownership Preservation at Call/Return Boundaries:
    Inlining a multi-block helper preserves `heapTotalRc` identically from entry to exit
    (zero leaked references, zero spurious drops, zero refcount drift). -/
theorem perceus_call_boundary_rc_conserved {P : Program} {f g : IrFunc}
    {cb ci callDst fid freshBase : Nat} {args : List Nat} {blk : Block}
    {h hOrig hInl : Heap} {env : Env} {rvOrig rvInl : Val}
    (hblk : f.blocks[cb]? = some blk)
    (hinst : blk.insts[ci]? = some (.call callDst fid args))
    (hfn : P fid = some g)
    (hvars : funcVarsLt freshBase f)
    (horig : EvalCFG P f 0 h env hOrig rvOrig)
    (hinl : EvalCFG P (inlineMultiBlock f cb ci g freshBase) 0 h env hInl rvInl) :
    hInl = hOrig ∧ rvInl = rvOrig ∧ heapTotalRc hInl = heapTotalRc hOrig := by
  have hsim := multiBlock_inline_sound hblk hinst hfn hvars (envAgreesBelow_refl freshBase env) horig
  have hmap0 : mapCallerBlk cb (g.blocks.length + 1) 0 = 0 := by simp [mapCallerBlk]
  rw [hmap0] at hsim
  have ⟨hh, hv⟩ := evalCFG_det hinl hsim
  exact ⟨hh, hv, congrArg heapTotalRc hh⟩

/-- Cancelling Perceus `rc_dup` / `rc_drop` boundary elision (`count_param_rc` pattern in
    `ir_opt_pgo_inline.zed`): when a live `rcPtr` argument is `rcDup`-ed immediately before the
    call and `rcDrop`-ed immediately upon callee entry, eliding the cancelling pair preserves
    the exact heap, environment, and total Perceus RC balance. -/
theorem perceus_dup_drop_boundary_elision_sound {P : Program} {h hEnd : Heap} {env envEnd : Env}
    {v : Nat} {addr : Nat} {obj : HeapObj} {rest : List Inst}
    (henv : env v = some (.rcPtr addr))
    (hget : h[addr]? = some obj)
    (hpos : obj.rc > 0)
    (hrest : EvalInsts P h env rest hEnd envEnd) :
    EvalInsts P h env (.rcDup v :: .rcDrop v :: rest) hEnd envEnd := by
  have hcancel := heapDup_then_drop_cancel hget hpos
  cases hdup : heapDup h addr with
  | none => simp [hdup] at hcancel
  | some h1 =>
    simp [hdup] at hcancel
    have hs1 : stepLocalInst h env (.rcDup v) = some (h1, env) := by
      simp [stepLocalInst, henv, hdup]
    have hs2 : stepLocalInst h1 env (.rcDrop v) = some (h, env) := by
      simp [stepLocalInst, henv, hcancel]
    exact .localStep hs1 (.localStep hs2 hrest)


/-! ============================================================================
    Part 5: COW-Mutation Budget Gating & Monotonic Bounded Code-Size Growth
    ============================================================================ -/

/-- Maximum basic blocks permitted for an inlined callee (`LIM[#bk] = 40` in `ir_opt_pgo_inline.zed`). -/
def MAX_CALLEE_BLOCKS : Nat := 40

/-- Maximum instruction count permitted for an inlined callee (`640` in `ir_opt_pgo_inline.zed`). -/
def MAX_CALLEE_OPS : Nat := 640

/-- Counts COW array mutation instructions (`s1_arr_push`/`s1_arr_set`/`s1_arr_concat`) in `g`. -/
def blockCowOps (blk : Block) : Nat :=
  (blk.insts.filter fun i => match i with | .cowPush _ _ _ => true | _ => false).length

def cowOpCount (g : IrFunc) : Nat :=
  (g.blocks.map blockCowOps).sum

/-- Counts direct callsites targeting `fid` inside caller `f`. -/
def blockCallsiteCount (fid : Nat) (blk : Block) : Nat :=
  (blk.insts.filter fun i => match i with | .call _ target _ => target == fid | _ => false).length

def callsiteCount (f : IrFunc) (fid : Nat) : Nat :=
  (f.blocks.map (blockCallsiteCount fid)).sum

/-- Exact COW-mutation denial gate mirroring `cow_deny` in `ir_opt_pgo_inline.zed` (lines 409–426):
    Denies inlining `g` into `f` whenever `g` contains `≥ 2` COW mutations, OR `g` contains `1`
    COW mutation and `f` calls `g` at `≥ 2` callsites. -/
def cowDeny (f g : IrFunc) (fid : Nat) : Bool :=
  (cowOpCount g ≥ 2) || (cowOpCount g == 1 && callsiteCount f fid ≥ 2)

/-- Core COW-Gating Bound Theorem: whenever `cowDeny f g fid = false`, inlining every callsite
    of `fid` in `f` introduces **at most 1** COW mutation site in the caller! -/
theorem cowDeny_false_bounds_cow_sites {f g : IrFunc} {fid : Nat}
    (hallow : cowDeny f g fid = false) :
    cowOpCount g * callsiteCount f fid ≤ 1 := by
  unfold cowDeny at hallow
  simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
             beq_eq_false_iff_ne] at hallow
  rcases hallow with ⟨hlt2, h1or⟩
  have hle1 : cowOpCount g ≤ 1 := by omega
  cases hcow : cowOpCount g with
  | zero => simp
  | succ k =>
    have hk0 : k = 0 := by omega
    subst hk0
    rcases h1or with hne1 | hsLt2
    · exact False.elim (hne1 hcow)
    · have hsLe1 : callsiteCount f fid ≤ 1 := by omega
      omega

/-- Exact characterization: for any active callsite (`callsiteCount f fid ≥ 1`),
    `cowDeny f g fid = false` iff `cowOpCount g * callsiteCount f fid ≤ 1`. -/
theorem cowDeny_false_iff_product_le_one {f g : IrFunc} {fid : Nat}
    (hactive : callsiteCount f fid ≥ 1) :
    cowDeny f g fid = false ↔ cowOpCount g * callsiteCount f fid ≤ 1 := by
  constructor
  · exact cowDeny_false_bounds_cow_sites
  · intro hprod
    unfold cowDeny
    simp only [Bool.or_eq_false_iff, Bool.and_eq_false_iff, decide_eq_false_iff_not,
               beq_eq_false_iff_ne]
    constructor
    · intro hge2
      have h2 : 2 * 1 ≤ cowOpCount g * callsiteCount f fid := Nat.mul_le_mul hge2 hactive
      omega
    · by_cases h1 : cowOpCount g = 1
      · right
        intro hs2
        rw [h1] at hprod
        omega
      · left; exact h1

/-- Execution-heat tier derived from PGO profiles (mirrors `CallsiteTier` in `ir_opt_pgo_inline.zed`). -/
inductive CallsiteTier where
  | hot
  | warm
  | cold
  deriving DecidableEq, Repr

/-- Tunable PGO inline budget configuration (mirrors `InlineBudgetConfig`). -/
structure InlineBudgetConfig where
  hotMaxOps : Nat
  warmMaxOps : Nat
  coldMaxOps : Nat
  maxCallerGrowthOps : Nat
  rcElisionBonus : Nat
  constArgBonus : Nat
  loopDepthMultiplier : Nat
  deriving DecidableEq, Repr

/-- Fail-closed callsite inlining decision (mirrors `InlineDecision` + COW guard). -/
inductive InlineDecision where
  | approve (effectiveCost budgetLimit growthOps : Nat)
  | denyCryptoSafe
  | denyRecursive
  | denyColdCallsite
  | denyCowMutation
  | denyHostFeatures
  | denyCalleeTooLarge
  | denyBudget
  deriving DecidableEq, Repr

/-- Growth cost charged to the caller's per-function growth budget:
    `liveOps + (if g.blocks.length == 1 then 0 else 1)` (mirrors `ir_opt_pgo_inline.zed` line 320). -/
def calleeGrowthOps (g : IrFunc) (liveOps : Nat) : Nat :=
  liveOps + (if g.blocks.length == 1 then 0 else 1)

/-- Fail-closed PGO + COW callsite gate. -/
def scoreCallsite (f g : IrFunc) (callerId calleeId : Nat)
    (tier : CallsiteTier) (liveOps constArgs rcParamOps loopDepth : Nat)
    (cfg : InlineBudgetConfig) : InlineDecision :=
  if f.cryptosafe || g.cryptosafe then
    .denyCryptoSafe
  else if callerId == calleeId then
    .denyRecursive
  else if f.hostFeatures != g.hostFeatures then
    .denyHostFeatures
  else if g.blocks.length == 0 || g.blocks.length > MAX_CALLEE_BLOCKS || funcInstCount g > MAX_CALLEE_OPS then
    .denyCalleeTooLarge
  else if cowDeny f g calleeId then
    .denyCowMutation
  else if tier == .cold && cfg.coldMaxOps == 0 then
    .denyColdCallsite
  else
    let growth := calleeGrowthOps g liveOps
    if growth > cfg.maxCallerGrowthOps then
      .denyBudget
    else
      let baseBudget := match tier with
        | .hot => cfg.hotMaxOps
        | .warm => cfg.warmMaxOps
        | .cold => cfg.coldMaxOps
      let depthClamped := min (max loopDepth 1) 4
      let multClamped := min (max cfg.loopDepthMultiplier 1) 8
      let blim := baseBudget * (if tier == .cold || loopDepth == 0 || multClamped ≤ 1 then 1 else depthClamped * multClamped)
      let rawCost := liveOps + (if g.blocks.length > 1 then g.blocks.length - 1 else 0)
      let bonus := rcParamOps * cfg.rcElisionBonus + constArgs * cfg.constArgBonus
      let effCost := rawCost - bonus
      if blim == 0 || effCost > blim then
        .denyBudget
      else
        .approve effCost blim growth

theorem scoreCallsite_denies_cryptosafe {f g : IrFunc} {cid gid lv ca rc ld : Nat}
    {tier : CallsiteTier} {cfg : InlineBudgetConfig}
    (hc : f.cryptosafe = true ∨ g.cryptosafe = true) :
    scoreCallsite f g cid gid tier lv ca rc ld cfg = .denyCryptoSafe := by
  unfold scoreCallsite
  rcases hc with hf | hg
  · simp [hf]
  · simp [hg]

theorem scoreCallsite_denies_recursive {f g : IrFunc} {cid lv ca rc ld : Nat}
    {tier : CallsiteTier} {cfg : InlineBudgetConfig}
    (hf : f.cryptosafe = false) (hg : g.cryptosafe = false) :
    scoreCallsite f g cid cid tier lv ca rc ld cfg = .denyRecursive := by
  unfold scoreCallsite
  simp [hf, hg]

theorem scoreCallsite_denies_cow {f g : IrFunc} {cid gid lv ca rc ld : Nat}
    {tier : CallsiteTier} {cfg : InlineBudgetConfig}
    (hf : f.cryptosafe = false) (hg : g.cryptosafe = false)
    (hne : cid ≠ gid) (hfeat : f.hostFeatures = g.hostFeatures)
    (hblksPos : g.blocks.length ≠ 0) (hblksLe : g.blocks.length ≤ MAX_CALLEE_BLOCKS)
    (hopsLe : funcInstCount g ≤ MAX_CALLEE_OPS)
    (hcow : cowDeny f g gid = true) :
    scoreCallsite f g cid gid tier lv ca rc ld cfg = .denyCowMutation := by
  unfold scoreCallsite
  have hne' : (cid == gid) = false := beq_false_of_ne hne
  have hgt : ¬ (g.blocks.length > MAX_CALLEE_BLOCKS) := by omega
  have hgt2 : ¬ (funcInstCount g > MAX_CALLEE_OPS) := by omega
  simp [hf, hg, hne', hfeat, hblksPos, hgt, hgt2, hcow]

/-- Candidate approved by `scoreCallsite` entering the workspace budget planner. -/
structure InlineCandidate where
  callerId : Nat
  calleeId : Nat
  growthOps : Nat
  deriving DecidableEq, Repr

/-- Per-caller cumulative growth ledger. -/
abbrev GrowthLedger := Nat → Nat

def zeroLedger : GrowthLedger := fun _ => 0

def ledgerAdd (used : GrowthLedger) (caller delta : Nat) : GrowthLedger :=
  fun u => if u == caller then used u + delta else used u

/-- Greedy workspace inline planner mirroring `plan_workspace_inlines_with_exts` (lines 479–489):
    approves each candidate iff `used[caller] + cand.growthOps ≤ cfg.maxCallerGrowthOps`. -/
def planInlinesAux (maxGrowth : Nat) (used : GrowthLedger) :
    List InlineCandidate → List InlineCandidate × GrowthLedger
  | [] => ([], used)
  | c :: rest =>
    if used c.callerId + c.growthOps ≤ maxGrowth then
      let used1 := ledgerAdd used c.callerId c.growthOps
      let res := planInlinesAux maxGrowth used1 rest
      (c :: res.1, res.2)
    else
      planInlinesAux maxGrowth used rest

def planInlines (cfg : InlineBudgetConfig) (cands : List InlineCandidate) :
    List InlineCandidate × GrowthLedger :=
  planInlinesAux cfg.maxCallerGrowthOps zeroLedger cands

/-- Total approved growth ops for a specific caller `u` in a plan list. -/
def callerPlanGrowth (u : Nat) (plan : List InlineCandidate) : Nat :=
  ((plan.filter (fun c => c.callerId == u)).map (·.growthOps)).sum

/-- Monotonicity: the per-caller growth ledger is monotonically non-decreasing across planner steps. -/
theorem planInlinesAux_monotone (maxGrowth : Nat) (used : GrowthLedger)
    (cands : List InlineCandidate) (u : Nat) :
    used u ≤ (planInlinesAux maxGrowth used cands).2 u := by
  induction cands generalizing used with
  | nil => exact Nat.le_refl _
  | cons c rest ih =>
    by_cases hle : used c.callerId + c.growthOps ≤ maxGrowth
    · simp only [planInlinesAux, hle, ↓reduceIte]
      have hstep : used u ≤ ledgerAdd used c.callerId c.growthOps u := by
        unfold ledgerAdd
        split <;> omega
      exact Nat.le_trans hstep (ih (ledgerAdd used c.callerId c.growthOps))
    · simp only [planInlinesAux, hle, ↓reduceIte]
      exact ih used

/-- Bounded Code-Size Growth Invariant: for every caller `u`, the final ledger entry never exceeds
    `maxGrowth` provided the initial ledger satisfies `∀ u, used u ≤ maxGrowth`. -/
theorem planInlinesAux_bounded (maxGrowth : Nat) (used : GrowthLedger)
    (cands : List InlineCandidate)
    (hinit : ∀ u, used u ≤ maxGrowth) :
    ∀ u, (planInlinesAux maxGrowth used cands).2 u ≤ maxGrowth := by
  induction cands generalizing used with
  | nil => exact hinit
  | cons c rest ih =>
    by_cases hle : used c.callerId + c.growthOps ≤ maxGrowth
    · simp only [planInlinesAux, hle, ↓reduceIte]
      apply ih
      intro u
      unfold ledgerAdd
      split
      · rename_i heq
        have hu : u = c.callerId := beq_iff_eq.mp heq
        subst hu
        exact hle
      · exact hinit u
    · simp only [planInlinesAux, hle, ↓reduceIte]
      exact ih used hinit

/-- Exact accounting: final ledger entry equals initial ledger plus sum of approved `growthOps`. -/
theorem planInlinesAux_exact_accounting (maxGrowth : Nat) (used : GrowthLedger)
    (cands : List InlineCandidate) (u : Nat) :
    (planInlinesAux maxGrowth used cands).2 u =
    used u + callerPlanGrowth u (planInlinesAux maxGrowth used cands).1 := by
  induction cands generalizing used with
  | nil => simp [planInlinesAux, callerPlanGrowth]
  | cons c rest ih =>
    by_cases hle : used c.callerId + c.growthOps ≤ maxGrowth
    · simp only [planInlinesAux, hle, ↓reduceIte]
      rw [ih (ledgerAdd used c.callerId c.growthOps)]
      unfold ledgerAdd callerPlanGrowth
      cases hbeq : (c.callerId == u) with
      | true =>
        have hu : c.callerId = u := beq_iff_eq.mp hbeq
        subst hu
        simp [Nat.add_assoc]
      | false =>
        have hne : u ≠ c.callerId := by
          intro h; subst h; simp at hbeq
        have hbeq' : (u == c.callerId) = false := beq_false_of_ne hne
        simp [hbeq, hbeq']
    · simp only [planInlinesAux, hle, ↓reduceIte]
      exact ih used

/-- Master Bounded Code-Size Growth Theorem:
    For ANY workspace candidate list and ANY `InlineBudgetConfig`, every caller `u`'s total
    approved inline code-size growth is monotonically accounted and strictly bounded by
    `cfg.maxCallerGrowthOps`. -/
theorem planInlines_bounded_growth (cfg : InlineBudgetConfig) (cands : List InlineCandidate) (u : Nat) :
    callerPlanGrowth u (planInlines cfg cands).1 = (planInlines cfg cands).2 u ∧
    callerPlanGrowth u (planInlines cfg cands).1 ≤ cfg.maxCallerGrowthOps := by
  unfold planInlines
  have hacc := planInlinesAux_exact_accounting cfg.maxCallerGrowthOps zeroLedger cands u
  have hbnd := planInlinesAux_bounded cfg.maxCallerGrowthOps zeroLedger cands (fun _ => Nat.zero_le _) u
  simp only [zeroLedger, Nat.zero_add] at hacc
  exact ⟨hacc.symm, by rw [← hacc]; exact hbnd⟩


/-! ============================================================================
    Part 6: Adversarial Negative-Control Counterexample Theorems (`¬ ...`)
    ============================================================================ -/

/-- Negative Control 1 — Missing Alpha-Renaming (Variable Capture):
    Inlining a callee with `freshBase = 0` (no alpha-renaming) into a caller that keeps a live
    variable `v = 0` across the callsite clobbers `v = 0`, returning `20` instead of `110`. -/
theorem neg_ctrl_missing_alpha_rename_captures_caller_var :
    ∃ (f g : IrFunc) (P : Program) (hOrig hBad : Heap) (vOrig vBad : Val),
      P 1 = some g ∧
      execCFG P 20 f 0 [] emptyEnv = some (hOrig, vOrig) ∧
      execCFG P 20 (inlineMultiBlock f 0 1 g 0) 0 [] emptyEnv = some (hBad, vBad) ∧
      vOrig ≠ vBad := by
  let f : IrFunc :=
    { params := []
      blocks := [{ params := []
                   insts := [.constI64 0 100, .call 1 1 [], .addI64 2 0 1]
                   term := .ret 2 }] }
  let g : IrFunc :=
    { params := []
      blocks := [{ params := []
                   insts := [.constI64 0 10]
                   term := .ret 0 }] }
  let P : Program := fun fid => if fid == 1 then some g else none
  refine ⟨f, g, P, [], [], .i64 110, .i64 20, rfl, rfl, rfl, ?_⟩
  decide

/-- Negative Control 2 — Sequential Instead of Parallel PHI Rewiring:
    Evaluating swap PHI edge `[(0 <- 1), (1 <- 0)]` sequentially (`evalPhiMovesSeq`) clobbers
    variable `0` before reading it for variable `1`, yielding `(20, 20)` instead of `(20, 10)`. -/
theorem neg_ctrl_sequential_phi_corrupts_swap :
    ∃ (env envPar envSeq : Env) (phis : List PhiMove),
      evalPhiMoves env phis = some envPar ∧
      evalPhiMovesSeq env phis = some envSeq ∧
      envPar 0 = some (.i64 20) ∧ envPar 1 = some (.i64 10) ∧
      envSeq 0 = some (.i64 20) ∧ envSeq 1 = some (.i64 20) ∧
      envPar 1 ≠ envSeq 1 := by
  let env : Env := envSet (envSet emptyEnv 0 (.i64 10)) 1 (.i64 20)
  let phis : List PhiMove := [{ dst := 0, src := 1 }, { dst := 1, src := 0 }]
  refine ⟨env,
    writeAll env [(0, .i64 20), (1, .i64 10)],
    envSet (envSet env 0 (.i64 20)) 1 (.i64 20),
    phis, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  decide

/-- Negative Control 3 — Missing Callee Entry Split (`m = 0` when `calleeTargetsBlk0 g = true`):
    When `g` has a back-edge targeting its own block `0`, fusing `g`'s block `0` into caller
    block `1` without an entry split causes the back-edge to re-execute caller's pre-call
    `allocArr` + `rcDup`, doubling `heapTotalRc` (`4 ≠ 2`) and breaking RC conservation! -/
theorem neg_ctrl_unsplit_blk0_backedge_corrupts_rc :
    ∃ (f g fBuggy : IrFunc) (P : Program) (hOrig hBuggy : Heap) (vOrig vBuggy : Val),
      calleeTargetsBlk0 g = true ∧
      P 1 = some g ∧
      execCFG P 30 f 0 [] emptyEnv = some (hOrig, vOrig) ∧
      execCFG P 30 fBuggy 0 [] emptyEnv = some (hBuggy, vBuggy) ∧
      heapTotalRc hOrig ≠ heapTotalRc hBuggy := by
  -- Caller `f`:
  --   blk 0: v2 = const 1; jmp 1 []
  --   blk 1: v0 = allocArr [1]; rcDup v0; v1 = call g(v2); ret v1
  let f : IrFunc :=
    { params := []
      blocks := [
        { params := [], insts := [.constI64 2 1], term := .jmp 1 [] },
        { params := [], insts := [.allocArr 0 [1], .rcDup 0, .call 1 1 [2]], term := .ret 1 }
      ] }
  -- Looping callee `g(p0)` with back-edge to block 0 (`calleeTargetsBlk0 g = true`):
  --   blk 0: brIf p0 -> blk 1, else blk 2
  --   blk 1: v1 = const 0; jmp 0 [p0 <- v1]
  --   blk 2: v2 = const 42; ret v2
  let g : IrFunc :=
    { params := [0]
      blocks := [
        { params := [0], insts := [], term := .brIf 0 1 2 },
        { params := [], insts := [.constI64 1 0], term := .jmp 0 [{ dst := 0, src := 1 }] },
        { params := [], insts := [.constI64 2 42], term := .ret 2 }
      ] }
  -- Buggy `m = 0` fused inlining (omits entry split despite `calleeTargetsBlk0 g = true`):
  --   blk 0: v2 = const 1; jmp 1 [v10 <- v2]
  --   blk 1 (fused prefix + g.blk0): v0 = allocArr [1]; rcDup v0; brIf v10 -> blk 2, else blk 3
  --   blk 2 (g.blk1): v11 = const 0; jmp 1 [v10 <- v11]   <-- back-edge re-runs allocArr + rcDup!
  --   blk 3 (g.blk2): v12 = const 42; ret v12
  let fBuggy : IrFunc :=
    { params := []
      blocks := [
        { params := [], insts := [.constI64 2 1], term := .jmp 1 [{ dst := 10, src := 2 }] },
        { params := [10], insts := [.allocArr 0 [1], .rcDup 0], term := .brIf 10 2 3 },
        { params := [], insts := [.constI64 11 0], term := .jmp 1 [{ dst := 10, src := 11 }] },
        { params := [], insts := [.constI64 12 42], term := .ret 12 }
      ] }
  let P : Program := fun fid => if fid == 1 then some g else none
  refine ⟨f, g, fBuggy, P,
    [{ rc := 2, elems := [1] }],
    [{ rc := 2, elems := [1] }, { rc := 2, elems := [1] }],
    .i64 42, .i64 42,
    rfl, rfl, rfl, rfl, ?_⟩
  decide

/-- Negative Control 4 — Unbalanced Perceus RC Boundary (Double-Drop Fault & Leak):
    (a) Dropping a uniquely owned (`rc = 1`) argument twice at a call/return boundary faults (`none`).
    (b) Omitting the callee drop after a caller dup leaks a reference (`heapTotalRc = 2 ≠ 1`). -/
theorem neg_ctrl_unbalanced_rc_boundary :
    let h0 : Heap := [{ rc := 1, elems := [7] }]
    (heapDrop h0 0).bind (fun h1 => heapDrop h1 0) = none ∧
    ∃ hLeaked, heapDup h0 0 = some hLeaked ∧ heapTotalRc hLeaked ≠ heapTotalRc h0 := by
  refine ⟨rfl, [{ rc := 2, elems := [7] }], rfl, ?_⟩
  decide

/-- Negative Control 5 — Removing `cowDeny` Allows Arbitrary COW Site Multiplication:
    For EVERY `k : Nat`, there exist caller `f` and callee `g` that `cowDeny` blocks,
    yet an unguarded inliner multiplies COW sites to `2 * (k + 1) > 1`. -/
theorem neg_ctrl_unguarded_cow_multiplies_sites (k : Nat) :
    ∃ (f g : IrFunc),
      cowDeny f g 1 = true ∧
      cowOpCount g * callsiteCount f 1 = 2 * (k + 1) ∧
      cowOpCount g * callsiteCount f 1 > 1 := by
  let g : IrFunc :=
    { params := [0, 1]
      blocks := [{ params := []
                   insts := [.cowPush 2 0 1, .cowPush 3 2 1]
                   term := .ret 3 }] }
  let f : IrFunc :=
    { params := [0, 1]
      blocks := [{ params := []
                   insts := List.replicate (k + 1) (.call 2 1 [0, 1])
                   term := .ret 2 }] }
  have hcowG : cowOpCount g = 2 := rfl
  have hcallsF : callsiteCount f 1 = k + 1 := by
    simp [f, callsiteCount, blockCallsiteCount]
  refine ⟨f, g, ?_, ?_, ?_⟩
  · simp [cowDeny, hcowG]
  · rw [hcowG, hcallsF]
  · rw [hcowG, hcallsF]; omega

/-- Unguarded acyclic call-chain size recurrence: each level calls the previous level twice. -/
def unguardedChainSize : Nat → Nat
  | 0 => 1
  | n + 1 => 2 * unguardedChainSize n

/-- Negative Control 6 — Removing `maxCallerGrowthOps` Causes Exponential `2^n` Blowup:
    Without the per-caller growth cap, inlining an acyclic 2-call chain of depth `n`
    expands to `2^n` instructions, exceeding any linear budget cap `B`. -/
theorem neg_ctrl_uncapped_inlining_exponential_blowup (n : Nat) :
    unguardedChainSize n = 2 ^ n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [unguardedChainSize, ih, Nat.pow_succ, Nat.mul_comm]

theorem neg_ctrl_uncapped_exceeds_budget (B : Nat) :
    ∃ n, unguardedChainSize n > B := by
  refine ⟨B + 1, ?_⟩
  rw [neg_ctrl_uncapped_inlining_exponential_blowup]
  have hlt : B + 1 < 2 ^ (B + 1) := Nat.lt_two_pow_self
  omega


/-! ============================================================================
    Part 7: Executable Kernel-Checked Positive Witnesses & Axiom Audit
    ============================================================================ -/

/-- Positive Witness: Multi-block diamond helper with COW array push (`s1_arr_push`). -/
def witnessCallee : IrFunc :=
  { params := [0, 1, 2]
    blocks := [
      { params := [], insts := [], term := .brIf 1 1 2 },
      { params := [], insts := [.cowPush 3 0 2], term := .ret 3 },
      { params := [], insts := [.constI64 4 1, .addI64 5 2 4, .cowPush 6 0 5], term := .ret 6 }
    ] }

def witnessCaller : IrFunc :=
  { params := []
    blocks := [{ params := []
                 insts := [.allocArr 0 [10], .constI64 1 1, .constI64 2 20, .call 3 1 [0, 1, 2]]
                 term := .ret 3 }] }

def witnessProg : Program := fun fid => if fid == 1 then some witnessCallee else none

/-- Kernel-checked end-to-end execution witness: original and multi-block inlined caller produce
    bit-identical heap `[{ rc := 1, elems := [10, 20] }]` (unique in-place COW, 0 allocations)
    and return value `.rcPtr 0`. -/
theorem witness_multiblock_cow_inline_exact :
    execCFG witnessProg 30 witnessCaller 0 [] emptyEnv =
      some ([{ rc := 1, elems := [10, 20] }], .rcPtr 0) ∧
    execCFG witnessProg 30 (inlineMultiBlock witnessCaller 0 3 witnessCallee 10) 0 [] emptyEnv =
      some ([{ rc := 1, elems := [10, 20] }], .rcPtr 0) :=
  ⟨rfl, rfl⟩

/-- Kernel-checked looping-callee witness: properly split `inlineMultiBlock` on a callee with
    `calleeTargetsBlk0 = true` preserves exact `heapTotalRc = 2` (unlike Negative Control #3!). -/
theorem witness_looping_callee_inline_preserves_rc :
    let f : IrFunc :=
      { params := []
        blocks := [
          { params := [], insts := [.constI64 2 1], term := .jmp 1 [] },
          { params := [], insts := [.allocArr 0 [1], .rcDup 0, .call 1 1 [2]], term := .ret 1 }
        ] }
    let g : IrFunc :=
      { params := [0]
        blocks := [
          { params := [0], insts := [], term := .brIf 0 1 2 },
          { params := [], insts := [.constI64 1 0], term := .jmp 0 [{ dst := 0, src := 1 }] },
          { params := [], insts := [.constI64 2 42], term := .ret 2 }
        ] }
    let P : Program := fun fid => if fid == 1 then some g else none
    calleeTargetsBlk0 g = true ∧
    execCFG P 30 f 0 [] emptyEnv = some ([{ rc := 2, elems := [1] }], .i64 42) ∧
    execCFG P 30 (inlineMultiBlock f 1 2 g 10) 0 [] emptyEnv =
      some ([{ rc := 2, elems := [1] }], .i64 42) :=
  ⟨rfl, rfl, rfl⟩

/-- Kernel-checked COW-gate witness: `witnessCallee` has 2 COW ops (one per branch), so `cowDeny`
    conservatively rejects it (`true`), whereas a single-COW helper called once is approved (`false`). -/
theorem witness_cow_gate_decisions :
    cowOpCount witnessCallee = 2 ∧
    cowDeny witnessCaller witnessCallee 1 = true ∧
    let singleCowCallee : IrFunc :=
      { params := [0, 1]
        blocks := [{ params := [], insts := [.cowPush 2 0 1], term := .ret 2 }] }
    cowOpCount singleCowCallee = 1 ∧
    callsiteCount witnessCaller 1 = 1 ∧
    cowDeny witnessCaller singleCowCallee 1 = false :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.MultiBlockInlineCowSound

/-! ============================================================================
    Zero-Trust Axiom Audit (`#guard_msgs`)
    ============================================================================ -/

/--
info: 'ZedVerify.MultiBlockInlineCowSound.heapCowPush_totalRc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.heapCowPush_totalRc

/--
info: 'ZedVerify.MultiBlockInlineCowSound.heapDup_then_drop_cancel' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.heapDup_then_drop_cancel

/--
info: 'ZedVerify.MultiBlockInlineCowSound.evalCFG_det' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.evalCFG_det

/--
info: 'ZedVerify.MultiBlockInlineCowSound.execCFG_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.execCFG_sound

/--
info: 'ZedVerify.MultiBlockInlineCowSound.multiBlock_inline_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.multiBlock_inline_sound

/--
info: 'ZedVerify.MultiBlockInlineCowSound.perceus_call_boundary_rc_conserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.perceus_call_boundary_rc_conserved

/--
info: 'ZedVerify.MultiBlockInlineCowSound.perceus_dup_drop_boundary_elision_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.perceus_dup_drop_boundary_elision_sound

/--
info: 'ZedVerify.MultiBlockInlineCowSound.cowDeny_false_bounds_cow_sites' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.cowDeny_false_bounds_cow_sites

/--
info: 'ZedVerify.MultiBlockInlineCowSound.planInlines_bounded_growth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.planInlines_bounded_growth

/--
info: 'ZedVerify.MultiBlockInlineCowSound.neg_ctrl_missing_alpha_rename_captures_caller_var' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.neg_ctrl_missing_alpha_rename_captures_caller_var

/--
info: 'ZedVerify.MultiBlockInlineCowSound.neg_ctrl_unsplit_blk0_backedge_corrupts_rc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.neg_ctrl_unsplit_blk0_backedge_corrupts_rc

/--
info: 'ZedVerify.MultiBlockInlineCowSound.witness_multiblock_cow_inline_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.MultiBlockInlineCowSound.witness_multiblock_cow_inline_exact
