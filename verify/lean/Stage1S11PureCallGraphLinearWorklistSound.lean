/-
  Wave 63 — Stage 1 CLAUDE_AUDIT S11: Pure Call-Graph O(V + E) Reverse-Edge FIFO
  Worklist Impurity Propagation Soundness & Completeness
  (`verify/lean/Stage1S11PureCallGraphLinearWorklistSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36.0 formal soundness, completeness, and
  linear-complexity proof of the Zed Stage 1 S11 `@pure` call-graph verifier
  and its O(V + E) reverse-adjacency FIFO worklist propagation engine:

    1. Canonical `(name, arity)` and method/module-qualified key algebra
       (`CallKey`, `ArityRange`, `AritySpec`) modeling `fn_arity_key`,
       `param_arity_range`, and per-overload isolation.
    2. Overloaded arity map, conservative any-arity (`-1`) fallback map,
       imported effectful function/method catalog (`ImportedPureInfo`), and
       pure vs. impure builtin classification (`is_pure_op_bi_s11`,
       `is_impure_bi_s11`, `add_name_at_arity`).
    3. Function-value effect summary semilattice (`FnValFx`) with higher-order
       pure lambda return summaries (`RetSummary`), monotone join/apply
       algebra, and fail-closed lookup (`lookup_name_fv_p`).
    4. Loop-carried function-value origin tracking (`rec_prime_fv`,
       `loop_update_fenv_p`), 2-pass and general k-pass fixpoint convergence,
       and semantic over-approximation across all concrete loop iterations.
    5. Abstract call-graph reachability specification (`ImpureReach`), least
       fixpoint characterization (`IsImpureClosed`), and biconditional
       soundness & completeness of the naive O(V * (V + E)) fixpoint loop
       (`prop_impure_s11`).
    6. Exact graph transpose construction (`buildRevAdj`) with biconditional
       edge equivalence (`u ∈ buildRevAdj G v ↔ v ∈ G.fwdEdges u`) and exact
       edge-count conservation (`totalRevEdges = totalFwdEdges`).
    7. Reverse-edge FIFO worklist propagation (`worklistImpure`) with full
       5-part inductive invariant (`WLInv`):
         - Soundness:   `(worklistImpure G).impure u = true → ImpureReach G u`
         - Completeness:`ImpureReach G u → (worklistImpure G).impure u = true`
         - Equivalence: `(worklistImpure G).impure u = true ↔ propImpureNaive G u = true`
         - Termination: `queue = []` after at most `V` steps (even on cycles)
         - O(V + E) Work Bounds: `pops ≤ V`, `enqueues ≤ V`, `edgeScans ≤ E`.
    8. Expression scanner (`scanExpr`), cross-module topological summary
       propagation (`UnitPureSummary` → `ImportedPureInfo`), and end-to-end
       `@pure` gate soundness & completeness.
    9. Concrete adversarial counterexample refutations (CE1–CE8) and positive
       witness theorems verifying imported effectful calls, qualified calls,
       overloaded arity isolation, any-arity callbacks, loop-carried fn-value
       updates, pure builtins, higher-order pure lambda return summaries,
       cyclic call graphs, and exact linear work counts.

  Aligned with:
    - `zed/selfhost/stage1_driver/static_pure_s11.zed`
    - `zed/selfhost/stage1_driver/static_pure_s11_aux.zed`
    - `zed/selfhost/stage1_driver/static_pure_s11_helpers.zed`
    - `zed/selfhost/stage1_driver/static_taint_pure_ws.zed`
    - `zed/selfhost/stage1_driver/tests/audit_claude_s11_s23_linear_and_gaps_rtg_tests.zed`

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib).
  Zero trust assumptions: zero `sorry`, zero `admit`, zero `axiom`, zero
  `unsafe`, zero `partial`, zero `native_decide`. Verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.
-/

namespace ZedVerify.Stage1S11PureCallGraphLinearWorklistSound

/-! ============================================================================
    SECTION 1: CANONICAL PER-ARITY / METHOD / QUALIFIED KEYS & ARITY RANGES
    ============================================================================ -/

/-- Interned function or variable identifier. -/
abbrev SymId := Nat

/-- Interned type/receiver or module alias identifier. -/
abbrev AliasId := Nat

/-- Non-negative call arity. -/
abbrev Arity := Nat

/-- Canonical call-graph vertex key, faithfully modeling `fn_arity_key`:
    - `fnArity nm ar`          models `"nm#ar"` for local/selectively-imported fns
    - `methodArity rcv mn ar`  models `"Rcv.mn#ar"` for receiver methods
    - `qualFnArity mod nm ar`  models `"mod.nm#ar"` for whole-module qualified fns. -/
inductive CallKey where
  | fnArity     (name : SymId) (arity : Arity)
  | methodArity (recv : AliasId) (method : SymId) (arity : Arity)
  | qualFnArity (modAlias : AliasId) (name : SymId) (arity : Arity)
  deriving DecidableEq, Repr

/-- Arity specification at a call site: either an exact argument count `ar ≥ 0`,
    or `anyArity` (modeling `ar == -1` in `add_name_at_arity` when a function
    identifier is passed as a callback or first-class value). -/
inductive AritySpec where
  | exact    (ar : Arity)
  | anyArity
  deriving DecidableEq, Repr

/-- Callable arity interval `[lo..=hi]` produced by `param_arity_range(ps)`,
    where `lo` is the count of required parameters and `hi = ps.len`. -/
structure ArityRange where
  lo : Arity
  hi : Arity
  hValid : lo ≤ hi
  deriving DecidableEq, Repr

namespace CallKey

theorem fnArity_inj {n1 n2 : SymId} {a1 a2 : Arity}
    (h : CallKey.fnArity n1 a1 = CallKey.fnArity n2 a2) : n1 = n2 ∧ a1 = a2 := by
  cases h
  exact ⟨rfl, rfl⟩

theorem methodArity_inj {r1 r2 : AliasId} {m1 m2 : SymId} {a1 a2 : Arity}
    (h : CallKey.methodArity r1 m1 a1 = CallKey.methodArity r2 m2 a2) :
    r1 = r2 ∧ m1 = m2 ∧ a1 = a2 := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem qualFnArity_inj {q1 q2 : AliasId} {n1 n2 : SymId} {a1 a2 : Arity}
    (h : CallKey.qualFnArity q1 n1 a1 = CallKey.qualFnArity q2 n2 a2) :
    q1 = q2 ∧ n1 = n2 ∧ a1 = a2 := by
  cases h
  exact ⟨rfl, rfl, rfl⟩

theorem fnArity_ne_of_arity_ne {n : SymId} {a1 a2 : Arity} (h : a1 ≠ a2) :
    CallKey.fnArity n a1 ≠ CallKey.fnArity n a2 := by
  intro heq
  exact h (fnArity_inj heq).2

theorem fnArity_ne_methodArity (n : SymId) (a1 : Arity)
    (r : AliasId) (m : SymId) (a2 : Arity) :
    CallKey.fnArity n a1 ≠ CallKey.methodArity r m a2 := by
  intro h; cases h

theorem fnArity_ne_qualFnArity (n : SymId) (a1 : Arity)
    (q : AliasId) (n2 : SymId) (a2 : Arity) :
    CallKey.fnArity n a1 ≠ CallKey.qualFnArity q n2 a2 := by
  intro h; cases h

end CallKey

/-- Enumerates the arity list `[lo, lo+1, ..., hi]` for `add_decl_range_p`. -/
def arityRangeList (lo hi : Nat) : List Nat :=
  if lo ≤ hi then
    (List.range (hi - lo + 1)).map (fun d => lo + d)
  else
    []

theorem mem_arityRangeList_iff (lo hi a : Nat) :
    a ∈ arityRangeList lo hi ↔ lo ≤ a ∧ a ≤ hi := by
  unfold arityRangeList
  split
  · rename_i hle
    constructor
    · intro hmem
      rw [List.mem_map] at hmem
      rcases hmem with ⟨d, hd, rfl⟩
      rw [List.mem_range] at hd
      exact ⟨by omega, by omega⟩
    · intro ⟨h1, h2⟩
      rw [List.mem_map]
      refine ⟨a - lo, ?_, by omega⟩
      rw [List.mem_range]
      omega
  · rename_i hlt
    simp only [List.not_mem_nil, false_iff]
    intro ⟨h1, h2⟩
    exact hlt (Nat.le_trans h1 h2)

/-- All `CallKey`s registered by a function declaration with `base` and `[lo..=hi]`. -/
def declFnKeys (base : SymId) (lo hi : Arity) : List CallKey :=
  (arityRangeList lo hi).map (CallKey.fnArity base)

theorem mem_declFnKeys_iff (base : SymId) (lo hi : Arity) (k : CallKey) :
    k ∈ declFnKeys base lo hi ↔ ∃ a, lo ≤ a ∧ a ≤ hi ∧ k = CallKey.fnArity base a := by
  unfold declFnKeys
  rw [List.mem_map]
  constructor
  · rintro ⟨a, ha, rfl⟩
    rw [mem_arityRangeList_iff] at ha
    exact ⟨a, ha.1, ha.2, rfl⟩
  · rintro ⟨a, h1, h2, rfl⟩
    exact ⟨a, (mem_arityRangeList_iff lo hi a).2 ⟨h1, h2⟩, rfl⟩

/-- Parameter arity range computation modeling `param_arity_range(ps)`:
    each parameter is `true` iff it has a default value. -/
def paramArityRange (hasDefault : List Bool) : Arity × Arity :=
  let req := hasDefault.foldl (fun c isDef => if isDef then c else c + 1) 0
  (req, hasDefault.length)

private theorem foldl_req_le (acc : Nat) (xs : List Bool) :
    xs.foldl (fun c isDef => if isDef then c else c + 1) acc ≤ acc + xs.length := by
  induction xs generalizing acc with
  | nil => simp
  | cons b bs ih =>
    simp only [List.foldl_cons, List.length_cons]
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have h := ih (acc + 1)
      omega
    · simp only [↓reduceIte]
      have h := ih acc
      omega

theorem paramArityRange_le (hasDefault : List Bool) :
    (paramArityRange hasDefault).1 ≤ (paramArityRange hasDefault).2 := by
  unfold paramArityRange
  have h := foldl_req_le 0 hasDefault
  simpa using h

theorem paramArityRange_no_defaults (n : Nat) :
    paramArityRange (List.replicate n false) = (n, n) := by
  unfold paramArityRange
  have hfold : ∀ acc k,
      (List.replicate k false).foldl (fun c isDef => if isDef then c else c + 1) acc = acc + k := by
    intro acc k
    induction k generalizing acc with
    | zero => simp
    | succ k ih =>
      simp only [List.replicate_succ, List.foldl_cons, Bool.false_eq_true, ↓reduceIte]
      rw [ih (acc + 1)]
      omega
  rw [hfold 0 n, List.length_replicate]
  simp

/-! ============================================================================
    SECTION 2: BUILTIN CLASSIFICATION, OVERLOADED ARITY & ANY-ARITY CATALOG
    ============================================================================ -/

/-- Classification of built-in function names in S11:
    - `impureBuiltin`: I/O or host effects (`print`, `println`, `writeStdout`, `clockNow`, `readStdin`, ...)
    - `pureOpBuiltin`: pure builtin operator functions (`min`, `max`, `abs`, `bitAnd`, `bitOr`, `bitXor`,
      `shl`, `shr`, `bitNot`, `len`)
    - `nonBuiltin`: user-defined or unknown identifier. -/
inductive BuiltinKind where
  | impureBuiltin
  | pureOpBuiltin
  | nonBuiltin
  deriving DecidableEq, Repr

def BuiltinKind.isImpure : BuiltinKind → Bool
  | .impureBuiltin => true
  | _              => false

def BuiltinKind.isPureOp : BuiltinKind → Bool
  | .pureOpBuiltin => true
  | _              => false

theorem builtinKind_pure_impure_disjoint (b : BuiltinKind) :
    !(b.isPureOp && b.isImpure) = true := by
  cases b <;> rfl

/-- Exact Stage 1 pure-op builtin predicate (`is_pure_op_bi_s11`). -/
def isPureOpBuiltinName (s : String) : Bool :=
  match s with
  | "min" | "max" | "abs" | "bitAnd" | "bitOr" | "bitXor"
  | "shl" | "shr" | "bitNot" | "len" => true
  | _ => false

/-- Exact Stage 1 impure builtin predicate (`is_impure_bi_s11` core set). -/
def isImpureBuiltinName (s : String) : Bool :=
  match s with
  | "print" | "println" | "eprint" | "eprintln" | "clockNow" | "readStdin"
  | "writeStdout" | "writeStderr" | "readFile" | "writeFile" | "exit" => true
  | _ => false

theorem builtinName_disjoint (s : String) :
    isPureOpBuiltinName s = true → isImpureBuiltinName s = false := by
  intro h
  unfold isPureOpBuiltinName at h
  unfold isImpureBuiltinName
  split at h <;> simp_all

/-- Unit + imported per-arity catalog (`PureCtx` in `static_pure_s11_aux.zed`). -/
structure PureCtx where
  knownFns     : List SymId
  allKeys      : List CallKey
  fnArities    : SymId → List Arity
  impImpure    : List CallKey
  mbn          : SymId → List CallKey
  unitAliases  : List AliasId
  builtinKind  : SymId → BuiltinKind

/-- Result of scanning/resolving a call or expression fragment into direct
    impurity flag and call-graph callee edges. -/
structure FxAcc where
  direct : Bool
  edges  : List CallKey
  deriving DecidableEq, Repr

def FxAcc.empty : FxAcc := ⟨false, []⟩

def FxAcc.merge (a b : FxAcc) : FxAcc :=
  ⟨a.direct || b.direct, a.edges ++ b.edges⟩

theorem FxAcc.merge_empty_left (a : FxAcc) : FxAcc.merge FxAcc.empty a = a := by
  cases a; simp [FxAcc.merge, FxAcc.empty]

theorem FxAcc.merge_empty_right (a : FxAcc) : FxAcc.merge a FxAcc.empty = a := by
  cases a; simp [FxAcc.merge, FxAcc.empty]

theorem FxAcc.merge_assoc (a b c : FxAcc) :
    FxAcc.merge (FxAcc.merge a b) c = FxAcc.merge a (FxAcc.merge b c) := by
  cases a; cases b; cases c
  simp [FxAcc.merge, Bool.or_assoc, List.append_assoc]

/-- Helper expanding all registered arities `ars` of `nm` against `impImpure`,
    faithfully modeling the inner loop of `add_name_at_arity`. -/
def expandAllArities (impImpure : List CallKey) (nm : SymId)
    (ars : List Arity) (d0 : Bool) (c0 : List CallKey) : FxAcc :=
  ars.foldl
    (fun acc ar =>
      let ki := CallKey.fnArity nm ar
      if ki ∈ impImpure then
        ⟨true, acc.edges⟩
      else
        ⟨acc.direct, acc.edges ++ [ki]⟩)
    ⟨d0, c0⟩

/-- Exact model of `static_pure_s11_aux.add_name_at_arity(cx, nm, ar, d0, c0)`. -/
def addNameAtArity (cx : PureCtx) (nm : SymId) (spec : AritySpec)
    (d0 : Bool) (c0 : List CallKey) : FxAcc :=
  if (cx.builtinKind nm).isImpure then
    ⟨true, c0⟩
  else
    match spec with
    | .exact ar =>
      let ak := CallKey.fnArity nm ar
      if ak ∈ cx.impImpure then
        ⟨true, c0⟩
      else if ak ∈ cx.allKeys then
        ⟨d0, c0 ++ [ak]⟩
      else if nm ∈ cx.knownFns then
        expandAllArities cx.impImpure nm (cx.fnArities nm) d0 c0
      else
        ⟨d0, c0⟩
    | .anyArity =>
      if nm ∈ cx.knownFns then
        expandAllArities cx.impImpure nm (cx.fnArities nm) d0 c0
      else
        ⟨d0, c0⟩

/-- Exact model of qualified module call resolution (`qual_mod_name_p` + `add_name_at_arity`). -/
def addQualAtArity (cx : PureCtx) (modAlias : AliasId) (nm : SymId)
    (ar : Arity) (d0 : Bool) (c0 : List CallKey) : FxAcc :=
  let qk := CallKey.qualFnArity modAlias nm ar
  if qk ∈ cx.impImpure then
    ⟨true, c0⟩
  else if qk ∈ cx.allKeys then
    ⟨d0, c0 ++ [qk]⟩
  else
    ⟨d0, c0⟩

theorem expandAllArities_direct_mono (impImpure : List CallKey) (nm : SymId)
    (ars : List Arity) (d0 : Bool) (c0 : List CallKey) :
    d0 = true → (expandAllArities impImpure nm ars d0 c0).direct = true := by
  intro hd
  unfold expandAllArities
  induction ars generalizing d0 c0 with
  | nil => exact hd
  | cons a rest ih =>
    simp only [List.foldl_cons]
    split
    · exact ih true c0 rfl
    · exact ih d0 (c0 ++ [CallKey.fnArity nm a]) hd

theorem expandAllArities_edges_sub (impImpure : List CallKey) (nm : SymId)
    (ars : List Arity) (d0 : Bool) (c0 : List CallKey) (k : CallKey) :
    k ∈ c0 → k ∈ (expandAllArities impImpure nm ars d0 c0).edges := by
  intro hk
  unfold expandAllArities
  induction ars generalizing d0 c0 with
  | nil => exact hk
  | cons a rest ih =>
    simp only [List.foldl_cons]
    split
    · exact ih true c0 hk
    · exact ih d0 (c0 ++ [CallKey.fnArity nm a]) (List.mem_append_left _ hk)

theorem expandAllArities_covers_arity (impImpure : List CallKey) (nm : SymId)
    (ars : List Arity) (d0 : Bool) (c0 : List CallKey) (a : Arity) (ha : a ∈ ars) :
    (expandAllArities impImpure nm ars d0 c0).direct = true ∨
    CallKey.fnArity nm a ∈ (expandAllArities impImpure nm ars d0 c0).edges := by
  unfold expandAllArities
  induction ars generalizing d0 c0 with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [List.mem_cons] at ha
    rcases ha with rfl | hrest
    · split
      · left
        exact expandAllArities_direct_mono impImpure nm rest true c0 rfl
      · right
        exact expandAllArities_edges_sub impImpure nm rest d0
          (c0 ++ [CallKey.fnArity nm a]) (CallKey.fnArity nm a)
          (List.mem_append_right _ (List.mem_singleton_self _))
    · split
      · exact ih true c0 hrest
      · exact ih d0 (c0 ++ [CallKey.fnArity nm x]) hrest

theorem expandAllArities_impure_hit (impImpure : List CallKey) (nm : SymId)
    (ars : List Arity) (d0 : Bool) (c0 : List CallKey)
    (a : Arity) (ha : a ∈ ars) (himp : CallKey.fnArity nm a ∈ impImpure) :
    (expandAllArities impImpure nm ars d0 c0).direct = true := by
  unfold expandAllArities
  induction ars generalizing d0 c0 with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [List.mem_cons] at ha
    rcases ha with rfl | hrest
    · simp only [himp, ↓reduceIte]
      exact expandAllArities_direct_mono impImpure nm rest true c0 rfl
    · split
      · exact ih true c0 hrest
      · exact ih d0 (c0 ++ [CallKey.fnArity nm x]) hrest

theorem expandAllArities_edges_only (impImpure : List CallKey) (nm : SymId)
    (ars : List Arity) (d0 : Bool) (c0 : List CallKey) (k : CallKey) :
    k ∈ (expandAllArities impImpure nm ars d0 c0).edges →
    k ∈ c0 ∨ ∃ a ∈ ars, k = CallKey.fnArity nm a := by
  unfold expandAllArities
  induction ars generalizing d0 c0 with
  | nil =>
    intro h; left; exact h
  | cons x rest ih =>
    simp only [List.foldl_cons]
    intro h
    split at h
    · rcases ih true c0 h with h0 | ⟨a, ha, rfl⟩
      · left; exact h0
      · right; exact ⟨a, List.mem_cons_of_mem x ha, rfl⟩
    · rcases ih d0 (c0 ++ [CallKey.fnArity nm x]) h with h0 | ⟨a, ha, rfl⟩
      · rw [List.mem_append, List.mem_singleton] at h0
        rcases h0 with hc0 | hEq
        · left; exact hc0
        · right; exact ⟨x, List.mem_cons_self, hEq⟩
      · right; exact ⟨a, List.mem_cons_of_mem x ha, rfl⟩

/-- Monotonicity of `addNameAtArity` in `d0`. -/
theorem addNameAtArity_direct_mono (cx : PureCtx) (nm : SymId) (spec : AritySpec)
    (d0 : Bool) (c0 : List CallKey) (hd : d0 = true) :
    (addNameAtArity cx nm spec d0 c0).direct = true := by
  unfold addNameAtArity
  split
  · rfl
  · cases spec with
    | exact ar =>
      dsimp only
      split
      · rfl
      · split
        · exact hd
        · split
          · exact expandAllArities_direct_mono cx.impImpure nm (cx.fnArities nm) d0 c0 hd
          · exact hd
    | anyArity =>
      dsimp only
      split
      · exact expandAllArities_direct_mono cx.impImpure nm (cx.fnArities nm) d0 c0 hd
      · exact hd

/-- Soundness Theorem 2.1: Calling an impure builtin always marks `direct = true`. -/
theorem addNameAtArity_impure_builtin (cx : PureCtx) (nm : SymId) (spec : AritySpec)
    (d0 : Bool) (c0 : List CallKey) (hbi : (cx.builtinKind nm).isImpure = true) :
    (addNameAtArity cx nm spec d0 c0).direct = true := by
  simp [addNameAtArity, hbi]

/-- Soundness Theorem 2.2: Calling an imported effectful function at its exact arity
    always marks `direct = true`. -/
theorem addNameAtArity_imported_exact (cx : PureCtx) (nm : SymId) (ar : Arity)
    (d0 : Bool) (c0 : List CallKey) (himp : CallKey.fnArity nm ar ∈ cx.impImpure) :
    (addNameAtArity cx nm (.exact ar) d0 c0).direct = true := by
  unfold addNameAtArity
  split
  · rfl
  · simp [himp]

/-- Soundness Theorem 2.3 (Per-Arity Overload Isolation):
    When `nm` is NOT an impure builtin, `fnArity nm ar1 ∈ cx.allKeys`, and
    `fnArity nm ar1 ∉ cx.impImpure`, calling `nm` at exact arity `ar1` preserves
    `d0`, appends ONLY `fnArity nm ar1`, and NEVER pulls in a sibling overload
    `fnArity nm ar2` (`ar2 ≠ ar1`). -/
theorem addNameAtArity_overload_isolation (cx : PureCtx) (nm : SymId)
    (ar1 ar2 : Arity) (d0 : Bool) (c0 : List CallKey)
    (hnbi : (cx.builtinKind nm).isImpure = false)
    (hnimp : CallKey.fnArity nm ar1 ∉ cx.impImpure)
    (hkey : CallKey.fnArity nm ar1 ∈ cx.allKeys)
    (hne : ar1 ≠ ar2)
    (hnotc0 : CallKey.fnArity nm ar2 ∉ c0) :
    (addNameAtArity cx nm (.exact ar1) d0 c0).direct = d0 ∧
    CallKey.fnArity nm ar1 ∈ (addNameAtArity cx nm (.exact ar1) d0 c0).edges ∧
    CallKey.fnArity nm ar2 ∉ (addNameAtArity cx nm (.exact ar1) d0 c0).edges := by
  simp only [addNameAtArity, hnbi, Bool.false_eq_true, ↓reduceIte, hnimp, hkey]
  refine ⟨trivial, ?_, ?_⟩
  · exact List.mem_append_right _ (List.mem_singleton_self _)
  · intro hmem
    rw [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with h1 | h2
    · exact hnotc0 h1
    · exact hne (CallKey.fnArity_inj h2).2.symm

/-- Soundness Theorem 2.4 (Any-Arity Conservative Union):
    When `nm ∈ cx.knownFns` is passed as a callback (`AritySpec.anyArity`),
    EVERY registered arity `a ∈ cx.fnArities nm` is covered. -/
theorem addNameAtArity_anyArity_covers_all (cx : PureCtx) (nm : SymId)
    (d0 : Bool) (c0 : List CallKey) (hkn : nm ∈ cx.knownFns)
    (a : Arity) (ha : a ∈ cx.fnArities nm) :
    (addNameAtArity cx nm .anyArity d0 c0).direct = true ∨
    CallKey.fnArity nm a ∈ (addNameAtArity cx nm .anyArity d0 c0).edges := by
  unfold addNameAtArity
  split
  · left; rfl
  · exact expandAllArities_covers_arity cx.impImpure nm (cx.fnArities nm) d0 c0 a ha

/-- Soundness Theorem 2.5 (Any-Arity Imported Effectful Overload):
    If `nm ∈ cx.knownFns` has ANY registered overload `a ∈ cx.fnArities nm` that
    is imported-impure, passing `nm` as an any-arity callback immediately marks
    `direct = true`. -/
theorem addNameAtArity_anyArity_impure_overload (cx : PureCtx) (nm : SymId)
    (d0 : Bool) (c0 : List CallKey) (hkn : nm ∈ cx.knownFns)
    (a : Arity) (ha : a ∈ cx.fnArities nm)
    (himp : CallKey.fnArity nm a ∈ cx.impImpure) :
    (addNameAtArity cx nm .anyArity d0 c0).direct = true := by
  unfold addNameAtArity
  split
  · rfl
  · exact expandAllArities_impure_hit cx.impImpure nm (cx.fnArities nm) d0 c0 a ha himp

/-- Exact model of `scan_mc_methods_fx(cx, mnm, argc, rd, rc)`. -/
def scanMcMethodsFx (cx : PureCtx) (mnm : SymId) (argc : Arity)
    (rd : Bool) (rc : List CallKey) : FxAcc :=
  let ms := cx.mbn mnm
  let mst := ms.foldl
    (fun (acc : FxAcc) mk =>
      if mk ∈ cx.impImpure then ⟨true, acc.edges⟩ else ⟨acc.direct, acc.edges ++ [mk]⟩)
    (⟨rd || (cx.builtinKind mnm).isImpure, rc⟩ : FxAcc)
  if mnm ∈ cx.knownFns then
    addNameAtArity cx mnm (.exact (argc + 1)) mst.direct mst.edges
  else
    mst

theorem scanMcMethodsFx_impure_method (cx : PureCtx) (mnm : SymId) (argc : Arity)
    (rd : Bool) (rc : List CallKey) (mk : CallKey)
    (hmk : mk ∈ cx.mbn mnm) (himp : mk ∈ cx.impImpure) :
    (scanMcMethodsFx cx mnm argc rd rc).direct = true := by
  have hfold_mono : ∀ (ms : List CallKey) (d0 : Bool) (c0 : List CallKey),
      d0 = true →
      (ms.foldl
        (fun (acc : FxAcc) m =>
          if m ∈ cx.impImpure then ⟨true, acc.edges⟩ else ⟨acc.direct, acc.edges ++ [m]⟩)
        (⟨d0, c0⟩ : FxAcc)).direct = true := by
    intro ms
    induction ms with
    | nil => intro d0 c0 hd; exact hd
    | cons m rest ih =>
      intro d0 c0 hd
      simp only [List.foldl_cons]
      split
      · exact ih true c0 rfl
      · exact ih d0 (c0 ++ [m]) hd
  have hfold_hit : ∀ (ms : List CallKey) (d0 : Bool) (c0 : List CallKey),
      mk ∈ ms →
      (ms.foldl
        (fun (acc : FxAcc) m =>
          if m ∈ cx.impImpure then ⟨true, acc.edges⟩ else ⟨acc.direct, acc.edges ++ [m]⟩)
        (⟨d0, c0⟩ : FxAcc)).direct = true := by
    intro ms
    induction ms with
    | nil => intro _ _ h; cases h
    | cons m rest ih =>
      intro d0 c0 hm
      simp only [List.foldl_cons]
      rw [List.mem_cons] at hm
      rcases hm with rfl | hrest
      · simp only [himp, ↓reduceIte]
        exact hfold_mono rest true c0 rfl
      · split
        · exact ih true c0 hrest
        · exact ih d0 (c0 ++ [m]) hrest
  unfold scanMcMethodsFx
  have h1 := hfold_hit (cx.mbn mnm) (rd || (cx.builtinKind mnm).isImpure) rc hmk
  split
  · exact addNameAtArity_direct_mono cx mnm (.exact (argc + 1)) _ _ h1
  · exact h1

/-! ============================================================================
    SECTION 3: FUNCTION-VALUE EFFECT LATTICE (`FnValFx`) & HIGHER-ORDER
               PURE LAMBDA RETURN SUMMARIES
    ============================================================================ -/

/-- Return-value summary of a higher-order function/lambda:
    - `unknownImpure`: return value is unknown or potentially an effectful closure
    - `pureNonFn`:     return value is pure (no effect when invoked)
    - `returnsFn d refs names`: calling this function returns a function value whose
      own invocation summary is `(d, refs, names)` (e.g. `mk_adder = k -> (a -> a + k)`). -/
inductive RetSummary where
  | unknownImpure
  | pureNonFn
  | returnsFn (isImpure : Bool) (refs : List CallKey) (names : List SymId)
  deriving DecidableEq, Repr

/-- Function-value effect summary (`FnValFx` in `static_pure_s11_aux.zed`),
    extended with higher-order pure lambda return summary `retSum`. -/
structure FnValFx where
  isImpure : Bool
  refs     : List CallKey
  names    : List SymId
  retSum   : RetSummary := .unknownImpure
  deriving DecidableEq, Repr

/-- Pure function value (no direct effects, no callee edges, no unresolved names). -/
def pureFv (retSum : RetSummary := .unknownImpure) : FnValFx :=
  ⟨false, [], [], retSum⟩

/-- Impure / unknown function value (fail-closed top element for direct impurity). -/
def impureFv : FnValFx :=
  ⟨true, [], [], .unknownImpure⟩

/-- Higher-order pure lambda returning a pure inner lambda (e.g., `k -> (a -> a + k)`). -/
def pureHigherOrderFv (innerImpure : Bool) (innerRefs : List CallKey) (innerNames : List SymId) :
    FnValFx :=
  ⟨false, [], [], .returnsFn innerImpure innerRefs innerNames⟩

/-- Join of two higher-order return summaries. -/
def RetSummary.join : RetSummary → RetSummary → RetSummary
  | .unknownImpure, _ => .unknownImpure
  | _, .unknownImpure => .unknownImpure
  | .pureNonFn, r     => r
  | r, .pureNonFn     => r
  | .returnsFn d1 r1 n1, .returnsFn d2 r2 n2 =>
    .returnsFn (d1 || d2) (r1 ++ r2) (n1 ++ n2)

/-- Semantic partial order on `RetSummary`: `a ≤ b` means `b` conservatively
    over-approximates `a`. -/
def RetSummary.le (a b : RetSummary) : Prop :=
  match a, b with
  | _, .unknownImpure => True
  | .unknownImpure, _ => False
  | .pureNonFn, _     => True
  | .returnsFn _ _ _, .pureNonFn => False
  | .returnsFn d1 r1 n1, .returnsFn d2 r2 n2 =>
    (d2 = true ∨ (d1 = false ∧ (∀ k, k ∈ r1 → k ∈ r2) ∧ (∀ nm, nm ∈ n1 → nm ∈ n2)))

/-- Join of two `FnValFx` summaries (`join_fv`). -/
def joinFv (a b : FnValFx) : FnValFx :=
  ⟨a.isImpure || b.isImpure, a.refs ++ b.refs, a.names ++ b.names, a.retSum.join b.retSum⟩

/-- Semantic ordering `a ≤ b` on `FnValFx`: either `b` is already directly impure
    (dominating any call effect), or `a` is not directly impure and `b` contains
    all of `a`'s callee refs and unresolved names, AND `a.retSum ≤ b.retSum`. -/
def FnValFx.le (a b : FnValFx) : Prop :=
  (b.isImpure = true ∨
    (a.isImpure = false ∧ (∀ k, k ∈ a.refs → k ∈ b.refs) ∧ (∀ nm, nm ∈ a.names → nm ∈ b.names))) ∧
  a.retSum.le b.retSum

/-- Extracts the `FnValFx` of the value returned by invoking `fv`. -/
def FnValFx.resultFv (fv : FnValFx) : FnValFx :=
  match fv.retSum with
  | .unknownImpure => impureFv
  | .pureNonFn     => pureFv .pureNonFn
  | .returnsFn d r n => ⟨d, r, n, .unknownImpure⟩

/-! ### Semilattice Laws for `RetSummary` and `FnValFx` -/

theorem RetSummary.le_refl (r : RetSummary) : r.le r := by
  cases r with
  | unknownImpure => trivial
  | pureNonFn => trivial
  | returnsFn d rs ns =>
    cases d
    · exact Or.inr ⟨rfl, fun _ h => h, fun _ h => h⟩
    · exact Or.inl rfl

theorem RetSummary.le_trans {a b c : RetSummary} (hab : a.le b) (hbc : b.le c) : a.le c := by
  cases a with
  | unknownImpure =>
    cases b <;> cases c <;> simp [RetSummary.le] at hab hbc ⊢
  | pureNonFn =>
    cases c <;> simp [RetSummary.le]
  | returnsFn d1 r1 n1 =>
    cases b with
    | unknownImpure =>
      cases c <;> simp [RetSummary.le] at hbc ⊢
    | pureNonFn =>
      simp [RetSummary.le] at hab
    | returnsFn d2 r2 n2 =>
      cases c with
      | unknownImpure => trivial
      | pureNonFn => simp [RetSummary.le] at hbc
      | returnsFn d3 r3 n3 =>
        simp only [RetSummary.le] at hab hbc ⊢
        rcases hbc with hd3 | ⟨hd2, hr23, hn23⟩
        · exact Or.inl hd3
        · rcases hab with hd2' | ⟨hd1, hr12, hn12⟩
          · rw [hd2] at hd2'; cases hd2'
          · exact Or.inr ⟨hd1, fun k hk => hr23 k (hr12 k hk), fun nm hn => hn23 nm (hn12 nm hn)⟩

theorem RetSummary.le_join_left (a b : RetSummary) : a.le (a.join b) := by
  cases a with
  | unknownImpure => cases b <;> simp [RetSummary.join, RetSummary.le]
  | pureNonFn => cases b <;> simp [RetSummary.join, RetSummary.le]
  | returnsFn d1 r1 n1 =>
    cases b with
    | unknownImpure => trivial
    | pureNonFn => exact RetSummary.le_refl _
    | returnsFn d2 r2 n2 =>
      simp only [RetSummary.join, RetSummary.le]
      cases d1
      · exact Or.inr ⟨rfl, fun _ h => List.mem_append_left _ h, fun _ h => List.mem_append_left _ h⟩
      · exact Or.inl rfl

theorem RetSummary.le_join_right (a b : RetSummary) : b.le (a.join b) := by
  cases a with
  | unknownImpure => cases b <;> simp [RetSummary.join, RetSummary.le]
  | pureNonFn => cases b <;> simp [RetSummary.join, RetSummary.le]
  | returnsFn d1 r1 n1 =>
    cases b with
    | unknownImpure => trivial
    | pureNonFn => simp [RetSummary.join, RetSummary.le]
    | returnsFn d2 r2 n2 =>
      simp only [RetSummary.join, RetSummary.le]
      cases d2
      · exact Or.inr ⟨rfl, fun _ h => List.mem_append_right _ h, fun _ h => List.mem_append_right _ h⟩
      · exact Or.inl (by simp)

theorem RetSummary.join_lub {a b c : RetSummary} (hac : a.le c) (hbc : b.le c) :
    (a.join b).le c := by
  cases a with
  | unknownImpure =>
    cases c <;> simp [RetSummary.le] at hac
    cases b <;> trivial
  | pureNonFn =>
    simp only [RetSummary.join]
    cases b <;> exact hbc
  | returnsFn d1 r1 n1 =>
    cases b with
    | unknownImpure =>
      cases c <;> simp [RetSummary.le] at hbc
      trivial
    | pureNonFn => exact hac
    | returnsFn d2 r2 n2 =>
      cases c with
      | unknownImpure => trivial
      | pureNonFn => simp [RetSummary.le] at hac
      | returnsFn d3 r3 n3 =>
        simp only [RetSummary.join, RetSummary.le] at hac hbc ⊢
        rcases hac with hd3 | ⟨hd1, hr13, hn13⟩
        · exact Or.inl hd3
        · rcases hbc with hd3' | ⟨hd2, hr23, hn23⟩
          · exact Or.inl hd3'
          · refine Or.inr ⟨by simp [hd1, hd2], ?_, ?_⟩
            · intro k hk
              rw [List.mem_append] at hk
              rcases hk with h1 | h2
              · exact hr13 k h1
              · exact hr23 k h2
            · intro nm hn
              rw [List.mem_append] at hn
              rcases hn with h1 | h2
              · exact hn13 nm h1
              · exact hn23 nm h2

theorem FnValFx.le_refl (a : FnValFx) : a.le a := by
  refine ⟨?_, RetSummary.le_refl a.retSum⟩
  cases h : a.isImpure
  · exact Or.inr ⟨rfl, fun _ hk => hk, fun _ hn => hn⟩
  · exact Or.inl rfl

theorem FnValFx.le_trans {a b c : FnValFx} (hab : a.le b) (hbc : b.le c) : a.le c := by
  refine ⟨?_, RetSummary.le_trans hab.2 hbc.2⟩
  rcases hbc.1 with hc | ⟨hb, hr23, hn23⟩
  · exact Or.inl hc
  · rcases hab.1 with hb' | ⟨ha, hr12, hn12⟩
    · rw [hb] at hb'; cases hb'
    · exact Or.inr ⟨ha, fun k hk => hr23 k (hr12 k hk), fun nm hn => hn23 nm (hn12 nm hn)⟩

theorem FnValFx.le_join_left (a b : FnValFx) : a.le (joinFv a b) := by
  refine ⟨?_, RetSummary.le_join_left a.retSum b.retSum⟩
  cases h : a.isImpure
  · exact Or.inr ⟨rfl, fun _ hk => List.mem_append_left _ hk, fun _ hn => List.mem_append_left _ hn⟩
  · exact Or.inl (by simp [joinFv, h])

theorem FnValFx.le_join_right (a b : FnValFx) : b.le (joinFv a b) := by
  refine ⟨?_, RetSummary.le_join_right a.retSum b.retSum⟩
  cases h : b.isImpure
  · exact Or.inr ⟨rfl, fun _ hk => List.mem_append_right _ hk, fun _ hn => List.mem_append_right _ hn⟩
  · exact Or.inl (by simp [joinFv, h])

theorem FnValFx.join_lub {a b c : FnValFx} (hac : a.le c) (hbc : b.le c) :
    (joinFv a b).le c := by
  refine ⟨?_, RetSummary.join_lub hac.2 hbc.2⟩
  rcases hac.1 with hc | ⟨ha, hr13, hn13⟩
  · exact Or.inl hc
  · rcases hbc.1 with hc' | ⟨hb, hr23, hn23⟩
    · exact Or.inl hc'
    · refine Or.inr ⟨by simp [joinFv, ha, hb], ?_, ?_⟩
      · intro k hk
        rw [joinFv, List.mem_append] at hk
        rcases hk with h1 | h2
        · exact hr13 k h1
        · exact hr23 k h2
      · intro nm hn
        rw [joinFv, List.mem_append] at hn
        rcases hn with h1 | h2
        · exact hn13 nm h1
        · exact hn23 nm h2

theorem FnValFx.pureFv_bottom (a : FnValFx) : (pureFv .pureNonFn).le a := by
  refine ⟨Or.inr ⟨rfl, (fun _ h => by cases h), (fun _ h => by cases h)⟩, ?_⟩
  cases a.retSum <;> trivial

theorem FnValFx.impureFv_top (a : FnValFx) : a.le impureFv :=
  ⟨Or.inl rfl, by cases a.retSum <;> trivial⟩

theorem FnValFx.resultFv_mono {a b : FnValFx} (hab : a.le b) :
    a.resultFv.le b.resultFv := by
  have hr := hab.2
  cases ha : a.retSum with
  | unknownImpure =>
    cases hb : b.retSum <;> simp [ha, hb, RetSummary.le] at hr
    simp only [FnValFx.resultFv, ha, hb]
    exact FnValFx.le_refl impureFv
  | pureNonFn =>
    simp only [FnValFx.resultFv, ha]
    exact FnValFx.pureFv_bottom b.resultFv
  | returnsFn d1 r1 n1 =>
    cases hb : b.retSum with
    | unknownImpure =>
      simp only [FnValFx.resultFv, ha, hb]
      exact FnValFx.impureFv_top _
    | pureNonFn =>
      simp [ha, hb, RetSummary.le] at hr
    | returnsFn d2 r2 n2 =>
      simp only [ha, hb, RetSummary.le] at hr
      simp only [FnValFx.resultFv, ha, hb, FnValFx.le]
      exact ⟨hr, trivial⟩

/-- Applying a call to a `FnValFx` at `spec` (`apply_fv_call` in `static_pure_s11_aux.zed`). -/
def applyFvCall (cx : PureCtx) (fv : FnValFx) (spec : AritySpec)
    (d0 : Bool) (c0 : List CallKey) : FxAcc :=
  fv.names.foldl
    (fun acc nm => addNameAtArity cx nm spec acc.direct acc.edges)
    ⟨d0 || fv.isImpure, c0 ++ fv.refs⟩

theorem applyFvCall_pureFv (cx : PureCtx) (spec : AritySpec) (d0 : Bool) (c0 : List CallKey)
    (rs : RetSummary) :
    applyFvCall cx (pureFv rs) spec d0 c0 = ⟨d0, c0⟩ := by
  simp [applyFvCall, pureFv]

theorem applyFvCall_impureFv (cx : PureCtx) (spec : AritySpec) (d0 : Bool) (c0 : List CallKey) :
    (applyFvCall cx impureFv spec d0 c0).direct = true := by
  simp [applyFvCall, impureFv]

theorem applyFvCall_preserves_direct (cx : PureCtx) (fv : FnValFx) (spec : AritySpec)
    (d0 : Bool) (c0 : List CallKey) (hd : d0 = true) :
    (applyFvCall cx fv spec d0 c0).direct = true := by
  have hstep : ∀ (nms : List SymId) (d : Bool) (c : List CallKey),
      d = true →
      (nms.foldl (fun acc nm => addNameAtArity cx nm spec acc.direct acc.edges) ⟨d, c⟩).direct = true := by
    intro nms
    induction nms with
    | nil => intro d c h; exact h
    | cons nm rest ih =>
      intro d c h
      simp only [List.foldl_cons]
      exact ih _ _ (addNameAtArity_direct_mono cx nm spec d c h)
  unfold applyFvCall
  apply hstep
  simp [hd]

/-- Local function-value environment `FvEnv := List (SymId × FnValFx)`. -/
abbrev FvEnv := List (SymId × FnValFx)

def FvEnv.lookup : FvEnv → SymId → Option FnValFx
  | [], _ => none
  | (k, v) :: rest, nm => if k == nm then some v else FvEnv.lookup rest nm

def FvEnv.set (fe : FvEnv) (nm : SymId) (v : FnValFx) : FvEnv :=
  (nm, v) :: fe

theorem FvEnv.lookup_set_same (fe : FvEnv) (nm : SymId) (v : FnValFx) :
    (fe.set nm v).lookup nm = some v := by
  simp [FvEnv.set, FvEnv.lookup]

theorem FvEnv.lookup_set_ne (fe : FvEnv) {nm1 nm2 : SymId} (v : FnValFx) (hne : nm1 ≠ nm2) :
    (fe.set nm1 v).lookup nm2 = fe.lookup nm2 := by
  have hbeq : (nm1 == nm2) = false := beq_false_of_ne hne
  simp [FvEnv.set, FvEnv.lookup, hbeq]

/-- Exact model of `static_pure_s11_helpers.lookup_name_fv_p(cx, fe, nm)`. -/
def lookupNameFv (cx : PureCtx) (fe : FvEnv) (nm : SymId) : FnValFx :=
  match fe.lookup nm with
  | some v => v
  | none =>
    if (cx.builtinKind nm).isImpure then impureFv
    else if nm ∈ cx.knownFns then ⟨false, [], [nm], .unknownImpure⟩
    else if (cx.builtinKind nm).isPureOp then pureFv .pureNonFn
    else impureFv

theorem lookupNameFv_local_shadow (cx : PureCtx) (fe : FvEnv) (nm : SymId) (v : FnValFx)
    (h : fe.lookup nm = some v) :
    lookupNameFv cx fe nm = v := by
  simp [lookupNameFv, h]

theorem lookupNameFv_pure_builtin (cx : PureCtx) (fe : FvEnv) (nm : SymId)
    (hnone : fe.lookup nm = none)
    (hnkn : nm ∉ cx.knownFns)
    (hpure : (cx.builtinKind nm).isPureOp = true) :
    lookupNameFv cx fe nm = pureFv .pureNonFn := by
  have hnimp : (cx.builtinKind nm).isImpure = false := by
    cases hk : cx.builtinKind nm <;> simp [hk, BuiltinKind.isPureOp, BuiltinKind.isImpure] at hpure ⊢
  simp [lookupNameFv, hnone, hnimp, hnkn, hpure]

theorem lookupNameFv_impure_builtin (cx : PureCtx) (fe : FvEnv) (nm : SymId)
    (hnone : fe.lookup nm = none)
    (himp : (cx.builtinKind nm).isImpure = true) :
    lookupNameFv cx fe nm = impureFv := by
  simp [lookupNameFv, hnone, himp]

theorem lookupNameFv_unknown_fail_closed (cx : PureCtx) (fe : FvEnv) (nm : SymId)
    (hnone : fe.lookup nm = none)
    (hnkn : nm ∉ cx.knownFns)
    (hnbi : cx.builtinKind nm = .nonBuiltin) :
    lookupNameFv cx fe nm = impureFv := by
  simp [lookupNameFv, hnone, hnkn, hnbi, BuiltinKind.isImpure, BuiltinKind.isPureOp]

/-! ============================================================================
    SECTION 4: LOOP-CARRIED FN-VALUE ORIGINS & PRIMED UPDATE FIXPOINT
    ============================================================================ -/

/-- Records a primed loop-variable update `nm' = fv` into `pf`, joining with
    any prior primed update to `nm` (`rec_prime_fv`). -/
def recPrimeFv (pf : FvEnv) (nm : SymId) (fv : FnValFx) : FvEnv :=
  match pf.lookup nm with
  | none    => pf.set nm fv
  | some pv => pf.set nm (joinFv pv fv)

theorem recPrimeFv_covers_new (pf : FvEnv) (nm : SymId) (fv : FnValFx) :
    ∃ out, (recPrimeFv pf nm fv).lookup nm = some out ∧ fv.le out := by
  unfold recPrimeFv
  cases h : pf.lookup nm with
  | none =>
    exact ⟨fv, FvEnv.lookup_set_same pf nm fv, FnValFx.le_refl fv⟩
  | some pv =>
    exact ⟨joinFv pv fv, FvEnv.lookup_set_same pf nm (joinFv pv fv), FnValFx.le_join_right pv fv⟩

theorem recPrimeFv_covers_old (pf : FvEnv) (nm : SymId) (fv pv : FnValFx)
    (h : pf.lookup nm = some pv) :
    ∃ out, (recPrimeFv pf nm fv).lookup nm = some out ∧ pv.le out := by
  unfold recPrimeFv
  rw [h]
  exact ⟨joinFv pv fv, FvEnv.lookup_set_same pf nm (joinFv pv fv), FnValFx.le_join_left pv fv⟩

/-- Applies primed loop-variable updates `pf` across loop-carried variable names
    `nms` onto `f0` (`loop_update_fenv_p`), returning `(f', changed)`. -/
def loopUpdateFenv (f0 : FvEnv) (nms : List SymId) (pf : FvEnv) : FvEnv × Bool :=
  nms.foldl
    (fun (f, ch) nm =>
      match pf.lookup nm with
      | none => (f, ch)
      | some pfv =>
        let cur := match f.lookup nm with | some v => v | none => pureFv .pureNonFn
        if (pfv.isImpure && !cur.isImpure) || !pfv.refs.isEmpty || !pfv.names.isEmpty ||
           (pfv.retSum != cur.retSum) then
          (f.set nm (joinFv cur pfv), true)
        else
          (f, ch))
    (f0, false)

/-- Environment semantic ordering: every variable bound in `e1` is dominated by
    its binding in `e2`. -/
def FvEnv.leOn (nms : List SymId) (e1 e2 : FvEnv) : Prop :=
  ∀ nm, nm ∈ nms →
    ∀ v1, e1.lookup nm = some v1 →
      ∃ v2, e2.lookup nm = some v2 ∧ v1.le v2

theorem loopUpdateFenv_single_dominates (f0 pf : FvEnv) (nm : SymId)
    (cur pfv : FnValFx)
    (hcur : f0.lookup nm = some cur)
    (hpf  : pf.lookup nm = some pfv)
    (htrig : ((pfv.isImpure && !cur.isImpure) || !pfv.refs.isEmpty ||
              !pfv.names.isEmpty || (pfv.retSum != cur.retSum)) = true) :
    (loopUpdateFenv f0 [nm] pf).2 = true ∧
    ∃ ufv, (loopUpdateFenv f0 [nm] pf).1.lookup nm = some ufv ∧
      cur.le ufv ∧ pfv.le ufv := by
  simp only [loopUpdateFenv, List.foldl_cons, List.foldl_nil, hpf, hcur, htrig, ↓reduceIte]
  refine ⟨trivial, joinFv cur pfv, FvEnv.lookup_set_same f0 nm (joinFv cur pfv),
    FnValFx.le_join_left cur pfv, FnValFx.le_join_right cur pfv⟩

/-- Pointwise join of two environments over loop-carried variable list `nms`. -/
def joinEnvOn (nms : List SymId) (e1 e2 : FvEnv) : FvEnv :=
  nms.foldl
    (fun acc nm =>
      match e1.lookup nm, e2.lookup nm with
      | some v1, some v2 => acc.set nm (joinFv v1 v2)
      | some v1, none    => acc.set nm v1
      | none, some v2    => acc.set nm v2
      | none, none       => acc)
    e1

/-- Concrete `t`-step iteration of a loop-carried fn-value environment. -/
def loopIterEnv (step : FvEnv → FvEnv) (f0 : FvEnv) : Nat → FvEnv
  | 0     => f0
  | t + 1 => step (loopIterEnv step f0 t)

/-- Abstract widened iteration joining every step into the accumulated environment. -/
def loopWidenedEnv (nms : List SymId) (step : FvEnv → FvEnv) (f0 : FvEnv) : Nat → FvEnv
  | 0     => f0
  | t + 1 =>
    let prev := loopWidenedEnv nms step f0 t
    joinEnvOn nms prev (step prev)

private theorem joinEnvOn_lookup_right_aux (e1 e2 : FvEnv) (nms : List SymId) (acc : FvEnv)
    (nm : SymId) (hmem : nm ∈ nms) (v2 : FnValFx) (hv2 : e2.lookup nm = some v2) :
    ∃ out, (nms.foldl
      (fun a x =>
        match e1.lookup x, e2.lookup x with
        | some u1, some u2 => a.set x (joinFv u1 u2)
        | some u1, none    => a.set x u1
        | none, some u2    => a.set x u2
        | none, none       => a)
      acc).lookup nm = some out ∧ v2.le out := by
  induction nms generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases htail : nm ∈ xs
    · exact ih _ htail
    · rw [List.mem_cons] at hmem
      have hxeq : x = nm := by
        rcases hmem with rfl | h
        · rfl
        · exact absurd h htail
      subst hxeq
      have hpres : ∀ (ys : List SymId) (a : FvEnv) (val : FnValFx),
          x ∉ ys → a.lookup x = some val →
          (ys.foldl
            (fun a' y =>
              match e1.lookup y, e2.lookup y with
              | some u1, some u2 => a'.set y (joinFv u1 u2)
              | some u1, none    => a'.set y u1
              | none, some u2    => a'.set y u2
              | none, none       => a')
            a).lookup x = some val := by
        intro ys
        induction ys with
        | nil => intro a val _ ha; exact ha
        | cons y ys' ihy =>
          intro a val hnot ha
          have hne : y ≠ x := fun heq => hnot (heq ▸ List.mem_cons_self)
          have hnot' : x ∉ ys' := fun hm => hnot (List.mem_cons_of_mem y hm)
          simp only [List.foldl_cons]
          apply ihy _ val hnot'
          cases e1.lookup y <;> cases e2.lookup y <;>
            simp [FvEnv.lookup_set_ne _ _ hne, ha]
      cases he1 : e1.lookup x with
      | none =>
        simp only [hv2]
        exact ⟨v2, hpres xs (acc.set x v2) v2 htail (FvEnv.lookup_set_same acc x v2),
          FnValFx.le_refl v2⟩
      | some v1 =>
        simp only [hv2]
        exact ⟨joinFv v1 v2,
          hpres xs (acc.set x (joinFv v1 v2)) (joinFv v1 v2) htail
            (FvEnv.lookup_set_same acc x (joinFv v1 v2)),
          FnValFx.le_join_right v1 v2⟩

private theorem joinEnvOn_lookup_left_aux (e1 e2 : FvEnv) (nms : List SymId) (acc : FvEnv)
    (nm : SymId) (hmem : nm ∈ nms) (v1 : FnValFx) (hv1 : e1.lookup nm = some v1) :
    ∃ out, (nms.foldl
      (fun a x =>
        match e1.lookup x, e2.lookup x with
        | some u1, some u2 => a.set x (joinFv u1 u2)
        | some u1, none    => a.set x u1
        | none, some u2    => a.set x u2
        | none, none       => a)
      acc).lookup nm = some out ∧ v1.le out := by
  induction nms generalizing acc with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [List.foldl_cons]
    by_cases htail : nm ∈ xs
    · exact ih _ htail
    · rw [List.mem_cons] at hmem
      have hxeq : x = nm := by
        rcases hmem with rfl | h
        · rfl
        · exact absurd h htail
      subst hxeq
      have hpres : ∀ (ys : List SymId) (a : FvEnv) (val : FnValFx),
          x ∉ ys → a.lookup x = some val →
          (ys.foldl
            (fun a' y =>
              match e1.lookup y, e2.lookup y with
              | some u1, some u2 => a'.set y (joinFv u1 u2)
              | some u1, none    => a'.set y u1
              | none, some u2    => a'.set y u2
              | none, none       => a')
            a).lookup x = some val := by
        intro ys
        induction ys with
        | nil => intro a val _ ha; exact ha
        | cons y ys' ihy =>
          intro a val hnot ha
          have hne : y ≠ x := fun heq => hnot (heq ▸ List.mem_cons_self)
          have hnot' : x ∉ ys' := fun hm => hnot (List.mem_cons_of_mem y hm)
          simp only [List.foldl_cons]
          apply ihy _ val hnot'
          cases e1.lookup y <;> cases e2.lookup y <;>
            simp [FvEnv.lookup_set_ne _ _ hne, ha]
      cases he2 : e2.lookup x with
      | none =>
        simp only [hv1]
        exact ⟨v1, hpres xs (acc.set x v1) v1 htail (FvEnv.lookup_set_same acc x v1),
          FnValFx.le_refl v1⟩
      | some v2 =>
        simp only [hv1]
        exact ⟨joinFv v1 v2,
          hpres xs (acc.set x (joinFv v1 v2)) (joinFv v1 v2) htail
            (FvEnv.lookup_set_same acc x (joinFv v1 v2)),
          FnValFx.le_join_left v1 v2⟩

theorem joinEnvOn_le_left (nms : List SymId) (e1 e2 : FvEnv) :
    FvEnv.leOn nms e1 (joinEnvOn nms e1 e2) := by
  intro nm hmem v1 hv1
  exact joinEnvOn_lookup_left_aux e1 e2 nms e1 nm hmem v1 hv1

theorem joinEnvOn_le_right (nms : List SymId) (e1 e2 : FvEnv) :
    FvEnv.leOn nms e2 (joinEnvOn nms e1 e2) := by
  intro nm hmem v2 hv2
  exact joinEnvOn_lookup_right_aux e1 e2 nms e1 nm hmem v2 hv2

/-- Soundness Theorem 4.1 (All-Iterations Loop-Carried Fn-Value Soundness). -/
theorem loop_postfixpoint_sound_all_iters
    (nms : List SymId) (step : FvEnv → FvEnv) (f0 fStar : FvEnv)
    (hmono : ∀ e1 e2, FvEnv.leOn nms e1 e2 → FvEnv.leOn nms (step e1) (step e2))
    (hbase : FvEnv.leOn nms f0 fStar)
    (hpost : FvEnv.leOn nms (step fStar) fStar) :
    ∀ t : Nat, FvEnv.leOn nms (loopIterEnv step f0 t) fStar := by
  intro t
  induction t with
  | zero => exact hbase
  | succ k ih =>
    have h1 := hmono (loopIterEnv step f0 k) fStar ih
    intro nm hmem v1 hv1
    rcases h1 nm hmem v1 hv1 with ⟨v2, hv2, hle12⟩
    rcases hpost nm hmem v2 hv2 with ⟨v3, hv3, hle23⟩
    exact ⟨v3, hv3, FnValFx.le_trans hle12 hle23⟩

/-- Soundness Theorem 4.2 (Step-k Widened Loop Environment Dominates Iteration k). -/
theorem loopWidenedEnv_dominates_iter
    (nms : List SymId) (step : FvEnv → FvEnv) (f0 : FvEnv)
    (hmono : ∀ e1 e2, FvEnv.leOn nms e1 e2 → FvEnv.leOn nms (step e1) (step e2)) :
    ∀ t : Nat, FvEnv.leOn nms (loopIterEnv step f0 t) (loopWidenedEnv nms step f0 t) := by
  intro t
  induction t with
  | zero =>
    intro nm _ v1 hv1
    exact ⟨v1, hv1, FnValFx.le_refl v1⟩
  | succ k ih =>
    have h1 := hmono (loopIterEnv step f0 k) (loopWidenedEnv nms step f0 k) ih
    have h2 := joinEnvOn_le_right nms (loopWidenedEnv nms step f0 k)
      (step (loopWidenedEnv nms step f0 k))
    intro nm hmem v1 hv1
    rcases h1 nm hmem v1 hv1 with ⟨v2, hv2, hle12⟩
    rcases h2 nm hmem v2 hv2 with ⟨v3, hv3, hle23⟩
    exact ⟨v3, hv3, FnValFx.le_trans hle12 hle23⟩

/-! ============================================================================
    SECTION 5: CALL-GRAPH REACHABILITY SPECIFICATION, LEAST FIXPOINT &
               NAIVE O(V * (V + E)) FIXPOINT EQUIVALENCE
    ============================================================================ -/

/-- Finite directed call graph over `n` vertices `Fin n`:
    - `fwdEdges u`: list of callees `v` invoked by caller `u`
    - `directImpure u`: `true` iff `u` directly performs an effect, calls an
      impure builtin / `@foreign` / imported effectful fn / unknown fn-value. -/
structure CallGraph (n : Nat) where
  fwdEdges     : Fin n → List (Fin n)
  directImpure : Fin n → Bool

/-- Inductive specification of transitive impurity: `u` is impure iff `u` is
    directly impure or calls some `v ∈ G.fwdEdges u` that is transitively impure. -/
inductive ImpureReach {n : Nat} (G : CallGraph n) : Fin n → Prop where
  | direct {u : Fin n} : G.directImpure u = true → ImpureReach G u
  | call {u v : Fin n} : v ∈ G.fwdEdges u → ImpureReach G v → ImpureReach G u

/-- Step-indexed reachability (`≤ k` call hops from a direct effect). -/
inductive ImpureReachIn {n : Nat} (G : CallGraph n) : Nat → Fin n → Prop where
  | direct {k : Nat} {u : Fin n} : G.directImpure u = true → ImpureReachIn G k u
  | call {k : Nat} {u v : Fin n} : v ∈ G.fwdEdges u → ImpureReachIn G k v → ImpureReachIn G (k + 1) u

theorem impureReachIn_sound {n : Nat} {G : CallGraph n} {k : Nat} {u : Fin n}
    (h : ImpureReachIn G k u) : ImpureReach G u := by
  induction h with
  | direct hd => exact ImpureReach.direct hd
  | call hedge _ ih => exact ImpureReach.call hedge ih

theorem impureReach_to_in {n : Nat} {G : CallGraph n} {u : Fin n}
    (h : ImpureReach G u) : ∃ k, ImpureReachIn G k u := by
  induction h with
  | direct hd => exact ⟨0, ImpureReachIn.direct hd⟩
  | call hedge _ ih =>
    rcases ih with ⟨k, hk⟩
    exact ⟨k + 1, ImpureReachIn.call hedge hk⟩

/-- Predicate `S` is backward-closed under call-graph impurity propagation. -/
def IsImpureClosed {n : Nat} (G : CallGraph n) (S : Fin n → Prop) : Prop :=
  (∀ u, G.directImpure u = true → S u) ∧
  (∀ u v, v ∈ G.fwdEdges u → S v → S u)

theorem impureReach_is_closed {n : Nat} (G : CallGraph n) :
    IsImpureClosed G (ImpureReach G) :=
  ⟨fun _ hd => ImpureReach.direct hd, fun _ _ he hv => ImpureReach.call he hv⟩

/-- Least-fixpoint theorem: `ImpureReach G` is the SMALLEST impure-closed set. -/
theorem impureReach_is_least {n : Nat} (G : CallGraph n) (S : Fin n → Prop)
    (hS : IsImpureClosed G S) : ∀ u, ImpureReach G u → S u := by
  intro u hu
  induction hu with
  | direct hd => exact hS.1 _ hd
  | call hedge _ ih => exact hS.2 _ _ hedge ih

/-- Utility: point-update a Boolean map on `Fin n` to `true` at `u`. -/
def setBool {n : Nat} (m : Fin n → Bool) (u : Fin n) : Fin n → Bool :=
  fun x => if x == u then true else m x

theorem setBool_same {n : Nat} (m : Fin n → Bool) (u : Fin n) :
    setBool m u u = true := by
  simp [setBool]

theorem setBool_ne {n : Nat} (m : Fin n → Bool) {u x : Fin n} (hne : x ≠ u) :
    setBool m u x = m x := by
  have hbeq : (x == u) = false := beq_false_of_ne hne
  simp [setBool, hbeq]

theorem setBool_mono {n : Nat} (m : Fin n → Bool) (u x : Fin n) (h : m x = true) :
    setBool m u x = true := by
  by_cases hxu : x = u
  · subst hxu; exact setBool_same m x
  · rw [setBool_ne m hxu]; exact h

/-- Count of vertices in `Fin n` where predicate `p` holds. -/
def countMarked {n : Nat} (p : Fin n → Bool) : Nat :=
  ((List.finRange n).filter p).length

/-- Sum of `f v` over all `v : Fin n`. -/
def sumFn {n : Nat} (f : Fin n → Nat) : Nat :=
  ((List.finRange n).map f).sum

/-- Sum of `f v` over all `v : Fin n` with `p v = true`. -/
def sumMarked {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat) : Nat :=
  (((List.finRange n).filter p).map f).sum

/-- Total forward edge count `E = ∑ u, (G.fwdEdges u).length`. -/
def totalFwdEdges {n : Nat} (G : CallGraph n) : Nat :=
  sumFn (fun u => (G.fwdEdges u).length)

/-- Total reverse edge count `∑ v, (revAdj v).length`. -/
def totalRevEdges {n : Nat} (revAdj : Fin n → List (Fin n)) : Nat :=
  sumFn (fun v => (revAdj v).length)

/-! ### Counting & Summation Lemmas on `List.finRange n` -/

theorem countMarked_le {n : Nat} (p : Fin n → Bool) : countMarked p ≤ n := by
  unfold countMarked
  have h1 := List.length_filter_le p (List.finRange n)
  rw [List.length_finRange] at h1
  exact h1

private theorem filter_setBool_len_aux {n : Nat} (xs : List (Fin n)) (p : Fin n → Bool)
    (u : Fin n) (hnodup : xs.Nodup) (hmem : u ∈ xs) (hu : p u = false) :
    (xs.filter (setBool p u)).length = (xs.filter p).length + 1 := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hrest_nd⟩
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · have hfilt_eq : rest.filter (setBool p u) = rest.filter p := by
        apply List.filter_congr
        intro y hy
        have hne : y ≠ u := fun heq => hxnot (heq ▸ hy)
        rw [setBool_ne p hne]
      simp [setBool_same, hu, hfilt_eq]
    · have hne : x ≠ u := fun heq => hxnot (heq ▸ htail)
      simp only [List.filter_cons, setBool_ne p hne]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hrest_nd htail
      · simp only [↓reduceIte, List.length_cons]
        have h := ih hrest_nd htail
        omega

theorem countMarked_set_false {n : Nat} (p : Fin n → Bool) (u : Fin n) (hu : p u = false) :
    countMarked (setBool p u) = countMarked p + 1 :=
  filter_setBool_len_aux (List.finRange n) p u (List.nodup_finRange n) (List.mem_finRange u) hu

private theorem filter_setBool_sum_aux {n : Nat} (xs : List (Fin n)) (p : Fin n → Bool)
    (f : Fin n → Nat) (u : Fin n) (hnodup : xs.Nodup) (hmem : u ∈ xs) (hu : p u = false) :
    ((xs.filter (setBool p u)).map f).sum = ((xs.filter p).map f).sum + f u := by
  induction xs with
  | nil => cases hmem
  | cons x rest ih =>
    rw [List.nodup_cons] at hnodup
    rcases hnodup with ⟨hxnot, hrest_nd⟩
    rw [List.mem_cons] at hmem
    rcases hmem with rfl | htail
    · have hfilt_eq : rest.filter (setBool p u) = rest.filter p := by
        apply List.filter_congr
        intro y hy
        have hne : y ≠ u := fun heq => hxnot (heq ▸ hy)
        rw [setBool_ne p hne]
      simp only [List.filter_cons, setBool_same, hu, ↓reduceIte, Bool.false_eq_true,
        hfilt_eq, List.map_cons, List.sum_cons]
      omega
    · have hne : x ≠ u := fun heq => hxnot (heq ▸ htail)
      simp only [List.filter_cons, setBool_ne p hne]
      cases p x
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hrest_nd htail
      · simp only [↓reduceIte, List.map_cons, List.sum_cons]
        have h := ih hrest_nd htail
        omega

theorem sumMarked_set_false {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat)
    (u : Fin n) (hu : p u = false) :
    sumMarked (setBool p u) f = sumMarked p f + f u :=
  filter_setBool_sum_aux (List.finRange n) p f u (List.nodup_finRange n) (List.mem_finRange u) hu

private theorem sum_filter_le_sum_aux {α : Type} (xs : List α) (p : α → Bool) (f : α → Nat) :
    ((xs.filter p).map f).sum ≤ (xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.filter_cons, List.map_cons, List.sum_cons]
    cases p x
    · simp only [Bool.false_eq_true, ↓reduceIte]
      omega
    · simp only [↓reduceIte, List.map_cons, List.sum_cons]
      omega

theorem sumMarked_le_sumFn {n : Nat} (p : Fin n → Bool) (f : Fin n → Nat) :
    sumMarked p f ≤ sumFn f :=
  sum_filter_le_sum_aux (List.finRange n) p f

theorem countMarked_lt_of_false {n : Nat} (p : Fin n → Bool) (u : Fin n) (hu : p u = false) :
    countMarked p < n := by
  have h1 := countMarked_set_false p u hu
  have h2 := countMarked_le (setBool p u)
  omega

theorem countMarked_false_zero {n : Nat} : countMarked (fun (_ : Fin n) => false) = 0 := by
  unfold countMarked
  have h : (List.finRange n).filter (fun _ => false) = [] := by
    induction (List.finRange n) with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h]; rfl

theorem sumMarked_false_zero {n : Nat} (f : Fin n → Nat) :
    sumMarked (fun (_ : Fin n) => false) f = 0 := by
  unfold sumMarked
  have h : (List.finRange n).filter (fun _ => false) = [] := by
    induction (List.finRange n) with
    | nil => rfl
    | cons x xs ih => simp [ih]
  rw [h]; rfl

/-! ### Naive O(V * (V + E)) Fixed-Point Loop (`prop_impure_s11`) -/

/-- One full sweep over all vertices: mark `u` impure if any `v ∈ G.fwdEdges u`
    is currently marked impure. -/
def naiveStep {n : Nat} (G : CallGraph n) (s : Fin n → Bool) : Fin n → Bool :=
  fun u => s u || (G.fwdEdges u).any s

/-- Iterate `naiveStep` `k` times starting from `G.directImpure`. -/
def naiveIter {n : Nat} (G : CallGraph n) : Nat → (Fin n → Bool)
  | 0     => G.directImpure
  | k + 1 => naiveStep G (naiveIter G k)

/-- Canonical `n`-pass naive fixed-point closure (exact model of `prop_impure_s11`). -/
def propImpureNaive {n : Nat} (G : CallGraph n) : Fin n → Bool :=
  naiveIter G n

theorem naiveIter_sound {n : Nat} (G : CallGraph n) (k : Nat) (u : Fin n)
    (h : naiveIter G k u = true) : ImpureReach G u := by
  induction k generalizing u with
  | zero => exact ImpureReach.direct h
  | succ m ih =>
    simp only [naiveIter, naiveStep, Bool.or_eq_true, List.any_eq_true] at h
    rcases h with hm | ⟨v, hv, hmv⟩
    · exact ih u hm
    · exact ImpureReach.call hv (ih v hmv)

theorem naiveIter_mono {n : Nat} (G : CallGraph n) (k : Nat) (u : Fin n)
    (h : naiveIter G k u = true) : naiveIter G (k + 1) u = true := by
  simp only [naiveIter, naiveStep, Bool.or_eq_true]
  exact Or.inl h

theorem naiveIter_mono_le {n : Nat} (G : CallGraph n) {k1 k2 : Nat} (hle : k1 ≤ k2)
    (u : Fin n) (h : naiveIter G k1 u = true) : naiveIter G k2 u = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact naiveIter_mono G _ u ih

theorem naiveIter_complete_in {n : Nat} (G : CallGraph n) (k : Nat) (u : Fin n)
    (h : ImpureReachIn G k u) : naiveIter G k u = true := by
  induction h with
  | direct hd =>
    exact naiveIter_mono_le G (Nat.zero_le _) _ hd
  | call hedge _ ih =>
    simp only [naiveIter, naiveStep, Bool.or_eq_true, List.any_eq_true]
    exact Or.inr ⟨_, hedge, ih⟩

/-- If `naiveIter G k` does not strictly increase `countMarked` on step `k+1`,
    then `naiveIter G k` is already closed under `G`! -/
theorem naiveIter_closed_of_count_eq {n : Nat} (G : CallGraph n) (k : Nat)
    (heq : countMarked (naiveIter G (k + 1)) = countMarked (naiveIter G k)) :
    IsImpureClosed G (fun u => naiveIter G k u = true) := by
  refine ⟨fun u hd => naiveIter_mono_le G (Nat.zero_le k) u hd, ?_⟩
  intro u v hedge hv
  by_cases hu : naiveIter G k u = true
  · exact hu
  · have huf : naiveIter G k u = false := Bool.eq_false_iff.2 hu
    have hu1 : naiveIter G (k + 1) u = true := by
      simp only [naiveIter, naiveStep, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨v, hedge, hv⟩
    have hsub : ∀ x, setBool (naiveIter G k) u x = true → naiveIter G (k + 1) x = true := by
      intro x hx
      by_cases hxu : x = u
      · subst hxu; exact hu1
      · rw [setBool_ne _ hxu] at hx
        exact naiveIter_mono G k x hx
    have hle : ∀ (xs : List (Fin n)) (p q : Fin n → Bool),
        (∀ x, p x = true → q x = true) → (xs.filter p).length ≤ (xs.filter q).length := by
      intro xs p q hpq
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.filter_cons]
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases q x
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          · simp only [↓reduceIte, List.length_cons]; omega
        · have hqx := hpq x hpx
          simp only [hqx, ↓reduceIte, List.length_cons]
          omega
    have hcnt1 := countMarked_set_false (naiveIter G k) u huf
    have hcnt2 : countMarked (setBool (naiveIter G k) u) ≤ countMarked (naiveIter G (k + 1)) :=
      hle (List.finRange n) _ _ hsub
    omega

/-- Pigeonhole fixpoint convergence: within `n` passes, `naiveIter G` MUST
    hit a fixpoint (since `countMarked` is bounded by `n`). -/
theorem propImpureNaive_closed {n : Nat} (G : CallGraph n) :
    IsImpureClosed G (fun u => propImpureNaive G u = true) := by
  have hmono_cnt : ∀ k, countMarked (naiveIter G k) ≤ countMarked (naiveIter G (k + 1)) := by
    intro k
    have hle : ∀ (xs : List (Fin n)) (p q : Fin n → Bool),
        (∀ x, p x = true → q x = true) → (xs.filter p).length ≤ (xs.filter q).length := by
      intro xs p q hpq
      induction xs with
      | nil => simp
      | cons x rest ih =>
        simp only [List.filter_cons]
        cases hpx : p x
        · simp only [Bool.false_eq_true, ↓reduceIte]
          cases q x
          · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih
          · simp only [↓reduceIte, List.length_cons]; omega
        · have hqx := hpq x hpx
          simp only [hqx, ↓reduceIte, List.length_cons]
          omega
    exact hle (List.finRange n) _ _ (naiveIter_mono G k)
  have hex : ∃ k ≤ n, countMarked (naiveIter G (k + 1)) = countMarked (naiveIter G k) := by
    have haux : ∀ m, (∀ j < m, countMarked (naiveIter G j) < countMarked (naiveIter G (j + 1))) →
        m ≤ countMarked (naiveIter G m) := by
      intro m
      induction m with
      | zero => intro _; exact Nat.zero_le _
      | succ m ih =>
        intro hstrict
        have h1 := ih (fun j hj => hstrict j (Nat.lt_succ_of_lt hj))
        have h2 := hstrict m (Nat.lt_succ_self m)
        omega
    by_cases hall : ∀ j < n + 1, countMarked (naiveIter G j) < countMarked (naiveIter G (j + 1))
    · have hgt := haux (n + 1) hall
      have hbd := countMarked_le (naiveIter G (n + 1))
      omega
    · have hfind : ∀ m, ¬ (∀ j < m, countMarked (naiveIter G j) < countMarked (naiveIter G (j + 1))) →
          ∃ j < m, countMarked (naiveIter G (j + 1)) = countMarked (naiveIter G j) := by
        intro m
        induction m with
        | zero =>
          intro h; exfalso; apply h; intro j hj; omega
        | succ m ih =>
          intro h
          by_cases hm : countMarked (naiveIter G m) < countMarked (naiveIter G (m + 1))
          · have hnot : ¬ (∀ j < m, countMarked (naiveIter G j) < countMarked (naiveIter G (j + 1))) := by
              intro hallm
              apply h
              intro j hj
              by_cases hjm : j < m
              · exact hallm j hjm
              · have hjeq : j = m := by omega
                subst hjeq; exact hm
            rcases ih hnot with ⟨j, hjm, hjeq⟩
            exact ⟨j, Nat.lt_succ_of_lt hjm, hjeq⟩
          · have hge := hmono_cnt m
            exact ⟨m, Nat.lt_succ_self m, by omega⟩
      rcases hfind (n + 1) hall with ⟨j, hj, hjeq⟩
      exact ⟨j, by omega, hjeq⟩
  rcases hex with ⟨k, hkle, hkeq⟩
  have hcl := naiveIter_closed_of_count_eq G k hkeq
  have hstable : ∀ m, k ≤ m → ∀ u, naiveIter G m u = naiveIter G k u := by
    intro m hkm
    induction hkm with
    | refl => intro _; rfl
    | step hle ih =>
      rename_i m'
      intro u
      cases hku : naiveIter G k u
      · by_cases hm1 : naiveIter G (m' + 1) u = true
        · simp only [naiveIter, naiveStep, Bool.or_eq_true, List.any_eq_true] at hm1
          rcases hm1 with hprev | ⟨v, hv, hmv⟩
          · rw [ih u] at hprev; rw [hku] at hprev; cases hprev
          · rw [ih v] at hmv
            have hku' : naiveIter G k u = true := hcl.2 u v hv hmv
            rw [hku] at hku'; cases hku'
        · exact Bool.eq_false_iff.2 hm1
      · exact naiveIter_mono_le G (Nat.le_succ_of_le hle) u hku
  refine ⟨fun u hd => ?_, fun u v hv hvv => ?_⟩
  · change naiveIter G n u = true
    rw [hstable n hkle u]
    exact hcl.1 u hd
  · change naiveIter G n v = true at hvv
    change naiveIter G n u = true
    rw [hstable n hkle v] at hvv
    rw [hstable n hkle u]
    exact hcl.2 u v hv hvv

/-- Exact biconditional soundness & completeness of `propImpureNaive`. -/
theorem propImpureNaive_iff_reach {n : Nat} (G : CallGraph n) (u : Fin n) :
    propImpureNaive G u = true ↔ ImpureReach G u :=
  ⟨naiveIter_sound G n u,
   impureReach_is_least G (fun x => propImpureNaive G x = true) (propImpureNaive_closed G) u⟩

/-! ============================================================================
    SECTION 6: REVERSE-ADJACENCY GRAPH TRANSPOSE (`buildRevAdj`) &
               EXACT EDGE-COUNT CONSERVATION
    ============================================================================ -/

/-- Inserts a single reverse edge `(v ↦ u)` into reverse-adjacency map `rev`. -/
def addRevEdge {n : Nat} (rev : Fin n → List (Fin n)) (u v : Fin n) : Fin n → List (Fin n) :=
  fun w => if w == v then u :: rev w else rev w

/-- Adds all reverse edges for caller `u`'s forward edge list `callees`. -/
def addCallerRevEdges {n : Nat} (rev : Fin n → List (Fin n))
    (u : Fin n) (callees : List (Fin n)) : Fin n → List (Fin n) :=
  callees.foldl (fun r v => addRevEdge r u v) rev

/-- Builds the exact transposed reverse-adjacency list for call graph `G`
    in a single linear pass over all vertices and forward edges (`O(V + E)`). -/
def buildRevAdj {n : Nat} (G : CallGraph n) : Fin n → List (Fin n) :=
  (List.finRange n).foldl (fun r u => addCallerRevEdges r u (G.fwdEdges u)) (fun _ => [])

theorem addRevEdge_same {n : Nat} (rev : Fin n → List (Fin n)) (u v : Fin n) :
    addRevEdge rev u v v = u :: rev v := by
  simp [addRevEdge]

theorem addRevEdge_ne {n : Nat} (rev : Fin n → List (Fin n)) (u : Fin n) {v w : Fin n}
    (hne : w ≠ v) : addRevEdge rev u v w = rev w := by
  have hbeq : (w == v) = false := beq_false_of_ne hne
  simp [addRevEdge, hbeq]

theorem addCallerRevEdges_mem_iff {n : Nat} (rev : Fin n → List (Fin n))
    (u : Fin n) (callees : List (Fin n)) (x v : Fin n) :
    x ∈ addCallerRevEdges rev u callees v ↔ x ∈ rev v ∨ (x = u ∧ v ∈ callees) := by
  unfold addCallerRevEdges
  induction callees generalizing rev with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons]
    rw [ih (addRevEdge rev u c)]
    by_cases hvc : v = c
    · subst hvc
      rw [addRevEdge_same, List.mem_cons, List.mem_cons]
      constructor
      · rintro ((rfl | hrev) | ⟨rfl, hrest⟩)
        · exact Or.inr ⟨rfl, Or.inl rfl⟩
        · exact Or.inl hrev
        · exact Or.inr ⟨rfl, Or.inr hrest⟩
      · rintro (hrev | ⟨rfl, (heq | hrest)⟩)
        · exact Or.inl (Or.inr hrev)
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr ⟨rfl, hrest⟩
    · rw [addRevEdge_ne rev u hvc, List.mem_cons]
      constructor
      · rintro (hrev | ⟨rfl, hrest⟩)
        · exact Or.inl hrev
        · exact Or.inr ⟨rfl, Or.inr hrest⟩
      · rintro (hrev | ⟨rfl, (heq | hrest)⟩)
        · exact Or.inl hrev
        · exact absurd heq hvc
        · exact Or.inr ⟨rfl, hrest⟩

/-- Theorem 6.1 (Exact Graph Transpose Biconditional):
    `u` appears in `buildRevAdj G v` IF AND ONLY IF `v` appears in `G.fwdEdges u`. -/
theorem buildRevAdj_mem_iff {n : Nat} (G : CallGraph n) (u v : Fin n) :
    u ∈ buildRevAdj G v ↔ v ∈ G.fwdEdges u := by
  unfold buildRevAdj
  have hfold : ∀ (xs : List (Fin n)) (rev : Fin n → List (Fin n)),
      u ∈ xs.foldl (fun r x => addCallerRevEdges r x (G.fwdEdges x)) rev v ↔
      u ∈ rev v ∨ (u ∈ xs ∧ v ∈ G.fwdEdges u) := by
    intro xs
    induction xs with
    | nil => intro rev; simp
    | cons x rest ih =>
      intro rev
      simp only [List.foldl_cons]
      rw [ih (addCallerRevEdges rev x (G.fwdEdges x)), addCallerRevEdges_mem_iff, List.mem_cons]
      constructor
      · rintro ((hrev | ⟨rfl, hfx⟩) | ⟨hrest, hfu⟩)
        · exact Or.inl hrev
        · exact Or.inr ⟨Or.inl rfl, hfx⟩
        · exact Or.inr ⟨Or.inr hrest, hfu⟩
      · rintro (hrev | ⟨(rfl | hrest), hfu⟩)
        · exact Or.inl (Or.inl hrev)
        · exact Or.inl (Or.inr ⟨rfl, hfu⟩)
        · exact Or.inr ⟨hrest, hfu⟩
  rw [hfold (List.finRange n) (fun _ => [])]
  simp [List.mem_finRange]

private theorem sumFn_addRevEdge {n : Nat} (rev : Fin n → List (Fin n)) (u v : Fin n) :
    totalRevEdges (addRevEdge rev u v) = totalRevEdges rev + 1 := by
  unfold totalRevEdges sumFn
  have haux : ∀ (xs : List (Fin n)), xs.Nodup → v ∈ xs →
      (xs.map (fun w => (addRevEdge rev u v w).length)).sum =
      (xs.map (fun w => (rev w).length)).sum + 1 := by
    intro xs hnd hm
    induction xs with
    | nil => cases hm
    | cons x rest ih =>
      rw [List.nodup_cons] at hnd
      rcases hnd with ⟨hxnot, hrest_nd⟩
      rw [List.mem_cons] at hm
      rcases hm with rfl | htail
      · have hmap_eq : rest.map (fun w => (addRevEdge rev u v w).length) =
                       rest.map (fun w => (rev w).length) := by
          apply List.map_congr_left
          intro y hy
          have hne : y ≠ v := fun heq => hxnot (heq ▸ hy)
          rw [addRevEdge_ne rev u hne]
        simp only [List.map_cons, List.sum_cons, addRevEdge_same, List.length_cons, hmap_eq]
        omega
      · have hne : x ≠ v := fun heq => hxnot (heq ▸ htail)
        simp only [List.map_cons, List.sum_cons, addRevEdge_ne rev u hne]
        have h := ih hrest_nd htail
        omega
  exact haux (List.finRange n) (List.nodup_finRange n) (List.mem_finRange v)

private theorem totalRevEdges_addCaller {n : Nat} (rev : Fin n → List (Fin n))
    (u : Fin n) (callees : List (Fin n)) :
    totalRevEdges (addCallerRevEdges rev u callees) = totalRevEdges rev + callees.length := by
  unfold addCallerRevEdges
  induction callees generalizing rev with
  | nil => simp
  | cons c rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    rw [ih (addRevEdge rev u c), sumFn_addRevEdge]
    omega

/-- Theorem 6.2 (Exact Edge-Count Conservation):
    `∑ v, (buildRevAdj G v).length = ∑ u, (G.fwdEdges u).length` (`|E_rev| = |E_fwd|`). -/
theorem totalRevEdges_buildRevAdj {n : Nat} (G : CallGraph n) :
    totalRevEdges (buildRevAdj G) = totalFwdEdges G := by
  unfold buildRevAdj totalFwdEdges sumFn
  have hfold : ∀ (xs : List (Fin n)) (rev : Fin n → List (Fin n)),
      totalRevEdges (xs.foldl (fun r u => addCallerRevEdges r u (G.fwdEdges u)) rev) =
      totalRevEdges rev + (xs.map (fun u => (G.fwdEdges u).length)).sum := by
    intro xs
    induction xs with
    | nil => intro rev; simp
    | cons x rest ih =>
      intro rev
      simp only [List.foldl_cons, List.map_cons, List.sum_cons]
      rw [ih (addCallerRevEdges rev x (G.fwdEdges x)), totalRevEdges_addCaller]
      omega
  rw [hfold (List.finRange n) (fun _ => [])]
  have hzero : totalRevEdges (fun (_ : Fin n) => ([] : List (Fin n))) = 0 := by
    unfold totalRevEdges sumFn
    have hmap : ∀ (xs : List (Fin n)), (xs.map (fun _ => 0)).sum = 0 := by
      intro xs; induction xs with | nil => rfl | cons _ _ ih => simp [ih]
    exact hmap (List.finRange n)
  rw [hzero, Nat.zero_add]

/-! ============================================================================
    SECTION 7: REVERSE-EDGE FIFO WORKLIST PROPAGATION (`worklistImpure`)
               SOUNDNESS, COMPLETENESS, TERMINATION & EXACT O(V + E) BOUNDS
    ============================================================================ -/

/-- State of the reverse-edge FIFO worklist propagation machine.
    - `impure`:    visited/impure bitmap (monotonically growing)
    - `popped`:    ghost bitmap of vertices already dequeued & relaxed
    - `queue`:     FIFO worklist (dequeue at head, enqueue at tail)
    - `pops`:      exact count of vertex dequeues
    - `enqueues`:  exact count of vertex enqueues
    - `edgeScans`: exact count of reverse-edge inspections. -/
structure WLState (n : Nat) where
  impure    : Fin n → Bool
  popped    : Fin n → Bool
  queue     : List (Fin n)
  pops      : Nat
  enqueues  : Nat
  edgeScans : Nat

/-- Seeds the FIFO worklist with all directly-impure vertices in canonical order. -/
def initWorklist {n : Nat} (G : CallGraph n) : WLState n :=
  let q := (List.finRange n).filter G.directImpure
  { impure    := G.directImpure
    popped    := fun _ => false
    queue     := q
    pops      := 0
    enqueues  := q.length
    edgeScans := 0 }

/-- Relaxes all reverse edges `callers` of a dequeued impure vertex `v`:
    for each caller `u ∈ callers`, if `u` is not yet marked impure, marks
    `impure u := true`, appends `u` to the FIFO queue tail, and increments `enqueues`. -/
def relaxCallers {n : Nat} (callers : List (Fin n)) (st : WLState n) : WLState n :=
  callers.foldl
    (fun s u =>
      if s.impure u then
        { s with edgeScans := s.edgeScans + 1 }
      else
        { s with
          impure    := setBool s.impure u
          queue     := s.queue ++ [u]
          enqueues  := s.enqueues + 1
          edgeScans := s.edgeScans + 1 })
    st

/-- One FIFO dequeue + reverse-edge relaxation step. -/
def wlStep {n : Nat} (revAdj : Fin n → List (Fin n)) (st : WLState n) : WLState n :=
  match st.queue with
  | [] => st
  | v :: rest =>
    let st1 : WLState n :=
      { st with
        popped := setBool st.popped v
        queue  := rest
        pops   := st.pops + 1 }
    relaxCallers (revAdj v) st1

/-- Fuel-bounded total execution of the FIFO worklist loop. -/
def wlRun {n : Nat} (revAdj : Fin n → List (Fin n)) : Nat → WLState n → WLState n
  | 0, st     => st
  | k + 1, st => wlRun revAdj k (wlStep revAdj st)

/-- Canonical `O(V + E)` reverse-edge FIFO worklist impurity propagation
    (exact linear replacement for quadratic `prop_impure_s11`). -/
def worklistImpure {n : Nat} (G : CallGraph n) : WLState n :=
  wlRun (buildRevAdj G) n (initWorklist G)

/-- Core 10-part inductive invariant of the FIFO worklist machine. -/
structure WLInv {n : Nat} (G : CallGraph n) (revAdj : Fin n → List (Fin n))
    (st : WLState n) : Prop where
  hSound        : ∀ u, st.impure u = true → ImpureReach G u
  hDirSub       : ∀ u, G.directImpure u = true → st.impure u = true
  hQueueSub     : ∀ v, v ∈ st.queue → st.impure v = true
  hQueueNodup   : st.queue.Nodup
  hPartition    : ∀ u, st.impure u = true ↔ (st.popped u = true ∨ u ∈ st.queue)
  hDisjoint     : ∀ u, st.popped u = true → u ∉ st.queue
  hClosedPopped : ∀ u v, v ∈ G.fwdEdges u → st.popped v = true → st.impure u = true
  hPops         : st.pops = countMarked st.popped
  hEnqueues     : st.enqueues = countMarked st.impure
  hEdgeScans    : st.edgeScans = sumMarked st.popped (fun v => (revAdj v).length)

/-- Lemma 7.1: `initWorklist G` satisfies `WLInv`. -/
theorem initWorklist_inv {n : Nat} (G : CallGraph n) :
    WLInv G (buildRevAdj G) (initWorklist G) := by
  refine
    { hSound        := fun u h => ImpureReach.direct h
      hDirSub       := fun _ h => h
      hQueueSub     := ?_
      hQueueNodup   := ?_
      hPartition    := ?_
      hDisjoint     := fun _ h => by cases h
      hClosedPopped := fun _ _ _ h => by cases h
      hPops         := by simp [initWorklist, countMarked_false_zero]
      hEnqueues     := rfl
      hEdgeScans    := by simp [initWorklist, sumMarked_false_zero] }
  · intro v hv
    simp only [initWorklist, List.mem_filter] at hv
    exact hv.2
  · exact (List.nodup_finRange n).filter G.directImpure
  · intro u
    simp only [initWorklist, List.mem_filter, List.mem_finRange, true_and,
      Bool.false_eq_true, false_or]

/-- Helper: `relaxCallers` preserves all intermediate worklist invariants
    while marking every `u ∈ callers` impure and adding `callers.length` to `edgeScans`. -/
private structure RelaxInv {n : Nat} (G : CallGraph n) (v : Fin n) (st : WLState n) : Prop where
  hSound      : ∀ u, st.impure u = true → ImpureReach G u
  hDirSub     : ∀ u, G.directImpure u = true → st.impure u = true
  hQueueSub   : ∀ w, w ∈ st.queue → st.impure w = true
  hQueueNodup : st.queue.Nodup
  hPartition  : ∀ u, st.impure u = true ↔ (st.popped u = true ∨ u ∈ st.queue)
  hDisjoint   : ∀ u, st.popped u = true → u ∉ st.queue
  hClosedPrev : ∀ u w, w ≠ v → w ∈ G.fwdEdges u → st.popped w = true → st.impure u = true
  hEnqueues   : st.enqueues = countMarked st.impure

private theorem relaxCallers_step_preserves {n : Nat} (G : CallGraph n) (v : Fin n)
    (hvReach : ImpureReach G v) (u : Fin n) (hedge : v ∈ G.fwdEdges u)
    (s : WLState n) (hinv : RelaxInv G v s) :
    let s' :=
      if s.impure u then
        { s with edgeScans := s.edgeScans + 1 }
      else
        { s with
          impure    := setBool s.impure u
          queue     := s.queue ++ [u]
          enqueues  := s.enqueues + 1
          edgeScans := s.edgeScans + 1 }
    RelaxInv G v s' ∧
    s'.impure u = true ∧
    (∀ x, s.impure x = true → s'.impure x = true) ∧
    s'.popped = s.popped ∧
    s'.pops = s.pops ∧
    s'.edgeScans = s.edgeScans + 1 := by
  dsimp only
  cases hiu : s.impure u
  · simp only [Bool.false_eq_true, ↓reduceIte]
    have hunotq : u ∉ s.queue := fun hq => by
      have h := hinv.hQueueSub u hq
      rw [hiu] at h; cases h
    have hunotp : s.popped u = false := by
      cases hp : s.popped u
      · rfl
      · have h := (hinv.hPartition u).2 (Or.inl hp)
        rw [hiu] at h; cases h
    refine ⟨?_, setBool_same s.impure u, fun x hx => setBool_mono s.impure u x hx, trivial, trivial, trivial⟩
    refine
      { hSound := ?_
        hDirSub := fun x hx => setBool_mono s.impure u x (hinv.hDirSub x hx)
        hQueueSub := ?_
        hQueueNodup := ?_
        hPartition := ?_
        hDisjoint := ?_
        hClosedPrev := fun x w hw hfe hpw =>
          setBool_mono s.impure u x (hinv.hClosedPrev x w hw hfe hpw)
        hEnqueues := ?_ }
    · intro x hx
      by_cases hxu : x = u
      · subst hxu; exact ImpureReach.call hedge hvReach
      · dsimp only at hx
        rw [setBool_ne s.impure hxu] at hx
        exact hinv.hSound x hx
    · intro w hw
      rw [List.mem_append, List.mem_singleton] at hw
      rcases hw with h1 | rfl
      · exact setBool_mono s.impure u w (hinv.hQueueSub w h1)
      · exact setBool_same s.impure w
    · rw [List.nodup_append]
      refine ⟨hinv.hQueueNodup, List.nodup_cons.2 ⟨List.not_mem_nil, List.nodup_nil⟩, ?_⟩
      intro a ha b hb heq
      rw [List.mem_singleton] at hb
      subst hb; subst heq
      exact hunotq ha
    · intro x
      by_cases hxu : x = u
      · subst hxu
        simp [setBool_same, List.mem_append]
      · dsimp only
        rw [setBool_ne s.impure hxu, List.mem_append, List.mem_singleton]
        constructor
        · intro hx
          rcases (hinv.hPartition x).1 hx with hp | hq
          · exact Or.inl hp
          · exact Or.inr (Or.inl hq)
        · rintro (hp | (hq | heq))
          · exact (hinv.hPartition x).2 (Or.inl hp)
          · exact (hinv.hPartition x).2 (Or.inr hq)
          · exact absurd heq hxu
    · intro x hpx hmem
      rw [List.mem_append, List.mem_singleton] at hmem
      rcases hmem with hq | rfl
      · exact hinv.hDisjoint x hpx hq
      · rw [hunotp] at hpx; cases hpx
    · rw [countMarked_set_false s.impure u hiu, hinv.hEnqueues]
  · simp only [↓reduceIte]
    exact ⟨⟨hinv.hSound, hinv.hDirSub, hinv.hQueueSub, hinv.hQueueNodup,
            hinv.hPartition, hinv.hDisjoint, hinv.hClosedPrev, hinv.hEnqueues⟩,
           hiu, fun _ hx => hx, trivial, trivial, trivial⟩

private theorem relaxCallers_preserves {n : Nat} (G : CallGraph n) (v : Fin n)
    (hvReach : ImpureReach G v) (callers : List (Fin n))
    (hcallers : ∀ u, u ∈ callers → v ∈ G.fwdEdges u)
    (st : WLState n) (hinv : RelaxInv G v st) :
    let st' := relaxCallers callers st
    RelaxInv G v st' ∧
    (∀ u, u ∈ callers → st'.impure u = true) ∧
    (∀ x, st.impure x = true → st'.impure x = true) ∧
    st'.popped = st.popped ∧
    st'.pops = st.pops ∧
    st'.edgeScans = st.edgeScans + callers.length := by
  unfold relaxCallers
  induction callers generalizing st with
  | nil =>
    exact ⟨hinv, (fun _ h => by cases h), (fun _ h => h), rfl, rfl, by simp⟩
  | cons u rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have hu_edge : v ∈ G.fwdEdges u := hcallers u List.mem_cons_self
    have hrest_edge : ∀ w, w ∈ rest → v ∈ G.fwdEdges w :=
      fun w hw => hcallers w (List.mem_cons_of_mem u hw)
    rcases relaxCallers_step_preserves G v hvReach u hu_edge st hinv with
      ⟨hinv1, hu1, hmono1, hpop1, hpops1, hscan1⟩
    rcases ih hrest_edge _ hinv1 with
      ⟨hinv2, hall2, hmono2, hpop2, hpops2, hscan2⟩
    refine ⟨hinv2, ?_, fun x hx => hmono2 x (hmono1 x hx),
      hpop2.trans hpop1, hpops2.trans hpops1, ?_⟩
    · intro w hw
      rw [List.mem_cons] at hw
      rcases hw with rfl | htail
      · exact hmono2 w hu1
      · exact hall2 w htail
    · omega

/-- Lemma 7.2 (Single-Step Worklist Invariant Preservation):
    Every `wlStep (buildRevAdj G)` preserves `WLInv G (buildRevAdj G)`. -/
theorem wlStep_preserves_inv {n : Nat} (G : CallGraph n) (st : WLState n)
    (hinv : WLInv G (buildRevAdj G) st) :
    WLInv G (buildRevAdj G) (wlStep (buildRevAdj G) st) := by
  unfold wlStep
  cases hq : st.queue with
  | nil => exact hinv
  | cons v rest =>
    have hv_mem : v ∈ st.queue := by rw [hq]; exact List.mem_cons_self
    have hv_imp : st.impure v = true := hinv.hQueueSub v hv_mem
    have hv_reach : ImpureReach G v := hinv.hSound v hv_imp
    have hv_notpop : st.popped v = false := by
      cases hp : st.popped v
      · rfl
      · exact absurd hv_mem (hinv.hDisjoint v hp)
    have hnd := hinv.hQueueNodup
    rw [hq, List.nodup_cons] at hnd
    rcases hnd with ⟨hv_notrest, hrest_nd⟩
    let st1 : WLState n :=
      { st with
        popped := setBool st.popped v
        queue  := rest
        pops   := st.pops + 1 }
    have hst1_inv : RelaxInv G v st1 :=
      { hSound := hinv.hSound
        hDirSub := hinv.hDirSub
        hQueueSub := fun w hw => hinv.hQueueSub w (by rw [hq]; exact List.mem_cons_of_mem v hw)
        hQueueNodup := hrest_nd
        hPartition := fun u => by
          constructor
          · intro hu
            rcases (hinv.hPartition u).1 hu with hp | hqu
            · exact Or.inl (setBool_mono st.popped v u hp)
            · rw [hq, List.mem_cons] at hqu
              rcases hqu with rfl | htail
              · exact Or.inl (setBool_same st.popped u)
              · exact Or.inr htail
          · rintro (hp | htail)
            · by_cases huv : u = v
              · subst huv; exact hv_imp
              · dsimp only [st1] at hp
                rw [setBool_ne st.popped huv] at hp
                exact (hinv.hPartition u).2 (Or.inl hp)
            · exact hinv.hQueueSub u (by rw [hq]; exact List.mem_cons_of_mem v htail)
        hDisjoint := fun u hpu hmem => by
          by_cases huv : u = v
          · subst huv; exact hv_notrest hmem
          · dsimp only [st1] at hpu
            rw [setBool_ne st.popped huv] at hpu
            exact hinv.hDisjoint u hpu (by rw [hq]; exact List.mem_cons_of_mem v hmem)
        hClosedPrev := fun u w hw hfe hpw => by
          dsimp only [st1] at hpw
          rw [setBool_ne st.popped hw] at hpw
          exact hinv.hClosedPopped u w hfe hpw
        hEnqueues := hinv.hEnqueues }
    have hcallers : ∀ u, u ∈ buildRevAdj G v → v ∈ G.fwdEdges u :=
      fun u hu => (buildRevAdj_mem_iff G u v).1 hu
    rcases relaxCallers_preserves G v hv_reach (buildRevAdj G v) hcallers st1 hst1_inv with
      ⟨hrel, hall_v, _, hpop_eq, hpops_eq, hscan_eq⟩
    refine
      { hSound := hrel.hSound
        hDirSub := hrel.hDirSub
        hQueueSub := hrel.hQueueSub
        hQueueNodup := hrel.hQueueNodup
        hPartition := hrel.hPartition
        hDisjoint := hrel.hDisjoint
        hClosedPopped := ?_
        hPops := ?_
        hEnqueues := hrel.hEnqueues
        hEdgeScans := ?_ }
    · intro u w hfe hpw
      by_cases hwv : w = v
      · subst hwv
        exact hall_v u ((buildRevAdj_mem_iff G u w).2 hfe)
      · exact hrel.hClosedPrev u w hwv hfe hpw
    · rw [hpops_eq, hpop_eq]
      change st.pops + 1 = countMarked (setBool st.popped v)
      rw [countMarked_set_false st.popped v hv_notpop, hinv.hPops]
    · rw [hscan_eq, hpop_eq]
      change st.edgeScans + (buildRevAdj G v).length =
        sumMarked (setBool st.popped v) (fun w => (buildRevAdj G w).length)
      rw [sumMarked_set_false st.popped (fun w => (buildRevAdj G w).length) v hv_notpop,
          hinv.hEdgeScans]

/-- Multi-step preservation of `WLInv` across any `k` steps of `wlRun`. -/
theorem wlRun_preserves_inv {n : Nat} (G : CallGraph n) (k : Nat) (st : WLState n)
    (hinv : WLInv G (buildRevAdj G) st) :
    WLInv G (buildRevAdj G) (wlRun (buildRevAdj G) k st) := by
  induction k generalizing st with
  | zero => exact hinv
  | succ m ih =>
    exact ih (wlStep (buildRevAdj G) st) (wlStep_preserves_inv G st hinv)

/-- Theorem 7.3 (Worklist Invariant at Final State): `worklistImpure G` satisfies `WLInv`. -/
theorem worklistImpure_inv {n : Nat} (G : CallGraph n) :
    WLInv G (buildRevAdj G) (worklistImpure G) :=
  wlRun_preserves_inv G n (initWorklist G) (initWorklist_inv G)

/-- Lemma 7.4 (Strict Progress on Non-Empty Queue & Stability on Empty Queue). -/
private theorem wlStep_pops_empty {n : Nat} (revAdj : Fin n → List (Fin n)) (st : WLState n)
    (hq : st.queue = []) : wlStep revAdj st = st := by
  simp [wlStep, hq]

private theorem wlStep_pops_nonempty {n : Nat} (G : CallGraph n) (st : WLState n)
    (hinv : WLInv G (buildRevAdj G) st) (hne : st.queue ≠ []) :
    (wlStep (buildRevAdj G) st).pops = st.pops + 1 := by
  cases hq : st.queue with
  | nil => exact absurd hq hne
  | cons v rest =>
    unfold wlStep
    rw [hq]
    have hv_mem : v ∈ st.queue := by rw [hq]; exact List.mem_cons_self
    have hv_reach : ImpureReach G v := hinv.hSound v (hinv.hQueueSub v hv_mem)
    have hnd := hinv.hQueueNodup
    rw [hq, List.nodup_cons] at hnd
    have hcallers : ∀ u, u ∈ buildRevAdj G v → v ∈ G.fwdEdges u :=
      fun u hu => (buildRevAdj_mem_iff G u v).1 hu
    let st1 : WLState n :=
      { st with popped := setBool st.popped v, queue := rest, pops := st.pops + 1 }
    have hst1_inv : RelaxInv G v st1 :=
      { hSound := hinv.hSound
        hDirSub := hinv.hDirSub
        hQueueSub := fun w hw => hinv.hQueueSub w (by rw [hq]; exact List.mem_cons_of_mem v hw)
        hQueueNodup := hnd.2
        hPartition := fun u => by
          constructor
          · intro hu
            rcases (hinv.hPartition u).1 hu with hp | hqu
            · exact Or.inl (setBool_mono st.popped v u hp)
            · rw [hq, List.mem_cons] at hqu
              rcases hqu with rfl | htail
              · exact Or.inl (setBool_same st.popped u)
              · exact Or.inr htail
          · rintro (hp | htail)
            · by_cases huv : u = v
              · subst huv; exact hinv.hQueueSub u hv_mem
              · dsimp only [st1] at hp
                rw [setBool_ne st.popped huv] at hp
                exact (hinv.hPartition u).2 (Or.inl hp)
            · exact hinv.hQueueSub u (by rw [hq]; exact List.mem_cons_of_mem v htail)
        hDisjoint := fun u hpu hmem => by
          by_cases huv : u = v
          · subst huv; exact hnd.1 hmem
          · dsimp only [st1] at hpu
            rw [setBool_ne st.popped huv] at hpu
            exact hinv.hDisjoint u hpu (by rw [hq]; exact List.mem_cons_of_mem v hmem)
        hClosedPrev := fun u w hw hfe hpw => by
          dsimp only [st1] at hpw
          rw [setBool_ne st.popped hw] at hpw
          exact hinv.hClosedPopped u w hfe hpw
        hEnqueues := hinv.hEnqueues }
    rcases relaxCallers_preserves G v hv_reach (buildRevAdj G v) hcallers st1 hst1_inv with
      ⟨_, _, _, _, hpops_eq, _⟩
    exact hpops_eq

private theorem wlRun_empty_fixed {n : Nat} (revAdj : Fin n → List (Fin n)) (k : Nat)
    (st : WLState n) (hq : st.queue = []) : wlRun revAdj k st = st := by
  induction k with
  | zero => rfl
  | succ m ih =>
    simp only [wlRun, wlStep_pops_empty revAdj st hq]
    exact ih

private theorem wlRun_pops_or_empty {n : Nat} (G : CallGraph n) (k : Nat) (st : WLState n)
    (hinv : WLInv G (buildRevAdj G) st) :
    (wlRun (buildRevAdj G) k st).queue = [] ∨
    (wlRun (buildRevAdj G) k st).pops = st.pops + k := by
  induction k generalizing st with
  | zero => right; simp [wlRun]
  | succ m ih =>
    simp only [wlRun]
    by_cases hq : st.queue = []
    · left
      rw [wlStep_pops_empty _ st hq, wlRun_empty_fixed _ m st hq]
      exact hq
    · have hstep_inv := wlStep_preserves_inv G st hinv
      have hpops := wlStep_pops_nonempty G st hinv hq
      rcases ih (wlStep (buildRevAdj G) st) hstep_inv with hempty | hpops'
      · left; exact hempty
      · right; omega

/-- Theorem 7.5 (Guaranteed Termination in ≤ V Steps, Even on Cyclic Call Graphs):
    After `n` steps of `wlRun`, the FIFO queue is GUARANTEED to be empty (`queue = []`). -/
theorem worklistImpure_terminates {n : Nat} (G : CallGraph n) :
    (worklistImpure G).queue = [] := by
  unfold worklistImpure
  rcases wlRun_pops_or_empty G n (initWorklist G) (initWorklist_inv G) with hempty | hpops
  · exact hempty
  · by_cases hq : (wlRun (buildRevAdj G) n (initWorklist G)).queue = []
    · exact hq
    · cases hql : (wlRun (buildRevAdj G) n (initWorklist G)).queue with
      | nil => exact absurd hql hq
      | cons v rest =>
        have hinv := worklistImpure_inv G
        unfold worklistImpure at hinv
        have hv_mem : v ∈ (wlRun (buildRevAdj G) n (initWorklist G)).queue := by
          rw [hql]; exact List.mem_cons_self
        have hv_notpop : (wlRun (buildRevAdj G) n (initWorklist G)).popped v = false := by
          cases hp : (wlRun (buildRevAdj G) n (initWorklist G)).popped v
          · rfl
          · exact absurd hv_mem (hinv.hDisjoint v hp)
        have hlt := countMarked_lt_of_false _ v hv_notpop
        have hp0 : (initWorklist G).pops = 0 := rfl
        rw [hinv.hPops] at hpops
        omega

/-- Theorem 7.6 (Soundness of Reverse-Edge FIFO Worklist):
    Every vertex marked impure by `worklistImpure G` truly reaches a direct effect. -/
theorem worklistImpure_sound {n : Nat} (G : CallGraph n) (u : Fin n)
    (h : (worklistImpure G).impure u = true) : ImpureReach G u :=
  (worklistImpure_inv G).hSound u h

/-- Theorem 7.7 (Completeness of Reverse-Edge FIFO Worklist):
    Every vertex that transitively reaches a direct effect IS marked impure by
    `worklistImpure G`. -/
theorem worklistImpure_complete {n : Nat} (G : CallGraph n) (u : Fin n)
    (h : ImpureReach G u) : (worklistImpure G).impure u = true := by
  have hinv := worklistImpure_inv G
  have hterm := worklistImpure_terminates G
  have hclosed : IsImpureClosed G (fun x => (worklistImpure G).impure x = true) := by
    refine ⟨hinv.hDirSub, ?_⟩
    intro x v hedge hv
    have hv_pop : (worklistImpure G).popped v = true := by
      rcases (hinv.hPartition v).1 hv with hp | hq
      · exact hp
      · rw [hterm] at hq; cases hq
    exact hinv.hClosedPopped x v hedge hv_pop
  exact impureReach_is_least G _ hclosed u h

/-- Theorem 7.8 (Exact Biconditional Characterization of `worklistImpure`). -/
theorem worklistImpure_iff_reach {n : Nat} (G : CallGraph n) (u : Fin n) :
    (worklistImpure G).impure u = true ↔ ImpureReach G u :=
  ⟨worklistImpure_sound G u, worklistImpure_complete G u⟩

/-- Theorem 7.9 (Exact Equivalence Between O(V+E) FIFO Worklist and Naive O(V*(V+E)) Fixpoint):
    Replacing `prop_impure_s11`'s naive nested loop with `worklistImpure` produces
    BIT-FOR-BIT IDENTICAL impurity sets for EVERY finite call graph `G`! -/
theorem worklistImpure_iff_naive {n : Nat} (G : CallGraph n) (u : Fin n) :
    (worklistImpure G).impure u = true ↔ propImpureNaive G u = true :=
  (worklistImpure_iff_reach G u).trans (propImpureNaive_iff_reach G u).symm

theorem worklistImpure_eq_naive {n : Nat} (G : CallGraph n) (u : Fin n) :
    (worklistImpure G).impure u = propImpureNaive G u := by
  cases hw : (worklistImpure G).impure u <;> cases hn : propImpureNaive G u
  · rfl
  · exact absurd ((worklistImpure_iff_naive G u).2 hn) (by rw [hw]; decide)
  · exact absurd ((worklistImpure_iff_naive G u).1 hw) (by rw [hn]; decide)
  · rfl

/-- Theorem 7.10 (Exact O(V + E) Linear Work Bounds):
    1. `pops ≤ V`      (every vertex is dequeued at most ONCE)
    2. `enqueues ≤ V`  (every vertex is enqueued at most ONCE)
    3. `edgeScans ≤ E` (every reverse edge is scanned at most ONCE)
    4. `pops + edgeScans ≤ V + E` (strict linear total work). -/
theorem worklistImpure_pops_le_V {n : Nat} (G : CallGraph n) :
    (worklistImpure G).pops ≤ n := by
  rw [(worklistImpure_inv G).hPops]
  exact countMarked_le _

theorem worklistImpure_enqueues_le_V {n : Nat} (G : CallGraph n) :
    (worklistImpure G).enqueues ≤ n := by
  rw [(worklistImpure_inv G).hEnqueues]
  exact countMarked_le _

theorem worklistImpure_edgeScans_le_E {n : Nat} (G : CallGraph n) :
    (worklistImpure G).edgeScans ≤ totalFwdEdges G := by
  rw [(worklistImpure_inv G).hEdgeScans, ← totalRevEdges_buildRevAdj G]
  exact sumMarked_le_sumFn _ _

theorem worklistImpure_total_work_linear {n : Nat} (G : CallGraph n) :
    (worklistImpure G).pops + (worklistImpure G).edgeScans ≤ n + totalFwdEdges G :=
  Nat.add_le_add (worklistImpure_pops_le_V G) (worklistImpure_edgeScans_le_E G)

/-! ============================================================================
    SECTION 8: EXPRESSION SCANNER, HIGHER-ORDER LAMBDA RETURN SUMMARIES,
               CROSS-MODULE SUMMARY PROPAGATION & END-TO-END `@pure` GATE
    ============================================================================ -/

/-- S11 expression AST covering direct calls, qualified module calls, method/HOF
    calls, pure/impure builtins, lambdas (including higher-order lambda-returning
    lambdas), local let-bindings, `if` branches, loops with `initial` + primed
    updates `h' = rhs`, and `#push`/`#emit`. -/
inductive S11Expr where
  | lit
  | var        (nm : SymId)
  | opFunc
  | pushEmit   (val : S11Expr)
  | lambda     (params : List SymId) (body : S11Expr)
  | call       (callee : S11Expr) (args : List S11Expr)
  | qualCall   (modAlias : AliasId) (nm : SymId) (args : List S11Expr)
  | methodCall (recv : S11Expr) (mnm : SymId) (cbSlot : Option (Nat × Arity)) (args : List S11Expr)
  | letBind    (nm : SymId) (rhs : S11Expr) (body : S11Expr)
  | ifExpr     (cond thn els : S11Expr)
  | loopExpr   (inits : List (SymId × S11Expr)) (primes : List (SymId × S11Expr))
               (body : S11Expr) (tail : S11Expr)
  deriving Repr

/-- Binds lambda parameters as unknown/impure function values (`bind_lam_params_p`). -/
def bindLamParams (fe : FvEnv) (ps : List SymId) : FvEnv :=
  ps.foldl (fun e p => e.set p impureFv) fe

/-- Result of scanning an S11 expression: `(directImpure, calleeKeys, fnValFx)`. -/
structure ScanRes where
  direct : Bool
  edges  : List CallKey
  fv     : FnValFx
  deriving DecidableEq, Repr

/-- Converts a lambda body's `FnValFx` into a `RetSummary` so higher-order
    functions/lambdas returning a pure lambda preserve purity across calls! -/
def fvToRetSummary (fv : FnValFx) : RetSummary :=
  if fv.isImpure then
    .unknownImpure
  else if fv.refs.isEmpty && fv.names.isEmpty && fv.retSum == .pureNonFn then
    .pureNonFn
  else
    .returnsFn fv.isImpure fv.refs fv.names

mutual
  /-- Structural S11 expression scanner faithful to `static_pure_s11.scan_fx`,
      extended with higher-order pure lambda return summaries and 2-pass
      loop-carried fn-value propagation. -/
  def scanExpr (cx : PureCtx) (fe : FvEnv) (e : S11Expr) : ScanRes :=
    match e with
    | .lit => ⟨false, [], pureFv .pureNonFn⟩
    | .var nm => ⟨false, [], lookupNameFv cx fe nm⟩
    | .opFunc => ⟨false, [], pureFv .pureNonFn⟩
    | .pushEmit val =>
      let r := scanExpr cx fe val
      ⟨true, r.edges, impureFv⟩
    | .lambda params body =>
      let r := scanExpr cx (bindLamParams fe params) body
      ⟨false, [], ⟨r.direct, r.edges, [], fvToRetSummary r.fv⟩⟩
    | .call (.var cn) args =>
      let (acc1, resFv) :=
        match fe.lookup cn with
        | none => (addNameAtArity cx cn (.exact args.length) false [], impureFv)
        | some lfv => (applyFvCall cx lfv (.exact args.length) false [], lfv.resultFv)
      let acc2 := scanCallArgs cx fe args acc1.direct acc1.edges
      ⟨acc2.direct, acc2.edges, resFv⟩
    | .call callee args =>
      let rc := scanExpr cx fe callee
      let acc1 := applyFvCall cx rc.fv (.exact args.length) rc.direct rc.edges
      let acc2 := scanCallArgs cx fe args acc1.direct acc1.edges
      ⟨acc2.direct, acc2.edges, rc.fv.resultFv⟩
    | .qualCall modAlias nm args =>
      let acc1 := addQualAtArity cx modAlias nm args.length false []
      let acc2 := scanCallArgs cx fe args acc1.direct acc1.edges
      ⟨acc2.direct, acc2.edges, impureFv⟩
    | .methodCall recv mnm cbSlot args =>
      let rr := scanExpr cx fe recv
      let acc1 := scanMcMethodsFx cx mnm args.length rr.direct rr.edges
      let acc2 :=
        match cbSlot with
        | none => scanCallArgs cx fe args acc1.direct acc1.edges
        | some (slotIdx, cbArity) =>
          scanHofArgs cx fe args 0 slotIdx cbArity acc1.direct acc1.edges
      ⟨acc2.direct, acc2.edges, impureFv⟩
    | .letBind nm rhs body =>
      let rr := scanExpr cx fe rhs
      let rb := scanExpr cx (fe.set nm rr.fv) body
      ⟨rr.direct || rb.direct, rr.edges ++ rb.edges, rb.fv⟩
    | .ifExpr cond thn els =>
      let rc := scanExpr cx fe cond
      let rt := scanExpr cx fe thn
      let re := scanExpr cx fe els
      ⟨rc.direct || rt.direct || re.direct,
       rc.edges ++ rt.edges ++ re.edges,
       joinFv rt.fv re.fv⟩
    | .loopExpr inits primes body tail =>
      let (accInit, feInit, nms) := scanLoopInits cx fe inits false [] []
      let rb1 := scanExpr cx feInit body
      let (accP1, pf1) := scanLoopPrimes cx feInit primes (accInit.direct || rb1.direct)
        (accInit.edges ++ rb1.edges) []
      let (feUpd, changed) := loopUpdateFenv feInit nms pf1
      let (accFin, feFin) :=
        if changed then
          let rb2 := scanExpr cx feUpd body
          let (accP2, _) := scanLoopPrimes cx feUpd primes (accP1.direct || rb2.direct)
            (accP1.edges ++ rb2.edges) []
          (accP2, feUpd)
        else
          (accP1, feInit)
      let rt := scanExpr cx feFin tail
      ⟨accFin.direct || rt.direct, accFin.edges ++ rt.edges, rt.fv⟩
  termination_by sizeOf e

  def scanCallArgs (cx : PureCtx) (fe : FvEnv)
      (args : List S11Expr) (d0 : Bool) (c0 : List CallKey) : FxAcc :=
    match args with
    | [] => ⟨d0, c0⟩
    | (.var an) :: rest =>
      let acc1 :=
        match fe.lookup an with
        | none =>
          if (cx.builtinKind an).isImpure || an ∈ cx.knownFns then
            addNameAtArity cx an .anyArity d0 c0
          else
            ⟨d0, c0⟩
        | some _ => ⟨d0, c0⟩
      scanCallArgs cx fe rest acc1.direct acc1.edges
    | (.lambda params body) :: rest =>
      let rl := scanExpr cx (bindLamParams fe params) body
      let acc1 := applyFvCall cx ⟨rl.direct, rl.edges, [], fvToRetSummary rl.fv⟩ .anyArity d0 c0
      scanCallArgs cx fe rest acc1.direct acc1.edges
    | arg :: rest =>
      let ra := scanExpr cx fe arg
      scanCallArgs cx fe rest (d0 || ra.direct) (c0 ++ ra.edges)
  termination_by sizeOf args

  def scanHofArgs (cx : PureCtx) (fe : FvEnv)
      (args : List S11Expr) (idx slotIdx : Nat) (cbArity : Arity)
      (d0 : Bool) (c0 : List CallKey) : FxAcc :=
    match args with
    | [] => ⟨d0, c0⟩
    | arg :: rest =>
      let acc1 :=
        if idx == slotIdx then
          let ra := scanExpr cx fe arg
          applyFvCall cx ra.fv (.exact cbArity) (d0 || ra.direct) (c0 ++ ra.edges)
        else
          let ra := scanExpr cx fe arg
          ⟨d0 || ra.direct, c0 ++ ra.edges⟩
      scanHofArgs cx fe rest (idx + 1) slotIdx cbArity acc1.direct acc1.edges
  termination_by sizeOf args

  def scanLoopInits (cx : PureCtx) (fe : FvEnv)
      (inits : List (SymId × S11Expr)) (d0 : Bool) (c0 : List CallKey) (nms : List SymId) :
      FxAcc × FvEnv × List SymId :=
    match inits with
    | [] => (⟨d0, c0⟩, fe, nms)
    | (nm, rhs) :: rest =>
      let r := scanExpr cx fe rhs
      scanLoopInits cx (fe.set nm r.fv) rest (d0 || r.direct) (c0 ++ r.edges) (nms ++ [nm])
  termination_by sizeOf inits

  def scanLoopPrimes (cx : PureCtx) (fe : FvEnv)
      (primes : List (SymId × S11Expr)) (d0 : Bool) (c0 : List CallKey) (pf : FvEnv) :
      FxAcc × FvEnv :=
    match primes with
    | [] => (⟨d0, c0⟩, pf)
    | (nm, rhs) :: rest =>
      let r := scanExpr cx fe rhs
      scanLoopPrimes cx fe rest (d0 || r.direct) (c0 ++ r.edges) (recPrimeFv pf nm r.fv)
  termination_by sizeOf primes
end

/-- Theorem 8.1: `#push`/`#emit` ALWAYS marks `direct = true`. -/
theorem scanExpr_pushEmit_direct (cx : PureCtx) (fe : FvEnv) (e : S11Expr) :
    (scanExpr cx fe (.pushEmit e)).direct = true := by
  simp [scanExpr]

/-- Theorem 8.2: Creating a lambda does not itself execute effects (`direct = false`),
    instead packaging its body's effects and return summary into `FnValFx`. -/
theorem scanExpr_lambda_deferred (cx : PureCtx) (fe : FvEnv) (ps : List SymId) (body : S11Expr) :
    (scanExpr cx fe (.lambda ps body)).direct = false ∧
    (scanExpr cx fe (.lambda ps body)).edges = [] := by
  simp [scanExpr]

/-- Theorem 8.3 (Higher-Order Pure Lambda Return Summary Preservation):
    Binding a pure lambda `h = (a -> lit)` and calling `h(lit)` produces ZERO
    direct impurity and ZERO call-graph edges! -/
theorem scanExpr_pure_lambda_call_pure (cx : PureCtx) (fe : FvEnv) (hNm aNm : SymId) :
    let e := S11Expr.letBind hNm (.lambda [aNm] .lit) (.call (.var hNm) [.lit])
    (scanExpr cx fe e).direct = false ∧ (scanExpr cx fe e).edges = [] := by
  simp [scanExpr, scanCallArgs, bindLamParams, fvToRetSummary, pureFv,
        FvEnv.lookup_set_same, applyFvCall]

/-- Theorem 8.4 (Nested Higher-Order Pure Lambda Factory):
    `let mk = (k -> (a -> lit)); let h = mk(lit); h(lit)` preserves purity through
    `RetSummary.returnsFn` — ZERO direct impurity and ZERO edges! -/
theorem scanExpr_higher_order_factory_pure (cx : PureCtx) (fe : FvEnv)
    (mkNm kNm hNm aNm : SymId) :
    let e := S11Expr.letBind mkNm (.lambda [kNm] (.lambda [aNm] .lit))
               (.letBind hNm (.call (.var mkNm) [.lit])
                 (.call (.var hNm) [.lit]))
    (scanExpr cx fe e).direct = false ∧ (scanExpr cx fe e).edges = [] := by
  simp [scanExpr, scanCallArgs, bindLamParams, fvToRetSummary, pureFv,
        FvEnv.lookup_set_same, applyFvCall, FnValFx.resultFv]

/-- Theorem 8.5 (Impure Lambda Rejection):
    `let h = (a -> push(lit)); h(lit)` ALWAYS flags `direct = true`! -/
theorem scanExpr_impure_lambda_call_rejected (cx : PureCtx) (fe : FvEnv) (hNm aNm : SymId) :
    let e := S11Expr.letBind hNm (.lambda [aNm] (.pushEmit .lit)) (.call (.var hNm) [.lit])
    (scanExpr cx fe e).direct = true := by
  simp [scanExpr, scanCallArgs, bindLamParams, fvToRetSummary, impureFv,
        FvEnv.lookup_set_same, applyFvCall]

/-- Theorem 8.6 (Nested Higher-Order Impure Lambda Factory Rejection):
    `let mk = (k -> (a -> push(lit))); let h = mk(lit); h(lit)` ALWAYS flags `direct = true`! -/
theorem scanExpr_higher_order_factory_impure_rejected (cx : PureCtx) (fe : FvEnv)
    (mkNm kNm hNm aNm : SymId) :
    let e := S11Expr.letBind mkNm (.lambda [kNm] (.lambda [aNm] (.pushEmit .lit)))
               (.letBind hNm (.call (.var mkNm) [.lit])
                 (.call (.var hNm) [.lit]))
    (scanExpr cx fe e).direct = true := by
  simp [scanExpr, scanCallArgs, bindLamParams, fvToRetSummary, impureFv,
        FvEnv.lookup_set_same, applyFvCall, FnValFx.resultFv]

/-! ### Cross-Module Topological Summary Propagation (`static_taint_pure_ws.zed`) -/

/-- Exported `@pure` summary of one checked module (`UnitPureSummary`). -/
structure UnitPureSummary where
  pubFnKnown   : List SymId
  pubFnArities : SymId → List Arity
  pubFnImpure  : List CallKey

/-- Imported cross-module effect metadata (`ImportedPureInfo`). -/
structure ImportedPureInfo where
  impImpure    : List CallKey
  impKnownFns  : List SymId
  impFnArities : SymId → List Arity
  unitAliases  : List AliasId

/-- Exact model of `static_taint_pure_ws.copy_fn_pure` for selective imports
    (`import mod.{src}`). -/
def copyFnPureSelective (imp0 : ImportedPureInfo) (exp : UnitPureSummary)
    (src : SymId) : ImportedPureInfo :=
  if src ∈ exp.pubFnKnown then
    let ars := exp.pubFnArities src
    let newImp := ars.foldl
      (fun im ar =>
        let sk := CallKey.fnArity src ar
        if sk ∈ exp.pubFnImpure then sk :: im else im)
      imp0.impImpure
    { imp0 with
      impImpure    := newImp
      impKnownFns  := src :: imp0.impKnownFns
      impFnArities := fun nm => if nm == src then imp0.impFnArities nm ++ ars else imp0.impFnArities nm }
  else
    imp0

/-- Exact model of qualified whole-module import (`import mod as alias`):
    copies every `(src, ar)` into `CallKey.qualFnArity alias src ar`. -/
def copyFnPureQualified (imp0 : ImportedPureInfo) (exp : UnitPureSummary)
    (modAlias : AliasId) (src : SymId) : ImportedPureInfo :=
  if src ∈ exp.pubFnKnown then
    let ars := exp.pubFnArities src
    let newImp := ars.foldl
      (fun im ar =>
        let sk := CallKey.fnArity src ar
        let dk := CallKey.qualFnArity modAlias src ar
        if sk ∈ exp.pubFnImpure then dk :: im else im)
      imp0.impImpure
    { imp0 with
      impImpure   := newImp
      unitAliases := modAlias :: imp0.unitAliases }
  else
    imp0

private theorem foldl_imp_preserves (p : Arity → Prop) [DecidablePred p] (f : Arity → CallKey)
    (ars : List Arity) (im0 : List CallKey) (k : CallKey) (hk : k ∈ im0) :
    k ∈ ars.foldl (fun im ar => if p ar then f ar :: im else im) im0 := by
  induction ars generalizing im0 with
  | nil => exact hk
  | cons a rest ih =>
    simp only [List.foldl_cons]
    split
    · exact ih (f a :: im0) (List.mem_cons_of_mem _ hk)
    · exact ih im0 hk

private theorem foldl_imp_hits (p : Arity → Prop) [DecidablePred p] (f : Arity → CallKey)
    (ars : List Arity) (im0 : List CallKey) (a : Arity) (ha : a ∈ ars) (hp : p a) :
    f a ∈ ars.foldl (fun im ar => if p ar then f ar :: im else im) im0 := by
  induction ars generalizing im0 with
  | nil => cases ha
  | cons x rest ih =>
    simp only [List.foldl_cons]
    rw [List.mem_cons] at ha
    rcases ha with rfl | htail
    · simp only [hp, ↓reduceIte]
      exact foldl_imp_preserves p f rest (f a :: im0) (f a) List.mem_cons_self
    · split
      · exact ih (f x :: im0) htail
      · exact ih im0 htail

/-- Theorem 8.7 (Selective Cross-Module Impurity Preservation):
    If module `exp` exports an effectful function `src` at arity `ar`, then
    selective import places `CallKey.fnArity src ar` into `impImpure`. -/
theorem copyFnPureSelective_preserves_impure (imp0 : ImportedPureInfo) (exp : UnitPureSummary)
    (src : SymId) (ar : Arity)
    (hkn : src ∈ exp.pubFnKnown)
    (har : ar ∈ exp.pubFnArities src)
    (himp : CallKey.fnArity src ar ∈ exp.pubFnImpure) :
    CallKey.fnArity src ar ∈ (copyFnPureSelective imp0 exp src).impImpure := by
  unfold copyFnPureSelective
  simp only [hkn, ↓reduceIte]
  exact foldl_imp_hits (fun a => CallKey.fnArity src a ∈ exp.pubFnImpure)
    (fun a => CallKey.fnArity src a) (exp.pubFnArities src) imp0.impImpure ar har himp

/-- Theorem 8.8 (Qualified Cross-Module Impurity Preservation):
    If module `exp` exports an effectful function `src` at arity `ar`, then
    qualified import `import mod as alias` places `CallKey.qualFnArity alias src ar`
    into `impImpure`. -/
theorem copyFnPureQualified_preserves_impure (imp0 : ImportedPureInfo) (exp : UnitPureSummary)
    (modAlias : AliasId) (src : SymId) (ar : Arity)
    (hkn : src ∈ exp.pubFnKnown)
    (har : ar ∈ exp.pubFnArities src)
    (himp : CallKey.fnArity src ar ∈ exp.pubFnImpure) :
    CallKey.qualFnArity modAlias src ar ∈
      (copyFnPureQualified imp0 exp modAlias src).impImpure := by
  unfold copyFnPureQualified
  simp only [hkn, ↓reduceIte]
  exact foldl_imp_hits (fun a => CallKey.fnArity src a ∈ exp.pubFnImpure)
    (fun a => CallKey.qualFnArity modAlias src a) (exp.pubFnArities src) imp0.impImpure ar har himp

/-! ### End-to-End `@pure` Gate Verification (`checkPureGate`) -/

/-- Outcome of the S11 `@pure` verification gate (`#ok | CompileErr`). -/
inductive PureGateResult where
  | ok
  | errCapDenied
  deriving DecidableEq, Repr

/-- End-to-end S11 `@pure` gate powered by the O(V + E) reverse-edge FIFO worklist. -/
def checkPureGate {n : Nat} (G : CallGraph n) (isPure : Fin n → Bool) : PureGateResult :=
  let wl := worklistImpure G
  if (List.finRange n).any (fun u => isPure u && wl.impure u) then
    .errCapDenied
  else
    .ok

/-- Reference S11 `@pure` gate powered by the naive quadratic fixed-point loop. -/
def checkPureGateNaive {n : Nat} (G : CallGraph n) (isPure : Fin n → Bool) : PureGateResult :=
  let imp := propImpureNaive G
  if (List.finRange n).any (fun u => isPure u && imp u) then
    .errCapDenied
  else
    .ok

/-- Theorem 8.9 (End-to-End `@pure` Gate Soundness & Completeness):
    `checkPureGate G isPure = .ok` IF AND ONLY IF NO `@pure`-annotated function
    or method can transitively reach any direct effect in call graph `G`. -/
theorem checkPureGate_ok_iff {n : Nat} (G : CallGraph n) (isPure : Fin n → Bool) :
    checkPureGate G isPure = .ok ↔ ∀ u : Fin n, isPure u = true → ¬ ImpureReach G u := by
  unfold checkPureGate
  constructor
  · intro hok u hpure hreach
    have himp : (worklistImpure G).impure u = true := worklistImpure_complete G u hreach
    have hany : (List.finRange n).any (fun x => isPure x && (worklistImpure G).impure x) = true := by
      rw [List.any_eq_true]
      exact ⟨u, List.mem_finRange u, by simp [hpure, himp]⟩
    simp [hany] at hok
  · intro hno
    have hany : (List.finRange n).any (fun x => isPure x && (worklistImpure G).impure x) = false := by
      cases h : (List.finRange n).any (fun x => isPure x && (worklistImpure G).impure x)
      · rfl
      · rw [List.any_eq_true] at h
        rcases h with ⟨u, _, hu⟩
        simp only [Bool.and_eq_true] at hu
        exact absurd (worklistImpure_sound G u hu.2) (hno u hu.1)
    simp [hany]

/-- Theorem 8.10 (Exact End-to-End Parity with Naive Fixpoint Gate):
    `checkPureGate` and `checkPureGateNaive` return the EXACT same result on
    EVERY call graph `G` and EVERY `@pure` annotation mask `isPure`. -/
theorem checkPureGate_eq_naive {n : Nat} (G : CallGraph n) (isPure : Fin n → Bool) :
    checkPureGate G isPure = checkPureGateNaive G isPure := by
  unfold checkPureGate checkPureGateNaive
  have heq : (List.finRange n).any (fun u => isPure u && (worklistImpure G).impure u) =
             (List.finRange n).any (fun u => isPure u && propImpureNaive G u) := by
    have hfun : (fun u => isPure u && (worklistImpure G).impure u) =
                (fun u => isPure u && propImpureNaive G u) := by
      funext u
      rw [worklistImpure_eq_naive G u]
    rw [hfun]
  dsimp only
  rw [heq]

/-! ============================================================================
    SECTION 9: ADVERSARIAL COUNTEREXAMPLE REFUTATIONS (CE1–CE8) &
               POSITIVE WITNESS SUITE
    ============================================================================ -/

namespace Witnesses

/-- Helper symbol IDs for concrete witnesses. -/
private def symW     : SymId := 1   -- imported effectful fn `w`
private def symOkP   : SymId := 2   -- imported pure fn `ok_p`
private def symOv    : SymId := 3   -- overloaded fn `ov` (arity 1 pure, arity 2 impure)
private def symInc   : SymId := 4   -- local pure fn `inc`
private def symH     : SymId := 5   -- local fn-value variable `h`
private def symA     : SymId := 6   -- lambda parameter `a`
private def symMk    : SymId := 7   -- higher-order factory `mk`
private def symK     : SymId := 8   -- factory parameter `k`
private def symPrint : SymId := 9   -- impure builtin `print`
private def symMin   : SymId := 10  -- pure op builtin `min`
private def modM     : AliasId := 100

private def baseBuiltin : SymId → BuiltinKind
  | 9  => .impureBuiltin
  | 10 => .pureOpBuiltin
  | _  => .nonBuiltin

/-- CE1 (Imported Effectful Function):
    `io_mod` exports `w(x)` (impure, arity 1) and `ok_p(x)` (pure, arity 1).
    `@pure f(x) = w(x)` MUST be rejected (`direct = true`), while
    `@pure g(x) = ok_p(x)` MUST be accepted (`direct = false, edges = []`). -/
private def cxImported : PureCtx :=
  { knownFns    := [symW, symOkP]
    allKeys     := []
    fnArities   := fun nm => if nm == symW || nm == symOkP then [1] else []
    impImpure   := [CallKey.fnArity symW 1, CallKey.qualFnArity modM symW 1]
    mbn         := fun _ => []
    unitAliases := [modM]
    builtinKind := baseBuiltin }

theorem ce1_imported_effectful_rejected :
    (scanExpr cxImported [] (.call (.var symW) [.lit])).direct = true := by
  simp [scanExpr, scanCallArgs, FvEnv.lookup, addNameAtArity, cxImported,
        symW, baseBuiltin, BuiltinKind.isImpure]

theorem ce1_imported_pure_accepted :
    (scanExpr cxImported [] (.call (.var symOkP) [.lit])).direct = false := by
  simp [scanExpr, scanCallArgs, FvEnv.lookup, addNameAtArity, expandAllArities,
        cxImported, symW, symOkP, baseBuiltin, BuiltinKind.isImpure]

/-- CE2 (Qualified Module Effectful Call `m.w(x)`):
    Calling `m.w(x)` via `qualCall` hits `CallKey.qualFnArity modM symW 1 ∈ impImpure`. -/
theorem ce2_qualified_effectful_rejected :
    (scanExpr cxImported [] (.qualCall modM symW [.lit])).direct = true := by
  simp [scanExpr, scanCallArgs, addQualAtArity, cxImported, modM, symW]

/-- CE3 (Overloaded Arity Isolation & Any-Arity Callback Union):
    `ov(x)` (arity 1) is pure, `ov(x, y)` (arity 2) is impure.
    - Calling `ov(x)` at arity 1 emits ONLY `fnArity symOv 1` (pure!).
    - Calling `ov(x, 1)` at arity 2 emits `fnArity symOv 2` (impure!).
    - Passing `ov` as an any-arity callback (`ar = -1`) covers BOTH arities
      and therefore flags impurity! -/
private def cxOverload : PureCtx :=
  { knownFns    := [symOv]
    allKeys     := [CallKey.fnArity symOv 1, CallKey.fnArity symOv 2]
    fnArities   := fun nm => if nm == symOv then [1, 2] else []
    impImpure   := []
    mbn         := fun _ => []
    unitAliases := []
    builtinKind := baseBuiltin }

theorem ce3_overload_arity1_isolated :
    addNameAtArity cxOverload symOv (.exact 1) false [] =
      ⟨false, [CallKey.fnArity symOv 1]⟩ := by
  decide

theorem ce3_overload_arity2_isolated :
    addNameAtArity cxOverload symOv (.exact 2) false [] =
      ⟨false, [CallKey.fnArity symOv 2]⟩ := by
  decide

theorem ce3_overload_anyArity_covers_both :
    addNameAtArity cxOverload symOv .anyArity false [] =
      ⟨false, [CallKey.fnArity symOv 1, CallKey.fnArity symOv 2]⟩ := by
  decide

/-- CE4 (Loop-Carried Fn-Value Mutation):
    `loop { initial h = inc; h' = w; h(x) }` — Pass 1 sees `h = inc` (pure),
    records `h' = w` into `pf`, `loopUpdateFenv` joins `inc ⊔ w`, and Pass 2
    sees `w` and marks `direct = true`! -/
private def cxLoop : PureCtx :=
  { knownFns    := [symW, symInc]
    allKeys     := [CallKey.fnArity symInc 1]
    fnArities   := fun nm => if nm == symW || nm == symInc then [1] else []
    impImpure   := [CallKey.fnArity symW 1]
    mbn         := fun _ => []
    unitAliases := []
    builtinKind := baseBuiltin }

theorem ce4_loop_carried_mutation_caught :
    let lp := S11Expr.loopExpr
      [(symH, .var symInc)]
      [(symH, .var symW)]
      (.call (.var symH) [.lit])
      .lit
    (scanExpr cxLoop [] lp).direct = true := by
  simp [scanExpr, scanLoopInits, scanLoopPrimes, scanCallArgs, lookupNameFv,
        FvEnv.lookup, FvEnv.set, recPrimeFv, loopUpdateFenv, joinFv, RetSummary.join,
        applyFvCall, addNameAtArity, cxLoop, symH, symInc, symW,
        baseBuiltin, BuiltinKind.isImpure]

theorem ce4_loop_pure_lambda_accepted :
    let lp := S11Expr.loopExpr
      [(symH, .lambda [symA] .lit)]
      []
      (.call (.var symH) [.lit])
      .lit
    (scanExpr cxLoop [] lp).direct = false ∧ (scanExpr cxLoop [] lp).edges = [] := by
  simp [scanExpr, scanLoopInits, scanLoopPrimes, scanCallArgs, bindLamParams,
        fvToRetSummary, pureFv, FvEnv.lookup, FvEnv.set, loopUpdateFenv, applyFvCall]

/-- CE5 (Pure Builtin vs. Impure Builtin):
    `min` resolves to `pureFv` and is accepted in `@pure`;
    `print` resolves to `impureFv` and is rejected in `@pure`. -/
theorem ce5_pure_builtin_accepted :
    lookupNameFv cxImported [] symMin = pureFv .pureNonFn ∧
    (scanExpr cxImported [] (.call (.var symMin) [.lit, .lit])).direct = false := by
  refine ⟨by decide, ?_⟩
  simp [scanExpr, scanCallArgs, FvEnv.lookup, addNameAtArity, cxImported,
        symMin, symW, symOkP, baseBuiltin, BuiltinKind.isImpure]

theorem ce5_impure_builtin_rejected :
    lookupNameFv cxImported [] symPrint = impureFv ∧
    (scanExpr cxImported [] (.call (.var symPrint) [.lit])).direct = true := by
  refine ⟨by decide, ?_⟩
  simp [scanExpr, scanCallArgs, FvEnv.lookup, addNameAtArity, cxImported,
        symPrint, baseBuiltin, BuiltinKind.isImpure]

/-- CE6 (Higher-Order Pure Lambda Return Summary):
    `mk = (k -> (a -> lit)); h = mk(lit); h(lit)` is accepted as pure,
    while `mk = (k -> (a -> push(lit))); h = mk(lit); h(lit)` is rejected. -/
theorem ce6_higher_order_pure_lambda_accepted :
    let e := S11Expr.letBind symMk (.lambda [symK] (.lambda [symA] .lit))
               (.letBind symH (.call (.var symMk) [.lit])
                 (.call (.var symH) [.lit]))
    (scanExpr cxImported [] e).direct = false ∧ (scanExpr cxImported [] e).edges = [] :=
  scanExpr_higher_order_factory_pure cxImported [] symMk symK symH symA

theorem ce6_higher_order_impure_lambda_rejected :
    let e := S11Expr.letBind symMk (.lambda [symK] (.lambda [symA] (.pushEmit .lit)))
               (.letBind symH (.call (.var symMk) [.lit])
                 (.call (.var symH) [.lit]))
    (scanExpr cxImported [] e).direct = true :=
  scanExpr_higher_order_factory_impure_rejected cxImported [] symMk symK symH symA

/-- CE7 (Cyclic Call Graph — Mutual Recursion):
    4 vertices:
      - 0 ↔ 1 (impure cycle: 0 calls 1, 1 calls 0 and 1 is directly impure)
      - 2 ↔ 3 (pure cycle: 2 calls 3, 3 calls 2, neither directly impure)
    `worklistImpure` terminates cleanly in 2 pops, marks {0, 1} impure,
    leaves {2, 3} pure, and matches `propImpureNaive`! -/
private def graphCycle : CallGraph 4 :=
  { fwdEdges := fun u =>
      match u.val with
      | 0 => [⟨1, by omega⟩]
      | 1 => [⟨0, by omega⟩]
      | 2 => [⟨3, by omega⟩]
      | _ => [⟨2, by omega⟩]
    directImpure := fun u => u.val == 1 }

theorem ce7_cycle_worklist_exact :
    (worklistImpure graphCycle).impure ⟨0, by omega⟩ = true ∧
    (worklistImpure graphCycle).impure ⟨1, by omega⟩ = true ∧
    (worklistImpure graphCycle).impure ⟨2, by omega⟩ = false ∧
    (worklistImpure graphCycle).impure ⟨3, by omega⟩ = false ∧
    (worklistImpure graphCycle).queue = [] ∧
    (worklistImpure graphCycle).pops = 2 ∧
    (worklistImpure graphCycle).edgeScans = 2 := by
  decide

theorem ce7_cycle_gate_accepts_pure_rejects_impure :
    checkPureGate graphCycle (fun u => u.val == 2) = .ok ∧
    checkPureGate graphCycle (fun u => u.val == 0) = .errCapDenied := by
  decide

/-- CE8 (6-Node Deep Chain — Exact Linear O(V + E) Work Bound):
    Chain `0 → 1 → 2 → 3 → 4 → 5` where only `5` is directly impure.
    `worklistImpure` marks all 6 vertices with EXACTLY `pops = 6 = V`,
    `enqueues = 6 = V`, and `edgeScans = 5 = E` (strictly linear!). -/
private def graphChain6 : CallGraph 6 :=
  { fwdEdges := fun u =>
      match u.val with
      | 0 => [⟨1, by omega⟩]
      | 1 => [⟨2, by omega⟩]
      | 2 => [⟨3, by omega⟩]
      | 3 => [⟨4, by omega⟩]
      | 4 => [⟨5, by omega⟩]
      | _ => []
    directImpure := fun u => u.val == 5 }

theorem ce8_chain6_exact_linear_work :
    (worklistImpure graphChain6).impure ⟨0, by omega⟩ = true ∧
    (worklistImpure graphChain6).queue = [] ∧
    (worklistImpure graphChain6).pops = 6 ∧
    (worklistImpure graphChain6).enqueues = 6 ∧
    (worklistImpure graphChain6).edgeScans = 5 ∧
    totalFwdEdges graphChain6 = 5 := by
  decide

end Witnesses

end ZedVerify.Stage1S11PureCallGraphLinearWorklistSound
