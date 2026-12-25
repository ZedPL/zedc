/-
  Stage1S11S23PureTaintContainerSound.lean — Zero-trust Lean 4.36.0 soundness proof
  for CLAUDE_AUDIT S11 & S23 in `zed/selfhost/stage1_driver`:

  - S11 (`@pure` transitive effect-freedom & implicit-flow / secret-return taint):
    1. Transitive `@pure` effect closure (`static_taint_pure_ext.zed`: `scan_call_fx`,
       `scan_mc_fx`, `scan_fx_s11`, `prop_impure`, `check_pure_graph_s11`) across direct
       calls, UFCS method calls (`x.g()`), higher-order callbacks (`.map`, `.foldl`,
       `.where`, `.reduce`, `.scan`), inline lambdas, `#push`/`#emit`, foreigns, and
       unknown function-value parameters.
    2. Branch-condition secret taint join across `if` and `match` (including arm guards
       and scrutinee pattern bindings) in `static_ext.zed` (`infer_compound_facets`) and
       secret-return enforcement (`E_TAINT_RETURN_VIOLATION`) without `declassify` /
       `without secret` / `@declassify` / `taint(#secret)` return type.

  - S23 (`@cryptosafe` secret element tracking across containers, structs, HOFs, and returns):
    3. Secret element taint preservation through struct field arrays (`h.key[i]` via
       `sfield_taint_scan` / `struct_field_secret_kind`), `.push`, `.map`, `.foldl`,
       and `@cryptosafe` helper functions returning unbounded plain `int` derived from
       a secret parameter without explicit declassification (`is_cs_int_secret_call`).
    4. IR-level `secret_arr_vregs` fixpoint propagation (`lower_field.zed`:
       `propagate_sec_sets`, `arr_rt_secret_kind`, `mark_secret_arr_lit`,
       `finish_struct_field_load`, `mark_struct_field_secret`) and `@cryptosafe` sink
       rejection (`E_CRYPTOSAFE_SECRET_BRANCH`, `E_CRYPTOSAFE_SECRET_INDEX`,
       `E_CRYPTOSAFE_SECRET_LOOP`), plus two-execution non-interference.

  Standalone zero-trust Lean 4.36.0 proof (zero imports, zero sorry/admit/axiom/unsafe/
  opaque/partial/noncomputable/native_decide/implemented_by/extern/run_elab/run_meta/elab/
  initialize/#eval).
-/

namespace ZedVerify.Stage1S11S23PureTaintContainerSound

/-! ============================================================================
    PART 1: TAINT LATTICE & JOIN ALGEBRA (`static_taint_pure_ext2.join_taint`)
    ============================================================================ -/

/-- Security/taint facet lattice matching Stage 1 (`""`, non-secret taint, `"secret"`). -/
inductive Taint where
  | clean   : Taint
  | tainted : Taint
  | secret  : Taint
  deriving DecidableEq, Repr

/-- Lattice ordering: `clean ≤ tainted ≤ secret`. -/
def Taint.rank : Taint → Nat
  | .clean   => 0
  | .tainted => 1
  | .secret  => 2

def Taint.le (a b : Taint) : Prop :=
  a.rank ≤ b.rank

instance : LE Taint where
  le := Taint.le

instance (a b : Taint) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.rank ≤ b.rank))

/-- Exact model of `static_taint_pure_ext2.join_taint`: prioritizes `secret` over
    non-secret taint, and non-secret taint over `clean`. -/
def Taint.join (t1 t2 : Taint) : Taint :=
  match t1, t2 with
  | .secret, _     => .secret
  | _, .secret     => .secret
  | .tainted, _    => .tainted
  | _, .tainted    => .tainted
  | .clean, .clean => .clean

theorem taint_le_refl (t : Taint) : t ≤ t := by
  cases t <;> decide

theorem taint_le_trans {a b c : Taint} (hab : a ≤ b) (hbc : b ≤ c) : a ≤ c :=
  Nat.le_trans hab hbc

theorem taint_le_antisymm {a b : Taint} (hab : a ≤ b) (hba : b ≤ a) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert hab hba; decide)

theorem taint_join_comm (a b : Taint) : Taint.join a b = Taint.join b a := by
  cases a <;> cases b <;> rfl

theorem taint_join_assoc (a b c : Taint) :
    Taint.join (Taint.join a b) c = Taint.join a (Taint.join b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem taint_join_idem (a : Taint) : Taint.join a a = a := by
  cases a <;> rfl

theorem taint_join_clean_left (a : Taint) : Taint.join .clean a = a := by
  cases a <;> rfl

theorem taint_join_clean_right (a : Taint) : Taint.join a .clean = a := by
  cases a <;> rfl

theorem taint_join_secret_left (a : Taint) : Taint.join .secret a = .secret := by
  cases a <;> rfl

theorem taint_join_secret_right (a : Taint) : Taint.join a .secret = .secret := by
  cases a <;> rfl

theorem taint_join_eq_secret_iff (a b : Taint) :
    Taint.join a b = .secret ↔ a = .secret ∨ b = .secret := by
  cases a <;> cases b <;> simp [Taint.join]

theorem taint_join_eq_clean_iff (a b : Taint) :
    Taint.join a b = .clean ↔ a = .clean ∧ b = .clean := by
  cases a <;> cases b <;> simp [Taint.join]

theorem taint_le_join_left (a b : Taint) : a ≤ Taint.join a b := by
  cases a <;> cases b <;> decide

theorem taint_le_join_right (a b : Taint) : b ≤ Taint.join a b := by
  cases a <;> cases b <;> decide

theorem taint_join_lub {a b c : Taint} (ha : a ≤ c) (hb : b ≤ c) : Taint.join a b ≤ c := by
  cases a <;> cases b <;> cases c <;> revert ha hb <;> decide

theorem taint_join_mono {a1 a2 b1 b2 : Taint} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    Taint.join a1 b1 ≤ Taint.join a2 b2 :=
  taint_join_lub (taint_le_trans ha (taint_le_join_left a2 b2))
                 (taint_le_trans hb (taint_le_join_right a2 b2))

/-- Fold-join over a list of taint labels (models `list_taint` in `static_ext.zed`). -/
def joinTaintList : List Taint → Taint
  | []      => .clean
  | t :: ts => Taint.join t (joinTaintList ts)

theorem joinTaintList_mem_secret {ts : List Taint} {t : Taint}
    (hmem : t ∈ ts) (hsec : t = .secret) : joinTaintList ts = .secret := by
  induction ts with
  | nil => cases hmem
  | cons hd tl ih =>
    cases hmem with
    | head =>
      subst hsec
      exact taint_join_secret_left _
    | tail _ htl =>
      rw [joinTaintList, ih htl, taint_join_secret_right]

theorem joinTaintList_clean_forall {ts : List Taint}
    (h : joinTaintList ts = .clean) : ∀ t ∈ ts, t = .clean := by
  induction ts with
  | nil =>
    intro t ht
    cases ht
  | cons hd tl ih =>
    simp [joinTaintList, taint_join_eq_clean_iff] at h
    intro t ht
    cases ht with
    | head => exact h.1
    | tail _ htl => exact ih h.2 t htl

/-! ============================================================================
    PART 2: S11 `@pure` TRANSITIVE EFFECT-FREEDOM (UFCS METHODS & HOF CALLBACKS)
    ============================================================================ -/

/-- Node identifier in the Stage 1 `@pure` call graph (top-level function or `Type.method`). -/
abbrev NodeId := Nat

/-- Higher-order collection methods whose callback argument is scanned by `scan_mc_fx`. -/
inductive HofKind where
  | map     : HofKind
  | foldl   : HofKind
  | filter  : HofKind
  | reduce  : HofKind
  | scan    : HofKind
  deriving DecidableEq, Repr

/-- Classification of a callback expression passed to a HOF method (models `scan_mc_fx`). -/
inductive CallbackSpec where
  | knownFn        : NodeId → CallbackSpec
  | pureOp         : CallbackSpec
  | impureBuiltin  : CallbackSpec
  | unknownFnParam : CallbackSpec
  | inlineLambda   : Bool → List NodeId → CallbackSpec
  deriving DecidableEq, Repr

/-- Summary of a function/method body produced by `scan_fx_s11` (direct impurity +
    outgoing call edges across direct calls, UFCS method dispatch, and HOF callbacks). -/
inductive PureExpr where
  | pureLeaf      : PureExpr
  | impureBuiltin : PureExpr
  | pushOrEmit    : PureExpr
  | callUnknown   : PureExpr
  | directCall    : NodeId → List NodeId → PureExpr
  | ufcsMethod    : List NodeId → PureExpr
  | hofCall       : HofKind → CallbackSpec → PureExpr
  | seq           : PureExpr → PureExpr → PureExpr
  deriving DecidableEq, Repr

/-- Direct impurity scanner matching `scan_call_fx`, `scan_mc_fx`, and `scan_fx_s11`. -/
def scanDirectImpure : PureExpr → Bool
  | .pureLeaf       => false
  | .impureBuiltin  => true
  | .pushOrEmit     => true
  | .callUnknown    => true
  | .directCall _ _ => false
  | .ufcsMethod _   => false
  | .hofCall _ cb   =>
    match cb with
    | .knownFn _        => false
    | .pureOp           => false
    | .impureBuiltin    => true
    | .unknownFnParam   => true
    | .inlineLambda d _ => d
  | .seq e1 e2      => scanDirectImpure e1 || scanDirectImpure e2

/-- Outgoing call-graph edges extracted by `scan_fx_s11` (direct callees, function-ref
    arguments, UFCS candidate methods from `mbn`, and HOF callbacks). -/
def scanCallEdges : PureExpr → List NodeId
  | .pureLeaf           => []
  | .impureBuiltin      => []
  | .pushOrEmit         => []
  | .callUnknown        => []
  | .directCall fn args => fn :: args
  | .ufcsMethod cands   => cands
  | .hofCall _ cb       =>
    match cb with
    | .knownFn fn        => [fn]
    | .pureOp            => []
    | .impureBuiltin     => []
    | .unknownFnParam    => []
    | .inlineLambda _ cs => cs
  | .seq e1 e2          => scanCallEdges e1 ++ scanCallEdges e2

/-- Declaration entry in a Stage 1 module for `@pure` graph checking. -/
structure PureDecl where
  id        : NodeId
  isPure    : Bool
  isForeign : Bool
  body      : PureExpr
  deriving DecidableEq, Repr

/-- A module's call graph built by `check_pure_graph_s11`. -/
structure PureGraph where
  decls : List PureDecl
  deriving DecidableEq, Repr

/-- Direct impurity predicate on a declaration: body is directly impure, or
    declaration is `@foreign` without `@pure`. -/
def declDirectImpure (d : PureDecl) : Bool :=
  scanDirectImpure d.body || (!d.isPure && d.isForeign)

/-- Lookup declaration by `NodeId`. -/
def PureGraph.findDecl (g : PureGraph) (id : NodeId) : Option PureDecl :=
  g.decls.find? (fun d => d.id == id)

/-- Direct impurity of a node in `g`. -/
def PureGraph.isDirectImpure (g : PureGraph) (id : NodeId) : Bool :=
  match g.findDecl id with
  | some d => declDirectImpure d
  | none   => false

/-- Outgoing edges of a node in `g`. -/
def PureGraph.edgesOf (g : PureGraph) (id : NodeId) : List NodeId :=
  match g.findDecl id with
  | some d => scanCallEdges d.body
  | none   => []

/-- Reflexive-transitive reachability in the unified S11 call graph (direct + UFCS + HOF). -/
inductive Reachable (g : PureGraph) : NodeId → NodeId → Prop where
  | refl (u : NodeId) : Reachable g u u
  | step {u v w : NodeId} (he : v ∈ g.edgesOf u) (hr : Reachable g v w) : Reachable g u w

/-- Bounded-step reachability for fixpoint induction. -/
inductive ReachableIn (g : PureGraph) : Nat → NodeId → NodeId → Prop where
  | zero (u : NodeId) : ReachableIn g 0 u u
  | succ {n : Nat} {u v w : NodeId} (he : v ∈ g.edgesOf u) (hr : ReachableIn g n v w) :
      ReachableIn g (n + 1) u w

theorem reachable_iff_reachableIn (g : PureGraph) (u w : NodeId) :
    Reachable g u w ↔ ∃ n, ReachableIn g n u w := by
  constructor
  · intro h
    induction h with
    | refl x => exact ⟨0, .zero x⟩
    | step he _ ih =>
      rcases ih with ⟨n, hn⟩
      exact ⟨n + 1, .succ he hn⟩
  · intro ⟨n, hn⟩
    induction hn with
    | zero x => exact .refl x
    | succ he _ ih => exact .step he ih

/-- One pass of `prop_impure`: marks `u` impure if already marked or any callee in
    `g.edgesOf u` is marked. -/
def propImpureStep (g : PureGraph) (marked : NodeId → Bool) : NodeId → Bool :=
  fun u => marked u || (g.edgesOf u).any marked

/-- `k`-step fixpoint iteration of `prop_impure` starting from `g.isDirectImpure`. -/
def propImpureIter (g : PureGraph) : Nat → NodeId → Bool
  | 0     => g.isDirectImpure
  | k + 1 => propImpureStep g (propImpureIter g k)

theorem propImpureStep_mono (g : PureGraph) {m1 m2 : NodeId → Bool}
    (hle : ∀ u, m1 u = true → m2 u = true) (u : NodeId) :
    propImpureStep g m1 u = true → propImpureStep g m2 u = true := by
  intro h
  simp [propImpureStep, Bool.or_eq_true, List.any_eq_true] at h ⊢
  rcases h with h1 | ⟨v, hv, hm⟩
  · exact Or.inl (hle u h1)
  · exact Or.inr ⟨v, hv, hle v hm⟩

theorem propImpureIter_mono_step (g : PureGraph) (k : Nat) (u : NodeId)
    (h : propImpureIter g k u = true) : propImpureIter g (k + 1) u = true := by
  simp [propImpureIter, propImpureStep, h]

theorem propImpureIter_mono (g : PureGraph) {k1 k2 : Nat} (hle : k1 ≤ k2) (u : NodeId)
    (h : propImpureIter g k1 u = true) : propImpureIter g k2 u = true := by
  induction hle with
  | refl => exact h
  | step _ ih => exact propImpureIter_mono_step g _ u ih

/-- Any node reaching a directly-impure node in `n` steps is marked by `propImpureIter g n`. -/
theorem propImpureIter_complete_steps (g : PureGraph) :
    ∀ n u w, ReachableIn g n u w → g.isDirectImpure w = true →
      propImpureIter g n u = true := by
  intro n
  induction n with
  | zero =>
    intro u w hr hd
    cases hr
    exact hd
  | succ k ih =>
    intro u w hr hd
    cases hr with
    | succ he hr' =>
      have hv : propImpureIter g k _ = true := ih _ w hr' hd
      simp [propImpureIter, propImpureStep, Bool.or_eq_true, List.any_eq_true]
      exact Or.inr ⟨_, he, hv⟩

/-- Static S11 `@pure` graph check: holds iff `imp` is a post-fixpoint containing all
    direct-impure nodes and no `@pure` declaration is in `imp`. -/
structure PureGraphChecked (g : PureGraph) (imp : NodeId → Bool) : Prop where
  contains_direct : ∀ u, g.isDirectImpure u = true → imp u = true
  edge_closed     : ∀ u v, v ∈ g.edgesOf u → imp v = true → imp u = true
  pure_disjoint   : ∀ d, d ∈ g.decls → d.isPure = true → imp d.id = false

theorem pureGraphChecked_backward_closed {g : PureGraph} {imp : NodeId → Bool}
    (hc : PureGraphChecked g imp) {u w : NodeId} (hr : Reachable g u w)
    (hw : imp w = true) : imp u = true := by
  induction hr with
  | refl => exact hw
  | step he _ ih => exact hc.edge_closed _ _ he (ih hw)

/-- Main S11 `@pure` soundness theorem: in a `PureGraphChecked` module, NO `@pure`
    declaration can transitively reach ANY directly-impure node (via direct calls,
    UFCS methods, `.map`/`.foldl` callbacks, lambdas, or foreigns). -/
theorem pure_graph_no_reachable_effect {g : PureGraph} {imp : NodeId → Bool}
    (hc : PureGraphChecked g imp) {d : PureDecl} (hd : d ∈ g.decls)
    (hp : d.isPure = true) {w : NodeId} (hr : Reachable g d.id w) :
    g.isDirectImpure w = false := by
  cases hdir : g.isDirectImpure w with
  | false => rfl
  | true =>
    have hw : imp w = true := hc.contains_direct w hdir
    have hu : imp d.id = true := pureGraphChecked_backward_closed hc hr hw
    have hf : imp d.id = false := hc.pure_disjoint d hd hp
    rw [hu] at hf
    cases hf

/-- Concrete operational effect relation: `CanPerformEffect g u` holds if executing `u`
    can trigger an observable side effect in 0 or more call steps (direct, UFCS, or HOF). -/
inductive CanPerformEffect (g : PureGraph) : NodeId → Prop where
  | direct {u : NodeId} (hd : g.isDirectImpure u = true) : CanPerformEffect g u
  | viaEdge {u v : NodeId} (he : v ∈ g.edgesOf u) (hv : CanPerformEffect g v) :
      CanPerformEffect g u

theorem canPerformEffect_iff_reachable_direct (g : PureGraph) (u : NodeId) :
    CanPerformEffect g u ↔ ∃ w, Reachable g u w ∧ g.isDirectImpure w = true := by
  constructor
  · intro h
    induction h with
    | direct hd => exact ⟨_, .refl _, hd⟩
    | viaEdge he _ ih =>
      rcases ih with ⟨w, hr, hd⟩
      exact ⟨w, .step he hr, hd⟩
  · intro ⟨w, hr, hd⟩
    induction hr with
    | refl => exact .direct hd
    | step he _ ih => exact .viaEdge he (ih hd)

/-- Operational S11 soundness: a `@pure`-checked declaration can NEVER perform an
    observable effect during execution. -/
theorem pure_checked_never_performs_effect {g : PureGraph} {imp : NodeId → Bool}
    (hc : PureGraphChecked g imp) {d : PureDecl} (hd : d ∈ g.decls)
    (hp : d.isPure = true) : ¬ CanPerformEffect g d.id := by
  intro heff
  rw [canPerformEffect_iff_reachable_direct] at heff
  rcases heff with ⟨w, hr, hdir⟩
  have hfalse := pure_graph_no_reachable_effect hc hd hp hr
  rw [hdir] at hfalse
  cases hfalse

/-- Specific S11 UFCS method corollary: if a `@pure` function calls a UFCS method
    whose candidate set includes `m`, then `m` cannot perform any effect. -/
theorem pure_ufcs_method_effect_free {g : PureGraph} {imp : NodeId → Bool}
    (hc : PureGraphChecked g imp) {d : PureDecl} (hd : d ∈ g.decls)
    (hp : d.isPure = true) {m : NodeId} (hm : m ∈ g.edgesOf d.id) :
    ¬ CanPerformEffect g m := by
  intro heff
  exact pure_checked_never_performs_effect hc hd hp (.viaEdge hm heff)

/-- Specific S11 `.map`/`.foldl` callback corollary: a `@pure` function invoking a HOF
    callback `cb` cannot pass an impure builtin, an unknown fn-param, or an effectful
    named function. -/
theorem pure_hof_callback_sound {g : PureGraph} {imp : NodeId → Bool}
    (hc : PureGraphChecked g imp) {d : PureDecl} (hd : d ∈ g.decls)
    (hfind : g.findDecl d.id = some d) (hp : d.isPure = true)
    {hk : HofKind} {cb : CallbackSpec} (hbody : d.body = .hofCall hk cb) :
    cb ≠ .impureBuiltin ∧ cb ≠ .unknownFnParam ∧
      (∀ fn, cb = .knownFn fn → ¬ CanPerformEffect g fn) := by
  have hnotdir : g.isDirectImpure d.id = false :=
    pure_graph_no_reachable_effect hc hd hp (.refl d.id)
  refine ⟨?_, ?_, ?_⟩
  · intro hbi
    subst hbi
    simp [PureGraph.isDirectImpure, hfind, declDirectImpure, hbody, scanDirectImpure] at hnotdir
  · intro hunk
    subst hunk
    simp [PureGraph.isDirectImpure, hfind, declDirectImpure, hbody, scanDirectImpure] at hnotdir
  · intro fn hfn heff
    subst hfn
    have hedge : fn ∈ g.edgesOf d.id := by
      simp [PureGraph.edgesOf, hfind, hbody, scanCallEdges]
    exact pure_checked_never_performs_effect hc hd hp (.viaEdge hedge heff)

/-! ### Negative Controls for S11 `@pure` -/

/-- Naive checker that only inspects `.directCall` edges (ignoring UFCS methods and HOFs). -/
def naiveDirectOnlyEdges : PureExpr → List NodeId
  | .directCall fn _ => [fn]
  | .seq e1 e2       => naiveDirectOnlyEdges e1 ++ naiveDirectOnlyEdges e2
  | _                => []

/-- Negative control 1 (S11): naive direct-only checker misses `@pure f(x: Printer) = x.g()`
    where `Printer.g()` calls `println`, whereas S11 catches it in 1 iteration. -/
theorem s11_neg_control_ufcs_method_caught :
    let dPrinterG : PureDecl := ⟨1, false, false, .impureBuiltin⟩
    let dPureF    : PureDecl := ⟨0, true,  false, .ufcsMethod [1]⟩
    let g : PureGraph := ⟨[dPureF, dPrinterG]⟩
    naiveDirectOnlyEdges dPureF.body = [] ∧
    propImpureIter g 1 0 = true := by
  decide

/-- Negative control 2 (S11): naive direct-only checker misses `@pure f(xs) = xs.map(g)`
    and `xs.foldl(0, g)` where `g` calls `println`, whereas S11 catches both. -/
theorem s11_neg_control_hof_map_foldl_caught :
    let dImpureG : PureDecl := ⟨1, false, false, .impureBuiltin⟩
    let dPureMap : PureDecl := ⟨0, true,  false, .hofCall .map (.knownFn 1)⟩
    let dPureFld : PureDecl := ⟨2, true,  false, .hofCall .foldl (.knownFn 1)⟩
    let g : PureGraph := ⟨[dPureMap, dImpureG, dPureFld]⟩
    naiveDirectOnlyEdges dPureMap.body = [] ∧
    naiveDirectOnlyEdges dPureFld.body = [] ∧
    propImpureIter g 1 0 = true ∧
    propImpureIter g 1 2 = true := by
  decide

/-- Negative control 3 (S11): `@pure f(xs, cb) = xs.map(cb)` with an unknown function
    parameter `cb` is immediately flagged directly impure by S11. -/
theorem s11_neg_control_unknown_cb_param_caught :
    let dPureParam : PureDecl := ⟨0, true, false, .hofCall .map .unknownFnParam⟩
    let g : PureGraph := ⟨[dPureParam]⟩
    g.isDirectImpure 0 = true := by
  decide

/-! ============================================================================
    PART 3: S11 IMPLICIT FLOW (`if`/`match`), SECRET RETURN & S23 CONTAINERS
    ============================================================================ -/

/-- Variable, field, and function identifiers. -/
abbrev VarId := Nat
abbrev FieldId := Nat
abbrev FnId := Nat

/-- Static taint metadata per variable/parameter (matching `StaticTypeMeta` in
    `static_facets.zed`: scalar `taint` and collection element `elemTaint`). -/
structure TaintMeta where
  taint     : Taint
  elemTaint : Taint
  deriving DecidableEq, Repr

def TaintMeta.clean : TaintMeta := ⟨.clean, .clean⟩
def TaintMeta.secretScalar : TaintMeta := ⟨.secret, .secret⟩
def TaintMeta.secretArr : TaintMeta := ⟨.clean, .secret⟩

/-- Struct field secret classification matching `sfield_taint_scan` /
    `struct_field_secret_kind` (`0` public, `1` scalar `#secret`, `2` secret-element array). -/
inductive FieldSecretKind where
  | pubField     : FieldSecretKind
  | secretScalar : FieldSecretKind
  | secretArr    : FieldSecretKind
  deriving DecidableEq, Repr

def FieldSecretKind.code : FieldSecretKind → Nat
  | .pubField     => 0
  | .secretScalar => 1
  | .secretArr    => 2

def FieldSecretKind.max (k1 k2 : FieldSecretKind) : FieldSecretKind :=
  match k1, k2 with
  | .secretArr, _        => .secretArr
  | _, .secretArr        => .secretArr
  | .secretScalar, _     => .secretScalar
  | _, .secretScalar     => .secretScalar
  | .pubField, .pubField => .pubField

def FieldSecretKind.elemTaint : FieldSecretKind → Taint
  | .pubField     => .clean
  | .secretScalar => .secret
  | .secretArr    => .secret

def FieldSecretKind.scalarTaint : FieldSecretKind → Taint
  | .pubField     => .clean
  | .secretScalar => .secret
  | .secretArr    => .clean

/-- Function signature summary for S11/S23 static taint inference (`FnFacetInfo` +
    `is_cs_int_secret_call`). -/
structure FnTaintSig where
  isCryptosafe     : Bool
  isSanitizer      : Bool
  hasDeclassify    : Bool
  retMeta          : TaintMeta
  retIsArray       : Bool
  retUnboundedInt  : Bool
  bodyUsesSecParam : Bool
  deriving DecidableEq, Repr

/-- Exact model of `is_cs_int_secret_call` in `static_taint_pure_ext2.zed`:
    a `@cryptosafe` non-sanitizer helper returning an unbounded plain `int` (no explicit
    return taint, not an array) whose body references a secret parameter without
    declassification propagates `secret` when invoked with a secret argument. -/
def isCsIntSecretCall (sig : FnTaintSig) (argHasSecret : Bool) : Bool :=
  argHasSecret &&
  sig.isCryptosafe &&
  !sig.isSanitizer &&
  (sig.retMeta.taint == .clean) &&
  !sig.retIsArray &&
  sig.retUnboundedInt &&
  !sig.hasDeclassify &&
  sig.bodyUsesSecParam

/-- Core expression language covering S11 (`if`, `match` with guard, `declassify`,
    `without secret`) and S23 (`structField`, `arrLit`, `arrIndex`, `arrLen`,
    `arrPush`, `arrMap`, `arrFoldl`, `fnCall`). -/
inductive TaintExpr where
  | lit           : Int → TaintExpr
  | var           : VarId → TaintExpr
  | binOp         : TaintExpr → TaintExpr → TaintExpr
  | ifExpr        : TaintExpr → TaintExpr → TaintExpr → TaintExpr
  | matchExpr     : TaintExpr → VarId → Option TaintExpr → TaintExpr → TaintExpr → TaintExpr
  | declassify    : TaintExpr → TaintExpr
  | withoutSecret : TaintExpr → TaintExpr
  | structField   : TaintExpr → FieldId → TaintExpr
  | arrLit        : List TaintExpr → TaintExpr
  | arrIndex      : TaintExpr → TaintExpr → TaintExpr
  | arrLen        : TaintExpr → TaintExpr
  | arrPush       : TaintExpr → TaintExpr → TaintExpr
  | arrMap        : TaintExpr → TaintExpr
  | arrFoldl      : TaintExpr → TaintExpr → TaintExpr
  | fnCall        : FnId → List TaintExpr → TaintExpr

/-- Static taint environment: variable facets, struct field kinds, and function signatures. -/
structure TaintCtx where
  vars   : VarId → TaintMeta
  fields : FieldId → FieldSecretKind
  fns    : FnId → FnTaintSig

def TaintCtx.setVar (ctx : TaintCtx) (x : VarId) (m : TaintMeta) : TaintCtx :=
  { ctx with vars := fun y => if y == x then m else ctx.vars y }

mutual
/-- Scalar taint inference matching `infer_expr_facets` in `static_ext.zed`. -/
def inferTaint (ctx : TaintCtx) : TaintExpr → Taint
  | .lit _           => .clean
  | .var x           => (ctx.vars x).taint
  | .binOp e1 e2     => Taint.join (inferTaint ctx e1) (inferTaint ctx e2)
  | .ifExpr c t e    =>
      -- S11: branch-condition secret taint join across `if`!
      Taint.join (Taint.join (inferTaint ctx c) (inferTaint ctx t)) (inferTaint ctx e)
  | .matchExpr sc patVar guardOpt arm1 arm2 =>
      -- S11: scrutinee taint joined with arm guard and arm bodies under pattern binding!
      let st := inferTaint ctx sc
      let ctx' := ctx.setVar patVar ⟨st, st⟩
      let gt := match guardOpt with | none => .clean | some g => inferTaint ctx' g
      let t1 := Taint.join (Taint.join st gt) (inferTaint ctx' arm1)
      Taint.join t1 (inferTaint ctx' arm2)
  | .declassify _    => .clean
  | .withoutSecret _ => .clean
  | .structField r f =>
      Taint.join (inferTaint ctx r) (ctx.fields f).scalarTaint
  | .arrLit _        => .clean
  | .arrIndex r ix   =>
      -- S23: indexing pulls element taint of receiver joined with index taint.
      Taint.join (inferElemTaint ctx r) (inferTaint ctx ix)
  | .arrLen _        => .clean
  | .arrPush r _     => inferTaint ctx r
  | .arrMap r        => inferTaint ctx r
  | .arrFoldl r init =>
      -- S23: foldl joins receiver scalar taint, receiver element taint, and init taint.
      Taint.join (Taint.join (inferTaint ctx r) (inferElemTaint ctx r)) (inferTaint ctx init)
  | .fnCall f args   =>
      let sig := ctx.fns f
      if sig.retMeta.taint != .clean then
        sig.retMeta.taint
      else
        let asec := anyArgSecret ctx args
        if isCsIntSecretCall sig asec then .secret else .clean

/-- Element taint inference matching `infer_elem_taint` in `static_ext.zed` (extended with
    exact branch/arm element-taint joins for `if`/`match` returning collections). -/
def inferElemTaint (ctx : TaintCtx) : TaintExpr → Taint
  | .declassify _    => .clean
  | .withoutSecret _ => .clean
  | .var x           =>
      let m := ctx.vars x
      if m.elemTaint != .clean then m.elemTaint else m.taint
  | .arrLit es       => inferListTaint ctx es
  | .structField r f =>
      -- S23: struct field array preserves `#secret` element taint via `sfield_taint_scan`.
      Taint.join (inferTaint ctx r) (ctx.fields f).elemTaint
  | .ifExpr c t e    =>
      Taint.join (Taint.join (inferTaint ctx c) (inferElemTaint ctx t)) (inferElemTaint ctx e)
  | .matchExpr sc patVar guardOpt arm1 arm2 =>
      let st := inferTaint ctx sc
      let ctx' := ctx.setVar patVar ⟨st, st⟩
      let gt := match guardOpt with | none => .clean | some g => inferTaint ctx' g
      let t1 := Taint.join (Taint.join st gt) (inferElemTaint ctx' arm1)
      Taint.join t1 (inferElemTaint ctx' arm2)
  | .arrLen _        => .clean
  | .arrPush r a     =>
      -- S23: `.push` joins receiver element taint with pushed element taint.
      Taint.join (inferElemTaint ctx r) (inferTaint ctx a)
  | .arrMap r        =>
      -- S23: `.map` preserves receiver element taint.
      inferElemTaint ctx r
  | .arrIndex r _    => inferElemTaint ctx r
  | .lit _           => .clean
  | .binOp e1 e2     => Taint.join (inferTaint ctx e1) (inferTaint ctx e2)
  | .arrFoldl r init =>
      Taint.join (Taint.join (inferTaint ctx r) (inferElemTaint ctx r)) (inferTaint ctx init)
  | .fnCall f args   => inferTaint ctx (.fnCall f args)

/-- Helper: join scalar taint across an expression list (`list_taint`). -/
def inferListTaint (ctx : TaintCtx) : List TaintExpr → Taint
  | []      => .clean
  | e :: es => Taint.join (inferTaint ctx e) (inferListTaint ctx es)

/-- Helper: checks whether any call argument carries `secret` scalar or element taint. -/
def anyArgSecret (ctx : TaintCtx) : List TaintExpr → Bool
  | []      => false
  | e :: es => (inferElemTaint ctx e == .secret) || anyArgSecret ctx es
end

/-! ### S11 Branch-Condition Implicit-Flow & Secret-Return Theorems -/

/-- S11 Theorem: `if` with a `secret` condition ALWAYS produces a `secret` result, even
    when both branches are public constants (`if s > 0 { 1 } else { 0 }`). -/
theorem s11_if_secret_cond_implicit_flow (ctx : TaintCtx) (c t e : TaintExpr)
    (hc : inferTaint ctx c = .secret) :
    inferTaint ctx (.ifExpr c t e) = .secret := by
  simp [inferTaint, hc, taint_join_secret_left]

/-- S11 Theorem: `match` with a `secret` scrutinee ALWAYS produces a `secret` result,
    even when all arm bodies are public constants (`match s { 0 -> 1, _ -> 2 }`). -/
theorem s11_match_secret_scrutinee_implicit_flow (ctx : TaintCtx)
    (sc arm1 arm2 : TaintExpr) (pv : VarId) (g : Option TaintExpr)
    (hsc : inferTaint ctx sc = .secret) :
    inferTaint ctx (.matchExpr sc pv g arm1 arm2) = .secret := by
  unfold inferTaint
  simp [hsc, taint_join_secret_left]

/-- S11 Theorem: `match` with a `secret` arm guard propagates `secret` into the result. -/
theorem s11_match_secret_guard_propagates (ctx : TaintCtx)
    (sc g arm1 arm2 : TaintExpr) (pv : VarId)
    (hg : inferTaint (ctx.setVar pv ⟨inferTaint ctx sc, inferTaint ctx sc⟩) g = .secret) :
    inferTaint ctx (.matchExpr sc pv (some g) arm1 arm2) = .secret := by
  simp only [inferTaint]
  rw [hg, taint_join_secret_right, taint_join_secret_left, taint_join_secret_left]

/-- S11 Return-taint check matching `check_fn_taint` in `static_taint_pure_ext.zed`:
    returns `true` iff the function is rejected with `E_TAINT_RETURN_VIOLATION`. -/
def rejectsSecretReturn (sig : FnTaintSig) (inferredRet : Taint) : Bool :=
  let okRet :=
    (sig.retMeta.taint == .secret) ||
    (sig.retMeta.taint == .tainted) ||
    (sig.retMeta.elemTaint == .secret)
  (inferredRet == .secret) &&
  !sig.isCryptosafe &&
  !sig.isSanitizer &&
  !sig.hasDeclassify &&
  !okRet

/-- S11 Theorem: A plain function (no `taint(#secret)` return type, not `@cryptosafe`,
    not sanitizer, not `@declassify`) returning a `secret`-inferred expression is
    rejected with `E_TAINT_RETURN_VIOLATION`. -/
theorem s11_return_gate_blocks_secret_leak (sig : FnTaintSig) (ctx : TaintCtx) (body : TaintExpr)
    (hcs : sig.isCryptosafe = false)
    (hsan : sig.isSanitizer = false)
    (hdc : sig.hasDeclassify = false)
    (hret : sig.retMeta = TaintMeta.clean)
    (hbody : inferTaint ctx body = .secret) :
    rejectsSecretReturn sig (inferTaint ctx body) = true := by
  simp [rejectsSecretReturn, hcs, hsan, hdc, hret, TaintMeta.clean, hbody]

/-- S11 Corollary: Implicit-flow `if s > 0 then 1 else 0` in a plain function returning `int`
    is rejected with `E_TAINT_RETURN_VIOLATION`. -/
theorem s11_if_implicit_flow_blocked_at_return (sig : FnTaintSig) (ctx : TaintCtx) (c : TaintExpr)
    (hcs : sig.isCryptosafe = false)
    (hsan : sig.isSanitizer = false)
    (hdc : sig.hasDeclassify = false)
    (hret : sig.retMeta = TaintMeta.clean)
    (hc : inferTaint ctx c = .secret) :
    rejectsSecretReturn sig (inferTaint ctx (.ifExpr c (.lit 1) (.lit 0))) = true :=
  s11_return_gate_blocks_secret_leak sig ctx (.ifExpr c (.lit 1) (.lit 0)) hcs hsan hdc hret
    (s11_if_secret_cond_implicit_flow ctx c (.lit 1) (.lit 0) hc)

/-- S11 Positive Controls: `declassify(e)`, `e without secret`, `@declassify`, and
    explicit `taint(#secret)` return types are all accepted. -/
theorem s11_return_gate_positive_controls (sig : FnTaintSig) (ctx : TaintCtx) (e : TaintExpr) :
    rejectsSecretReturn sig (inferTaint ctx (.declassify e)) = false ∧
    rejectsSecretReturn sig (inferTaint ctx (.withoutSecret e)) = false ∧
    rejectsSecretReturn { sig with hasDeclassify := true } (inferTaint ctx e) = false ∧
    rejectsSecretReturn { sig with retMeta := TaintMeta.secretScalar } (inferTaint ctx e) = false := by
  simp [rejectsSecretReturn, inferTaint, TaintMeta.secretScalar]

/-- S11 Negative Control: a naive `if` taint rule that omits the branch condition (`join t e`)
    misclassifies `if s > 0 then 1 else 0` as `clean`, failing to catch the implicit flow. -/
def naiveIfTaint (ctx : TaintCtx) (t e : TaintExpr) : Taint :=
  Taint.join (inferTaint ctx t) (inferTaint ctx e)

theorem s11_neg_control_naive_if_misses_implicit_flow (ctx : TaintCtx) (c : TaintExpr)
    (hc : inferTaint ctx c = .secret) :
    naiveIfTaint ctx (.lit 1) (.lit 0) = .clean ∧
    inferTaint ctx (.ifExpr c (.lit 1) (.lit 0)) = .secret := by
  constructor
  · simp [naiveIfTaint, inferTaint, Taint.join]
  · exact s11_if_secret_cond_implicit_flow ctx c (.lit 1) (.lit 0) hc

/-! ============================================================================
    PART 4: S23 SECRET ELEMENT TAINT THROUGH STRUCTS, `.push`, `.map`, `.foldl`,
            AND `@cryptosafe` HELPER RETURN TYPES
    ============================================================================ -/

/-- S23 Form 1: Struct field array `h.key` (where `key: [int with taint(#secret)]`) has
    `secret` element taint, and indexing `h.key[i]` produces scalar `secret`. -/
theorem s23_struct_field_arr_preserves_secret (ctx : TaintCtx) (h ix : TaintExpr) (f : FieldId)
    (hf : ctx.fields f = .secretArr) :
    inferElemTaint ctx (.structField h f) = .secret ∧
    inferTaint ctx (.arrIndex (.structField h f) ix) = .secret := by
  have he : inferElemTaint ctx (.structField h f) = .secret := by
    simp [inferElemTaint, hf, FieldSecretKind.elemTaint, taint_join_secret_right]
  refine ⟨he, ?_⟩
  simp [inferTaint, he, taint_join_secret_left]

/-- S23 Form 1 (Union projection): `FieldSecretKind.max` over union members is sound —
    if ANY union member has a `secretArr` field, the merged field kind is `secretArr`. -/
theorem s23_union_field_secret_max_sound (k1 k2 : FieldSecretKind)
    (h : k1 = .secretArr ∨ k2 = .secretArr) :
    FieldSecretKind.max k1 k2 = .secretArr := by
  cases k1 <;> cases k2 <;> simp [FieldSecretKind.max] at h ⊢

/-- S23 Control: `.len` on a secret-element struct field array `h.key.len` is `clean`. -/
theorem s23_struct_field_len_is_clean (ctx : TaintCtx) (h : TaintExpr) (f : FieldId) :
    inferTaint ctx (.arrLen (.structField h f)) = .clean := by
  simp [inferTaint]

/-- S23 Form 2a: `k.push(v)` preserves `secret` element taint from the receiver `k`,
    so `k.push(4)[i]` is `secret`. -/
theorem s23_push_preserves_receiver_secret (ctx : TaintCtx) (k v ix : TaintExpr)
    (hk : inferElemTaint ctx k = .secret) :
    inferElemTaint ctx (.arrPush k v) = .secret ∧
    inferTaint ctx (.arrIndex (.arrPush k v) ix) = .secret := by
  have he : inferElemTaint ctx (.arrPush k v) = .secret := by
    simp [inferElemTaint, hk, taint_join_secret_left]
  refine ⟨he, ?_⟩
  simp [inferTaint, he, taint_join_secret_left]

/-- S23 Form 2b: Pushing a `secret` scalar `s` onto a public array `pubArr` taints the
    resulting array's elements with `secret`, so `pubArr.push(s)[i]` is `secret`. -/
theorem s23_push_propagates_secret_elem (ctx : TaintCtx) (pubArr s ix : TaintExpr)
    (hs : inferTaint ctx s = .secret) :
    inferElemTaint ctx (.arrPush pubArr s) = .secret ∧
    inferTaint ctx (.arrIndex (.arrPush pubArr s) ix) = .secret := by
  have he : inferElemTaint ctx (.arrPush pubArr s) = .secret := by
    simp [inferElemTaint, hs, taint_join_secret_right]
  refine ⟨he, ?_⟩
  simp [inferTaint, he, taint_join_secret_left]

/-- S23 Form 3: `k.map(f)` preserves `secret` element taint from `k`, so `k.map(f)[i]`
    is `secret` (even across chained `.push` and `.map`). -/
theorem s23_map_preserves_secret (ctx : TaintCtx) (k ix : TaintExpr)
    (hk : inferElemTaint ctx k = .secret) :
    inferElemTaint ctx (.arrMap k) = .secret ∧
    inferTaint ctx (.arrIndex (.arrMap k) ix) = .secret := by
  have he : inferElemTaint ctx (.arrMap k) = .secret := by
    simp [inferElemTaint, hk]
  refine ⟨he, ?_⟩
  simp [inferTaint, he, taint_join_secret_left]

/-- S23 Form 4: `k.foldl(init, f)` yields scalar `secret` whenever `k` has `secret`
    elements OR `init` is `secret`. -/
theorem s23_foldl_preserves_secret (ctx : TaintCtx) (k init : TaintExpr)
    (h : inferElemTaint ctx k = .secret ∨ inferTaint ctx init = .secret) :
    inferTaint ctx (.arrFoldl k init) = .secret := by
  rcases h with hk | hi
  · simp [inferTaint, hk, taint_join_secret_right, taint_join_secret_left]
  · simp [inferTaint, hi, taint_join_secret_right]

/-- S23 Form 5: Calling a `@cryptosafe` helper returning unbounded plain `int` (non-sanitizer,
    no declassification, body uses a secret param) with a secret-element array or secret
    scalar argument yields `secret`. -/
theorem s23_cryptosafe_helper_return_preserves_secret (ctx : TaintCtx) (f : FnId)
    (arg : TaintExpr) (rest : List TaintExpr)
    (hcs  : (ctx.fns f).isCryptosafe = true)
    (hsan : (ctx.fns f).isSanitizer = false)
    (hret : (ctx.fns f).retMeta.taint = .clean)
    (harr : (ctx.fns f).retIsArray = false)
    (hunb : (ctx.fns f).retUnboundedInt = true)
    (hdc  : (ctx.fns f).hasDeclassify = false)
    (huse : (ctx.fns f).bodyUsesSecParam = true)
    (harg : inferElemTaint ctx arg = .secret) :
    inferTaint ctx (.fnCall f (arg :: rest)) = .secret := by
  simp [inferTaint, anyArgSecret, isCsIntSecretCall, hcs, hsan, hret, harr, hunb, hdc, huse, harg]

/-- S23 Form 5 Control: A `@cryptosafe` helper with bounded return type (`int[0..=1]`,
    `retUnboundedInt = false`, e.g., `ct_eq`) or explicit `declassify` does NOT trigger
    false-positive secret return taint. -/
theorem s23_cryptosafe_bounded_or_declassified_clean (ctx : TaintCtx) (f : FnId)
    (args : List TaintExpr)
    (hret : (ctx.fns f).retMeta.taint = .clean)
    (hctl : (ctx.fns f).retUnboundedInt = false ∨ (ctx.fns f).hasDeclassify = true) :
    inferTaint ctx (.fnCall f args) = .clean := by
  rcases hctl with hb | hd
  · simp [inferTaint, isCsIntSecretCall, hret, hb]
  · simp [inferTaint, isCsIntSecretCall, hret, hd]

/-- S23 End-to-End Pipeline: `h.key.push(4).map(x -> x).foldl(0, ...)` preserves `secret`
    all the way from struct field declaration to scalar fold result. -/
theorem s23_pipeline_struct_push_map_foldl_secret (ctx : TaintCtx) (h : TaintExpr) (f : FieldId)
    (hf : ctx.fields f = .secretArr) :
    inferTaint ctx (.arrFoldl (.arrMap (.arrPush (.structField h f) (.lit 4))) (.lit 0)) = .secret := by
  have h1 : inferElemTaint ctx (.structField h f) = .secret :=
    (s23_struct_field_arr_preserves_secret ctx h (.lit 0) f hf).1
  have h2 : inferElemTaint ctx (.arrPush (.structField h f) (.lit 4)) = .secret :=
    (s23_push_preserves_receiver_secret ctx (.structField h f) (.lit 4) (.lit 0) h1).1
  have h3 : inferElemTaint ctx (.arrMap (.arrPush (.structField h f) (.lit 4))) = .secret :=
    (s23_map_preserves_secret ctx (.arrPush (.structField h f) (.lit 4)) (.lit 0) h2).1
  exact s23_foldl_preserves_secret ctx _ (.lit 0) (Or.inl h3)

/-! ============================================================================
    PART 5: S23 IR-LEVEL `secret_arr_vregs` PROPAGATION & `@cryptosafe` SINKS
            (`lower_field.zed`: `propagate_sec_sets`, `arr_rt_secret_kind`,
             `mark_secret_arr_lit`)
    ============================================================================ -/

/-- Virtual register and struct-slot identifiers in Stage 1 IR (`IrBuilder`). -/
abbrev VReg := Nat
abbrev SlotKey := Nat × Nat  -- `(baseVReg, byteOffset)` corresponding to `u0 * 65536 + im`

/-- IR runtime array operations classified by `arr_rt_secret_kind` in `lower_field.zed`. -/
inductive ArrRtOp where
  | push        : ArrRtOp   -- `s1_arr_push_rc` / `s1_arr_push`
  | map         : ArrRtOp   -- `s1_arr_map_rc` / `s1_arr_where` / `s1_arr_slice` / ...
  | concatOrZip : ArrRtOp   -- `s1_arr_concat_rc` / `s1_arr_zip`
  | arrSet      : ArrRtOp   -- `s1_arr_set_rc`
  | setChecked  : ArrRtOp   -- `s1_arr_set_checked_rc` (marks `v + 1`)
  | boxPair     : ArrRtOp   -- `s1_box_pair` (marks slot `(v, 8)`)
  deriving DecidableEq, Repr

/-- Stage 1 IR instruction model for `propagate_sec_sets`. -/
inductive IrInst where
  | phi        : VReg → VReg → IrInst                 -- `dst ← src`
  | storeField : VReg → Nat → VReg → IrInst           -- `store_i64 [base + off] ← val`
  | loadField  : VReg → VReg → Nat → IrInst           -- `dst ← load_i64 [base + off]`
  | select     : VReg → VReg → VReg → VReg → IrInst   -- `dst ← select c t e`
  | alu        : VReg → VReg → VReg → IrInst          -- `dst ← a op b`
  | arrRtCall  : VReg → ArrRtOp → VReg → VReg → VReg → IrInst
  | arrIndex   : VReg → VReg → VReg → IrInst          -- `dst ← arr[ix]`
  deriving DecidableEq, Repr

/-- IR secret state `(sv, sa, ss)` matching `propagate_sec_sets`:
    - `sv`: scalar secret vregs (`b.secret`)
    - `sa`: secret-element array handle vregs (`b.secret_arr_vregs`)
    - `ss`: struct/pair memory slots holding a secret-element array handle (`ss`) -/
structure IrSecState where
  sv : VReg → Bool
  sa : VReg → Bool
  ss : SlotKey → Bool

def IrSecState.le (s1 s2 : IrSecState) : Prop :=
  (∀ v, s1.sv v = true → s2.sv v = true) ∧
  (∀ v, s1.sa v = true → s2.sa v = true) ∧
  (∀ k, s1.ss k = true → s2.ss k = true)

def setBool {α : Type} [DecidableEq α] (f : α → Bool) (x : α) : α → Bool :=
  fun y => if y == x then true else f y

theorem setBool_self {α : Type} [DecidableEq α] (f : α → Bool) (x : α) :
    setBool f x x = true := by
  simp [setBool]

theorem setBool_preserve {α : Type} [DecidableEq α] (f : α → Bool) (c : Bool) (x y : α)
    (hy : f y = true) : (if c then setBool f x else f) y = true := by
  cases c
  · exact hy
  · by_cases hxy : y = x
    · subst hxy; exact setBool_self f y
    · simp [setBool, beq_false_of_ne hxy, hy]

/-- Exact step function of `propagate_sec_sets` on one `IrInst`. -/
def stepIrInst (st : IrSecState) : IrInst → IrSecState
  | .phi dst src =>
      { st with
        sv := if st.sv src then setBool st.sv dst else st.sv
        sa := if st.sa src then setBool st.sa dst else st.sa }
  | .storeField base off val =>
      { st with
        ss := if st.sa val then setBool st.ss (base, off) else st.ss }
  | .loadField dst base off =>
      { st with
        sa := if st.ss (base, off) then setBool st.sa dst else st.sa }
  | .select dst c t e =>
      { st with
        sv := if st.sv c || st.sv t || st.sv e then setBool st.sv dst else st.sv
        sa := if st.sa t || st.sa e then setBool st.sa dst else st.sa }
  | .alu dst a b =>
      { st with
        sv := if st.sv a || st.sv b then setBool st.sv dst else st.sv }
  | .arrRtCall dst op a0 a1 a2 =>
      match op with
      | .push =>
          { st with sa := if st.sa a0 || st.sv a1 then setBool st.sa dst else st.sa }
      | .map =>
          { st with sa := if st.sa a0 then setBool st.sa dst else st.sa }
      | .concatOrZip =>
          { st with sa := if st.sa a0 || st.sa a1 then setBool st.sa dst else st.sa }
      | .arrSet =>
          { st with sa := if st.sa a0 || st.sv a2 then setBool st.sa dst else st.sa }
      | .setChecked =>
          { st with sa := if st.sa a0 || st.sv a2 then setBool st.sa (dst + 1) else st.sa }
      | .boxPair =>
          { st with ss := if st.sa a1 then setBool st.ss (dst, 8) else st.ss }
  | .arrIndex dst arr _ =>
      -- `lower_arr_index`: indexing a `secret_arr_vregs` handle produces a scalar secret vreg.
      { st with sv := if st.sa arr then setBool st.sv dst else st.sv }

/-- Model of `mark_secret_arr_lit`: marks array literal vreg `ap` in `sa` iff any element
    word in `ws` is in `sv`. -/
def markSecretArrLit (st : IrSecState) (ap : VReg) (ws : List VReg) : IrSecState :=
  { st with sa := if ws.any st.sv then setBool st.sa ap else st.sa }

/-- Monotonicity of `stepIrInst` (inflationary: `st ≤ stepIrInst st inst`). -/
theorem stepIrInst_inflationary (st : IrSecState) (inst : IrInst) :
    IrSecState.le st (stepIrInst st inst) := by
  cases inst with
  | phi dst src =>
    exact ⟨fun v hv => setBool_preserve _ _ _ _ hv,
           fun v hv => setBool_preserve _ _ _ _ hv,
           fun _ h => h⟩
  | storeField base off val =>
    exact ⟨fun _ h => h,
           fun _ h => h,
           fun k hk => setBool_preserve _ _ _ _ hk⟩
  | loadField dst base off =>
    exact ⟨fun _ h => h,
           fun v hv => setBool_preserve _ _ _ _ hv,
           fun _ h => h⟩
  | select dst c t e =>
    exact ⟨fun v hv => setBool_preserve _ _ _ _ hv,
           fun v hv => setBool_preserve _ _ _ _ hv,
           fun _ h => h⟩
  | alu dst a b =>
    exact ⟨fun v hv => setBool_preserve _ _ _ _ hv,
           fun _ h => h,
           fun _ h => h⟩
  | arrRtCall dst op a0 a1 a2 =>
    cases op with
    | push =>
      exact ⟨fun _ h => h, fun v hv => setBool_preserve _ _ _ _ hv, fun _ h => h⟩
    | map =>
      exact ⟨fun _ h => h, fun v hv => setBool_preserve _ _ _ _ hv, fun _ h => h⟩
    | concatOrZip =>
      exact ⟨fun _ h => h, fun v hv => setBool_preserve _ _ _ _ hv, fun _ h => h⟩
    | arrSet =>
      exact ⟨fun _ h => h, fun v hv => setBool_preserve _ _ _ _ hv, fun _ h => h⟩
    | setChecked =>
      exact ⟨fun _ h => h, fun v hv => setBool_preserve _ _ _ _ hv, fun _ h => h⟩
    | boxPair =>
      exact ⟨fun _ h => h, fun _ h => h, fun k hk => setBool_preserve _ _ _ _ hk⟩
  | arrIndex dst arr ix =>
    exact ⟨fun v hv => setBool_preserve _ _ _ _ hv,
           fun _ h => h,
           fun _ h => h⟩

/-- S23 IR Theorem 1: `s1_arr_push_rc` propagates `secret_arr_vregs` from either a secret
    array receiver `a0` OR a secret pushed element `a1`, and subsequent `lower_arr_index`
    marks the loaded element in `sv`. -/
theorem s23_ir_push_then_index_marks_secret (st : IrSecState)
    (k2v ev kp elem ix : VReg)
    (hsec : st.sa kp = true ∨ st.sv elem = true) :
    let st1 := stepIrInst st (.arrRtCall k2v .push kp elem 0)
    let st2 := stepIrInst st1 (.arrIndex ev k2v ix)
    st1.sa k2v = true ∧ st2.sv ev = true := by
  have hcond : (st.sa kp || st.sv elem) = true := by
    rcases hsec with h | h <;> simp [h]
  have h1 : (stepIrInst st (.arrRtCall k2v .push kp elem 0)).sa k2v = true := by
    simp [stepIrInst, hcond, setBool_self]
  refine ⟨h1, ?_⟩
  simp [stepIrInst, hcond, setBool_self]

/-- S23 IR Theorem 2: `s1_arr_map_rc` preserves `secret_arr_vregs` and subsequent
    `lower_arr_index` marks the loaded element in `sv`. -/
theorem s23_ir_map_then_index_marks_secret (st : IrSecState)
    (k2v ev kp cb ix : VReg)
    (hsec : st.sa kp = true) :
    let st1 := stepIrInst st (.arrRtCall k2v .map kp cb 0)
    let st2 := stepIrInst st1 (.arrIndex ev k2v ix)
    st1.sa k2v = true ∧ st2.sv ev = true := by
  have h1 : (stepIrInst st (.arrRtCall k2v .map kp cb 0)).sa k2v = true := by
    simp [stepIrInst, hsec, setBool_self]
  refine ⟨h1, ?_⟩
  simp [stepIrInst, hsec, setBool_self]

/-- S23 IR Theorem 3: Storing a secret array handle into a struct field slot `(base, off)`
    and loading it back into `dst` preserves `secret_arr_vregs` (`store_i64` -> `load_i64`). -/
theorem s23_ir_struct_store_load_preserves_secret_arr (st : IrSecState)
    (base off val dst : VReg)
    (hsec : st.sa val = true) :
    let st1 := stepIrInst st (.storeField base off val)
    let st2 := stepIrInst st1 (.loadField dst base off)
    st1.ss (base, off) = true ∧ st2.sa dst = true := by
  have h1 : (stepIrInst st (.storeField base off val)).ss (base, off) = true := by
    simp [stepIrInst, hsec, setBool_self]
  refine ⟨h1, ?_⟩
  simp [stepIrInst, hsec, setBool_self]

/-- S23 IR Theorem 4: `s1_box_pair` with a secret array payload marks slot `(pairV, 8)`
    so loading payload word at offset `8` recovers `secret_arr_vregs`. -/
theorem s23_ir_box_pair_preserves_secret_arr (st : IrSecState)
    (pairV tagV arrV dst : VReg)
    (hsec : st.sa arrV = true) :
    let st1 := stepIrInst st (.arrRtCall pairV .boxPair tagV arrV 0)
    let st2 := stepIrInst st1 (.loadField dst pairV 8)
    st2.sa dst = true := by
  simp [stepIrInst, hsec, setBool_self]

/-- S23 IR Theorem 5: `s1_arr_set_checked_rc` marks `IR_WORD_HI` (`dst + 1`) in `sa`. -/
theorem s23_ir_set_checked_marks_word_hi (st : IrSecState)
    (dst a0 a1 a2 : VReg) (hsec : st.sa a0 = true ∨ st.sv a2 = true) :
    (stepIrInst st (.arrRtCall dst .setChecked a0 a1 a2)).sa (dst + 1) = true := by
  have hcond : (st.sa a0 || st.sv a2) = true := by
    rcases hsec with h | h <;> simp [h]
  simp [stepIrInst, hcond, setBool_self]

/-- S23 IR Theorem 6: `phi` and `select` propagate both scalar `sv` and array `sa` secrecy. -/
theorem s23_ir_phi_select_preserves_secret_arr (st : IrSecState)
    (dst1 dst2 c src other : VReg) (hsec : st.sa src = true) :
    let st1 := stepIrInst st (.phi dst1 src)
    let st2 := stepIrInst st1 (.select dst2 c dst1 other)
    st1.sa dst1 = true ∧ st2.sa dst2 = true := by
  have h1 : (stepIrInst st (.phi dst1 src)).sa dst1 = true := by
    simp [stepIrInst, hsec, setBool_self]
  refine ⟨h1, ?_⟩
  simp [stepIrInst, hsec, setBool_self]

/-- S23 IR Theorem 7: `mark_secret_arr_lit` marks `ap` in `secret_arr_vregs` iff at least
    one element word in `ws` is secret in `sv` (with zero false positives on all-public
    literals when `ap` was not already secret). -/
theorem s23_ir_mark_secret_arr_lit_iff (st : IrSecState) (ap : VReg) (ws : List VReg)
    (hfresh : st.sa ap = false) :
    (markSecretArrLit st ap ws).sa ap = true ↔ ∃ w ∈ ws, st.sv w = true := by
  dsimp only [markSecretArrLit]
  cases hany : ws.any st.sv with
  | true =>
    simp only [↓reduceIte, setBool_self, true_iff]
    exact List.any_eq_true.mp hany
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, hfresh, false_iff, not_exists, not_and]
    intro w hw hsw
    have : ws.any st.sv = true := List.any_eq_true.mpr ⟨w, hw, hsw⟩
    rw [hany] at this
    cases this

/-- `@cryptosafe` sink kinds enforced by `check_fn_taint` and `ir_validate`. -/
inductive CryptoSink where
  | branchCond : CryptoSink  -- `E_CRYPTOSAFE_SECRET_BRANCH`
  | matchScrut : CryptoSink  -- `E_CRYPTOSAFE_SECRET_BRANCH`
  | arrIndex   : CryptoSink  -- `E_CRYPTOSAFE_SECRET_INDEX`
  | loopGuard  : CryptoSink  -- `E_CRYPTOSAFE_SECRET_LOOP`
  deriving DecidableEq, Repr

/-- `@cryptosafe` sink validator: rejects any sink fed by a `secret` operand. -/
def cryptoSinkRejected (isCryptosafe : Bool) (_sink : CryptoSink) (operandTaint : Taint) : Bool :=
  isCryptosafe && (operandTaint == .secret)

/-- S23 Theorem: Inside `@cryptosafe`, any secret derived from `h.key[i]`, `k.push(4)[i]`,
    `k.map(f)[i]`, `k.foldl(0, f)`, or `extract(k, i)` is rejected at EVERY constant-time
    sink (branch, match, array index, and loop guard). -/
theorem s23_cryptosafe_rejects_all_sinks (sink : CryptoSink) (t : Taint)
    (ht : t = .secret) :
    cryptoSinkRejected true sink t = true := by
  subst ht
  rfl

/-! ============================================================================
    PART 6: TWO-EXECUTION NON-INTERFERENCE FOR S11 & S23 CORE EXPRESSIONS
    ============================================================================ -/

/-- Runtime value for two-execution non-interference. -/
inductive Val where
  | intVal : Int → Val
  | arrVal : List Int → Val
  deriving DecidableEq, Repr

/-- Extract integer value (default 0 for type-mismatched cases). -/
def Val.asInt : Val → Int
  | .intVal n => n
  | .arrVal _ => 0

/-- Extract array value (default `[]` for type-mismatched cases). -/
def Val.asArr : Val → List Int
  | .intVal _ => []
  | .arrVal xs => xs

/-- Safe array lookup with sentinel 0 (models `arr[i] else #outOfBounds -> @sentinel 0`). -/
def listGetZero : List Int → Nat → Int
  | [],      _     => 0
  | x :: _,  0     => x
  | _ :: xs, k + 1 => listGetZero xs k

/-- Concrete runtime environment for two-execution semantics. -/
structure RunEnv where
  vars   : VarId → Val
  fields : Int → FieldId → Val
  fns    : FnId → List Val → Val

def RunEnv.setVar (env : RunEnv) (x : VarId) (v : Val) : RunEnv :=
  { env with vars := fun y => if y == x then v else env.vars y }

mutual
/-- Concrete evaluation of `TaintExpr` using structural recursion over `TaintExpr` and
    `List TaintExpr`. For `matchExpr`, scrutinee pattern variable `pv` binds `.intVal sv`. -/
def evalCore (env : RunEnv) : TaintExpr → Val
  | .lit n           => .intVal n
  | .var x           => env.vars x
  | .binOp e1 e2     => .intVal ((evalCore env e1).asInt + (evalCore env e2).asInt)
  | .ifExpr c t e    =>
      if (evalCore env c).asInt > 0 then evalCore env t else evalCore env e
  | .matchExpr sc pv gOpt arm1 arm2 =>
      let sv := (evalCore env sc).asInt
      let env' := env.setVar pv (.intVal sv)
      let gOk := match gOpt with | none => true | some g => (evalCore env' g).asInt > 0
      if sv == 0 && gOk then evalCore env' arm1 else evalCore env' arm2
  | .declassify e    => evalCore env e
  | .withoutSecret e => evalCore env e
  | .structField r f => env.fields (evalCore env r).asInt f
  | .arrLit es       => .arrVal (evalCoreInts env es)
  | .arrIndex r ix   =>
      .intVal (listGetZero (evalCore env r).asArr (evalCore env ix).asInt.toNat)
  | .arrLen r        => .intVal (Int.ofNat (evalCore env r).asArr.length)
  | .arrPush r a     => .arrVal ((evalCore env r).asArr ++ [(evalCore env a).asInt])
  | .arrMap r        => .arrVal ((evalCore env r).asArr.map (fun x => x + 1))
  | .arrFoldl r init =>
      .intVal ((evalCore env r).asArr.foldl (fun acc x => acc + x) (evalCore env init).asInt)
  | .fnCall f args   => env.fns f (evalCoreVals env args)

def evalCoreInts (env : RunEnv) : List TaintExpr → List Int
  | []      => []
  | e :: es => (evalCore env e).asInt :: evalCoreInts env es

def evalCoreVals (env : RunEnv) : List TaintExpr → List Val
  | []      => []
  | e :: es => evalCore env e :: evalCoreVals env es
end

mutual
/-- Structural predicate: expression contains no explicit `declassify`/`withoutSecret`,
    no `arrLen` on length-varying secret arrays, and no external `fnCall`. -/
def isDeclassifyFree : TaintExpr → Bool
  | .lit _           => true
  | .var _           => true
  | .binOp e1 e2     => isDeclassifyFree e1 && isDeclassifyFree e2
  | .ifExpr c t e    => isDeclassifyFree c && isDeclassifyFree t && isDeclassifyFree e
  | .matchExpr sc _ gOpt a1 a2 =>
      isDeclassifyFree sc &&
      (match gOpt with | none => true | some g => isDeclassifyFree g) &&
      isDeclassifyFree a1 && isDeclassifyFree a2
  | .declassify _    => false
  | .withoutSecret _ => false
  | .structField r _ => isDeclassifyFree r
  | .arrLit es       => listDeclassifyFree es
  | .arrIndex r ix   => isDeclassifyFree r && isDeclassifyFree ix
  | .arrLen _        => false
  | .arrPush r a     => isDeclassifyFree r && isDeclassifyFree a
  | .arrMap r        => isDeclassifyFree r
  | .arrFoldl r init => isDeclassifyFree r && isDeclassifyFree init
  | .fnCall _ _      => false

def listDeclassifyFree : List TaintExpr → Bool
  | []      => true
  | e :: es => isDeclassifyFree e && listDeclassifyFree es
end

/-- Low-equivalence of two runtime environments with respect to static `TaintCtx`:
    - Every variable with `taint = clean` agrees on its integer view (`asInt`).
    - Every variable with `elemTaint = clean` and `taint = clean` agrees on its array view (`asArr`).
    - Every struct field with `scalarTaint = clean` agrees on `asInt` for equal receivers,
      and with `elemTaint = clean` agrees on `asArr` for equal receivers. -/
structure LowEq (ctx : TaintCtx) (e1 e2 : RunEnv) : Prop where
  var_scalar : ∀ x, (ctx.vars x).taint = .clean → (e1.vars x).asInt = (e2.vars x).asInt
  var_arr    : ∀ x, (ctx.vars x).taint = .clean → (ctx.vars x).elemTaint = .clean →
                    (e1.vars x).asArr = (e2.vars x).asArr
  fld_scalar : ∀ obj f, (ctx.fields f).scalarTaint = .clean →
                    (e1.fields obj f).asInt = (e2.fields obj f).asInt
  fld_arr    : ∀ obj f, (ctx.fields f).elemTaint = .clean →
                    (e1.fields obj f).asArr = (e2.fields obj f).asArr

theorem lowEq_setVar {ctx : TaintCtx} {e1 e2 : RunEnv} (hlo : LowEq ctx e1 e2)
    (x : VarId) (t : Taint) (v1 v2 : Val)
    (hval : t = .clean → v1.asInt = v2.asInt ∧ v1.asArr = v2.asArr) :
    LowEq (ctx.setVar x ⟨t, t⟩) (e1.setVar x v1) (e2.setVar x v2) := by
  refine ⟨?_, ?_, hlo.fld_scalar, hlo.fld_arr⟩
  · intro y hy
    by_cases hyx : y = x
    · subst hyx
      simp [TaintCtx.setVar] at hy
      simp [RunEnv.setVar]
      exact (hval hy).1
    · simp [TaintCtx.setVar, hyx] at hy
      simp [RunEnv.setVar, hyx]
      exact hlo.var_scalar y hy
  · intro y hy1 hy2
    by_cases hyx : y = x
    · subst hyx
      simp [TaintCtx.setVar] at hy1
      simp [RunEnv.setVar]
      exact (hval hy1).2
    · simp [TaintCtx.setVar, hyx] at hy1 hy2
      simp [RunEnv.setVar, hyx]
      exact hlo.var_arr y hy1 hy2

/-- Mutual two-execution non-interference theorem for S11 + S23:
    Under any two `LowEq` environments `e1` and `e2`, every declassify-free expression `expr`:
    1. If `inferTaint ctx expr = clean`, produces the exact same integer value (`asInt`).
    2. If `inferElemTaint ctx expr = clean`, produces the exact same array contents (`asArr`). -/
theorem noninterference_core (expr : TaintExpr) :
    ∀ (ctx : TaintCtx) (e1 e2 : RunEnv),
      LowEq ctx e1 e2 →
      isDeclassifyFree expr = true →
      (inferTaint ctx expr = .clean → (evalCore e1 expr).asInt = (evalCore e2 expr).asInt) ∧
      (inferElemTaint ctx expr = .clean → (evalCore e1 expr).asArr = (evalCore e2 expr).asArr) := by
  match expr with
  | .lit n =>
    intro _ _ _ _ _
    exact ⟨fun _ => rfl, fun _ => rfl⟩
  | .var x =>
    intro ctx e1 e2 hlo _
    refine ⟨fun ht => ?_, fun he => ?_⟩
    · simp [inferTaint] at ht
      simp [evalCore]
      exact hlo.var_scalar x ht
    · simp [inferElemTaint] at he
      simp [evalCore]
      cases hme : (ctx.vars x).elemTaint with
      | clean =>
        simp [hme] at he
        exact hlo.var_arr x he hme
      | tainted => simp [hme] at he
      | secret  => simp [hme] at he
  | .binOp a b =>
    intro ctx e1 e2 hlo hdf
    simp [isDeclassifyFree] at hdf
    have iha := noninterference_core a ctx e1 e2 hlo hdf.1
    have ihb := noninterference_core b ctx e1 e2 hlo hdf.2
    refine ⟨fun ht => ?_, fun _ => ?_⟩
    · simp [inferTaint, taint_join_eq_clean_iff] at ht
      simp only [evalCore, Val.asInt.eq_1]
      rw [iha.1 ht.1, ihb.1 ht.2]
    · simp [evalCore, Val.asArr]
  | .ifExpr c t e =>
    intro ctx e1 e2 hlo hdf
    simp [isDeclassifyFree] at hdf
    have ihc := noninterference_core c ctx e1 e2 hlo hdf.1.1
    have iht := noninterference_core t ctx e1 e2 hlo hdf.1.2
    have ihe := noninterference_core e ctx e1 e2 hlo hdf.2
    refine ⟨fun ht => ?_, fun he => ?_⟩
    · simp [inferTaint, taint_join_eq_clean_iff] at ht
      simp [evalCore, ihc.1 ht.1.1]
      split
      · exact iht.1 ht.1.2
      · exact ihe.1 ht.2
    · simp [inferElemTaint, taint_join_eq_clean_iff] at he
      simp [evalCore, ihc.1 he.1.1]
      split
      · exact iht.2 he.1.2
      · exact ihe.2 he.2
  | .matchExpr sc pv gOpt a1 a2 =>
    intro ctx e1 e2 hlo hdf
    unfold isDeclassifyFree at hdf
    simp [Bool.and_eq_true] at hdf
    rcases hdf with ⟨⟨⟨hdsc, hdg⟩, hda1⟩, hda2⟩
    have ihsc := noninterference_core sc ctx e1 e2 hlo hdsc
    have hlo' : LowEq (ctx.setVar pv ⟨inferTaint ctx sc, inferTaint ctx sc⟩)
        (e1.setVar pv (.intVal (evalCore e1 sc).asInt))
        (e2.setVar pv (.intVal (evalCore e2 sc).asInt)) :=
      lowEq_setVar hlo pv (inferTaint ctx sc)
        (.intVal (evalCore e1 sc).asInt) (.intVal (evalCore e2 sc).asInt)
        (fun hclean => ⟨ihsc.1 hclean, rfl⟩)
    have iha1 := noninterference_core a1 _ _ _ hlo' hda1
    have iha2 := noninterference_core a2 _ _ _ hlo' hda2
    have hguardEq : ∀ (_hst : inferTaint ctx sc = .clean),
        (match gOpt with
         | none => Taint.clean
         | some g => inferTaint (ctx.setVar pv ⟨inferTaint ctx sc, inferTaint ctx sc⟩) g) = .clean →
        (match gOpt with
         | none => true
         | some g => decide ((evalCore (e1.setVar pv (.intVal (evalCore e1 sc).asInt)) g).asInt > 0)) =
        (match gOpt with
         | none => true
         | some g => decide ((evalCore (e2.setVar pv (.intVal (evalCore e2 sc).asInt)) g).asInt > 0)) := by
      intro _ hgclean
      cases gOpt with
      | none => rfl
      | some g =>
        simp at hdg hgclean
        have ihg := noninterference_core g _ _ _ hlo' hdg
        simp [ihg.1 hgclean]
    refine ⟨fun ht => ?_, fun he => ?_⟩
    · unfold inferTaint at ht
      simp [taint_join_eq_clean_iff] at ht
      rcases ht with ⟨⟨⟨hst, hgc⟩, ha1c⟩, ha2c⟩
      have hscEq := ihsc.1 hst
      have hgEq := hguardEq hst hgc
      unfold evalCore
      dsimp only
      rw [← hscEq] at hgEq iha1 iha2 ⊢
      rw [hgEq]
      cases gOpt with
      | none =>
        simp only
        split
        · exact iha1.1 ha1c
        · exact iha2.1 ha2c
      | some g =>
        simp only
        split
        · exact iha1.1 ha1c
        · exact iha2.1 ha2c
    · unfold inferElemTaint at he
      simp [taint_join_eq_clean_iff] at he
      rcases he with ⟨⟨⟨hst, hgc⟩, ha1c⟩, ha2c⟩
      have hscEq := ihsc.1 hst
      have hgEq := hguardEq hst hgc
      unfold evalCore
      dsimp only
      rw [← hscEq] at hgEq iha1 iha2 ⊢
      rw [hgEq]
      cases gOpt with
      | none =>
        simp only
        split
        · exact iha1.2 ha1c
        · exact iha2.2 ha2c
      | some g =>
        simp only
        split
        · exact iha1.2 ha1c
        · exact iha2.2 ha2c
  | .declassify _ =>
    intro _ _ _ _ hdf; simp [isDeclassifyFree] at hdf
  | .withoutSecret _ =>
    intro _ _ _ _ hdf; simp [isDeclassifyFree] at hdf
  | .structField r f =>
    intro ctx e1 e2 hlo hdf
    simp [isDeclassifyFree] at hdf
    have ihr := noninterference_core r ctx e1 e2 hlo hdf
    refine ⟨fun ht => ?_, fun he => ?_⟩
    · simp [inferTaint, taint_join_eq_clean_iff] at ht
      simp [evalCore, ihr.1 ht.1]
      exact hlo.fld_scalar _ f ht.2
    · simp [inferElemTaint, taint_join_eq_clean_iff] at he
      simp [evalCore, ihr.1 he.1]
      exact hlo.fld_arr _ f he.2
  | .arrLit es =>
    intro ctx e1 e2 hlo hdf
    simp [isDeclassifyFree] at hdf
    refine ⟨fun _ => ?_, fun he => ?_⟩
    · simp [evalCore, Val.asInt]
    · simp [evalCore, Val.asArr]
      simp [inferElemTaint] at he
      exact noninterference_list es ctx e1 e2 hlo hdf he
  | .arrIndex r ix =>
    intro ctx e1 e2 hlo hdf
    simp [isDeclassifyFree] at hdf
    have ihr := noninterference_core r ctx e1 e2 hlo hdf.1
    have ihix := noninterference_core ix ctx e1 e2 hlo hdf.2
    refine ⟨fun ht => ?_, fun _ => ?_⟩
    · simp [inferTaint, taint_join_eq_clean_iff] at ht
      simp only [evalCore, Val.asInt.eq_1]
      rw [ihr.2 ht.1, ihix.1 ht.2]
    · simp [evalCore, Val.asArr]
  | .arrLen _ =>
    intro _ _ _ _ hdf; simp [isDeclassifyFree] at hdf
  | .arrPush r a =>
    intro ctx e1 e2 hlo hdf
    simp [isDeclassifyFree] at hdf
    have ihr := noninterference_core r ctx e1 e2 hlo hdf.1
    have iha := noninterference_core a ctx e1 e2 hlo hdf.2
    refine ⟨fun _ => ?_, fun he => ?_⟩
    · simp [evalCore, Val.asInt]
    · simp [inferElemTaint, taint_join_eq_clean_iff] at he
      simp only [evalCore, Val.asArr.eq_2]
      rw [ihr.2 he.1, iha.1 he.2]
  | .arrMap r =>
    intro ctx e1 e2 hlo hdf
    simp [isDeclassifyFree] at hdf
    have ihr := noninterference_core r ctx e1 e2 hlo hdf
    refine ⟨fun _ => ?_, fun he => ?_⟩
    · simp [evalCore, Val.asInt]
    · simp [inferElemTaint] at he
      simp only [evalCore, Val.asArr.eq_2]
      rw [ihr.2 he]
  | .arrFoldl r init =>
    intro ctx e1 e2 hlo hdf
    simp [isDeclassifyFree] at hdf
    have ihr := noninterference_core r ctx e1 e2 hlo hdf.1
    have ihi := noninterference_core init ctx e1 e2 hlo hdf.2
    refine ⟨fun ht => ?_, fun _ => ?_⟩
    · simp [inferTaint, taint_join_eq_clean_iff] at ht
      simp only [evalCore, Val.asInt.eq_1]
      rw [ihr.2 ht.1.2, ihi.1 ht.2]
    · simp [evalCore, Val.asArr]
  | .fnCall _ _ =>
    intro _ _ _ _ hdf; simp [isDeclassifyFree] at hdf
where
  noninterference_list : ∀ (es : List TaintExpr) (ctx : TaintCtx) (e1 e2 : RunEnv),
      LowEq ctx e1 e2 →
      listDeclassifyFree es = true →
      inferListTaint ctx es = .clean →
      evalCoreInts e1 es = evalCoreInts e2 es
    | [], _, _, _, _, _, _ => rfl
    | e :: es, ctx, e1, e2, hlo, hdf, ht => by
      simp [listDeclassifyFree] at hdf
      simp [inferListTaint, taint_join_eq_clean_iff] at ht
      have hhd := (noninterference_core e ctx e1 e2 hlo hdf.1).1 ht.1
      have htl := noninterference_list es ctx e1 e2 hlo hdf.2 ht.2
      simp [evalCoreInts, hhd, htl]

/-! ============================================================================
    PART 7: UNIFIED END-TO-END CLAUDE_AUDIT S11 & S23 MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- Master Soundness Theorem for CLAUDE_AUDIT S11 & S23:
    Combines all five formal pillars verified in this module:
    1. `@pure` Transitive Effect-Freedom: every `@pure`-checked declaration in `g` can
       never transitively perform an effect via direct calls, UFCS methods, `.map`/`.foldl`
       callbacks, lambdas, or foreigns.
    2. Branch-Condition Implicit-Flow Join: `if` with a `secret` condition and `match` with
       a `secret` scrutinee always infer `secret`, blocking plain-return leaks.
    3. Container & Struct Element Taint Preservation: `h.key[i]`, `k.push(v)[i]`,
       `k.map(f)[i]`, and `k.foldl(init, f)` preserve `secret` element taint.
    4. IR `secret_arr_vregs` Propagation: `.push` and `.map` preserve `secret_arr_vregs`
       through `lower_arr_index` into scalar `sv`.
    5. Two-Execution Non-Interference: any declassify-free expression inferred `clean`
       evaluates identically across all `LowEq` runs. -/
theorem stage1_s11_s23_master_soundness
    {g : PureGraph} {imp : NodeId → Bool} (hc : PureGraphChecked g imp)
    (ctx : TaintCtx) (e1 e2 : RunEnv) (hlo : LowEq ctx e1 e2) :
    -- (1) S11 `@pure` transitive effect-freedom
    (∀ d, d ∈ g.decls → d.isPure = true → ¬ CanPerformEffect g d.id) ∧
    -- (2) S11 `if` & `match` branch-condition implicit-flow taint join
    (∀ c t e, inferTaint ctx c = .secret → inferTaint ctx (.ifExpr c t e) = .secret) ∧
    (∀ sc pv gOpt a1 a2, inferTaint ctx sc = .secret →
        inferTaint ctx (.matchExpr sc pv gOpt a1 a2) = .secret) ∧
    -- (3) S23 struct field array -> `.push` -> `.map` -> `.foldl` secret preservation
    (∀ h f, ctx.fields f = .secretArr →
        inferTaint ctx (.arrFoldl (.arrMap (.arrPush (.structField h f) (.lit 4))) (.lit 0)) = .secret) ∧
    -- (4) S23 IR `secret_arr_vregs` preservation across `.push` / `.map` + `lower_arr_index`
    (∀ st k2v ev kp elem ix, st.sa kp = true →
        (stepIrInst (stepIrInst st (.arrRtCall k2v .push kp elem 0)) (.arrIndex ev k2v ix)).sv ev = true ∧
        (stepIrInst (stepIrInst st (.arrRtCall k2v .map kp elem 0)) (.arrIndex ev k2v ix)).sv ev = true) ∧
    -- (5) S11 + S23 two-execution non-interference
    (∀ expr, isDeclassifyFree expr = true → inferTaint ctx expr = .clean →
        (evalCore e1 expr).asInt = (evalCore e2 expr).asInt) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro d hd hp
    exact pure_checked_never_performs_effect hc hd hp
  · intro c t e hsec
    exact s11_if_secret_cond_implicit_flow ctx c t e hsec
  · intro sc pv gOpt a1 a2 hsec
    exact s11_match_secret_scrutinee_implicit_flow ctx sc a1 a2 pv gOpt hsec
  · intro h f hf
    exact s23_pipeline_struct_push_map_foldl_secret ctx h f hf
  · intro st k2v ev kp elem ix hkp
    exact ⟨(s23_ir_push_then_index_marks_secret st k2v ev kp elem ix (Or.inl hkp)).2,
           (s23_ir_map_then_index_marks_secret st k2v ev kp elem ix hkp).2⟩
  · intro expr hdf hclean
    exact (noninterference_core expr ctx e1 e2 hlo hdf).1 hclean

end ZedVerify.Stage1S11S23PureTaintContainerSound
