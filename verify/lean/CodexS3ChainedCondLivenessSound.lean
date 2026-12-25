/-
  CodexS3ChainedCondLivenessSound.lean

  Zero-trust Lean 4.36 formalization for `CODEX_AUDIT` S3 + Req #18:
  1. Soundness of local-variable liveness across chained `if / else if / else`
     expressions (`zed/selfhost/check/block_check/unused_val/{exprs,liveness}.zed`),
     proving zero false `W_UNUSED_LOCAL` warnings for variables read in secondary
     branches (conditions, `else if` bodies, or trailing `else`).
  2. Primary-vs-recovery error-cascade suppression (`zed/selfhost/check/err_cascade_filter.zed`),
     proving monotone suppression of derivative errors, preservation of primary and
     independent hard errors, Rule 3 unused-local silencing under function hard errors,
     and exact count conservation.
  3. Concrete negative-control counterexamples showing how buggy liveness pruning and
     over-broad same-function suppression fail.
-/

namespace CodexS3ChainedCondLivenessSound

/-! ## Part 1: Chained `if / else if / else` Semantics & Local Liveness (S3) -/

/-- Expression AST modeling local reads, binary ops, and chained `if / else if / else`. -/
inductive Expr where
  | lit : Nat → Expr
  | var : Nat → Expr
  | bin : Expr → Expr → Expr
  | ite : Expr → Expr → Expr → Expr
  deriving Repr, DecidableEq

/-- Construct an `if / else if / ... / else` chain from `(cond, branch)` arms and trailing `else`. -/
def chainIf : List (Expr × Expr) → Expr → Expr
  | [], elseB => elseB
  | (c, t) :: rest, elseB => .ite c t (chainIf rest elseB)

/-- Big-step operational semantics over an environment mapping variable IDs to values. -/
def eval (env : Nat → Nat) : Expr → Nat
  | .lit n => n
  | .var x => env x
  | .bin e1 e2 => eval env e1 + eval env e2
  | .ite c t e => if eval env c ≠ 0 then eval env t else eval env e

/-- Semantic observability: variable `x` is read by `e` if changing only `x` can change `eval`. -/
def semRead (x : Nat) (e : Expr) : Prop :=
  ∃ env1 env2 : Nat → Nat, (∀ y, y ≠ x → env1 y = env2 y) ∧ eval env1 e ≠ eval env2 e

/-- Sound static liveness collector matching `unused_val/exprs.zed` (`step_expr` on `#if`).
    Visits condition, `then` branch, and every nested `else if` / `else` branch unconditionally. -/
def liveVars : Expr → List Nat
  | .lit _ => []
  | .var x => [x]
  | .bin e1 e2 => liveVars e1 ++ liveVars e2
  | .ite c t e => liveVars c ++ liveVars t ++ liveVars e

def isLive (x : Nat) (e : Expr) : Bool := (liveVars e).contains x
def emitsUnusedWarn (x : Nat) (e : Expr) : Bool := !isLive x e

/-- Buggy liveness variant (S3 defect): drops the `else` / `else if` secondary branch. -/
def buggyLiveVars : Expr → List Nat
  | .lit _ => []
  | .var x => [x]
  | .bin e1 e2 => buggyLiveVars e1 ++ buggyLiveVars e2
  | .ite c t _ => buggyLiveVars c ++ buggyLiveVars t

def buggyEmitsUnusedWarn (x : Nat) (e : Expr) : Bool := !(buggyLiveVars e).contains x

/-- Theorem 1 (Preservation / Frame): if two environments agree on all `liveVars e`,
    they evaluate `e` to the exact same value. -/
theorem eval_agree_on_live (e : Expr) (env1 env2 : Nat → Nat)
    (h : ∀ v, v ∈ liveVars e → env1 v = env2 v) :
    eval env1 e = eval env2 e := by
  induction e with
  | lit _ => rfl
  | var x => exact h x (by simp [liveVars])
  | bin e1 e2 ih1 ih2 =>
      simp only [eval]
      rw [ih1 (fun v hv => h v (by simp [liveVars, hv])),
          ih2 (fun v hv => h v (by simp [liveVars, hv]))]
  | ite c t e ihc iht ihe =>
      simp only [eval]
      rw [ihc (fun v hv => h v (by simp [liveVars, hv])),
          iht (fun v hv => h v (by simp [liveVars, hv])),
          ihe (fun v hv => h v (by simp [liveVars, hv]))]

/-- Theorem 2 (Soundness): any semantically read variable is collected in `liveVars e`. -/
theorem semRead_implies_live (x : Nat) (e : Expr) (hread : semRead x e) :
    x ∈ liveVars e := by
  rcases hread with ⟨env1, env2, hagree, hneq⟩
  by_cases hx : x ∈ liveVars e
  · exact hx
  · exfalso
    apply hneq
    exact eval_agree_on_live e env1 env2 (fun v hv => hagree v (fun heq => hx (heq ▸ hv)))

/-- Theorem 3 (Zero False Unused Warnings): no semantically read variable triggers `W_UNUSED_LOCAL`. -/
theorem no_false_unused_warning_sound (x : Nat) (e : Expr) (hread : semRead x e) :
    emitsUnusedWarn x e = false := by
  have hmem : x ∈ liveVars e := semRead_implies_live x e hread
  simp [emitsUnusedWarn, isLive, hmem]

/-- Theorem 4 (Chained `if/else if/else` Arm Coverage): every variable live in any arm
    (primary or secondary `else if`) condition or body is live in the full chain. -/
theorem chainIf_arm_live (arms : List (Expr × Expr)) (elseB c t : Expr) (x : Nat)
    (harm : (c, t) ∈ arms) (hx : x ∈ liveVars c ∨ x ∈ liveVars t) :
    x ∈ liveVars (chainIf arms elseB) := by
  induction arms with
  | nil => cases harm
  | cons hd tl ih =>
      rcases hd with ⟨c0, t0⟩
      simp only [List.mem_cons] at harm
      rcases harm with heq | htail
      · cases heq
        simp only [chainIf, liveVars, List.mem_append]
        rcases hx with hxc | hxt
        · exact Or.inl (Or.inl hxc)
        · exact Or.inl (Or.inr hxt)
      · simp only [chainIf, liveVars, List.mem_append]
        exact Or.inr (ih htail)

/-- Theorem 5 (Chained `if/else if/else` Trailing `else` Coverage): every variable live in
    the final `else` branch is live in the full chain. -/
theorem chainIf_else_live (arms : List (Expr × Expr)) (e : Expr) (x : Nat)
    (hx : x ∈ liveVars e) :
    x ∈ liveVars (chainIf arms e) := by
  induction arms with
  | nil => exact hx
  | cons hd tl ih =>
      rcases hd with ⟨c0, t0⟩
      simp only [chainIf, liveVars, List.mem_append]
      exact Or.inr ih

/-- Concrete S3 chained conditional: `if v0 { 1 } else if v1 { v2 } else { 0 }`.
    Local variable `v2` (id = 2) is only read in the secondary `else if` branch. -/
def s3ChainExpr : Expr :=
  chainIf [(.var 0, .lit 1), (.var 1, .var 2)] (.lit 0)

/-- Theorem 6 (Negative Control #1 — Buggy Liveness Counterexample):
    `v2` is semantically read in `s3ChainExpr`; the sound analyzer emits no false warning,
    whereas `buggyEmitsUnusedWarn` falsely reports `v2` as unused. -/
theorem buggy_liveness_false_warning_counterexample :
    semRead 2 s3ChainExpr ∧
    emitsUnusedWarn 2 s3ChainExpr = false ∧
    buggyEmitsUnusedWarn 2 s3ChainExpr = true := by
  refine ⟨?_, by decide, by decide⟩
  refine ⟨(fun v => if v == 1 then 1 else 0),
          (fun v => if v == 1 then 1 else if v == 2 then 7 else 0), ?_, by decide⟩
  intro y hy
  cases y with
  | zero => rfl
  | succ n =>
      cases n with
      | zero => rfl
      | succ m =>
          cases m with
          | zero => exact absurd rfl hy
          | succ _ => rfl

/-! ## Part 2: Primary-vs-Recovery Error-Cascade Suppression (Req #18) -/

/-- Diagnostic codes modeling `zed/selfhost/check/err_cascade_filter.zed`. -/
inductive DiagCode where
  | resUnresolved | importNotFound | parseErr | unknownType | typeMismatch
  | unknownField | notCallable | unusedLocal | otherHardErr | otherWarning
  deriving Repr, DecidableEq

/-- Checker diagnostic record with span, optional primary symbol, and optional function scope. -/
structure CheckDiag where
  code : DiagCode
  spanStart : Nat
  spanEnd : Nat
  sym : Option Nat
  fnId : Option Nat
  mentionsSentinel : Bool
  deriving Repr, DecidableEq

/-- Causal role matching `DiagRole` in `err_cascade_filter.zed`. -/
inductive DiagRole where
  | primaryError | recoveryCascadeWarning | standaloneWarning
  deriving Repr, DecidableEq

def isRule1Root : DiagCode → Bool
  | .resUnresolved | .importNotFound | .parseErr => true
  | _ => false

def isHardError : DiagCode → Bool
  | .unusedLocal | .otherWarning => false
  | _ => true

def isRule1Secondary : DiagCode → Bool
  | .typeMismatch | .unknownType | .unknownField | .notCallable => true
  | _ => false

def isRule2Secondary : DiagCode → Bool
  | .typeMismatch | .unknownField | .notCallable => true
  | _ => false

def isUnusedCode : DiagCode → Bool
  | .unusedLocal => true
  | _ => false

def spansOverlap (a b : CheckDiag) : Bool :=
  if a.spanStart < a.spanEnd && b.spanStart < b.spanEnd then
    decide (a.spanStart < b.spanEnd ∧ b.spanStart < a.spanEnd)
  else
    decide (a.spanStart ≤ b.spanEnd ∧ b.spanStart ≤ a.spanEnd)

def symMatches : Option Nat → Option Nat → Bool
  | some c, some r => c == r
  | _, _ => false

def rule1ScopeMatches (r d : CheckDiag) : Bool :=
  r.code == .importNotFound || r.fnId.isNone || d.fnId.isNone || r.fnId == d.fnId

/-- Rule 1: root parse/import/unresolved error suppresses overlapping, sentinel, or same-symbol secondary. -/
def rule1Suppresses (r d : CheckDiag) : Bool :=
  isRule1Root r.code && isRule1Secondary d.code && rule1ScopeMatches r d &&
    (spansOverlap r d || d.mentionsSentinel || symMatches d.sym r.sym)

/-- Rule 2: function-local poisoned binding (`E_RES_UNRESOLVED` / `E_UNKNOWN_TYPE`) suppresses secondary. -/
def isPoisonRoot (r : CheckDiag) : Bool :=
  r.fnId.isSome && r.sym.isSome && (r.code == .resUnresolved || r.code == .unknownType)

def rule2Suppresses (r d : CheckDiag) : Bool :=
  isPoisonRoot r && isRule2Secondary d.code && r.fnId == d.fnId &&
    (symMatches d.sym r.sym || (d.mentionsSentinel && (d.sym.isNone || symMatches d.sym r.sym)))

/-- Rule 3: any non-unused hard error in function `fnId` suppresses `W_UNUSED_LOCAL` in that function. -/
def rule3Suppresses (r d : CheckDiag) : Bool :=
  isUnusedCode d.code && d.fnId.isSome && r.fnId == d.fnId &&
    isHardError r.code && !isUnusedCode r.code

def suppressedBy (r d : CheckDiag) : Bool :=
  rule1Suppresses r d || rule2Suppresses r d || rule3Suppresses r d

/-- Order-independent suppression predicate over a batch `ds`. -/
def isSuppressedIn (ds : List CheckDiag) (d : CheckDiag) : Bool :=
  ds.any (fun r => (r != d) && suppressedBy r d)

/-- Causal role classifier matching `classify_diag_role` in `err_cascade_filter.zed`. -/
def classifyRole (ds : List CheckDiag) (d : CheckDiag) : DiagRole :=
  if isSuppressedIn ds d then .recoveryCascadeWarning
  else if isHardError d.code && !isUnusedCode d.code then .primaryError
  else .standaloneWarning

/-- Sound cascade filter retaining all non-suppressed diagnostics. -/
def filterCascades (ds : List CheckDiag) : List CheckDiag :=
  ds.filter (fun d => !isSuppressedIn ds d)

/-- Buggy cascade filter: drops any non-root error whenever the same function has a Rule 1 root,
    ignoring symbol and span independence. -/
def buggyFilterDropSameFn (ds : List CheckDiag) : List CheckDiag :=
  ds.filter (fun d =>
    isRule1Root d.code ||
    !(ds.any (fun r => (r != d) && isRule1Root r.code && r.fnId == d.fnId)))

/-- Theorem 7 (Monotonicity of Derivative Error Suppression):
    expanding the diagnostic batch never un-suppresses a previously suppressed error. -/
theorem suppressed_monotone (ds1 ds2 : List CheckDiag) (d : CheckDiag)
    (hsub : ∀ r, r ∈ ds1 → r ∈ ds2) (hsup : isSuppressedIn ds1 d = true) :
    isSuppressedIn ds2 d = true := by
  simp only [isSuppressedIn, List.any_eq_true] at hsup ⊢
  rcases hsup with ⟨r, hr1, hcond⟩
  exact ⟨r, hsub r hr1, hcond⟩

/-- Theorem 8 (Monotone Contraction of Filtered Output):
    if `ds1 ⊆ ds2` and `d` is suppressed in `ds1`, `d` cannot appear in `filterCascades ds2`. -/
theorem filterCascades_monotone_drop (ds1 ds2 : List CheckDiag) (d : CheckDiag)
    (hsub : ∀ r, r ∈ ds1 → r ∈ ds2) (hsup : isSuppressedIn ds1 d = true) :
    d ∉ filterCascades ds2 := by
  intro hmem
  simp only [filterCascades, List.mem_filter, Bool.not_eq_true'] at hmem
  have hsup2 := suppressed_monotone ds1 ds2 d hsub hsup
  rw [hsup2] at hmem
  exact Bool.false_ne_true hmem.2.symm

/-- Theorem 9 (Primary Root Preservation): Rule 1 roots (`E_RES_UNRESOLVED`, `E_IMPORT_NOT_FOUND`,
    `E_PARSE_*`) are never suppressed and always classify as `.primaryError`. -/
theorem primary_root_never_suppressed (ds : List CheckDiag) (d : CheckDiag)
    (hroot : isRule1Root d.code = true) :
    isSuppressedIn ds d = false ∧ classifyRole ds d = .primaryError := by
  have hnot : ∀ r, suppressedBy r d = false := by
    intro r
    cases hc : d.code <;> simp [hc, isRule1Root] at hroot
    all_goals simp [suppressedBy, rule1Suppresses, rule2Suppresses, rule3Suppresses,
                    isRule1Secondary, isRule2Secondary, isUnusedCode, hc]
  have hsup : isSuppressedIn ds d = false := by
    simp only [isSuppressedIn, List.any_eq_false]
    intro r _
    simp [hnot r]
  have hhard : isHardError d.code = true ∧ isUnusedCode d.code = false := by
    cases hc : d.code <;> simp [hc, isRule1Root] at hroot
    all_goals simp [isHardError, isUnusedCode]
  exact ⟨hsup, by simp [classifyRole, hsup, hhard.1, hhard.2]⟩

/-- Theorem 10 (Independent Hard Error Preservation): an `otherHardErr` is never suppressed
    and is always retained in `filterCascades ds`. -/
theorem independent_hard_error_preserved (ds : List CheckDiag) (d : CheckDiag)
    (hmem : d ∈ ds) (hcode : d.code = .otherHardErr) :
    d ∈ filterCascades ds ∧ classifyRole ds d = .primaryError := by
  have hsup : isSuppressedIn ds d = false := by
    simp only [isSuppressedIn, List.any_eq_false]
    intro r _
    simp [suppressedBy, rule1Suppresses, rule2Suppresses, rule3Suppresses,
          isRule1Secondary, isRule2Secondary, isUnusedCode, hcode]
  exact ⟨by simp [filterCascades, hmem, hsup],
         by simp [classifyRole, hsup, hcode, isHardError, isUnusedCode]⟩

/-- Theorem 11 (Rule 3 Soundness — Unused-Local Silencing Under Function Hard Errors):
    a `W_UNUSED_LOCAL` in function `fid` is classified as `.recoveryCascadeWarning` and dropped
    whenever any non-unused hard error exists in function `fid`. -/
theorem unused_suppressed_under_fn_hard_error (ds : List CheckDiag) (r d : CheckDiag) (fid : Nat)
    (hr_mem : r ∈ ds) (hr_hard : isHardError r.code = true) (hr_fn : r.fnId = some fid)
    (hd_unused : d.code = .unusedLocal) (hd_fn : d.fnId = some fid) :
    classifyRole ds d = .recoveryCascadeWarning ∧ d ∉ filterCascades ds := by
  have hne : r ≠ d := by
    intro heq
    rw [heq, hd_unused] at hr_hard
    simp [isHardError] at hr_hard
  have hr_not_unused : isUnusedCode r.code = false := by
    cases hc : r.code <;> simp [hc, isHardError] at hr_hard
    all_goals simp [isUnusedCode]
  have hsup : isSuppressedIn ds d = true := by
    simp only [isSuppressedIn, List.any_eq_true]
    refine ⟨r, hr_mem, ?_⟩
    have hbne : (r != d) = true := bne_iff_ne.mpr hne
    have hd_is_u : isUnusedCode d.code = true := by simp [hd_unused, isUnusedCode]
    simp [hbne, suppressedBy, rule3Suppresses, hd_is_u, hd_fn, hr_fn, hr_hard, hr_not_unused]
  exact ⟨by simp [classifyRole, hsup], by simp [filterCascades, hsup]⟩

/-- Theorem 12 (Standalone Warning Preservation): if function `fid` has no hard errors,
    `W_UNUSED_LOCAL` is classified as `.standaloneWarning` and preserved. -/
theorem standalone_unused_preserved_when_fn_clean (ds : List CheckDiag) (d : CheckDiag) (fid : Nat)
    (hmem : d ∈ ds) (hd_unused : d.code = .unusedLocal) (hd_fn : d.fnId = some fid)
    (hclean : ∀ r ∈ ds, r.fnId = some fid → isHardError r.code = false) :
    classifyRole ds d = .standaloneWarning ∧ d ∈ filterCascades ds := by
  have hsup : isSuppressedIn ds d = false := by
    simp only [isSuppressedIn, List.any_eq_false]
    intro r hr
    by_cases hfn : r.fnId = some fid
    · have hnh := hclean r hr hfn
      simp [suppressedBy, rule1Suppresses, rule2Suppresses, rule3Suppresses,
            isRule1Secondary, isRule2Secondary, hd_unused, hnh]
    · have hbeq : (r.fnId == d.fnId) = false := by rw [hd_fn]; exact beq_false_of_ne hfn
      simp [suppressedBy, rule1Suppresses, rule2Suppresses, rule3Suppresses,
            isRule1Secondary, isRule2Secondary, hd_unused, hbeq]
  exact ⟨by simp [classifyRole, hsup, hd_unused, isHardError],
         by simp [filterCascades, hmem, hsup]⟩

/-- Theorem 13 (Exact Count Conservation): retained + suppressed = total input diagnostics. -/
theorem filterCascades_conservation (ds : List CheckDiag) :
    (filterCascades ds).length + (ds.filter (isSuppressedIn ds)).length = ds.length := by
  have haux : ∀ (l : List CheckDiag) (p : CheckDiag → Bool),
      (l.filter (fun x => !p x)).length + (l.filter p).length = l.length := by
    intro l p
    induction l with
    | nil => rfl
    | cons a t ih => cases hpa : p a <;> simp [List.filter, hpa] <;> omega
  exact haux ds (isSuppressedIn ds)

/-- Concrete Req #18 batch: two independent errors in function `fid = 1` on disjoint spans/symbols. -/
def req18RootDiag : CheckDiag :=
  { code := .resUnresolved, spanStart := 10, spanEnd := 15, sym := some 1,
    fnId := some 1, mentionsSentinel := false }

def req18IndepDiag : CheckDiag :=
  { code := .otherHardErr, spanStart := 40, spanEnd := 48, sym := some 2,
    fnId := some 1, mentionsSentinel := false }

def req18Batch : List CheckDiag := [req18RootDiag, req18IndepDiag]

/-- Theorem 14 (Negative Control #2 — Over-Suppression Counterexample):
    `filterCascades` retains both independent errors, while `buggyFilterDropSameFn` drops
    `req18IndepDiag` merely because it shares `fnId = some 1`. -/
theorem buggy_over_suppression_counterexample :
    req18IndepDiag ∈ filterCascades req18Batch ∧
    req18IndepDiag ∉ buggyFilterDropSameFn req18Batch := by
  decide

/-! ## Part 3: End-to-End Integration (S3 Liveness + Req #18 Cascade Filter) -/

/-- Combined pipeline: emits `W_UNUSED_LOCAL` for `(x, fid)` if `emitsUnusedWarn x e` holds,
    then runs `filterCascades` over the combined diagnostic batch. -/
def combinedUnusedDiags (x fid : Nat) (e : Expr) (prior : List CheckDiag) : List CheckDiag :=
  let cand : CheckDiag :=
    { code := .unusedLocal, spanStart := 0, spanEnd := 1, sym := some x,
      fnId := some fid, mentionsSentinel := false }
  filterCascades (if emitsUnusedWarn x e then cand :: prior else prior)

/-- Theorem 15 (End-to-End S3 + Req #18 Soundness):
    if local `x` is semantically read in `e` (including any secondary `else if`/`else` branch),
    OR if function `fid` already carries a hard error in `prior`, then the combined pipeline
    emits no `W_UNUSED_LOCAL` diagnostic. -/
theorem combined_s3_req18_no_spurious_unused
    (x fid : Nat) (e : Expr) (prior : List CheckDiag)
    (hprior_no : ∀ d ∈ prior, d.code ≠ .unusedLocal)
    (hguard : semRead x e ∨ ∃ r ∈ prior, isHardError r.code = true ∧ r.fnId = some fid) :
    ∀ d ∈ combinedUnusedDiags x fid e prior, d.code ≠ .unusedLocal := by
  intro d hd
  simp only [combinedUnusedDiags] at hd
  rcases hguard with hread | ⟨r, hr_mem, hr_hard, hr_fn⟩
  · have hnowarn := no_false_unused_warning_sound x e hread
    simp only [hnowarn, Bool.false_eq_true, ↓reduceIte, filterCascades, List.mem_filter] at hd
    exact hprior_no d hd.1
  · split at hd
    · let cand : CheckDiag :=
        { code := .unusedLocal, spanStart := 0, spanEnd := 1, sym := some x,
          fnId := some fid, mentionsSentinel := false }
      have hmem_raw : d ∈ cand :: prior := (List.mem_filter.mp hd).1
      rcases List.mem_cons.mp hmem_raw with rfl | hdp
      · exfalso
        exact (unused_suppressed_under_fn_hard_error (cand :: prior) r cand fid
          (List.mem_cons_of_mem _ hr_mem) hr_hard hr_fn rfl rfl).2 hd
      · exact hprior_no d hdp
    · exact hprior_no d (List.mem_filter.mp hd).1

end CodexS3ChainedCondLivenessSound

#print axioms CodexS3ChainedCondLivenessSound.eval_agree_on_live
#print axioms CodexS3ChainedCondLivenessSound.semRead_implies_live
#print axioms CodexS3ChainedCondLivenessSound.no_false_unused_warning_sound
#print axioms CodexS3ChainedCondLivenessSound.chainIf_arm_live
#print axioms CodexS3ChainedCondLivenessSound.chainIf_else_live
#print axioms CodexS3ChainedCondLivenessSound.buggy_liveness_false_warning_counterexample
#print axioms CodexS3ChainedCondLivenessSound.suppressed_monotone
#print axioms CodexS3ChainedCondLivenessSound.filterCascades_monotone_drop
#print axioms CodexS3ChainedCondLivenessSound.primary_root_never_suppressed
#print axioms CodexS3ChainedCondLivenessSound.independent_hard_error_preserved
#print axioms CodexS3ChainedCondLivenessSound.unused_suppressed_under_fn_hard_error
#print axioms CodexS3ChainedCondLivenessSound.standalone_unused_preserved_when_fn_clean
#print axioms CodexS3ChainedCondLivenessSound.filterCascades_conservation
#print axioms CodexS3ChainedCondLivenessSound.buggy_over_suppression_counterexample
#print axioms CodexS3ChainedCondLivenessSound.combined_s3_req18_no_spurious_unused
