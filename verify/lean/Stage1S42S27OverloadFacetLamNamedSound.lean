/-
  Wave 56 — Stage 1 S42 Arity-Keyed Overload Facet/Range/Unit Checking &
            S27 Lambda Named-Argument Permutation Soundness.
  1. S42: Overloaded function environments keyed by `(Name, Arity)` carrying
     per-parameter `(RangeBound, UnitExp, SecretTaint)` facets. Proves disjoint
     arity signatures never shadow or drop checks on sibling overloads, and
     accepted calls enforce range, unit, and non-interference taint invariants.
  2. S27: Lambda named-argument resolution as a finite map from call-site labels
     to parameter indices. Proves fail-closed rejection of unknown, duplicate,
     and missing labels, exact bijection between call-site and parameter indices,
     order-independence across permutations, and positional evaluation parity.
  3. Combined S42 + S27 master soundness and constructive negative controls.
  Standalone zero-trust Lean 4.36 proof (core Init only, zero external imports).
-/

namespace ZedVerify.Stage1S42S27OverloadFacetLamNamedSound

/-! === PART 1: S42 FACET DOMAINS (RANGE, UNIT EXPONENTS, SECRET TAINT) === -/

inductive RangeBound where
  | unbounded
  | bounded (lo hi : Int)
  deriving DecidableEq, Repr

def RangeBound.Satisfies (b : RangeBound) (v : Int) : Prop :=
  match b with | .unbounded => True | .bounded lo hi => lo ≤ v ∧ v ≤ hi

def RangeBound.check (b : RangeBound) (v : Int) : Bool :=
  match b with | .unbounded => true | .bounded lo hi => decide (lo ≤ v ∧ v ≤ hi)

def RangeBound.Refines (a b : RangeBound) : Prop :=
  match a, b with
  | _, .unbounded => True
  | .unbounded, .bounded _ _ => False
  | .bounded lo₁ hi₁, .bounded lo₂ hi₂ => lo₂ ≤ lo₁ ∧ hi₁ ≤ hi₂

theorem RangeBound.check_eq_true_iff (b : RangeBound) (v : Int) :
    b.check v = true ↔ b.Satisfies v := by
  cases b <;> simp [RangeBound.check, RangeBound.Satisfies]

theorem RangeBound.refines_trans {a b c : RangeBound}
    (hab : a.Refines b) (hbc : b.Refines c) : a.Refines c := by
  cases a <;> cases b <;> cases c <;> simp [RangeBound.Refines] at hab hbc ⊢ <;> omega

theorem RangeBound.refines_sound {a b : RangeBound} {v : Int}
    (hsub : a.Refines b) (hsat : a.Satisfies v) : b.Satisfies v := by
  cases a <;> cases b <;> simp [RangeBound.Refines, RangeBound.Satisfies] at hsub hsat ⊢ <;> omega

structure UnitExp where
  mExp : Int
  sExp : Int
  kgExp : Int
  deriving DecidableEq, Repr

def UnitExp.dimless : UnitExp := ⟨0, 0, 0⟩
def UnitExp.mul (u₁ u₂ : UnitExp) : UnitExp := ⟨u₁.mExp + u₂.mExp, u₁.sExp + u₂.sExp, u₁.kgExp + u₂.kgExp⟩
def UnitExp.div (u₁ u₂ : UnitExp) : UnitExp := ⟨u₁.mExp - u₂.mExp, u₁.sExp - u₂.sExp, u₁.kgExp - u₂.kgExp⟩

theorem UnitExp.mul_comm (u₁ u₂ : UnitExp) : u₁.mul u₂ = u₂.mul u₁ := by
  cases u₁; cases u₂; simp only [UnitExp.mul]; congr 1 <;> omega

theorem UnitExp.mul_div_cancel (u₁ u₂ : UnitExp) : (u₁.mul u₂).div u₂ = u₁ := by
  cases u₁; cases u₂; simp [UnitExp.mul, UnitExp.div, Int.add_sub_cancel]

inductive SecretTaint where
  | pub
  | secret
  deriving DecidableEq, Repr

def SecretTaint.flowsTo (src dst : SecretTaint) : Bool :=
  match src, dst with
  | .pub, _ => true
  | .secret, .secret => true
  | .secret, .pub => false

theorem SecretTaint.flowsTo_properties :
    (∀ t : SecretTaint, t.flowsTo t = true) ∧
    (∀ a b c : SecretTaint, a.flowsTo b = true → b.flowsTo c = true → a.flowsTo c = true) ∧
    (SecretTaint.secret.flowsTo SecretTaint.pub = false) := by
  refine ⟨fun t => by cases t <;> rfl, ?_, rfl⟩
  intro a b c hab hbc; cases a <;> cases b <;> cases c <;> simp [SecretTaint.flowsTo] at hab hbc ⊢

/-! === PART 2: S42 ARITY-KEYED OVERLOAD ENVIRONMENT & FACET CHECKING === -/

structure ParamFacet where
  range : RangeBound
  unit : UnitExp
  taint : SecretTaint
  deriving DecidableEq, Repr

structure ArgVal where
  val : Int
  unit : UnitExp
  taint : SecretTaint
  deriving DecidableEq, Repr

def ParamFacet.Satisfies (f : ParamFacet) (a : ArgVal) : Prop :=
  f.range.Satisfies a.val ∧ a.unit = f.unit ∧ a.taint.flowsTo f.taint = true

def ParamFacet.checkArg (f : ParamFacet) (a : ArgVal) : Bool :=
  f.range.check a.val && decide (a.unit = f.unit) && a.taint.flowsTo f.taint

theorem ParamFacet.checkArg_eq_true_iff (f : ParamFacet) (a : ArgVal) :
    f.checkArg a = true ↔ f.Satisfies a := by
  unfold ParamFacet.checkArg ParamFacet.Satisfies
  simp [Bool.and_eq_true, RangeBound.check_eq_true_iff, and_assoc]

def checkArgs : List ParamFacet → List ArgVal → Bool
  | [], [] => true
  | f :: fs, a :: as => f.checkArg a && checkArgs fs as
  | _, _ => false

theorem checkArgs_eq_true_iff (params : List ParamFacet) (args : List ArgVal) :
    checkArgs params args = true ↔
      ∃ hlen : args.length = params.length,
        ∀ (i : Nat) (hi : i < params.length),
          (params[i]'hi).Satisfies (args[i]'(hlen ▸ hi)) := by
  induction params generalizing args with
  | nil =>
    cases args with
    | nil => exact ⟨fun _ => ⟨rfl, fun _ hi => by cases hi⟩, fun _ => rfl⟩
    | cons _ _ => simp [checkArgs]
  | cons f fs ih =>
    cases args with
    | nil => simp [checkArgs]
    | cons a as =>
      simp only [checkArgs, Bool.and_eq_true, ParamFacet.checkArg_eq_true_iff, ih]
      constructor
      · rintro ⟨hhead, hlen, htail⟩
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact hhead
        | succ j => exact htail j (by simpa using hi)
      · rintro ⟨hlen, hall⟩
        refine ⟨hall 0 (Nat.zero_lt_succ _), by simpa using hlen, fun j hj =>
          hall (j + 1) (Nat.succ_lt_succ hj)⟩

structure OverloadSig where
  name : String
  params : List ParamFacet
  deriving DecidableEq, Repr

def OverloadSig.arity (s : OverloadSig) : Nat := s.params.length

abbrev OverloadEnv := List OverloadSig

def OverloadEnv.register (env : OverloadEnv) (sig : OverloadSig) : OverloadEnv := sig :: env

def OverloadEnv.lookup (env : OverloadEnv) (name : String) (arity : Nat) : Option OverloadSig :=
  match env with
  | [] => none
  | sig :: rest => if sig.name = name ∧ sig.arity = arity then some sig else OverloadEnv.lookup rest name arity

inductive CallCheckErr where
  | noMatchingArity
  | facetViolation
  deriving DecidableEq, Repr

inductive CallCheckResult where
  | ok (sig : OverloadSig)
  | err (e : CallCheckErr)
  deriving DecidableEq, Repr

def OverloadEnv.checkCall (env : OverloadEnv) (name : String) (args : List ArgVal) : CallCheckResult :=
  match env.lookup name args.length with
  | none => .err .noMatchingArity
  | some sig => if checkArgs sig.params args then .ok sig else .err .facetViolation

theorem OverloadEnv.lookup_register_same (env : OverloadEnv) (sig : OverloadSig) :
    (env.register sig).lookup sig.name sig.arity = some sig := by
  simp [OverloadEnv.register, OverloadEnv.lookup]

theorem OverloadEnv.lookup_register_disjoint_arity (env : OverloadEnv) (sig : OverloadSig)
    (name : String) (arity : Nat) (hneq : sig.arity ≠ arity) :
    (env.register sig).lookup name arity = env.lookup name arity := by
  have h : ¬ (sig.name = name ∧ sig.arity = arity) := fun ⟨_, ha⟩ => hneq ha
  simp [OverloadEnv.register, OverloadEnv.lookup, h]

theorem OverloadEnv.lookup_register_disjoint_name (env : OverloadEnv) (sig : OverloadSig)
    (name : String) (arity : Nat) (hneq : sig.name ≠ name) :
    (env.register sig).lookup name arity = env.lookup name arity := by
  have h : ¬ (sig.name = name ∧ sig.arity = arity) := fun ⟨hn, _⟩ => hneq hn
  simp [OverloadEnv.register, OverloadEnv.lookup, h]

theorem OverloadEnv.checkCall_register_disjoint_arity (env : OverloadEnv) (sig : OverloadSig)
    (name : String) (args : List ArgVal) (hneq : sig.arity ≠ args.length) :
    (env.register sig).checkCall name args = env.checkCall name args := by
  unfold OverloadEnv.checkCall
  rw [OverloadEnv.lookup_register_disjoint_arity env sig name args.length hneq]

theorem OverloadEnv.checkCall_append_disjoint_arities (siblings env : OverloadEnv)
    (name : String) (args : List ArgVal)
    (hdisj : ∀ s ∈ siblings, s.arity ≠ args.length) :
    OverloadEnv.checkCall (siblings ++ env) name args = env.checkCall name args := by
  induction siblings with
  | nil => rfl
  | cons s rest ih =>
    have hs : s.arity ≠ args.length := hdisj s (List.Mem.head rest)
    have hrest : ∀ s' ∈ rest, s'.arity ≠ args.length := fun s' hm => hdisj s' (List.Mem.tail s hm)
    change OverloadEnv.checkCall (OverloadEnv.register (rest ++ env) s) name args = env.checkCall name args
    rw [OverloadEnv.checkCall_register_disjoint_arity _ s name args hs]
    exact ih hrest

theorem OverloadEnv.checkCall_ok_sound (env : OverloadEnv) (name : String) (args : List ArgVal)
    (sig : OverloadSig) (hok : env.checkCall name args = .ok sig) :
    env.lookup name args.length = some sig ∧
    ∃ hlen : args.length = sig.params.length,
      ∀ (i : Nat) (hi : i < sig.params.length),
        (sig.params[i]'hi).Satisfies (args[i]'(hlen ▸ hi)) := by
  unfold OverloadEnv.checkCall at hok
  cases hlu : env.lookup name args.length with
  | none => simp [hlu] at hok
  | some s =>
    simp only [hlu] at hok
    cases hchk : checkArgs s.params args with
    | false => simp [hchk] at hok
    | true =>
      simp only [hchk, ↓reduceIte, CallCheckResult.ok.injEq] at hok
      subst hok
      exact ⟨rfl, (checkArgs_eq_true_iff s.params args).mp hchk⟩

theorem OverloadEnv.checkCall_rejects_secret_to_public (env : OverloadEnv) (name : String)
    (args : List ArgVal) (sig : OverloadSig)
    (hlu : env.lookup name args.length = some sig)
    (i : Nat) (hi : i < sig.params.length) (hia : i < args.length)
    (hpub : (sig.params[i]'hi).taint = .pub)
    (hsec : (args[i]'hia).taint = .secret) :
    env.checkCall name args = .err .facetViolation := by
  unfold OverloadEnv.checkCall
  rw [hlu]
  cases hchk : checkArgs sig.params args with
  | false => simp [hchk]
  | true =>
    exfalso
    rcases (checkArgs_eq_true_iff sig.params args).mp hchk with ⟨hlen, hall⟩
    rcases hall i hi with ⟨_, _, hflow⟩
    have heq : (args[i]'(hlen ▸ hi)) = (args[i]'hia) := rfl
    rw [heq, hsec, hpub] at hflow
    cases hflow

/-- Buggy name-only lookup modeled as a constructive negative control for S42. -/
def nameOnlyLookup (env : OverloadEnv) (name : String) : Option OverloadSig :=
  match env with
  | [] => none
  | sig :: rest => if sig.name = name then some sig else nameOnlyLookup rest name

theorem s42_nameOnly_shadow_vs_arityKeyed_counterexample :
    let meters : UnitExp := ⟨1, 0, 0⟩
    let sig1 : OverloadSig := ⟨"scale", [⟨.bounded 0 100, meters, .pub⟩]⟩
    let sig2 : OverloadSig := ⟨"scale", [⟨.unbounded, .dimless, .secret⟩, ⟨.unbounded, .dimless, .secret⟩]⟩
    let env : OverloadEnv := OverloadEnv.register [sig1] sig2
    let badArg : ArgVal := ⟨999, .dimless, .secret⟩
    nameOnlyLookup env "scale" = some sig2 ∧
    env.lookup "scale" 1 = some sig1 ∧
    env.checkCall "scale" [badArg] = .err .facetViolation := by
  decide

/-! === PART 3: S27 LAMBDA NAMED-ARGUMENT PERMUTATION SOUNDNESS === -/

inductive NamedArgErr where
  | unknownLabel (lbl : String)
  | duplicateLabel (lbl : String)
  | missingParam (param : String)
  deriving DecidableEq, Repr

def hasStr (xs : List String) (s : String) : Bool :=
  match xs with
  | [] => false
  | x :: rest => decide (x = s) || hasStr rest s

theorem hasStr_eq_true_iff (xs : List String) (s : String) :
    hasStr xs s = true ↔ s ∈ xs := by
  induction xs with
  | nil => simp [hasStr]
  | cons x rest ih =>
    simp only [hasStr, Bool.or_eq_true, decide_eq_true_eq, ih, List.mem_cons]
    exact ⟨fun h => h.elim (fun e => Or.inl e.symm) Or.inr,
           fun h => h.elim (fun e => Or.inl e.symm) Or.inr⟩

inductive AllDistinct {α : Type} : List α → Prop where
  | nil : AllDistinct []
  | cons {x : α} {xs : List α} : x ∉ xs → AllDistinct xs → AllDistinct (x :: xs)

def findParamIdx (params : List String) (lbl : String) : Option Nat :=
  match params with
  | [] => none
  | p :: rest => if p = lbl then some 0 else (findParamIdx rest lbl).map (· + 1)

theorem findParamIdx_sound {params : List String} {lbl : String} {idx : Nat}
    (h : findParamIdx params lbl = some idx) :
    ∃ hi : idx < params.length, params[idx]'hi = lbl := by
  induction params generalizing idx with
  | nil => simp [findParamIdx] at h
  | cons p rest ih =>
    unfold findParamIdx at h
    split at h
    · rename_i heq; cases h; exact ⟨Nat.zero_lt_succ _, heq⟩
    · cases hrest : findParamIdx rest lbl with
      | none => simp [hrest] at h
      | some j =>
        simp only [hrest, Option.map_some, Option.some.injEq] at h
        subst h
        rcases ih hrest with ⟨hj, hget⟩
        exact ⟨Nat.succ_lt_succ hj, hget⟩

theorem findParamIdx_complete {params : List String} {lbl : String} (hm : lbl ∈ params) :
    ∃ idx, findParamIdx params lbl = some idx := by
  induction params with
  | nil => cases hm
  | cons p rest ih =>
    unfold findParamIdx
    by_cases hpeq : p = lbl
    · exact ⟨0, by simp [hpeq]⟩
    · simp only [hpeq, ↓reduceIte]
      cases hm with
      | head => exact absurd rfl hpeq
      | tail _ htail =>
        rcases ih htail with ⟨j, hj⟩
        exact ⟨j + 1, by simp [hj]⟩

theorem findParamIdx_getElem {params : List String} (hnd : AllDistinct params)
    (i : Nat) (hi : i < params.length) :
    findParamIdx params (params[i]'hi) = some i := by
  induction hnd generalizing i with
  | nil => cases hi
  | @cons p rest hnotmem _ ih =>
    cases i with
    | zero => simp [findParamIdx]
    | succ j =>
      have hj : j < rest.length := by simpa using hi
      have hget : (p :: rest)[j + 1]'hi = rest[j]'hj := rfl
      rw [hget]; unfold findParamIdx
      have hneq : p ≠ rest[j]'hj := fun heq => hnotmem (heq ▸ List.getElem_mem hj)
      simp [hneq, ih j hj]

def lookupNamed {α : Type} (call : List (String × α)) (lbl : String) : Option α :=
  match call with
  | [] => none
  | (k, v) :: rest => if k = lbl then some v else lookupNamed rest lbl

theorem lookupNamed_mem {α : Type} {call : List (String × α)} {lbl : String} {v : α}
    (h : lookupNamed call lbl = some v) : (lbl, v) ∈ call := by
  induction call with
  | nil => simp [lookupNamed] at h
  | cons kv rest ih =>
    rcases kv with ⟨k, w⟩; unfold lookupNamed at h
    split at h
    · rename_i heq; cases h; subst heq; exact List.Mem.head rest
    · exact List.Mem.tail _ (ih h)

theorem lookupNamed_of_mem_distinct {α : Type} {call : List (String × α)}
    (hnd : AllDistinct (call.map Prod.fst)) {lbl : String} {v : α}
    (hm : (lbl, v) ∈ call) : lookupNamed call lbl = some v := by
  induction call with
  | nil => cases hm
  | cons kv rest ih =>
    rcases kv with ⟨k, w⟩
    cases hnd with
    | cons hnotmem hndRest =>
      cases hm with
      | head => simp [lookupNamed]
      | tail _ htail =>
        have hneq : k ≠ lbl := fun heq => hnotmem (heq ▸ List.mem_map.mpr ⟨(lbl, v), htail, rfl⟩)
        simp [lookupNamed, hneq, ih hndRest htail]

def validateCallLabels {α : Type} (params : List String)
    (call : List (String × α)) (seen : List String := []) : Except NamedArgErr Unit :=
  match call with
  | [] => .ok ()
  | (lbl, _) :: rest =>
    if !hasStr params lbl then .error (.unknownLabel lbl)
    else if hasStr seen lbl then .error (.duplicateLabel lbl)
    else validateCallLabels params rest (lbl :: seen)

def collectPositional {α : Type} (params : List String) (call : List (String × α)) :
    Except NamedArgErr (List α) :=
  match params with
  | [] => .ok []
  | p :: rest =>
    match lookupNamed call p with
    | none => .error (.missingParam p)
    | some v =>
      match collectPositional rest call with
      | .error e => .error e
      | .ok vs => .ok (v :: vs)

def resolveNamedArgs {α : Type} (params : List String) (call : List (String × α)) :
    Except NamedArgErr (List α) :=
  match validateCallLabels params call [] with
  | .error e => .error e
  | .ok () => collectPositional params call

theorem validateCallLabels_ok_aux {α : Type} {params : List String}
    {call : List (String × α)} {seen : List String}
    (hok : validateCallLabels params call seen = .ok ()) :
    (∀ kv ∈ call, kv.1 ∈ params) ∧
    (∀ kv ∈ call, kv.1 ∉ seen) ∧
    AllDistinct (call.map Prod.fst) := by
  induction call generalizing seen with
  | nil => exact ⟨(fun _ h => nomatch h), (fun _ h => nomatch h), AllDistinct.nil⟩
  | cons kv rest ih =>
    rcases kv with ⟨lbl, v⟩
    unfold validateCallLabels at hok
    cases hmem : hasStr params lbl with
    | false => simp [hmem] at hok
    | true =>
      cases hseen : hasStr seen lbl with
      | true => simp [hmem, hseen] at hok
      | false =>
        simp only [hmem, hseen, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hok
        rcases ih hok with ⟨hrestIn, hrestNotSeen, hrestNd⟩
        have hlblIn : lbl ∈ params := (hasStr_eq_true_iff params lbl).mp hmem
        have hlblNotSeen : lbl ∉ seen := fun hm =>
          Bool.false_ne_true (hseen ▸ (hasStr_eq_true_iff seen lbl).mpr hm)
        refine ⟨?_, ?_, ?_⟩
        · intro x hx; cases hx with | head => exact hlblIn | tail _ ht => exact hrestIn x ht
        · intro x hx
          cases hx with
          | head => exact hlblNotSeen
          | tail _ ht => intro hxs; exact hrestNotSeen x ht (List.Mem.tail lbl hxs)
        · apply AllDistinct.cons _ hrestNd
          intro hdup
          rcases List.mem_map.mp hdup with ⟨kv', hkv'Mem, hkv'Eq⟩
          have hns := hrestNotSeen kv' hkv'Mem
          rw [hkv'Eq] at hns
          exact hns (List.Mem.head seen)

theorem resolveNamedArgs_rejects_unknown {α : Type} (params : List String)
    (call : List (String × α)) (lbl : String) (v : α)
    (hm : (lbl, v) ∈ call) (hunk : lbl ∉ params) :
    ∃ e, resolveNamedArgs params call = .error e := by
  cases hres : resolveNamedArgs params call with
  | error e => exact ⟨e, rfl⟩
  | ok _ =>
    exfalso; unfold resolveNamedArgs at hres
    cases hv : validateCallLabels params call [] with
    | error _ => simp [hv] at hres
    | ok _ => exact hunk ((validateCallLabels_ok_aux hv).1 (lbl, v) hm)

theorem resolveNamedArgs_rejects_duplicate {α : Type} (params : List String)
    (call : List (String × α)) (hdup : ¬ AllDistinct (call.map Prod.fst)) :
    ∃ e, resolveNamedArgs params call = .error e := by
  cases hres : resolveNamedArgs params call with
  | error e => exact ⟨e, rfl⟩
  | ok _ =>
    exfalso; unfold resolveNamedArgs at hres
    cases hv : validateCallLabels params call [] with
    | error _ => simp [hv] at hres
    | ok _ => exact hdup (validateCallLabels_ok_aux hv).2.2

theorem collectPositional_ok_spec {α : Type} {params : List String} {call : List (String × α)}
    {pos : List α} (hok : collectPositional params call = .ok pos) :
    ∃ hlen : pos.length = params.length,
      ∀ (i : Nat) (hi : i < params.length),
        lookupNamed call (params[i]'hi) = some (pos[i]'(hlen ▸ hi)) := by
  induction params generalizing pos with
  | nil =>
    simp [collectPositional] at hok; subst hok
    exact ⟨rfl, fun _ hi => by cases hi⟩
  | cons p rest ih =>
    unfold collectPositional at hok
    cases hlu : lookupNamed call p with
    | none => simp [hlu] at hok
    | some v =>
      simp only [hlu] at hok
      cases hrest : collectPositional rest call with
      | error _ => simp [hrest] at hok
      | ok vs =>
        simp only [hrest, Except.ok.injEq] at hok; subst hok
        rcases ih hrest with ⟨hlen, hall⟩
        refine ⟨by simp [hlen], fun i hi => ?_⟩
        cases i with
        | zero => exact hlu
        | succ j => exact hall j (by simpa using hi)

theorem resolveNamedArgs_rejects_missing {α : Type} (params : List String)
    (call : List (String × α)) (p : String) (hp : p ∈ params)
    (hmiss : ∀ v, (p, v) ∉ call) :
    ∃ e, resolveNamedArgs params call = .error e := by
  cases hres : resolveNamedArgs params call with
  | error e => exact ⟨e, rfl⟩
  | ok _ =>
    exfalso; unfold resolveNamedArgs at hres
    cases hv : validateCallLabels params call [] with
    | error _ => simp [hv] at hres
    | ok _ =>
      simp only [hv] at hres
      rcases collectPositional_ok_spec hres with ⟨_, hall⟩
      rcases findParamIdx_complete hp with ⟨idx, hidx⟩
      rcases findParamIdx_sound hidx with ⟨hi, hget⟩
      have hlu := hall idx hi; rw [hget] at hlu
      exact hmiss _ (lookupNamed_mem hlu)

theorem collectPositional_perm_eq {α : Type} (params : List String)
    {call₁ call₂ : List (String × α)}
    (hnd₁ : AllDistinct (call₁.map Prod.fst))
    (hnd₂ : AllDistinct (call₂.map Prod.fst))
    (hperm : ∀ kv, kv ∈ call₁ ↔ kv ∈ call₂) :
    collectPositional params call₁ = collectPositional params call₂ := by
  induction params with
  | nil => rfl
  | cons p rest ih =>
    unfold collectPositional
    have hlu : lookupNamed call₁ p = lookupNamed call₂ p := by
      cases h1 : lookupNamed call₁ p with
      | some v => exact (lookupNamed_of_mem_distinct hnd₂ ((hperm (p, v)).mp (lookupNamed_mem h1))).symm
      | none =>
        cases h2 : lookupNamed call₂ p with
        | none => rfl
        | some v =>
          have h1' := lookupNamed_of_mem_distinct hnd₁ ((hperm (p, v)).mpr (lookupNamed_mem h2))
          rw [h1] at h1'; cases h1'
    rw [hlu, ih]

theorem validateCallLabels_of_valid {α : Type} {params : List String}
    {call : List (String × α)} {seen : List String}
    (hin : ∀ kv ∈ call, kv.1 ∈ params)
    (hdisj : ∀ kv ∈ call, kv.1 ∉ seen)
    (hnd : AllDistinct (call.map Prod.fst)) :
    validateCallLabels params call seen = .ok () := by
  induction call generalizing seen with
  | nil => rfl
  | cons kv rest ih =>
    rcases kv with ⟨lbl, v⟩
    cases hnd with
    | cons hnotmem hndRest =>
      unfold validateCallLabels
      have hmem : hasStr params lbl = true :=
        (hasStr_eq_true_iff params lbl).mpr (hin (lbl, v) (List.Mem.head rest))
      have hseen : hasStr seen lbl = false := by
        cases hs : hasStr seen lbl with
        | false => rfl
        | true => exfalso; exact hdisj (lbl, v) (List.Mem.head rest) ((hasStr_eq_true_iff seen lbl).mp hs)
      simp only [hmem, hseen, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      apply ih (fun x hx => hin x (List.Mem.tail _ hx)) _ hndRest
      intro x hx hxs
      cases hxs with
      | head => exact hnotmem (List.mem_map.mpr ⟨x, hx, rfl⟩)
      | tail _ ht => exact hdisj x (List.Mem.tail _ hx) ht

theorem resolveNamedArgs_order_independent {α : Type} (params : List String)
    (call₁ call₂ : List (String × α)) (pos : List α)
    (hok₁ : resolveNamedArgs params call₁ = .ok pos)
    (hnd₂ : AllDistinct (call₂.map Prod.fst))
    (hperm : ∀ kv, kv ∈ call₁ ↔ kv ∈ call₂) :
    resolveNamedArgs params call₂ = .ok pos := by
  unfold resolveNamedArgs at hok₁ ⊢
  cases hv₁ : validateCallLabels params call₁ [] with
  | error _ => simp [hv₁] at hok₁
  | ok _ =>
    simp only [hv₁] at hok₁
    rcases validateCallLabels_ok_aux hv₁ with ⟨hin₁, _, hnd₁⟩
    have hv₂ : validateCallLabels params call₂ [] = .ok () :=
      validateCallLabels_of_valid (fun kv hm => hin₁ kv ((hperm kv).mpr hm)) (fun _ _ h => nomatch h) hnd₂
    rw [hv₂, ← collectPositional_perm_eq params hnd₁ hnd₂ hperm]
    exact hok₁

private theorem collectPositional_zip_eq {α : Type} :
    ∀ (params : List String) (args : List α),
      AllDistinct params → args.length = params.length →
      collectPositional params (params.zip args) = .ok args
  | [], [], _, _ => rfl
  | [], _ :: _, _, hlen => by simp at hlen
  | _ :: _, [], _, hlen => by simp at hlen
  | p :: rest, a :: as, .cons hnotmem hndRest, hlen => by
    have hlen' : as.length = rest.length := by simpa using hlen
    have hgen : ∀ (qs : List String), p ∉ qs →
        collectPositional qs ((p, a) :: rest.zip as) = collectPositional qs (rest.zip as) := by
      intro qs hpnq
      induction qs with
      | nil => rfl
      | cons q qrest ihq =>
        have hneq : p ≠ q := fun heq => hpnq (heq ▸ List.Mem.head qrest)
        simp [collectPositional, lookupNamed, hneq, ihq (fun hm => hpnq (List.Mem.tail q hm))]
    simp only [List.zip_cons_cons, collectPositional, lookupNamed, ↓reduceIte]
    rw [hgen rest hnotmem, collectPositional_zip_eq rest as hndRest hlen']

theorem resolveNamedArgs_canonical_zip {α β : Type} (params : List String) (args : List α)
    (hnd : AllDistinct params) (hlen : args.length = params.length)
    (evalLam : List α → β) :
    (resolveNamedArgs params (params.zip args)).map evalLam = .ok (evalLam args) := by
  have hzipFst : (params.zip args).map Prod.fst = params := by
    clear hnd
    induction params generalizing args with
    | nil => cases args <;> rfl
    | cons p rest ih =>
      cases args with
      | nil => simp at hlen
      | cons a as => simp [ih as (by simpa using hlen)]
  have hv : validateCallLabels params (params.zip args) [] = .ok () := by
    apply validateCallLabels_of_valid
    · intro kv hmem
      have : kv.1 ∈ (params.zip args).map Prod.fst := List.mem_map.mpr ⟨kv, hmem, rfl⟩
      rwa [hzipFst] at this
    · intro _ _ h; cases h
    · rw [hzipFst]; exact hnd
  unfold resolveNamedArgs
  rw [hv, collectPositional_zip_eq params args hnd hlen]
  rfl

theorem allDistinct_subset_length {xs ys : List String}
    (hnd : AllDistinct xs) (hsub : ∀ x ∈ xs, x ∈ ys) :
    xs.length ≤ ys.length := by
  induction hnd generalizing ys with
  | nil => exact Nat.zero_le _
  | @cons x rest hnotmem _ ih =>
    have hx : x ∈ ys := hsub x (List.Mem.head rest)
    have hsub' : ∀ z ∈ rest, z ∈ ys.erase x := fun z hz =>
      (List.mem_erase_of_ne (by intro heq; subst heq; exact hnotmem hz)).mpr (hsub z (List.Mem.tail x hz))
    have hle := ih hsub'
    have herase : (ys.erase x).length = ys.length - 1 := List.length_erase_of_mem hx
    have hpos : 0 < ys.length := List.length_pos_of_mem hx
    simp only [List.length_cons]; omega

theorem resolveNamedArgs_index_bijection {α : Type} (params : List String)
    (call : List (String × α)) (pos : List α)
    (hndP : AllDistinct params)
    (hok : resolveNamedArgs params call = .ok pos) :
    call.length = params.length ∧ ∃ (f : Fin call.length → Fin params.length),
      (∀ i, findParamIdx params (call[i.1]'i.2).1 = some (f i).1) ∧
      (∀ i j, f i = f j → i = j) ∧
      (∀ k : Fin params.length, ∃ i : Fin call.length, f i = k) := by
  unfold resolveNamedArgs at hok
  cases hv : validateCallLabels params call [] with
  | error _ => simp [hv] at hok
  | ok _ =>
    simp only [hv] at hok
    rcases validateCallLabels_ok_aux hv with ⟨hin, _, hndCall⟩
    rcases collectPositional_ok_spec hok with ⟨_, hallPos⟩
    have hsub1 : ∀ x ∈ call.map Prod.fst, x ∈ params := fun x hx => by
      rcases List.mem_map.mp hx with ⟨kv, hkv, rfl⟩; exact hin kv hkv
    have hsub2 : ∀ p ∈ params, p ∈ call.map Prod.fst := fun p hp => by
      rcases findParamIdx_complete hp with ⟨idx, hidx⟩
      rcases findParamIdx_sound hidx with ⟨hi, hget⟩
      have hlu := hallPos idx hi; rw [hget] at hlu
      exact List.mem_map.mpr ⟨(p, _), lookupNamed_mem hlu, rfl⟩
    have hle1 := allDistinct_subset_length hndCall hsub1
    have hle2 := allDistinct_subset_length hndP hsub2
    have hlen : call.length = params.length := by rw [List.length_map] at hle1 hle2; omega
    have hidxExists : ∀ i : Fin call.length,
        ∃ k : Fin params.length, findParamIdx params (call[i.1]'i.2).1 = some k.1 := fun i => by
      rcases findParamIdx_complete (hin _ (List.getElem_mem i.2)) with ⟨k, hk⟩
      exact ⟨⟨k, (findParamIdx_sound hk).1⟩, hk⟩
    let f : Fin call.length → Fin params.length := fun i =>
      match h : findParamIdx params (call[i.1]'i.2).1 with
      | some k => if hk : k < params.length then ⟨k, hk⟩ else False.elim (hk (findParamIdx_sound h).1)
      | none => False.elim (by rcases hidxExists i with ⟨_, hk⟩; rw [h] at hk; cases hk)
    have hfSpec : ∀ i : Fin call.length, findParamIdx params (call[i.1]'i.2).1 = some (f i).1 := by
      intro i; dsimp only [f]; split
      · rename_i k hk; simp [(findParamIdx_sound hk).1, hk]
      · rename_i hn; rcases hidxExists i with ⟨_, hk⟩; rw [hn] at hk; cases hk
    have hcallInj : ∀ (i j : Fin call.length), (call[i.1]'i.2).1 = (call[j.1]'j.2).1 → i = j := by
      have haux : ∀ (xs : List String), AllDistinct xs →
          ∀ (a b : Nat) (ha : a < xs.length) (hb : b < xs.length), xs[a]'ha = xs[b]'hb → a = b := by
        intro xs hndxs; induction hndxs with
        | nil => intro _ _ ha; cases ha
        | @cons x rest hnm _ ih =>
          intro a b ha hb heq
          cases a with
          | zero =>
            cases b with
            | zero => rfl
            | succ b' =>
              have hb' : b' < rest.length := by simpa using hb
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exfalso; exact hnm (heq ▸ List.getElem_mem hb')
          | succ a' =>
            cases b with
            | zero =>
              have ha' : a' < rest.length := by simpa using ha
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at heq
              exfalso; exact hnm (heq.symm ▸ List.getElem_mem ha')
            | succ b' =>
              exact congrArg Nat.succ (ih a' b' (by simpa using ha) (by simpa using hb) heq)
      intro i j heq
      have hi' : i.1 < (call.map Prod.fst).length := by simp [i.2]
      have hj' : j.1 < (call.map Prod.fst).length := by simp [j.2]
      exact Fin.ext (haux (call.map Prod.fst) hndCall i.1 j.1 hi' hj' (by simpa using heq))
    refine ⟨hlen, f, hfSpec, ?_, ?_⟩
    · intro i j hfeq
      have h1 : params[(f i).1]'(f i).2 = (call[i.1]'i.2).1 := (findParamIdx_sound (hfSpec i)).2
      have h2 : params[(f j).1]'(f j).2 = (call[j.1]'j.2).1 := (findParamIdx_sound (hfSpec j)).2
      have h12 : params[(f i).1]'(f i).2 = params[(f j).1]'(f j).2 := by simp [hfeq]
      exact hcallInj i j (h1.symm.trans (h12.trans h2))
    · intro k
      rcases List.mem_iff_getElem.mp (hsub2 _ (List.getElem_mem k.2)) with ⟨idx, hidxLt, hidxEq⟩
      have hidxLt' : idx < call.length := by simpa using hidxLt
      refine ⟨⟨idx, hidxLt'⟩, ?_⟩
      have hlbl : (call[idx]'hidxLt').1 = params[k.1]'k.2 := by simpa using hidxEq
      have hf1 := hfSpec ⟨idx, hidxLt'⟩
      rw [hlbl, findParamIdx_getElem hndP k.1 k.2] at hf1
      injection hf1 with hf1'
      exact Fin.ext hf1'.symm

/-! === PART 4: COMBINED S42 + S27 MASTER SOUNDNESS === -/

def checkNamedOverloadCall (env : OverloadEnv) (name : String)
    (params : List String) (call : List (String × ArgVal)) :
    Except NamedArgErr CallCheckResult :=
  match resolveNamedArgs params call with
  | .error e => .error e
  | .ok posArgs => .ok (env.checkCall name posArgs)

theorem master_s42_s27_soundness (env : OverloadEnv) (sibling : OverloadSig)
    (name : String) (params : List String)
    (call₁ call₂ : List (String × ArgVal)) (sig : OverloadSig)
    (hok₁ : checkNamedOverloadCall env name params call₁ = .ok (.ok sig))
    (hnd₂ : AllDistinct (call₂.map Prod.fst))
    (hperm : ∀ kv, kv ∈ call₁ ↔ kv ∈ call₂)
    (hdisj : sibling.arity ≠ params.length) :
    checkNamedOverloadCall (env.register sibling) name params call₂ = .ok (.ok sig) ∧
    (∃ posArgs, resolveNamedArgs params call₂ = .ok posArgs ∧
      ∃ hlen : posArgs.length = sig.params.length,
        ∀ (i : Nat) (hi : i < sig.params.length),
          (sig.params[i]'hi).Satisfies (posArgs[i]'(hlen ▸ hi))) := by
  unfold checkNamedOverloadCall at hok₁ ⊢
  cases hres₁ : resolveNamedArgs params call₁ with
  | error _ => simp [hres₁] at hok₁
  | ok posArgs =>
    simp only [hres₁, Except.ok.injEq] at hok₁
    have hres₂ : resolveNamedArgs params call₂ = .ok posArgs :=
      resolveNamedArgs_order_independent params call₁ call₂ posArgs hres₁ hnd₂ hperm
    have hlenPos : posArgs.length = params.length := by
      unfold resolveNamedArgs at hres₁
      cases hv : validateCallLabels params call₁ [] with
      | error _ => simp [hv] at hres₁
      | ok _ => simp only [hv] at hres₁; exact (collectPositional_ok_spec hres₁).1
    simp only [hres₂]
    rw [OverloadEnv.checkCall_register_disjoint_arity env sibling name posArgs (hlenPos ▸ hdisj), hok₁]
    exact ⟨rfl, posArgs, rfl, (OverloadEnv.checkCall_ok_sound env name posArgs sig hok₁).2⟩

theorem s27_s42_concrete_witnesses :
    let m : UnitExp := ⟨1, 0, 0⟩
    let s : UnitExp := ⟨0, 1, 0⟩
    let sig2 : OverloadSig := ⟨"move", [⟨.bounded 0 100, m, .pub⟩, ⟨.bounded 1 60, s, .pub⟩]⟩
    let sig1 : OverloadSig := ⟨"move", [⟨.unbounded, .dimless, .secret⟩]⟩
    let env : OverloadEnv := OverloadEnv.register [sig2] sig1
    let params := ["dist", "time"]
    let callAB : List (String × ArgVal) := [("dist", ⟨50, m, .pub⟩), ("time", ⟨10, s, .pub⟩)]
    let callBA : List (String × ArgVal) := [("time", ⟨10, s, .pub⟩), ("dist", ⟨50, m, .pub⟩)]
    let callDup : List (String × ArgVal) := [("dist", ⟨50, m, .pub⟩), ("dist", ⟨50, m, .pub⟩)]
    let callUnk : List (String × ArgVal) := [("dist", ⟨50, m, .pub⟩), ("bogus", ⟨10, s, .pub⟩)]
    checkNamedOverloadCall env "move" params callAB = .ok (.ok sig2) ∧
    checkNamedOverloadCall env "move" params callBA = .ok (.ok sig2) ∧
    checkNamedOverloadCall env "move" params callDup = .error (.duplicateLabel "dist") ∧
    checkNamedOverloadCall env "move" params callUnk = .error (.unknownLabel "bogus") :=
  ⟨rfl, rfl, rfl, rfl⟩

end ZedVerify.Stage1S42S27OverloadFacetLamNamedSound
