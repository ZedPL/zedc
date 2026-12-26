/-
  ZABI Lazy Singleton `DynLib.load` Idempotency & Acyclic Dependency Initialization Soundness
  Zero-trust standalone Lean 4 proof (core `Init` only, zero Mathlib, zero unverified postulates).
  Wave 96 (`w96_lean_05_zabi_singleton_dag`) for ZedPL/zedc.
-/

namespace ZedVerify.ZabiSingletonInitLinear

abbrev Digest := Nat
abbrev HandleId := Nat
abbrev DepGraph := Digest → List Digest
inductive LibState where | Unloaded | Loading | Bound (h : HandleId)
  deriving DecidableEq, Repr
inductive LoadError where
  | CycleDetected (d : Digest) | UnboundDep (caller callee : Digest) | FuelExhausted
  deriving DecidableEq, Repr
structure Registry where
  entries    : List (Digest × HandleId)
  nextHandle : HandleId
  initLog    : List Digest -- reverse-chronological: head is most recently initialized
  deriving DecidableEq, Repr
structure LoadResult where
  handle : HandleId
  reg    : Registry
  deriving DecidableEq, Repr
def Registry.empty : Registry := { entries := [], nextHandle := 0, initLog := [] }
def lookupDigest : List (Digest × HandleId) → Digest → Option HandleId
  | [], _ => none
  | (k, h) :: rest, d => if k == d then some h else lookupDigest rest d
def Registry.stateOf (r : Registry) (stack : List Digest) (d : Digest) : LibState :=
  match lookupDigest r.entries d with
  | some h => .Bound h
  | none   => if d ∈ stack then .Loading else .Unloaded
def firstUnboundDep (entries : List (Digest × HandleId)) : List Digest → Option Digest
  | [] => none
  | c :: cs => match lookupDigest entries c with | some _ => firstUnboundDep entries cs | none => some c
def bindReg (r : Registry) (d : Digest) : Registry :=
  { entries := (d, r.nextHandle) :: r.entries, nextHandle := r.nextHandle + 1, initLog := d :: r.initLog }
/-- Single-step lazy singleton load requiring all direct callees to be already `Bound`. -/
def dynLibLoadOne (g : DepGraph) (r : Registry) (d : Digest) : Except LoadError LoadResult :=
  match lookupDigest r.entries d with
  | some h => .ok ⟨h, r⟩
  | none => match firstUnboundDep r.entries (g d) with
    | some c => .error (.UnboundDep d c)
    | none   => .ok ⟨r.nextHandle, bindReg r d⟩
mutual
  /-- Lazy DFS singleton `DynLib.load` with active stack cycle detection and depth fuel. -/
  def dynLibLoad (g : DepGraph) :
      Nat → List Digest → Registry → Digest → Except LoadError LoadResult
    | 0, _, _, _ => .error .FuelExhausted
    | fuel + 1, stack, r, d =>
      match lookupDigest r.entries d with
      | some h => .ok ⟨h, r⟩
      | none =>
        if d ∈ stack then .error (.CycleDetected d)
        else match dynLibLoadDeps g fuel (d :: stack) r (g d) with
          | .error e => .error e
          | .ok r1 => match lookupDigest r1.entries d with
            | some h => .ok ⟨h, r1⟩
            | none   => .ok ⟨r1.nextHandle, bindReg r1 d⟩
  def dynLibLoadDeps (g : DepGraph) :
      Nat → List Digest → Registry → List Digest → Except LoadError Registry
    | _, _, r, [] => .ok r
    | fuel, stack, r, c :: cs =>
      match dynLibLoad g fuel stack r c with
      | .error e => .error e
      | .ok res  => dynLibLoadDeps g fuel stack res.reg cs
end
/-- Topological batch loader applying `dynLibLoadOne` in order. -/
def loadTopoOrder (g : DepGraph) (r : Registry) : List Digest → Except LoadError Registry
  | [] => .ok r
  | d :: ds => match dynLibLoadOne g r d with | .error e => .error e | .ok res => loadTopoOrder g res.reg ds

/-! ### Invariants & Order Predicates -/
def NoDupKeys : List (Digest × HandleId) → Prop
  | [] => True
  | (k, _) :: rest => lookupDigest rest k = none ∧ NoDupKeys rest
def HandlesBelow (entries : List (Digest × HandleId)) (bound : HandleId) : Prop :=
  ∀ d h, lookupDigest entries d = some h → h < bound
def InjectiveHandles (entries : List (Digest × HandleId)) : Prop :=
  ∀ d1 d2 h, lookupDigest entries d1 = some h → lookupDigest entries d2 = some h → d1 = d2
def DepsBoundBefore (g : DepGraph) (entries : List (Digest × HandleId)) : Prop :=
  ∀ d h, lookupDigest entries d = some h → ∀ c ∈ g d, (lookupDigest entries c).isSome = true
inductive TraceOrderSound (g : DepGraph) : List Digest → Prop where
  | nil : TraceOrderSound g []
  | cons {d rest} : (∀ c ∈ g d, c ∈ rest) → d ∉ rest → TraceOrderSound g rest → TraceOrderSound g (d :: rest)
def LogMatchesEntries (entries : List (Digest × HandleId)) (log : List Digest) : Prop :=
  ∀ d, (lookupDigest entries d).isSome = true ↔ d ∈ log
structure RegistryWF (g : DepGraph) (r : Registry) : Prop where
  noDup        : NoDupKeys r.entries
  handlesBelow : HandlesBelow r.entries r.nextHandle
  injHandles   : InjectiveHandles r.entries
  depsBound    : DepsBoundBefore g r.entries
  traceSound   : TraceOrderSound g r.initLog
  logSync      : LogMatchesEntries r.entries r.initLog
def Extends (r1 r2 : Registry) : Prop :=
  ∀ d h, lookupDigest r1.entries d = some h → lookupDigest r2.entries d = some h
/-- `InitedBefore log callee caller`: `callee` initialized strictly earlier than `caller`. -/
inductive InitedBefore : List Digest → Digest → Digest → Prop where
  | head {caller rest callee} : callee ∈ rest → InitedBefore (caller :: rest) callee caller
  | tail {x rest callee caller} : InitedBefore rest callee caller → InitedBefore (x :: rest) callee caller
inductive NoDupList : List Digest → Prop where
  | nil : NoDupList []
  | cons {x xs} : x ∉ xs → NoDupList xs → NoDupList (x :: xs)
def HasAcyclicRank (g : DepGraph) (rank : Digest → Nat) : Prop :=
  ∀ d c, c ∈ g d → rank c < rank d
def TopoPrefixSound (g : DepGraph) : List Digest → List Digest → Prop
  | _, [] => True
  | bound, d :: rest => (∀ c ∈ g d, c ∈ bound) ∧ TopoPrefixSound g (d :: bound) rest

/-! ### Helper Lemmas -/
theorem lookupDigest_cons_eq (d : Digest) (h : HandleId) (rest : List (Digest × HandleId)) :
    lookupDigest ((d, h) :: rest) d = some h := by simp [lookupDigest]
theorem lookupDigest_cons_ne {k d : Digest} (hne : k ≠ d) (h : HandleId)
    (rest : List (Digest × HandleId)) :
    lookupDigest ((k, h) :: rest) d = lookupDigest rest d := by simp [lookupDigest, beq_false_of_ne hne]
theorem firstUnboundDep_none_iff (entries : List (Digest × HandleId)) (deps : List Digest) :
    firstUnboundDep entries deps = none ↔ ∀ c ∈ deps, (lookupDigest entries c).isSome = true := by
  induction deps with
  | nil => simp [firstUnboundDep]
  | cons c cs ih =>
    constructor
    · intro h; simp only [firstUnboundDep] at h
      cases hlu : lookupDigest entries c with
      | none => simp [hlu] at h
      | some _ =>
        simp [hlu] at h; intro x hx
        cases hx with | head => simp [hlu] | tail _ hm => exact ih.mp h x hm
    · intro hall; simp only [firstUnboundDep]
      have hc := hall c (List.mem_cons_self ..)
      cases hlu : lookupDigest entries c with
      | none => simp [hlu] at hc | some _ => exact ih.mpr (fun x hx => hall x (List.mem_cons_of_mem c hx))
theorem extends_refl (r : Registry) : Extends r r := fun _ _ h => h
theorem extends_trans {r1 r2 r3 : Registry} (h12 : Extends r1 r2) (h23 : Extends r2 r3) :
    Extends r1 r3 := fun d h hl => h23 d h (h12 d h hl)
theorem registryWF_empty (g : DepGraph) : RegistryWF g Registry.empty :=
  ⟨trivial,
   fun _ _ hl => by simp [Registry.empty, lookupDigest] at hl,
   fun _ _ _ h1 _ => by simp [Registry.empty, lookupDigest] at h1,
   fun _ _ hl => by simp [Registry.empty, lookupDigest] at hl,
   .nil,
   fun _ => by simp [Registry.empty, lookupDigest]⟩

/-! ### Trace Order & Single-Initialization Theorems -/
theorem traceOrder_noDup {g : DepGraph} {log : List Digest} (h : TraceOrderSound g log) :
    NoDupList log := by
  induction h with | nil => exact .nil | cons _ hnot _ ih => exact .cons hnot ih
theorem traceOrder_callee_before_caller {g : DepGraph} {log : List Digest}
    (ht : TraceOrderSound g log) {d c : Digest} (hd : d ∈ log) (hc : c ∈ g d) :
    InitedBefore log c d := by
  induction ht with
  | nil => cases hd
  | @cons _ _ hdeps _ _ ih =>
    cases hd with | head => exact .head (hdeps c hc) | tail _ hm => exact .tail (ih hm)

/-! ### Core Registration Step Preservation -/
theorem bindReg_preserves_wf {g : DepGraph} {r : Registry} {d : Digest}
    (hwf : RegistryWF g r) (hunbound : lookupDigest r.entries d = none)
    (hdeps : ∀ c ∈ g d, (lookupDigest r.entries c).isSome = true) :
    RegistryWF g (bindReg r d) ∧ Extends r (bindReg r d) ∧
      lookupDigest (bindReg r d).entries d = some r.nextHandle := by
  have hExt : Extends r (bindReg r d) := fun k h hl => by
    have hne : d ≠ k := fun heq => by subst heq; rw [hunbound] at hl; cases hl
    simp [bindReg, lookupDigest_cons_ne hne, hl]
  have hBelow : HandlesBelow (bindReg r d).entries (bindReg r d).nextHandle := fun k h hl => by
    by_cases hkd : d = k
    · subst hkd; simp [bindReg, lookupDigest_cons_eq] at hl; subst hl; exact Nat.lt_succ_self _
    · simp [bindReg, lookupDigest_cons_ne hkd] at hl
      exact Nat.lt_trans (hwf.handlesBelow k h hl) (Nat.lt_succ_self _)
  have hInj : InjectiveHandles (bindReg r d).entries := fun d1 d2 h h1 h2 => by
    by_cases he1 : d = d1
    · subst he1; simp [bindReg, lookupDigest_cons_eq] at h1; subst h1
      by_cases he2 : d = d2
      · exact he2
      · simp [bindReg, lookupDigest_cons_ne he2] at h2
        exact absurd (hwf.handlesBelow d2 _ h2) (Nat.lt_irrefl _)
    · simp [bindReg, lookupDigest_cons_ne he1] at h1
      by_cases he2 : d = d2
      · subst he2; simp [bindReg, lookupDigest_cons_eq] at h2; subst h2
        exact absurd (hwf.handlesBelow d1 _ h1) (Nat.lt_irrefl _)
      · simp [bindReg, lookupDigest_cons_ne he2] at h2; exact hwf.injHandles d1 d2 h h1 h2
  have hDeps : DepsBoundBefore g (bindReg r d).entries := fun k h hl c hc => by
    by_cases hkd : d = k
    · subst hkd; have hcb := hdeps c hc
      cases hlu : lookupDigest r.entries c with
      | none => simp [hlu] at hcb | some v => simp [hExt c v hlu]
    · simp [bindReg, lookupDigest_cons_ne hkd] at hl; have hcb := hwf.depsBound k h hl c hc
      cases hlu : lookupDigest r.entries c with
      | none => simp [hlu] at hcb | some v => simp [hExt c v hlu]
  have hdNotInLog : d ∉ r.initLog := fun hm => by
    have hs := (hwf.logSync d).mpr hm; simp [hunbound] at hs
  have hTrace : TraceOrderSound g (bindReg r d).initLog :=
    .cons (fun c hc => (hwf.logSync c).mp (hdeps c hc)) hdNotInLog hwf.traceSound
  have hLogSync : LogMatchesEntries (bindReg r d).entries (bindReg r d).initLog := fun k => by
    by_cases hkd : d = k
    · subst hkd; simp [bindReg, lookupDigest_cons_eq]
    · constructor
      · intro hs; simp [bindReg, lookupDigest_cons_ne hkd] at hs
        exact List.mem_cons_of_mem d ((hwf.logSync k).mp hs)
      · intro hm; cases hm with
        | head => exact absurd rfl hkd
        | tail _ hm' => simp [bindReg, lookupDigest_cons_ne hkd]; exact (hwf.logSync k).mpr hm'
  exact ⟨⟨⟨hunbound, hwf.noDup⟩, hBelow, hInj, hDeps, hTrace, hLogSync⟩,
    hExt, lookupDigest_cons_eq d r.nextHandle r.entries⟩

/-! ### Lazy Singleton Idempotency, Uniqueness & Cycle Fail-Closed Theorems -/
theorem dynLibLoadOne_idempotent (g : DepGraph) (r : Registry) (d : Digest) (h : HandleId)
    (hb : lookupDigest r.entries d = some h) : dynLibLoadOne g r d = .ok ⟨h, r⟩ := by
  simp [dynLibLoadOne, hb]
theorem dynLibLoad_idempotent (g : DepGraph) (fuel : Nat) (stack : List Digest)
    (r : Registry) (d : Digest) (h : HandleId) (hfuel : 0 < fuel)
    (hb : lookupDigest r.entries d = some h) : dynLibLoad g fuel stack r d = .ok ⟨h, r⟩ := by
  cases fuel with | zero => cases hfuel | succ _ => simp [dynLibLoad, hb]
theorem dynLibLoad_cycle_fail_closed (g : DepGraph) (fuel : Nat) (stack : List Digest)
    (r : Registry) (d : Digest) (hunbound : lookupDigest r.entries d = none) (hmem : d ∈ stack) :
    dynLibLoad g (fuel + 1) stack r d = .error (.CycleDetected d) := by
  simp [dynLibLoad, hunbound, hmem]
theorem singleton_handle_uniqueness {g : DepGraph} {r : Registry} (hwf : RegistryWF g r)
    {d1 d2 : Digest} {h : HandleId}
    (h1 : lookupDigest r.entries d1 = some h) (h2 : lookupDigest r.entries d2 = some h) :
    d1 = d2 := hwf.injHandles d1 d2 h h1 h2

/-! ### General Soundness of Lazy DFS `dynLibLoad` (Arbitrary Graph) -/
theorem dynLibLoad_sound_aux (g : DepGraph) :
    ∀ fuel,
      (∀ stack r d res, RegistryWF g r → dynLibLoad g fuel stack r d = .ok res →
        RegistryWF g res.reg ∧ Extends r res.reg ∧ lookupDigest res.reg.entries d = some res.handle) ∧
      (∀ stack r deps r', RegistryWF g r → dynLibLoadDeps g fuel stack r deps = .ok r' →
        RegistryWF g r' ∧ Extends r r' ∧ ∀ c ∈ deps, (lookupDigest r'.entries c).isSome = true) := by
  intro fuel
  induction fuel with
  | zero =>
    refine ⟨fun _ _ _ _ _ hres => by simp [dynLibLoad] at hres, fun stack r deps r' hwf hres => ?_⟩
    cases deps with
    | nil => simp [dynLibLoadDeps] at hres; subst hres; exact ⟨hwf, extends_refl r, fun _ h => by cases h⟩
    | cons _ _ => simp [dynLibLoadDeps, dynLibLoad] at hres
  | succ f ih =>
    obtain ⟨_, ihDeps⟩ := ih
    have hLoadStep : ∀ stack r d res, RegistryWF g r → dynLibLoad g (f + 1) stack r d = .ok res →
        RegistryWF g res.reg ∧ Extends r res.reg ∧ lookupDigest res.reg.entries d = some res.handle := by
      intro stack r d res hwf hres; simp only [dynLibLoad] at hres
      cases hlu : lookupDigest r.entries d with
      | some h => simp [hlu] at hres; subst hres; exact ⟨hwf, extends_refl r, hlu⟩
      | none =>
        simp only [hlu] at hres; split at hres
        · cases hres
        · cases hdeps : dynLibLoadDeps g f (d :: stack) r (g d) with
          | error _ => simp [hdeps] at hres
          | ok r1 =>
            simp only [hdeps] at hres
            obtain ⟨hwf1, hExt1, hBound1⟩ := ihDeps (d :: stack) r (g d) r1 hwf hdeps
            cases hlu1 : lookupDigest r1.entries d with
            | some h => simp [hlu1] at hres; subst hres; exact ⟨hwf1, hExt1, hlu1⟩
            | none =>
              simp [hlu1] at hres; subst hres
              obtain ⟨hwf2, hExt2, hBound2⟩ := bindReg_preserves_wf hwf1 hlu1 hBound1
              exact ⟨hwf2, extends_trans hExt1 hExt2, hBound2⟩
    refine ⟨hLoadStep, fun stack r deps r' hwf hres => ?_⟩
    induction deps generalizing r with
    | nil => simp [dynLibLoadDeps] at hres; subst hres; exact ⟨hwf, extends_refl r, fun _ h => by cases h⟩
    | cons c cs ihcs =>
      simp only [dynLibLoadDeps] at hres
      cases h1 : dynLibLoad g (f + 1) stack r c with
      | error _ => simp [h1] at hres
      | ok res1 =>
        simp only [h1] at hres
        obtain ⟨hwf1, hExt1, hBound1⟩ := hLoadStep stack r c res1 hwf h1
        obtain ⟨hwf2, hExt2, hBound2⟩ := ihcs res1.reg hwf1 hres
        exact ⟨hwf2, extends_trans hExt1 hExt2, fun x hx => by
          cases hx with | head => simp [hExt2 c res1.handle hBound1] | tail _ hm => exact hBound2 x hm⟩
theorem dynLibLoad_sound {g : DepGraph} {fuel : Nat} {stack : List Digest}
    {r : Registry} {d : Digest} {res : LoadResult}
    (hwf : RegistryWF g r) (hres : dynLibLoad g fuel stack r d = .ok res) :
    RegistryWF g res.reg ∧ Extends r res.reg ∧
      lookupDigest res.reg.entries d = some res.handle ∧ res.reg.stateOf [] d = .Bound res.handle := by
  obtain ⟨hwf', hExt, hBound⟩ := (dynLibLoad_sound_aux g fuel).1 stack r d res hwf hres
  exact ⟨hwf', hExt, hBound, by simp [Registry.stateOf, hBound]⟩
/-- Repeated `DynLib.load` of the same digest returns the exact same singleton handle and
    leaves the registry unchanged, even after arbitrary subsequent monotonic loads. -/
theorem dynLibLoad_repeat_same_handle {g : DepGraph} {fuel1 fuel2 : Nat}
    {stack1 stack2 : List Digest} {r rMid : Registry} {d : Digest} {res1 : LoadResult}
    (hwf : RegistryWF g r) (hres1 : dynLibLoad g fuel1 stack1 r d = .ok res1)
    (hExt : Extends res1.reg rMid) (hfuel2 : 0 < fuel2) :
    dynLibLoad g fuel2 stack2 rMid d = .ok ⟨res1.handle, rMid⟩ := by
  obtain ⟨_, _, hBound, _⟩ := dynLibLoad_sound hwf hres1
  exact dynLibLoad_idempotent g fuel2 stack2 rMid d res1.handle hfuel2 (hExt d res1.handle hBound)

/-! ### Acyclic DAG Completeness & Termination of Lazy `DynLib.load` -/
theorem dynLibLoad_acyclic_complete_aux (g : DepGraph) (rank : Digest → Nat)
    (hacyc : HasAcyclicRank g rank) :
    ∀ fuel stack r d, RegistryWF g r → (∀ x ∈ stack, rank d < rank x) → rank d < fuel →
      ∃ res, dynLibLoad g fuel stack r d = .ok res ∧
        RegistryWF g res.reg ∧ Extends r res.reg ∧ lookupDigest res.reg.entries d = some res.handle ∧
        (∀ k, (lookupDigest res.reg.entries k).isSome = true →
          (lookupDigest r.entries k).isSome = true ∨ rank k ≤ rank d) := by
  intro fuel
  induction fuel with
  | zero => intro _ _ _ _ _ hlt; cases hlt
  | succ f ih =>
    intro stack r d hwf hstack hlt
    have hle : rank d ≤ f := Nat.le_of_lt_succ hlt
    cases hlu : lookupDigest r.entries d with
    | some h => exact ⟨⟨h, r⟩, by simp [dynLibLoad, hlu], hwf, extends_refl r, hlu, fun _ hk => Or.inl hk⟩
    | none =>
      have hdNotStack : d ∉ stack := fun hm => Nat.lt_irrefl (rank d) (hstack d hm)
      have hDepsOk : ∀ (deps : List Digest) (reg : Registry), RegistryWF g reg →
          (∀ c ∈ deps, rank c < rank d) →
          ∃ r1, dynLibLoadDeps g f (d :: stack) reg deps = .ok r1 ∧
            RegistryWF g r1 ∧ Extends reg r1 ∧
            (∀ c ∈ deps, (lookupDigest r1.entries c).isSome = true) ∧
            (∀ k, (lookupDigest r1.entries k).isSome = true →
              (lookupDigest reg.entries k).isSome = true ∨ rank k < rank d) := by
        intro deps
        induction deps with
        | nil =>
          intro reg hwf0 _
          exact ⟨reg, by simp [dynLibLoadDeps], hwf0, extends_refl reg,
            (fun _ h => by cases h), (fun _ hk => Or.inl hk)⟩
        | cons c cs ihcs =>
          intro reg hwf0 hdepsRank
          have hcLtD : rank c < rank d := hdepsRank c (List.mem_cons_self ..)
          have hcStack : ∀ x ∈ d :: stack, rank c < rank x := fun x hx => by
            cases hx with | head => exact hcLtD | tail _ hm => exact Nat.lt_trans hcLtD (hstack x hm)
          obtain ⟨res1, hres1, hwf1, hExt1, hBound1, hRank1⟩ :=
            ih (d :: stack) reg c hwf0 hcStack (Nat.lt_of_lt_of_le hcLtD hle)
          obtain ⟨r2, hr2, hwf2, hExt2, hBound2, hRank2⟩ :=
            ihcs res1.reg hwf1 (fun x hx => hdepsRank x (List.mem_cons_of_mem c hx))
          refine ⟨r2, by simp [dynLibLoadDeps, hres1, hr2], hwf2, extends_trans hExt1 hExt2, ?_, ?_⟩
          · intro x hx
            cases hx with | head => simp [hExt2 c res1.handle hBound1] | tail _ hm => exact hBound2 x hm
          · intro k hk
            exact (hRank2 k hk).elim
              (fun hk1 => (hRank1 k hk1).elim Or.inl (fun hleC => Or.inr (Nat.lt_of_le_of_lt hleC hcLtD)))
              Or.inr
      obtain ⟨r1, hr1, hwf1, hExt1, hBound1, hRank1⟩ := hDepsOk (g d) r hwf (fun c hc => hacyc d c hc)
      have hdStillUnbound : lookupDigest r1.entries d = none := by
        cases hlu1 : lookupDigest r1.entries d with
        | none => rfl
        | some _ =>
          exact (hRank1 d (by simp [hlu1])).elim
            (fun hk0 => by simp [hlu] at hk0) (fun hltD => absurd hltD (Nat.lt_irrefl (rank d)))
      obtain ⟨hwf2, hExt2, hBound2⟩ := bindReg_preserves_wf hwf1 hdStillUnbound hBound1
      refine ⟨⟨r1.nextHandle, bindReg r1 d⟩,
        by simp [dynLibLoad, hlu, hdNotStack, hr1, hdStillUnbound],
        hwf2, extends_trans hExt1 hExt2, hBound2, fun k hk => ?_⟩
      by_cases hkd : d = k
      · subst hkd; exact Or.inr (Nat.le_refl (rank d))
      · simp [bindReg, lookupDigest_cons_ne hkd] at hk
        exact (hRank1 k hk).elim Or.inl (fun hltD => Or.inr (Nat.le_of_lt hltD))
theorem dynLibLoad_acyclic_complete {g : DepGraph} {rank : Digest → Nat}
    (hacyc : HasAcyclicRank g rank) {r : Registry} (hwf : RegistryWF g r)
    (d : Digest) {fuel : Nat} (hfuel : rank d < fuel) :
    ∃ res, dynLibLoad g fuel [] r d = .ok res ∧ RegistryWF g res.reg ∧ Extends r res.reg ∧
      lookupDigest res.reg.entries d = some res.handle ∧
      (∀ c ∈ g d, (lookupDigest res.reg.entries c).isSome = true ∧ InitedBefore res.reg.initLog c d) := by
  obtain ⟨res, hok, hwf', hExt, hBound, _⟩ :=
    dynLibLoad_acyclic_complete_aux g rank hacyc fuel [] r d hwf (fun _ h => by cases h) hfuel
  exact ⟨res, hok, hwf', hExt, hBound, fun c hc => ⟨hwf'.depsBound d res.handle hBound c hc,
    traceOrder_callee_before_caller hwf'.traceSound ((hwf'.logSync d).mp (by simp [hBound])) hc⟩⟩

/-! ### Topological Load Order Soundness & Idempotency -/
theorem topoPrefix_mono {g : DepGraph} {l b1 b2 : List Digest}
    (hsub : ∀ x ∈ b1, x ∈ b2) (ht : TopoPrefixSound g b1 l) : TopoPrefixSound g b2 l := by
  induction l generalizing b1 b2 with
  | nil => trivial
  | cons y ys ih =>
    obtain ⟨hy, hys⟩ := ht
    refine ⟨fun c hc => hsub c (hy c hc), ih ?_ hys⟩
    intro z hz; cases hz with | head => exact List.mem_cons_self .. | tail _ hm => exact List.mem_cons_of_mem y (hsub z hm)
theorem loadTopoOrder_sound_and_complete {g : DepGraph} {r : Registry} {order : List Digest}
    (hwf : RegistryWF g r) (htopo : TopoPrefixSound g r.initLog order) :
    ∃ r', loadTopoOrder g r order = .ok r' ∧ RegistryWF g r' ∧ Extends r r' ∧
      (∀ d ∈ order, (lookupDigest r'.entries d).isSome = true) ∧ loadTopoOrder g r' order = .ok r' := by
  have hAux : ∀ (ord : List Digest) (reg : Registry),
      RegistryWF g reg → TopoPrefixSound g reg.initLog ord →
      ∃ r', loadTopoOrder g reg ord = .ok r' ∧ RegistryWF g r' ∧ Extends reg r' ∧
        (∀ d ∈ ord, (lookupDigest r'.entries d).isSome = true) := by
    intro ord
    induction ord with
    | nil => intro reg hwf0 _; exact ⟨reg, rfl, hwf0, extends_refl reg, (fun _ h => by cases h)⟩
    | cons d ds ih =>
      intro reg hwf0 ⟨hdDeps, hdsTopo⟩
      cases hlu : lookupDigest reg.entries d with
      | some h =>
        have hdInLog : d ∈ reg.initLog := (hwf0.logSync d).mp (by simp [hlu])
        have hdsTopo' : TopoPrefixSound g reg.initLog ds :=
          topoPrefix_mono (fun x hx => by cases hx with | head => exact hdInLog | tail _ hm => exact hm) hdsTopo
        obtain ⟨r', hr', hwf', hExt', hBound'⟩ := ih reg hwf0 hdsTopo'
        refine ⟨r', by simp [loadTopoOrder, dynLibLoadOne_idempotent g reg d h hlu, hr'], hwf', hExt', ?_⟩
        intro x hx; cases hx with | head => simp [hExt' d h hlu] | tail _ hm => exact hBound' x hm
      | none =>
        have hDepsBound : ∀ c ∈ g d, (lookupDigest reg.entries c).isSome = true :=
          fun c hc => (hwf0.logSync c).mpr (hdDeps c hc)
        have hFirstNone : firstUnboundDep reg.entries (g d) = none :=
          (firstUnboundDep_none_iff reg.entries (g d)).mpr hDepsBound
        obtain ⟨hwf1, hExt1, hBound1⟩ := bindReg_preserves_wf hwf0 hlu hDepsBound
        obtain ⟨r', hr', hwf', hExt', hBound'⟩ := ih (bindReg reg d) hwf1 hdsTopo
        refine ⟨r', by simp [loadTopoOrder, dynLibLoadOne, hlu, hFirstNone, hr'],
          hwf', extends_trans hExt1 hExt', ?_⟩
        intro x hx; cases hx with | head => simp [hExt' d reg.nextHandle hBound1] | tail _ hm => exact hBound' x hm
  obtain ⟨r', hr', hwf', hExt', hBound'⟩ := hAux order r hwf htopo
  have hIdem : ∀ (ord : List Digest), (∀ d ∈ ord, (lookupDigest r'.entries d).isSome = true) →
      loadTopoOrder g r' ord = .ok r' := by
    intro ord
    induction ord with
    | nil => intro _; rfl
    | cons d ds ih =>
      intro hall; have hd := hall d (List.mem_cons_self ..)
      cases hlu : lookupDigest r'.entries d with
      | none => simp [hlu] at hd
      | some h =>
        simp [loadTopoOrder, dynLibLoadOne_idempotent g r' d h hlu,
          ih (fun x hx => hall x (List.mem_cons_of_mem d hx))]
  exact ⟨r', hr', hwf', hExt', hBound', hIdem order hBound'⟩

/-! ### Master End-to-End ZABI Singleton DAG Theorem -/
theorem zabi_singleton_dag_end_to_end {g : DepGraph} {rank : Digest → Nat}
    (hacyc : HasAcyclicRank g rank) (d : Digest) :
    ∃ res,
      dynLibLoad g (rank d + 1) [] Registry.empty d = .ok res ∧
      RegistryWF g res.reg ∧ NoDupList res.reg.initLog ∧
      res.reg.stateOf [] d = .Bound res.handle ∧
      (∀ fuel2 stack2, 0 < fuel2 → dynLibLoad g fuel2 stack2 res.reg d = .ok ⟨res.handle, res.reg⟩) ∧
      (∀ c ∈ g d, ∃ hc, res.reg.stateOf [] c = .Bound hc ∧ InitedBefore res.reg.initLog c d) := by
  obtain ⟨res, hok, hwf, _, hBound, hCallees⟩ :=
    dynLibLoad_acyclic_complete hacyc (registryWF_empty g) d (Nat.lt_succ_self (rank d))
  refine ⟨res, hok, hwf, traceOrder_noDup hwf.traceSound, by simp [Registry.stateOf, hBound], ?_, ?_⟩
  · intro fuel2 stack2 hfuel2; exact dynLibLoad_idempotent g fuel2 stack2 res.reg d res.handle hfuel2 hBound
  · intro c hc; obtain ⟨hcb, hbef⟩ := hCallees c hc
    cases hlu : lookupDigest res.reg.entries c with
    | none => simp [hlu] at hcb | some hcId => exact ⟨hcId, by simp [Registry.stateOf, hlu], hbef⟩

end ZedVerify.ZabiSingletonInitLinear
