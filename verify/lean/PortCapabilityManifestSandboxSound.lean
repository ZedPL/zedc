/-
  Zero-Trust Lean 4.36.0 Proof:
  Compile-Time PortCaps Manifest Capability Attenuation & Pure Zero-Syscall Sandbox Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/PortCapabilityManifestSandboxSound.lean

  Standalone zero-trust proof using Lean 4 core `Init` only (zero Mathlib, zero external imports,
  zero `sorry`, zero `axiom`, zero `admit`, zero `unsafe`, zero `implemented_by`).

  Formally proves:
  1. PortCaps capability set algebra and intersectional attenuation (`attenuate`, `attenuateChain`,
     `attenuateDiamond`) are monotone non-escalating, intersection-bounded by every manifest along
     an import chain, and strictly absorbing at `PortCaps = []` (pure seal).
  2. Compile-time capability checking (`checkExpr`, `checkFn`, `ProgramWellTyped`) over a concrete
     expression/call/loop/branch/lexical-seal/syscall IR is sound with respect to a concrete
     fuel-indexed operational semantics (`evalExpr`, `evalFn`) that records every executed host OS
     syscall into an audit trace (including along trap/error exits).
  3. Every syscall emitted at runtime is authorized by the function's declared `PortCaps`, its
     effective manifest capability ceiling, and every manifest in its transitive import chain.
  4. Pure code (`PortCaps = []`) — whether declared directly, sealed by any upstream/intermediate
     `zed.manifest` grant, or enclosed in a lexical `withSeal []` sandbox — is guaranteed to perform
     ZERO host OS syscalls (`trace = []`) across all inputs and arbitrary execution depths.
  5. Concrete negative-control counterexample/refutation theorems proving that dropping compile-time
     syscall gating, transitive call-graph subset checking, intersectional diamond manifest sealing,
     or lexical seal attenuation permits unauthorized syscall escapes.
-/

namespace ZedVerify.PortCapabilityManifestSandboxSound

/-! ============================================================================
    Part 1: Port Capabilities, Host Syscalls, and `CapSet` Algebra
    ============================================================================ -/

/-- Host port capabilities governed by Zed `zed.manifest` grants and `PortCaps = [...]`. -/
inductive PortCap where
  | fsRead
  | fsWrite
  | netSocket
  | clock
  | envRead
  | procSpawn
  | sysRandom
  | stdio
  | pmu
  | foreignFFI
  | store
  | custom (id : Nat)
  deriving DecidableEq, Repr

/-- Concrete host OS syscall primitives reachable from Zed runtime ports. -/
inductive SyscallKind where
  | sysOpenRead
  | sysOpenWrite
  | sysSocketConnect
  | sysClockGettime
  | sysGetEnv
  | sysForkExec
  | sysGetRandom
  | sysWriteStdio
  | sysPmuRead
  | sysForeignCall
  | sysStoreQuery
  | sysCustom (id : Nat)
  deriving DecidableEq, Repr

/-- Every host OS syscall requires a specific non-ambient `PortCap`. -/
def requiredCap : SyscallKind → PortCap
  | .sysOpenRead      => .fsRead
  | .sysOpenWrite     => .fsWrite
  | .sysSocketConnect => .netSocket
  | .sysClockGettime  => .clock
  | .sysGetEnv        => .envRead
  | .sysForkExec      => .procSpawn
  | .sysGetRandom     => .sysRandom
  | .sysWriteStdio    => .stdio
  | .sysPmuRead       => .pmu
  | .sysForeignCall   => .foreignFFI
  | .sysStoreQuery    => .store
  | .sysCustom id     => .custom id

/-- Inverse map showing `requiredCap` is injective (one-to-one with port capabilities). -/
def capToSyscall : PortCap → SyscallKind
  | .fsRead      => .sysOpenRead
  | .fsWrite     => .sysOpenWrite
  | .netSocket   => .sysSocketConnect
  | .clock       => .sysClockGettime
  | .envRead     => .sysGetEnv
  | .procSpawn   => .sysForkExec
  | .sysRandom   => .sysGetRandom
  | .stdio       => .sysWriteStdio
  | .pmu         => .sysPmuRead
  | .foreignFFI  => .sysForeignCall
  | .store       => .sysStoreQuery
  | .custom id   => .sysCustom id

theorem requiredCap_capToSyscall (c : PortCap) :
    requiredCap (capToSyscall c) = c := by
  cases c <;> rfl

theorem capToSyscall_requiredCap (sc : SyscallKind) :
    capToSyscall (requiredCap sc) = sc := by
  cases sc <;> rfl

theorem requiredCap_injective {sc1 sc2 : SyscallKind}
    (h : requiredCap sc1 = requiredCap sc2) : sc1 = sc2 := by
  have h2 := congrArg capToSyscall h
  simpa [capToSyscall_requiredCap] using h2

/-- A capability set (`PortCaps = [...]`) represented as a finite list of `PortCap`. -/
abbrev CapSet := List PortCap

namespace CapSet

/-- Pure capability set (`PortCaps = []`): zero host port capabilities. -/
def pure : CapSet := []

/-- Propositional subset relation on capability sets. -/
def Subset (s1 s2 : CapSet) : Prop := ∀ c, c ∈ s1 → c ∈ s2

/-- Propositional extensional equivalence on capability sets. -/
def Equiv (s1 s2 : CapSet) : Prop := Subset s1 s2 ∧ Subset s2 s1

/-- Executable membership check on `CapSet`. -/
def memB (c : PortCap) (s : CapSet) : Bool :=
  s.any (fun x => decide (x = c))

/-- Executable subset check on `CapSet`. -/
def subsetB (s1 s2 : CapSet) : Bool :=
  s1.all (fun c => memB c s2)

/-- Executable capability intersection (used for attenuation and manifest sealing). -/
def inter (s1 s2 : CapSet) : CapSet :=
  s1.filter (fun c => memB c s2)

/-- Executable capability union. -/
def union (s1 s2 : CapSet) : CapSet :=
  s1 ++ s2

theorem memB_eq_true_iff (c : PortCap) (s : CapSet) :
    memB c s = true ↔ c ∈ s := by
  induction s with
  | nil => simp [memB]
  | cons x xs ih =>
    simp only [memB, List.any_cons, Bool.or_eq_true, decide_eq_true_eq, List.mem_cons]
    constructor
    · rintro (hEq | hTail)
      · exact Or.inl hEq.symm
      · exact Or.inr (ih.mp hTail)
    · rintro (hEq | hTail)
      · exact Or.inl hEq.symm
      · exact Or.inr (ih.mpr hTail)

theorem memB_pure (c : PortCap) : memB c CapSet.pure = false := rfl

theorem subsetB_eq_true_iff (s1 s2 : CapSet) :
    subsetB s1 s2 = true ↔ Subset s1 s2 := by
  induction s1 with
  | nil => simp [subsetB, Subset]
  | cons x xs ih =>
    simp only [subsetB, List.all_cons, Bool.and_eq_true, memB_eq_true_iff]
    constructor
    · intro ⟨hx, hxs⟩ c hc
      cases List.mem_cons.mp hc with
      | inl hEq => rw [hEq]; exact hx
      | inr hMem => exact (ih.mp hxs) c hMem
    · intro hSub
      refine ⟨hSub x List.mem_cons_self, ih.mpr fun c hc => hSub c (List.mem_cons_of_mem x hc)⟩

theorem subset_refl (s : CapSet) : Subset s s := fun _ hc => hc

theorem subset_trans {s1 s2 s3 : CapSet}
    (h12 : Subset s1 s2) (h23 : Subset s2 s3) : Subset s1 s3 :=
  fun c hc => h23 c (h12 c hc)

theorem pure_subset (s : CapSet) : Subset CapSet.pure s := by
  intro _ hc; cases hc

theorem subset_pure_iff (s : CapSet) : Subset s CapSet.pure ↔ s = [] := by
  cases s with
  | nil => simp [Subset, CapSet.pure]
  | cons x xs =>
    constructor
    · intro h; cases h x List.mem_cons_self
    · intro h; cases h

theorem mem_inter_iff (c : PortCap) (s1 s2 : CapSet) :
    c ∈ inter s1 s2 ↔ c ∈ s1 ∧ c ∈ s2 := by
  simp only [inter, List.mem_filter, memB_eq_true_iff]

theorem inter_subset_left (s1 s2 : CapSet) : Subset (inter s1 s2) s1 := by
  intro c hc
  exact (mem_inter_iff c s1 s2).mp hc |>.1

theorem inter_subset_right (s1 s2 : CapSet) : Subset (inter s1 s2) s2 := by
  intro c hc
  exact (mem_inter_iff c s1 s2).mp hc |>.2

theorem subset_inter_iff (s a b : CapSet) :
    Subset s (inter a b) ↔ Subset s a ∧ Subset s b := by
  constructor
  · intro h
    exact ⟨subset_trans h (inter_subset_left a b), subset_trans h (inter_subset_right a b)⟩
  · rintro ⟨ha, hb⟩ c hc
    exact (mem_inter_iff c a b).mpr ⟨ha c hc, hb c hc⟩

theorem inter_mono {a1 a2 b1 b2 : CapSet}
    (ha : Subset a1 a2) (hb : Subset b1 b2) :
    Subset (inter a1 b1) (inter a2 b2) := by
  intro c hc
  have ⟨h1, h2⟩ := (mem_inter_iff c a1 b1).mp hc
  exact (mem_inter_iff c a2 b2).mpr ⟨ha c h1, hb c h2⟩

theorem inter_pure_left (s : CapSet) : inter CapSet.pure s = [] := rfl

theorem inter_pure_right (s : CapSet) : inter s CapSet.pure = [] := by
  apply (subset_pure_iff (inter s CapSet.pure)).mp
  exact inter_subset_right s CapSet.pure

theorem inter_comm_equiv (s1 s2 : CapSet) : Equiv (inter s1 s2) (inter s2 s1) := by
  constructor <;> intro c hc
  · have ⟨h1, h2⟩ := (mem_inter_iff c s1 s2).mp hc
    exact (mem_inter_iff c s2 s1).mpr ⟨h2, h1⟩
  · have ⟨h2, h1⟩ := (mem_inter_iff c s2 s1).mp hc
    exact (mem_inter_iff c s1 s2).mpr ⟨h1, h2⟩

theorem inter_idem_equiv (s : CapSet) : Equiv (inter s s) s := by
  constructor
  · exact inter_subset_left s s
  · intro c hc
    exact (mem_inter_iff c s s).mpr ⟨hc, hc⟩

end CapSet

/-! ============================================================================
    Part 2: Transitive Intersectional Manifest Attenuation (`zed.manifest`)
    ============================================================================ -/

/-- Package identifier (`0` = root package, `1..` = dependency packages). -/
abbrev PkgId := Nat

/-- Compilation unit identifier inside a package. -/
abbrev UnitId := Nat

/-- Top-level function identifier inside a compiled program. -/
abbrev FnId := Nat

/-- A single `zed.manifest` capability grant boundary for a package. -/
structure Manifest where
  pkgId  : PkgId
  grants : UnitId → CapSet

/-- Single-step capability attenuation: intersecting caller/parent capabilities with a grant. -/
def attenuate (parentCaps : CapSet) (grantCaps : CapSet) : CapSet :=
  CapSet.inter parentCaps grantCaps

/-- Transitive intersectional attenuation along an import/dependency manifest chain. -/
def attenuateChain (rootCaps : CapSet) : List CapSet → CapSet
  | [] => rootCaps
  | g :: rest => attenuateChain (attenuate rootCaps g) rest

/-- Diamond dependency attenuation: a capability must be allowed along ALL dependency paths. -/
def attenuateDiamond (rootCaps : CapSet) (pathA pathB : List CapSet) : CapSet :=
  attenuate (attenuateChain rootCaps pathA) (attenuateChain rootCaps pathB)

/-- Extract the grant chain for a target unit along a list of enclosing/intermediate manifests. -/
def manifestGrantChain (targetUnit : UnitId) (manifests : List Manifest) : List CapSet :=
  manifests.map (fun m => m.grants targetUnit)

theorem attenuate_subset_left (a b : CapSet) : CapSet.Subset (attenuate a b) a :=
  CapSet.inter_subset_left a b

theorem attenuate_subset_right (a b : CapSet) : CapSet.Subset (attenuate a b) b :=
  CapSet.inter_subset_right a b

theorem attenuate_pure_left (b : CapSet) : attenuate CapSet.pure b = [] :=
  CapSet.inter_pure_left b

theorem attenuate_pure_right (a : CapSet) : attenuate a CapSet.pure = [] :=
  CapSet.inter_pure_right a

theorem attenuateChain_nil (rootCaps : CapSet) :
    attenuateChain rootCaps [] = rootCaps := rfl

theorem attenuateChain_cons (rootCaps g : CapSet) (rest : List CapSet) :
    attenuateChain rootCaps (g :: rest) = attenuateChain (attenuate rootCaps g) rest := rfl

/-- Non-escalation invariant: attenuating along any manifest chain never exceeds `rootCaps`. -/
theorem attenuateChain_subset_root (rootCaps : CapSet) (chain : List CapSet) :
    CapSet.Subset (attenuateChain rootCaps chain) rootCaps := by
  induction chain generalizing rootCaps with
  | nil => exact CapSet.subset_refl rootCaps
  | cons g rest ih =>
    exact CapSet.subset_trans (ih (attenuate rootCaps g)) (attenuate_subset_left rootCaps g)

/-- Monotonicity of chain attenuation with respect to initial capability ceiling. -/
theorem attenuateChain_mono {r1 r2 : CapSet} (hSub : CapSet.Subset r1 r2) (chain : List CapSet) :
    CapSet.Subset (attenuateChain r1 chain) (attenuateChain r2 chain) := by
  induction chain generalizing r1 r2 with
  | nil => exact hSub
  | cons g rest ih =>
    apply ih
    exact CapSet.inter_mono hSub (CapSet.subset_refl g)

/-- Intersectional invariant: every manifest grant `g` in `chain` upper-bounds the attenuated set. -/
theorem attenuateChain_subset_member (rootCaps : CapSet) (chain : List CapSet)
    {g : CapSet} (hMem : g ∈ chain) :
    CapSet.Subset (attenuateChain rootCaps chain) g := by
  induction chain generalizing rootCaps with
  | nil => cases hMem
  | cons x xs ih =>
    cases List.mem_cons.mp hMem with
    | inl hEq =>
      subst hEq
      exact CapSet.subset_trans (attenuateChain_subset_root (attenuate rootCaps g) xs)
        (attenuate_subset_right rootCaps g)
    | inr hTail =>
      exact ih (attenuate rootCaps x) hTail

/-- Exact membership characterization for transitive manifest chain attenuation. -/
theorem mem_attenuateChain_iff (c : PortCap) (rootCaps : CapSet) (chain : List CapSet) :
    c ∈ attenuateChain rootCaps chain ↔ c ∈ rootCaps ∧ ∀ g ∈ chain, c ∈ g := by
  induction chain generalizing rootCaps with
  | nil =>
    simp [attenuateChain]
  | cons x xs ih =>
    simp only [attenuateChain, ih, attenuate, CapSet.mem_inter_iff, List.mem_cons]
    constructor
    · rintro ⟨⟨hRoot, hX⟩, hRest⟩
      refine ⟨hRoot, ?_⟩
      intro g hg
      cases hg with
      | inl hEq => rw [hEq]; exact hX
      | inr hIn => exact hRest g hIn
    · rintro ⟨hRoot, hAll⟩
      exact ⟨⟨hRoot, hAll x (Or.inl rfl)⟩, fun g hg => hAll g (Or.inr hg)⟩

/-- Pure root absorption: if the root manifest is pure (`PortCaps = []`), the chain yields `[]`. -/
theorem attenuateChain_pure_root (chain : List CapSet) :
    attenuateChain CapSet.pure chain = [] := by
  apply (CapSet.subset_pure_iff _).mp
  exact attenuateChain_subset_root CapSet.pure chain

/-- Pure seal absorption: if ANY manifest in the chain grants `[]`, the attenuated result is `[]`. -/
theorem attenuateChain_pure_member (rootCaps : CapSet) (chain : List CapSet)
    (hPure : CapSet.pure ∈ chain) :
    attenuateChain rootCaps chain = [] := by
  apply (CapSet.subset_pure_iff _).mp
  exact attenuateChain_subset_member rootCaps chain hPure

/-- Diamond attenuation is bounded by every manifest on BOTH path A and path B. -/
theorem attenuateDiamond_subset_both (rootCaps : CapSet) (pathA pathB : List CapSet) :
    CapSet.Subset (attenuateDiamond rootCaps pathA pathB) (attenuateChain rootCaps pathA) ∧
    CapSet.Subset (attenuateDiamond rootCaps pathA pathB) (attenuateChain rootCaps pathB) :=
  ⟨attenuate_subset_left _ _, attenuate_subset_right _ _⟩

/-- If EITHER branch of a diamond dependency chain contains a pure seal `[]`, the diamond yields `[]`. -/
theorem attenuateDiamond_pure_either (rootCaps : CapSet) (pathA pathB : List CapSet)
    (hPure : CapSet.pure ∈ pathA ∨ CapSet.pure ∈ pathB) :
    attenuateDiamond rootCaps pathA pathB = [] := by
  cases hPure with
  | inl hA =>
    have hEqA := attenuateChain_pure_member rootCaps pathA hA
    simp only [attenuateDiamond, hEqA]
    exact attenuate_pure_left _
  | inr hB =>
    have hEqB := attenuateChain_pure_member rootCaps pathB hB
    simp only [attenuateDiamond, hEqB]
    exact attenuate_pure_right _

/-! ============================================================================
    Part 3: Concrete IR, Program Model, and Compile-Time Capability Checker
    ============================================================================ -/

/-- Pure binary arithmetic/comparison operators (zero host side effects). -/
inductive BinOp where
  | add
  | sub
  | mul
  | eqInt
  deriving DecidableEq, Repr

/-- Evaluate a pure binary operator on two 64-bit-modeled `Int` values. -/
def evalBinOp : BinOp → Int → Int → Int
  | .add,   a, b => a + b
  | .sub,   a, b => a - b
  | .mul,   a, b => a * b
  | .eqInt, a, b => if a == b then 1 else 0

/-- Concrete Zed IR expression language including calls, bounded loops, lexical capability seals,
    and host OS syscalls. -/
inductive Expr where
  | constVal       (v : Int)
  | varRef         (x : Nat)
  | binOp          (op : BinOp) (lhs rhs : Expr)
  | letBind        (x : Nat) (rhs body : Expr)
  | ifBranch       (cond thenE elseE : Expr)
  | loopRepeat     (bound : Nat) (accVar : Nat) (init step : Expr)
  | callFn         (callee : FnId) (arg : Expr)
  | withSeal       (mask : CapSet) (body : Expr)
  | performSyscall (sc : SyscallKind) (arg : Expr)
  deriving Repr

/-- Top-level function declaration with its declared `PortCaps` signature and body IR. -/
structure FnDecl where
  id           : FnId
  paramVar     : Nat
  declaredCaps : CapSet
  body         : Expr
  deriving Repr

/-- Compiled program pairing its function table with each function's effective manifest-attenuated
    capability ceiling (`manifestCaps`). -/
structure Program where
  funcs        : FnId → Option FnDecl
  manifestCaps : FnId → CapSet

/-- Compile-time capability checker for expressions under an active capability budget `budget`. -/
def checkExpr (prog : Program) (budget : CapSet) : Expr → Bool
  | .constVal _ => true
  | .varRef _ => true
  | .binOp _ lhs rhs =>
      checkExpr prog budget lhs && checkExpr prog budget rhs
  | .letBind _ rhs body =>
      checkExpr prog budget rhs && checkExpr prog budget body
  | .ifBranch cond thenE elseE =>
      checkExpr prog budget cond && checkExpr prog budget thenE && checkExpr prog budget elseE
  | .loopRepeat _ _ init step =>
      checkExpr prog budget init && checkExpr prog budget step
  | .callFn callee arg =>
      checkExpr prog budget arg &&
      match prog.funcs callee with
      | none => false
      | some f => CapSet.subsetB f.declaredCaps budget
  | .withSeal mask body =>
      checkExpr prog (attenuate budget mask) body
  | .performSyscall sc arg =>
      checkExpr prog budget arg && CapSet.memB (requiredCap sc) budget

/-- Compile-time capability check for a single function declaration:
    1. Its declared `PortCaps` must be a subset of its effective manifest ceiling `manifestCaps f.id`.
    2. Its body must check under `f.declaredCaps`. -/
def checkFn (prog : Program) (f : FnDecl) : Bool :=
  CapSet.subsetB f.declaredCaps (prog.manifestCaps f.id) &&
  checkExpr prog f.declaredCaps f.body

/-- Whole-program compile-time capability soundness invariant. -/
def ProgramWellTyped (prog : Program) : Prop :=
  ∀ fid f, prog.funcs fid = some f → f.id = fid ∧ checkFn prog f = true

/-- Monotonicity of `checkExpr`: widening the capability budget preserves compile-time approval. -/
theorem checkExpr_mono (prog : Program) {b1 b2 : CapSet}
    (hSub : CapSet.Subset b1 b2) (e : Expr)
    (hOk : checkExpr prog b1 e = true) :
    checkExpr prog b2 e = true := by
  induction e generalizing b1 b2 with
  | constVal _ => rfl
  | varRef _ => rfl
  | binOp _ lhs rhs ihl ihr =>
    simp only [checkExpr, Bool.and_eq_true] at hOk ⊢
    exact ⟨ihl hSub hOk.1, ihr hSub hOk.2⟩
  | letBind _ rhs body ihr ihb =>
    simp only [checkExpr, Bool.and_eq_true] at hOk ⊢
    exact ⟨ihr hSub hOk.1, ihb hSub hOk.2⟩
  | ifBranch cond thenE elseE ihc iht ihe =>
    simp only [checkExpr, Bool.and_eq_true] at hOk ⊢
    exact ⟨⟨ihc hSub hOk.1.1, iht hSub hOk.1.2⟩, ihe hSub hOk.2⟩
  | loopRepeat _ _ init step ihi ihs =>
    simp only [checkExpr, Bool.and_eq_true] at hOk ⊢
    exact ⟨ihi hSub hOk.1, ihs hSub hOk.2⟩
  | callFn callee arg iha =>
    simp only [checkExpr, Bool.and_eq_true] at hOk ⊢
    refine ⟨iha hSub hOk.1, ?_⟩
    cases hFn : prog.funcs callee with
    | none => simp [hFn] at hOk
    | some f =>
      simp only [hFn, CapSet.subsetB_eq_true_iff] at hOk ⊢
      exact CapSet.subset_trans hOk.2 hSub
  | withSeal mask body ihb =>
    simp only [checkExpr] at hOk ⊢
    exact ihb (CapSet.inter_mono hSub (CapSet.subset_refl mask)) hOk
  | performSyscall sc arg iha =>
    simp only [checkExpr, Bool.and_eq_true, CapSet.memB_eq_true_iff] at hOk ⊢
    exact ⟨iha hSub hOk.1, hSub (requiredCap sc) hOk.2⟩

/-- Syntactic predicate stating an expression contains no direct `performSyscall` nodes. -/
def noDirectSyscall : Expr → Prop
  | .constVal _ => True
  | .varRef _ => True
  | .binOp _ lhs rhs => noDirectSyscall lhs ∧ noDirectSyscall rhs
  | .letBind _ rhs body => noDirectSyscall rhs ∧ noDirectSyscall body
  | .ifBranch cond thenE elseE =>
      noDirectSyscall cond ∧ noDirectSyscall thenE ∧ noDirectSyscall elseE
  | .loopRepeat _ _ init step => noDirectSyscall init ∧ noDirectSyscall step
  | .callFn _ arg => noDirectSyscall arg
  | .withSeal _ body => noDirectSyscall body
  | .performSyscall _ _ => False

/-- Any expression checked under `PortCaps = []` is syntactically free of direct syscalls. -/
theorem checkExpr_pure_noDirectSyscall (prog : Program) (e : Expr)
    (hOk : checkExpr prog CapSet.pure e = true) :
    noDirectSyscall e := by
  induction e with
  | constVal _ => trivial
  | varRef _ => trivial
  | binOp _ lhs rhs ihl ihr =>
    simp only [checkExpr, Bool.and_eq_true] at hOk
    exact ⟨ihl hOk.1, ihr hOk.2⟩
  | letBind _ rhs body ihr ihb =>
    simp only [checkExpr, Bool.and_eq_true] at hOk
    exact ⟨ihr hOk.1, ihb hOk.2⟩
  | ifBranch cond thenE elseE ihc iht ihe =>
    simp only [checkExpr, Bool.and_eq_true] at hOk
    exact ⟨ihc hOk.1.1, iht hOk.1.2, ihe hOk.2⟩
  | loopRepeat _ _ init step ihi ihs =>
    simp only [checkExpr, Bool.and_eq_true] at hOk
    exact ⟨ihi hOk.1, ihs hOk.2⟩
  | callFn _ arg iha =>
    simp only [checkExpr, Bool.and_eq_true] at hOk
    exact iha hOk.1
  | withSeal mask body ihb =>
    simp only [checkExpr, attenuate_pure_left] at hOk
    exact ihb hOk
  | performSyscall sc arg =>
    simp [checkExpr, CapSet.memB_pure] at hOk

/-! ============================================================================
    Part 4: Operational Semantics with Complete Host Syscall Audit Trace
    ============================================================================ -/

/-- Local variable environment mapping variable IDs to integer values. -/
abbrev Env := Nat → Int

/-- Update a single variable binding in `Env`. -/
def Env.set (env : Env) (x : Nat) (v : Int) : Env :=
  fun y => if y = x then v else env y

/-- A single host OS syscall event observed at the sandbox boundary. -/
structure SyscallEvent where
  kind   : SyscallKind
  argVal : Int
  deriving DecidableEq, Repr

/-- Chronological trace of all host OS syscalls emitted during execution. -/
abbrev Trace := List SyscallEvent

/-- Execution outcome: either a value + audit trace, or a trap/out-of-fuel error + audit trace.
    Crucially, errors STILL preserve all syscalls emitted prior to the trap. -/
inductive EvalResult where
  | ok  (val : Int) (trace : Trace)
  | err (trace : Trace)
  deriving DecidableEq, Repr

/-- Extract the syscall audit trace from any `EvalResult` (normal or trapped). -/
def EvalResult.trace : EvalResult → Trace
  | .ok _ tr => tr
  | .err tr  => tr

/-- Host syscall oracle return value (abstract deterministic model of host response). -/
def hostSyscallReturn : SyscallKind → Int → Int
  | _, v => v

/-- Helper to evaluate bounded loop iterations while preserving the full syscall trace. -/
def evalLoop (evalStep : Env → Expr → EvalResult)
    (accVar : Nat) (step : Expr) (env : Env) : Nat → Int → Trace → EvalResult
  | 0, acc, tr => .ok acc tr
  | n + 1, acc, tr =>
    match evalStep (env.set accVar acc) step with
    | .err trStep => .err (tr ++ trStep)
    | .ok acc' trStep => evalLoop evalStep accVar step env n acc' (tr ++ trStep)

/-- Fuel-indexed big-step operational semantics for `Expr` with exact host syscall tracing.
    Note: `withSeal` is purely a compile-time capability boundary (zero runtime overhead),
    evaluating its body directly; soundness proves that compile-time checking guarantees
    the runtime trace stays within the attenuated capability set! -/
def evalExpr (prog : Program) : Nat → Env → Expr → EvalResult
  | 0, _, _ => .err []
  | fuel + 1, env, e =>
    match e with
    | .constVal v => .ok v []
    | .varRef x => .ok (env x) []
    | .binOp op lhs rhs =>
      match evalExpr prog fuel env lhs with
      | .err trL => .err trL
      | .ok vL trL =>
        match evalExpr prog fuel env rhs with
        | .err trR => .err (trL ++ trR)
        | .ok vR trR => .ok (evalBinOp op vL vR) (trL ++ trR)
    | .letBind x rhs body =>
      match evalExpr prog fuel env rhs with
      | .err trR => .err trR
      | .ok vR trR =>
        match evalExpr prog fuel (env.set x vR) body with
        | .err trB => .err (trR ++ trB)
        | .ok vB trB => .ok vB (trR ++ trB)
    | .ifBranch cond thenE elseE =>
      match evalExpr prog fuel env cond with
      | .err trC => .err trC
      | .ok vC trC =>
        let branchRes :=
          if vC != 0 then evalExpr prog fuel env thenE
          else evalExpr prog fuel env elseE
        match branchRes with
        | .err trB => .err (trC ++ trB)
        | .ok vB trB => .ok vB (trC ++ trB)
    | .loopRepeat bound accVar init step =>
      match evalExpr prog fuel env init with
      | .err trI => .err trI
      | .ok vI trI =>
        evalLoop (evalExpr prog fuel) accVar step env bound vI trI
    | .callFn callee arg =>
      match evalExpr prog fuel env arg with
      | .err trA => .err trA
      | .ok vA trA =>
        match prog.funcs callee with
        | none => .err trA
        | some f =>
          let calleeEnv : Env := fun y => if y = f.paramVar then vA else 0
          match evalExpr prog fuel calleeEnv f.body with
          | .err trF => .err (trA ++ trF)
          | .ok vF trF => .ok vF (trA ++ trF)
    | .withSeal _ body =>
      evalExpr prog fuel env body
    | .performSyscall sc arg =>
      match evalExpr prog fuel env arg with
      | .err trA => .err trA
      | .ok vA trA =>
        .ok (hostSyscallReturn sc vA) (trA ++ [{ kind := sc, argVal := vA }])

/-- Execute a top-level function `fid` on input `argVal` with execution fuel `fuel`. -/
def evalFn (prog : Program) (fuel : Nat) (fid : FnId) (argVal : Int) : EvalResult :=
  match prog.funcs fid with
  | none => .err []
  | some f =>
    let initEnv : Env := fun y => if y = f.paramVar then argVal else 0
    evalExpr prog fuel initEnv f.body

/-- Every syscall event in `tr` has its required `PortCap` authorized in `allowed`. -/
def TraceAuthorized (allowed : CapSet) (tr : Trace) : Prop :=
  ∀ ev, ev ∈ tr → requiredCap ev.kind ∈ allowed

theorem traceAuthorized_nil (allowed : CapSet) : TraceAuthorized allowed [] := by
  intro _ h; cases h

theorem traceAuthorized_singleton (allowed : CapSet) (ev : SyscallEvent) :
    TraceAuthorized allowed [ev] ↔ requiredCap ev.kind ∈ allowed := by
  constructor
  · intro h; exact h ev List.mem_cons_self
  · intro h ev' hMem
    cases List.mem_singleton.mp hMem
    exact h

theorem traceAuthorized_append (allowed : CapSet) (t1 t2 : Trace) :
    TraceAuthorized allowed (t1 ++ t2) ↔
    TraceAuthorized allowed t1 ∧ TraceAuthorized allowed t2 := by
  constructor
  · intro h
    exact ⟨fun ev hev => h ev (List.mem_append_left t2 hev),
           fun ev hev => h ev (List.mem_append_right t1 hev)⟩
  · rintro ⟨h1, h2⟩ ev hev
    cases List.mem_append.mp hev with
    | inl hL => exact h1 ev hL
    | inr hR => exact h2 ev hR

theorem traceAuthorized_mono {a b : CapSet} (hSub : CapSet.Subset a b) {tr : Trace}
    (hAuth : TraceAuthorized a tr) : TraceAuthorized b tr :=
  fun ev hev => hSub (requiredCap ev.kind) (hAuth ev hev)

/-- Key bridge: a trace authorized under `PortCaps = []` MUST be the empty trace (zero syscalls). -/
theorem traceAuthorized_pure_iff (tr : Trace) :
    TraceAuthorized CapSet.pure tr ↔ tr = [] := by
  cases tr with
  | nil => simp [TraceAuthorized]
  | cons ev rest =>
    constructor
    · intro h
      have hMem := h ev List.mem_cons_self
      cases hMem
    · intro h; cases h

/-! ============================================================================
    Part 5: Soundness Preservation & Zero-Syscall Master Theorems
    ============================================================================ -/

/-- Preservation lemma for bounded loop evaluation. -/
theorem evalLoop_trace_authorized
    (evalStep : Env → Expr → EvalResult)
    (allowed : CapSet) (accVar : Nat) (step : Expr) (env : Env)
    (hStep : ∀ env', TraceAuthorized allowed (evalStep env' step).trace)
    (n : Nat) (acc : Int) (tr : Trace)
    (hTr : TraceAuthorized allowed tr) :
    TraceAuthorized allowed (evalLoop evalStep accVar step env n acc tr).trace := by
  induction n generalizing acc tr with
  | zero =>
    simpa [evalLoop, EvalResult.trace] using hTr
  | succ k ih =>
    simp only [evalLoop]
    have hCur := hStep (env.set accVar acc)
    cases hRes : evalStep (env.set accVar acc) step with
    | err trStep =>
      rw [hRes] at hCur
      simp only [EvalResult.trace] at hCur ⊢
      exact (traceAuthorized_append allowed tr trStep).mpr ⟨hTr, hCur⟩
    | ok acc' trStep =>
      rw [hRes] at hCur
      simp only [EvalResult.trace] at hCur
      exact ih acc' (tr ++ trStep) ((traceAuthorized_append allowed tr trStep).mpr ⟨hTr, hCur⟩)

/-- Fundamental Soundness Theorem for `evalExpr`:
    In any compile-time well-typed program, every host OS syscall emitted during execution of a
    checked expression (at any fuel bound, including trapped executions) is authorized by `budget`. -/
theorem evalExpr_trace_authorized (prog : Program) (hWT : ProgramWellTyped prog) :
    ∀ (fuel : Nat) (env : Env) (budget : CapSet) (e : Expr),
      checkExpr prog budget e = true →
      TraceAuthorized budget (evalExpr prog fuel env e).trace := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ budget _ _
    simp [evalExpr, EvalResult.trace, traceAuthorized_nil]
  | succ k ih =>
    intro env budget e hChk
    cases e with
    | constVal v =>
      simp [evalExpr, EvalResult.trace, traceAuthorized_nil]
    | varRef x =>
      simp [evalExpr, EvalResult.trace, traceAuthorized_nil]
    | binOp op lhs rhs =>
      simp only [checkExpr, Bool.and_eq_true] at hChk
      have hL := ih env budget lhs hChk.1
      have hR := ih env budget rhs hChk.2
      simp only [evalExpr]
      cases hEL : evalExpr prog k env lhs with
      | err trL =>
        rw [hEL] at hL; exact hL
      | ok vL trL =>
        rw [hEL] at hL
        cases hER : evalExpr prog k env rhs with
        | err trR =>
          rw [hER] at hR
          simp only [EvalResult.trace] at hL hR ⊢
          exact (traceAuthorized_append budget trL trR).mpr ⟨hL, hR⟩
        | ok vR trR =>
          rw [hER] at hR
          simp only [EvalResult.trace] at hL hR ⊢
          exact (traceAuthorized_append budget trL trR).mpr ⟨hL, hR⟩
    | letBind x rhs body =>
      simp only [checkExpr, Bool.and_eq_true] at hChk
      have hR := ih env budget rhs hChk.1
      simp only [evalExpr]
      cases hER : evalExpr prog k env rhs with
      | err trR =>
        rw [hER] at hR; exact hR
      | ok vR trR =>
        rw [hER] at hR
        have hB := ih (env.set x vR) budget body hChk.2
        cases hEB : evalExpr prog k (env.set x vR) body with
        | err trB =>
          rw [hEB] at hB
          simp only [hEB, EvalResult.trace] at hR hB ⊢
          exact (traceAuthorized_append budget trR trB).mpr ⟨hR, hB⟩
        | ok vB trB =>
          rw [hEB] at hB
          simp only [hEB, EvalResult.trace] at hR hB ⊢
          exact (traceAuthorized_append budget trR trB).mpr ⟨hR, hB⟩
    | ifBranch cond thenE elseE =>
      simp only [checkExpr, Bool.and_eq_true] at hChk
      have hC := ih env budget cond hChk.1.1
      simp only [evalExpr]
      cases hEC : evalExpr prog k env cond with
      | err trC =>
        rw [hEC] at hC; exact hC
      | ok vC trC =>
        rw [hEC] at hC
        have hBranch : TraceAuthorized budget
            (if vC != 0 then evalExpr prog k env thenE else evalExpr prog k env elseE).trace := by
          by_cases hCond : (vC != 0) = true
          · simp only [hCond, ↓reduceIte]
            exact ih env budget thenE hChk.1.2
          · simp only [hCond, Bool.false_eq_true, ↓reduceIte]
            exact ih env budget elseE hChk.2
        cases hEB : (if vC != 0 then evalExpr prog k env thenE else evalExpr prog k env elseE) with
        | err trB =>
          rw [hEB] at hBranch
          simp only [hEB, EvalResult.trace] at hC hBranch ⊢
          exact (traceAuthorized_append budget trC trB).mpr ⟨hC, hBranch⟩
        | ok vB trB =>
          rw [hEB] at hBranch
          simp only [hEB, EvalResult.trace] at hC hBranch ⊢
          exact (traceAuthorized_append budget trC trB).mpr ⟨hC, hBranch⟩
    | loopRepeat bound accVar init step =>
      simp only [checkExpr, Bool.and_eq_true] at hChk
      have hI := ih env budget init hChk.1
      simp only [evalExpr]
      cases hEI : evalExpr prog k env init with
      | err trI =>
        rw [hEI] at hI; exact hI
      | ok vI trI =>
        rw [hEI] at hI
        simp only [EvalResult.trace] at hI
        exact evalLoop_trace_authorized (evalExpr prog k) budget accVar step env
          (fun env' => ih env' budget step hChk.2) bound vI trI hI
    | callFn callee arg =>
      simp only [checkExpr, Bool.and_eq_true] at hChk
      have hA := ih env budget arg hChk.1
      simp only [evalExpr]
      cases hEA : evalExpr prog k env arg with
      | err trA =>
        rw [hEA] at hA; exact hA
      | ok vA trA =>
        rw [hEA] at hA
        cases hFn : prog.funcs callee with
        | none =>
          simp [hFn] at hChk
        | some f =>
          simp only [hFn, CapSet.subsetB_eq_true_iff] at hChk
          have ⟨_, hFnChk⟩ := hWT callee f hFn
          simp only [checkFn, Bool.and_eq_true] at hFnChk
          have hBodyAuth : TraceAuthorized f.declaredCaps
              (evalExpr prog k (fun y => if y = f.paramVar then vA else 0) f.body).trace :=
            ih (fun y => if y = f.paramVar then vA else 0) f.declaredCaps f.body hFnChk.2
          have hBodyBudget : TraceAuthorized budget
              (evalExpr prog k (fun y => if y = f.paramVar then vA else 0) f.body).trace :=
            traceAuthorized_mono hChk.2 hBodyAuth
          cases hEF : evalExpr prog k (fun y => if y = f.paramVar then vA else 0) f.body with
          | err trF =>
            rw [hEF] at hBodyBudget
            simp only [hEF, EvalResult.trace] at hA hBodyBudget ⊢
            exact (traceAuthorized_append budget trA trF).mpr ⟨hA, hBodyBudget⟩
          | ok vF trF =>
            rw [hEF] at hBodyBudget
            simp only [hEF, EvalResult.trace] at hA hBodyBudget ⊢
            exact (traceAuthorized_append budget trA trF).mpr ⟨hA, hBodyBudget⟩
    | withSeal mask body =>
      simp only [checkExpr] at hChk
      have hSealed := ih env (attenuate budget mask) body hChk
      simp only [evalExpr]
      exact traceAuthorized_mono (attenuate_subset_left budget mask) hSealed
    | performSyscall sc arg =>
      simp only [checkExpr, Bool.and_eq_true, CapSet.memB_eq_true_iff] at hChk
      have hA := ih env budget arg hChk.1
      simp only [evalExpr]
      cases hEA : evalExpr prog k env arg with
      | err trA =>
        rw [hEA] at hA; exact hA
      | ok vA trA =>
        rw [hEA] at hA
        simp only [EvalResult.trace] at hA ⊢
        apply (traceAuthorized_append budget trA [{ kind := sc, argVal := vA }]).mpr
        refine ⟨hA, ?_⟩
        exact (traceAuthorized_singleton budget { kind := sc, argVal := vA }).mpr hChk.2

/-- Function-level trace authorization: every syscall emitted by `evalFn prog fuel fid argVal`
    is authorized by BOTH `f.declaredCaps` AND `prog.manifestCaps fid`. -/
theorem evalFn_trace_authorized (prog : Program) (hWT : ProgramWellTyped prog)
    (fid : FnId) (f : FnDecl) (hFn : prog.funcs fid = some f)
    (fuel : Nat) (argVal : Int) :
    TraceAuthorized f.declaredCaps (evalFn prog fuel fid argVal).trace ∧
    TraceAuthorized (prog.manifestCaps fid) (evalFn prog fuel fid argVal).trace := by
  have ⟨hId, hFnChk⟩ := hWT fid f hFn
  simp only [checkFn, Bool.and_eq_true, CapSet.subsetB_eq_true_iff, hId] at hFnChk
  have hDecl : TraceAuthorized f.declaredCaps (evalFn prog fuel fid argVal).trace := by
    simp only [evalFn, hFn]
    exact evalExpr_trace_authorized prog hWT fuel
      (fun y => if y = f.paramVar then argVal else 0) f.declaredCaps f.body hFnChk.2
  exact ⟨hDecl, traceAuthorized_mono hFnChk.1 hDecl⟩

/-- Transitive manifest chain authorization: if `prog.manifestCaps fid` is attenuated from
    `rootCaps` along `chain`, then every syscall emitted by `fid` is authorized by `rootCaps`
    AND by every individual manifest grant `g ∈ chain`. -/
theorem evalFn_trace_authorized_by_chain (prog : Program) (hWT : ProgramWellTyped prog)
    (fid : FnId) (f : FnDecl) (hFn : prog.funcs fid = some f)
    (rootCaps : CapSet) (chain : List CapSet)
    (hAtt : prog.manifestCaps fid = attenuateChain rootCaps chain)
    (fuel : Nat) (argVal : Int) :
    TraceAuthorized rootCaps (evalFn prog fuel fid argVal).trace ∧
    (∀ g ∈ chain, TraceAuthorized g (evalFn prog fuel fid argVal).trace) := by
  have hMan := (evalFn_trace_authorized prog hWT fid f hFn fuel argVal).2
  rw [hAtt] at hMan
  refine ⟨traceAuthorized_mono (attenuateChain_subset_root rootCaps chain) hMan, ?_⟩
  intro g hg
  exact traceAuthorized_mono (attenuateChain_subset_member rootCaps chain hg) hMan

/-- Pure Expression Zero-Syscall Theorem:
    Any expression checked under `PortCaps = []` emits ZERO syscalls across all fuel & inputs. -/
theorem pure_expr_zero_syscalls (prog : Program) (hWT : ProgramWellTyped prog)
    (fuel : Nat) (env : Env) (e : Expr)
    (hPure : checkExpr prog CapSet.pure e = true) :
    (evalExpr prog fuel env e).trace = [] := by
  have hAuth := evalExpr_trace_authorized prog hWT fuel env CapSet.pure e hPure
  exact (traceAuthorized_pure_iff _).mp hAuth

/-- Pure Function Zero-Syscall Theorem (`PortCaps = []`):
    Any function declaring `PortCaps = []` in a well-typed program performs ZERO host OS syscalls
    (both directly and transitively across arbitrary call depths and loops). -/
theorem pure_fn_zero_syscalls (prog : Program) (hWT : ProgramWellTyped prog)
    (fid : FnId) (f : FnDecl) (hFn : prog.funcs fid = some f)
    (hPure : f.declaredCaps = CapSet.pure)
    (fuel : Nat) (argVal : Int) :
    (evalFn prog fuel fid argVal).trace = [] := by
  have hDecl := (evalFn_trace_authorized prog hWT fid f hFn fuel argVal).1
  rw [hPure] at hDecl
  exact (traceAuthorized_pure_iff _).mp hDecl

/-- Manifest-Sealed Pure Zero-Syscall Theorem:
    If a function's effective manifest ceiling is attenuated along a chain where EITHER the root
    manifest OR ANY intermediate manifest seals `PortCaps = []`, then the function's declared
    capabilities MUST be `[]` AND its execution performs ZERO host OS syscalls. -/
theorem manifest_sealed_pure_zero_syscalls (prog : Program) (hWT : ProgramWellTyped prog)
    (fid : FnId) (f : FnDecl) (hFn : prog.funcs fid = some f)
    (rootCaps : CapSet) (chain : List CapSet)
    (hAtt : prog.manifestCaps fid = attenuateChain rootCaps chain)
    (hSeal : rootCaps = CapSet.pure ∨ CapSet.pure ∈ chain)
    (fuel : Nat) (argVal : Int) :
    f.declaredCaps = [] ∧ (evalFn prog fuel fid argVal).trace = [] := by
  have hAttEmpty : attenuateChain rootCaps chain = [] := by
    cases hSeal with
    | inl hRoot =>
      rw [hRoot]
      exact attenuateChain_pure_root chain
    | inr hMem =>
      exact attenuateChain_pure_member rootCaps chain hMem
  have ⟨hId, hFnChk⟩ := hWT fid f hFn
  simp only [checkFn, Bool.and_eq_true, CapSet.subsetB_eq_true_iff, hId, hAtt, hAttEmpty] at hFnChk
  have hDeclEmpty : f.declaredCaps = [] := (CapSet.subset_pure_iff f.declaredCaps).mp hFnChk.1
  exact ⟨hDeclEmpty, pure_fn_zero_syscalls prog hWT fid f hFn hDeclEmpty fuel argVal⟩

/-- Lexical Sandbox Seal Zero-Syscall Theorem:
    Even inside an effectful context (`budget ≠ []`), any expression wrapped in `withSeal [] body`
    and accepted by `checkExpr` executes with ZERO host OS syscalls (`trace = []`). -/
theorem lexical_seal_pure_zero_syscalls (prog : Program) (hWT : ProgramWellTyped prog)
    (fuel : Nat) (env : Env) (budget : CapSet) (body : Expr)
    (hChk : checkExpr prog budget (.withSeal CapSet.pure body) = true) :
    (evalExpr prog fuel env (.withSeal CapSet.pure body)).trace = [] := by
  cases fuel with
  | zero =>
    rfl
  | succ k =>
    simp only [checkExpr, attenuate_pure_right] at hChk
    simp only [evalExpr]
    exact pure_expr_zero_syscalls prog hWT k env body hChk

/-- Diamond Manifest Seal Zero-Syscall Theorem:
    In a diamond dependency graph, if EITHER path seals `PortCaps = []`, the leaf function
    cannot hold any capabilities and performs ZERO host OS syscalls. -/
theorem diamond_manifest_sealed_pure_zero_syscalls (prog : Program) (hWT : ProgramWellTyped prog)
    (fid : FnId) (f : FnDecl) (hFn : prog.funcs fid = some f)
    (rootCaps : CapSet) (pathA pathB : List CapSet)
    (hAtt : prog.manifestCaps fid = attenuateDiamond rootCaps pathA pathB)
    (hSeal : CapSet.pure ∈ pathA ∨ CapSet.pure ∈ pathB)
    (fuel : Nat) (argVal : Int) :
    f.declaredCaps = [] ∧ (evalFn prog fuel fid argVal).trace = [] := by
  have hDiamEmpty : attenuateDiamond rootCaps pathA pathB = [] :=
    attenuateDiamond_pure_either rootCaps pathA pathB hSeal
  have ⟨hId, hFnChk⟩ := hWT fid f hFn
  simp only [checkFn, Bool.and_eq_true, CapSet.subsetB_eq_true_iff, hId, hAtt, hDiamEmpty] at hFnChk
  have hDeclEmpty : f.declaredCaps = [] := (CapSet.subset_pure_iff f.declaredCaps).mp hFnChk.1
  exact ⟨hDeclEmpty, pure_fn_zero_syscalls prog hWT fid f hFn hDeclEmpty fuel argVal⟩

/-- Master Soundness Theorem:
    Compile-time `PortCaps` manifest capability attenuation guarantees:
    (1) Non-escalation and intersectional sealing across arbitrary manifest chains,
    (2) Every runtime host OS syscall is authorized by both declared `PortCaps` and the attenuated
        manifest chain,
    (3) Every `PortCaps = []` pure function performs zero syscalls (`trace = []`),
    (4) Any manifest chain containing a pure seal `[]` forces `declaredCaps = []` and zero syscalls,
    (5) Lexical `withSeal []` sandboxes inside effectful code perform zero syscalls. -/
theorem port_capability_manifest_sandbox_sound
    (prog : Program) (hWT : ProgramWellTyped prog) :
    (∀ rootCaps chain,
      CapSet.Subset (attenuateChain rootCaps chain) rootCaps ∧
      (∀ g ∈ chain, CapSet.Subset (attenuateChain rootCaps chain) g)) ∧
    (∀ fid f fuel argVal, prog.funcs fid = some f →
      TraceAuthorized f.declaredCaps (evalFn prog fuel fid argVal).trace ∧
      TraceAuthorized (prog.manifestCaps fid) (evalFn prog fuel fid argVal).trace) ∧
    (∀ fid f fuel argVal, prog.funcs fid = some f →
      f.declaredCaps = CapSet.pure →
      (evalFn prog fuel fid argVal).trace = []) ∧
    (∀ fid f rootCaps chain fuel argVal, prog.funcs fid = some f →
      prog.manifestCaps fid = attenuateChain rootCaps chain →
      (rootCaps = CapSet.pure ∨ CapSet.pure ∈ chain) →
      f.declaredCaps = [] ∧ (evalFn prog fuel fid argVal).trace = []) ∧
    (∀ fuel env budget body,
      checkExpr prog budget (.withSeal CapSet.pure body) = true →
      (evalExpr prog fuel env (.withSeal CapSet.pure body)).trace = []) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro rootCaps chain
    exact ⟨attenuateChain_subset_root rootCaps chain,
           fun g hg => attenuateChain_subset_member rootCaps chain hg⟩
  · intro fid f fuel argVal hFn
    exact evalFn_trace_authorized prog hWT fid f hFn fuel argVal
  · intro fid f fuel argVal hFn hPure
    exact pure_fn_zero_syscalls prog hWT fid f hFn hPure fuel argVal
  · intro fid f rootCaps chain fuel argVal hFn hAtt hSeal
    exact manifest_sealed_pure_zero_syscalls prog hWT fid f hFn rootCaps chain hAtt hSeal fuel argVal
  · intro fuel env budget body hChk
    exact lexical_seal_pure_zero_syscalls prog hWT fuel env budget body hChk

/-! ============================================================================
    Part 6: Positive Witness & Concrete Negative-Control Refutation Theorems
    ============================================================================ -/

/-- Positive Witness: A concrete multi-function program with a pure helper (`PortCaps = []`)
    called from an effectful `main` (`PortCaps = [.fsRead, .stdio]`), including a `withSeal []`
    pure sandbox block, is compile-time well-typed and the pure helper emits zero syscalls. -/
def positiveProg : Program :=
  let fnPure : FnDecl :=
    { id := 0, paramVar := 0, declaredCaps := CapSet.pure,
      body := .loopRepeat 3 1 (.varRef 0) (.binOp .add (.varRef 1) (.constVal 1)) }
  let fnMain : FnDecl :=
    { id := 1, paramVar := 0, declaredCaps := [.fsRead, .stdio],
      body := .letBind 2 (.withSeal CapSet.pure (.callFn 0 (.varRef 0)))
                (.performSyscall .sysWriteStdio (.varRef 2)) }
  { funcs := fun
      | 0 => some fnPure
      | 1 => some fnMain
      | _ => none
    manifestCaps := fun
      | 0 => attenuateChain [.fsRead, .stdio] [CapSet.pure]
      | 1 => attenuateChain [.fsRead, .stdio, .clock] [[.fsRead, .stdio]]
      | _ => CapSet.pure }

theorem positive_witness_well_typed : ProgramWellTyped positiveProg := by
  intro fid f hFn
  cases fid with
  | zero =>
    simp only [positiveProg] at hFn
    injection hFn with hEq; subst hEq
    exact ⟨rfl, by decide⟩
  | succ k =>
    cases k with
    | zero =>
      simp only [positiveProg] at hFn
      injection hFn with hEq; subst hEq
      exact ⟨rfl, by decide⟩
    | succ _ =>
      simp only [positiveProg] at hFn
      cases hFn

theorem positive_witness_pure_helper_zero_syscalls (fuel : Nat) (argVal : Int) :
    (evalFn positiveProg fuel 0 argVal).trace = [] := by
  exact pure_fn_zero_syscalls positiveProg positive_witness_well_typed 0
    { id := 0, paramVar := 0, declaredCaps := CapSet.pure,
      body := .loopRepeat 3 1 (.varRef 0) (.binOp .add (.varRef 1) (.constVal 1)) }
    rfl rfl fuel argVal

/-- Negative Control 1 (Direct Syscall in Pure Code):
    A `PortCaps = []` function attempting a direct `sysOpenRead` syscall is rejected by the
    compile-time checker (`checkFn = false`), and if executed unchecked, emits a non-empty
    syscall trace (`trace.length = 1 ≠ 0`). -/
theorem refute_direct_syscall_in_pure_code :
    let badFn : FnDecl :=
      { id := 0, paramVar := 0, declaredCaps := CapSet.pure,
        body := .performSyscall .sysOpenRead (.constVal 42) }
    let prog : Program :=
      { funcs := fun | 0 => some badFn | _ => none
        manifestCaps := fun _ => CapSet.pure }
    checkFn prog badFn = false ∧
    (evalFn prog 4 0 0).trace ≠ [] ∧
    (evalFn prog 4 0 0).trace.length = 1 := by
  decide

/-- Negative Control 2 (Transitive Pure-Calls-Impure Escalation):
    A `PortCaps = []` function calling an effectful helper (`PortCaps = [.fsWrite]`) that
    executes `sysOpenWrite` is rejected by `checkFn` (`checkFn = false`), and if executed
    without the call-graph subset gate, leaks a host syscall (`trace.length = 1 ≠ 0`). -/
theorem refute_transitive_pure_calls_impure :
    let impureHelper : FnDecl :=
      { id := 1, paramVar := 0, declaredCaps := [.fsWrite],
        body := .performSyscall .sysOpenWrite (.varRef 0) }
    let badPureCaller : FnDecl :=
      { id := 0, paramVar := 0, declaredCaps := CapSet.pure,
        body := .callFn 1 (.constVal 7) }
    let prog : Program :=
      { funcs := fun
          | 0 => some badPureCaller
          | 1 => some impureHelper
          | _ => none
        manifestCaps := fun
          | 0 => CapSet.pure
          | 1 => [.fsWrite]
          | _ => CapSet.pure }
    checkFn prog impureHelper = true ∧
    checkFn prog badPureCaller = false ∧
    (evalFn prog 6 0 0).trace ≠ [] ∧
    (evalFn prog 6 0 0).trace.length = 1 := by
  decide

/-- Negative Control 3 (Diamond Manifest Escalation Bypass Refutation):
    In a diamond dependency where Path A grants `[.netSocket]` and Path B seals `[]`,
    intersectional attenuation yields `[]`. A leaf function claiming `[.netSocket]` is
    rejected by `checkFn` (`checkFn = false`), refuting union-of-paths bypasses. -/
theorem refute_diamond_manifest_escalation :
    let rootCaps : CapSet := [.netSocket, .stdio]
    let pathA : List CapSet := [[.netSocket]]
    let pathB : List CapSet := [CapSet.pure]
    let leafCaps := attenuateDiamond rootCaps pathA pathB
    let leafFn : FnDecl :=
      { id := 0, paramVar := 0, declaredCaps := [.netSocket],
        body := .performSyscall .sysSocketConnect (.constVal 80) }
    let prog : Program :=
      { funcs := fun | 0 => some leafFn | _ => none
        manifestCaps := fun _ => leafCaps }
    leafCaps = [] ∧
    checkFn prog leafFn = false ∧
    (evalFn prog 4 0 0).trace ≠ [] := by
  decide

/-- Negative Control 4 (Lexical Seal Escape Refutation):
    Inside an effectful function with `budget = [.fsRead, .stdio]`, attempting `sysOpenRead`
    inside `withSeal [.stdio] (...)` is rejected by `checkExpr` (`checkExpr = false`),
    proving outer ambient capabilities cannot leak across a lexical `withSeal` boundary. -/
theorem refute_lexical_seal_escape :
    let prog : Program :=
      { funcs := fun _ => none
        manifestCaps := fun _ => [.fsRead, .stdio] }
    let e : Expr := .withSeal [.stdio] (.performSyscall .sysOpenRead (.constVal 1))
    checkExpr prog [.fsRead, .stdio] e = false ∧
    (evalExpr prog 4 (fun _ => 0) e).trace ≠ [] := by
  decide

/-- Negative Control 5 (Downstream Manifest Override After Upstream Pure Seal):
    Once an upstream manifest seals a chain to `PortCaps = []`, a downstream dependency manifest
    claiming `[.procSpawn, .foreignFFI]` still attenuates to `[]`, so `checkFn` rejects `procSpawn`. -/
theorem refute_downstream_override_after_pure_seal :
    let effCaps := attenuateChain [.procSpawn, .foreignFFI] [CapSet.pure, [.procSpawn, .foreignFFI]]
    let rogueFn : FnDecl :=
      { id := 0, paramVar := 0, declaredCaps := [.procSpawn],
        body := .performSyscall .sysForkExec (.constVal 0) }
    let prog : Program :=
      { funcs := fun | 0 => some rogueFn | _ => none
        manifestCaps := fun _ => effCaps }
    effCaps = [] ∧
    checkFn prog rogueFn = false ∧
    (evalFn prog 4 0 0).trace ≠ [] := by
  decide

end ZedVerify.PortCapabilityManifestSandboxSound

#print axioms ZedVerify.PortCapabilityManifestSandboxSound.port_capability_manifest_sandbox_sound
