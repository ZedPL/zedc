/-
  Wave 109 — Zero-Trust Lean 4.36 Formal Proof (`w109_45`)
  Module: verify/lean/W109FourMainTreeShakeNoLeakSound.lean (ZedPL/zedc)
  Proves: (1) 4-standalone-`main` (`zedc`, `zedc-cross`, `zedi`, `zedsh`) PE reachability
  & tree-shaking isolation (zero foreign backends in `zedc`, executable BFS soundness);
  (2) `zedc-cross` orthogonal `libzed_be_* x libzed_os_*` ZABI v1 dynamic resolution;
  (3) Perceus refcount invariants across ZABI v1 dylib boundaries (inductive preservation,
  transfer RC conservation, no-UAF during borrows, zero-leak on empty roots);
  (4) Unified end-to-end soundness theorem & negative-control necessity counterexamples.
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W109FourMainTreeShakeNoLeakSound.lean
-/
namespace ZedVerify.W109FourMainTreeShakeNoLeakSound

/-! ## Section 1: Four Standalone Binaries, Entrypoints & Target Axes -/
inductive Binary where | zedc | zedcCross | zedi | zedsh deriving DecidableEq, Repr
inductive Entrypoint where | hostMain | crossMain | zediMain | zedshMain deriving DecidableEq, Repr
def binaryEntrypoint : Binary → Entrypoint
  | .zedc => .hostMain | .zedcCross => .crossMain | .zedi => .zediMain | .zedsh => .zedshMain
def entrypointBinary : Entrypoint → Binary
  | .hostMain => .zedc | .crossMain => .zedcCross | .zediMain => .zedi | .zedshMain => .zedsh
theorem entrypointBinary_binaryEntrypoint (b : Binary) : entrypointBinary (binaryEntrypoint b) = b := by cases b <;> rfl
theorem binaryEntrypoint_entrypointBinary (e : Entrypoint) : binaryEntrypoint (entrypointBinary e) = e := by cases e <;> rfl
theorem binaryEntrypoint_injective {b1 b2 : Binary} (h : binaryEntrypoint b1 = binaryEntrypoint b2) : b1 = b2 := by
  have h' := congrArg entrypointBinary h; rw [entrypointBinary_binaryEntrypoint, entrypointBinary_binaryEntrypoint] at h'; exact h'
inductive HostIsa where | x86_64 | aarch64 | riscv64 | wasm32 deriving DecidableEq, Repr
inductive IsaBackend where
  | native (isa : HostIsa) | armCortexM | rv32imac | kintex7Fpga | ptxGpu | spirvGpu deriving DecidableEq, Repr
inductive OsKind where | linux | macos | windows | wasi deriving DecidableEq, Repr
inductive TargetClass where | hosted | bareMetalMcu | fpga | gpu | standalone deriving DecidableEq, Repr
structure HostProfile where
  isa : HostIsa
  os  : OsKind
  deriving DecidableEq, Repr

/-! ## Section 2: Call-Graph Symbols, Partial Evaluation & Inductive Reachability -/
inductive SymNode where
  | entry (e : Entrypoint) | sharedFrontend | sharedRuntime | hostStaticDispatch
  | crossDynamicDispatch | zabiDynLoader | beStaticSym (isa : IsaBackend)
  | osStaticSym (os : OsKind) | zediReplCore | zedshShellCore deriving DecidableEq, Repr
def isForeignBeSym (host : HostProfile) : SymNode → Prop | .beStaticSym isa => isa ≠ .native host.isa | _ => False
def isForeignOsSym (host : HostProfile) : SymNode → Prop | .osStaticSym os => os ≠ host.os | _ => False
def isZediOrZedshSym : SymNode → Prop | .entry .zediMain | .entry .zedshMain | .zediReplCore | .zedshShellCore => True | _ => False
def isCompilerBackendOrLoader : SymNode → Prop
  | .beStaticSym _ | .osStaticSym _ | .zabiDynLoader | .hostStaticDispatch | .crossDynamicDispatch => True | _ => False
inductive Reachable (edges : SymNode → List SymNode) : SymNode → SymNode → Prop where
  | refl (u : SymNode) : Reachable edges u u
  | step {u v w : SymNode} : v ∈ edges u → Reachable edges v w → Reachable edges u w
theorem reachable_trans {edges : SymNode → List SymNode} {u v w : SymNode} (h1 : Reachable edges u v) (h2 : Reachable edges v w) : Reachable edges u w := by
  induction h1 with | refl _ => exact h2 | step hmem _ ih => exact Reachable.step hmem (ih h2)
theorem reachable_preserves_invariant {edges : SymNode → List SymNode} (P : SymNode → Prop) (hclosed : ∀ u v, P u → v ∈ edges u → P v) {u v : SymNode} (hreach : Reachable edges u v) (hu : P u) : P v := by
  induction hreach with | refl _ => exact hu | step hmem _ ih => exact ih (hclosed _ _ hu hmem)
def peEdges (host : HostProfile) : SymNode → List SymNode
  | .entry .hostMain => [.sharedFrontend, .hostStaticDispatch]
  | .entry .crossMain => [.sharedFrontend, .crossDynamicDispatch]
  | .entry .zediMain => [.sharedFrontend, .zediReplCore]
  | .entry .zedshMain => [.sharedFrontend, .zedshShellCore]
  | .sharedFrontend => [.sharedRuntime] | .sharedRuntime => []
  | .hostStaticDispatch => [.beStaticSym (.native host.isa), .osStaticSym host.os]
  | .crossDynamicDispatch => [.zabiDynLoader]
  | .zabiDynLoader | .beStaticSym _ | .osStaticSym _ | .zediReplCore | .zedshShellCore => [.sharedRuntime]
def rawEdges : SymNode → List SymNode
  | .entry .hostMain => [.sharedFrontend, .hostStaticDispatch]
  | .hostStaticDispatch => [.beStaticSym (.native .x86_64), .beStaticSym (.native .aarch64),
      .beStaticSym .kintex7Fpga, .osStaticSym .linux, .osStaticSym .macos, .zabiDynLoader]
  | n => peEdges { isa := .x86_64, os := .linux } n
def HostSafe (host : HostProfile) : SymNode → Prop
  | .entry .hostMain | .sharedFrontend | .sharedRuntime | .hostStaticDispatch => True
  | .beStaticSym isa => isa = .native host.isa | .osStaticSym os => os = host.os | _ => False
def CrossSafe : SymNode → Prop
  | .entry .crossMain | .sharedFrontend | .sharedRuntime | .crossDynamicDispatch | .zabiDynLoader => True | _ => False
def ZediSafe : SymNode → Prop
  | .entry .zediMain | .sharedFrontend | .sharedRuntime | .zediReplCore => True | _ => False
def ZedshSafe : SymNode → Prop
  | .entry .zedshMain | .sharedFrontend | .sharedRuntime | .zedshShellCore => True | _ => False
theorem hostSafe_closed (host : HostProfile) (u v : SymNode) (hu : HostSafe host u) (hmem : v ∈ peEdges host u) : HostSafe host v := by
  cases u with
  | entry e => cases e <;> simp [HostSafe, peEdges] at hu hmem; rcases hmem with rfl | rfl <;> trivial
  | sharedFrontend | beStaticSym _ | osStaticSym _ => simp [peEdges] at hmem; subst hmem; trivial
  | sharedRuntime => simp [peEdges] at hmem
  | hostStaticDispatch => simp [peEdges] at hmem; rcases hmem with rfl | rfl <;> simp [HostSafe]
  | _ => cases hu
theorem crossSafe_closed (host : HostProfile) (u v : SymNode) (hu : CrossSafe u) (hmem : v ∈ peEdges host u) : CrossSafe v := by
  cases u with
  | entry e => cases e <;> simp [CrossSafe, peEdges] at hu hmem; rcases hmem with rfl | rfl <;> trivial
  | sharedFrontend | crossDynamicDispatch | zabiDynLoader => simp [peEdges] at hmem; subst hmem; trivial
  | sharedRuntime => simp [peEdges] at hmem | _ => cases hu
theorem zediSafe_closed (host : HostProfile) (u v : SymNode) (hu : ZediSafe u) (hmem : v ∈ peEdges host u) : ZediSafe v := by
  cases u with
  | entry e => cases e <;> simp [ZediSafe, peEdges] at hu hmem; rcases hmem with rfl | rfl <;> trivial
  | sharedFrontend | zediReplCore => simp [peEdges] at hmem; subst hmem; trivial
  | sharedRuntime => simp [peEdges] at hmem | _ => cases hu
theorem zedshSafe_closed (host : HostProfile) (u v : SymNode) (hu : ZedshSafe u) (hmem : v ∈ peEdges host u) : ZedshSafe v := by
  cases u with
  | entry e => cases e <;> simp [ZedshSafe, peEdges] at hu hmem; rcases hmem with rfl | rfl <;> trivial
  | sharedFrontend | zedshShellCore => simp [peEdges] at hmem; subst hmem; trivial
  | sharedRuntime => simp [peEdges] at hmem | _ => cases hu
theorem hostMain_treeShake_zero_foreign_be (host : HostProfile) (n : SymNode) (hr : Reachable (peEdges host) (.entry .hostMain) n) : ¬ isForeignBeSym host n := by
  have hs := reachable_preserves_invariant (HostSafe host) (hostSafe_closed host) hr trivial; cases n <;> simp [HostSafe, isForeignBeSym] at hs ⊢; exact hs
theorem hostMain_treeShake_zero_foreign_os (host : HostProfile) (n : SymNode) (hr : Reachable (peEdges host) (.entry .hostMain) n) : ¬ isForeignOsSym host n := by
  have hs := reachable_preserves_invariant (HostSafe host) (hostSafe_closed host) hr trivial; cases n <;> simp [HostSafe, isForeignOsSym] at hs ⊢; exact hs
theorem hostMain_treeShake_zero_zabi_loader (host : HostProfile) : ¬ Reachable (peEdges host) (.entry .hostMain) .zabiDynLoader := fun hr =>
  reachable_preserves_invariant (HostSafe host) (hostSafe_closed host) hr trivial
theorem hostMain_treeShake_zero_zedi_zedsh (host : HostProfile) (n : SymNode) (hr : Reachable (peEdges host) (.entry .hostMain) n) : ¬ isZediOrZedshSym n := by
  have hs := reachable_preserves_invariant (HostSafe host) (hostSafe_closed host) hr trivial
  cases n with | entry e => cases e <;> simp [HostSafe, isZediOrZedshSym] at hs ⊢ | _ => simp [HostSafe, isZediOrZedshSym] at hs ⊢
theorem hostMain_reaches_own_host_be_and_os (host : HostProfile) :
    Reachable (peEdges host) (.entry .hostMain) (.beStaticSym (.native host.isa)) ∧
    Reachable (peEdges host) (.entry .hostMain) (.osStaticSym host.os) :=
  ⟨Reachable.step (v := .hostStaticDispatch) (by simp [peEdges]) (Reachable.step (v := .beStaticSym (.native host.isa)) (by simp [peEdges]) (Reachable.refl _)),
   Reachable.step (v := .hostStaticDispatch) (by simp [peEdges]) (Reachable.step (v := .osStaticSym host.os) (by simp [peEdges]) (Reachable.refl _))⟩
theorem crossMain_reaches_zabi_loader_and_zero_static_be (host : HostProfile) :
    Reachable (peEdges host) (.entry .crossMain) .zabiDynLoader ∧
    (∀ isa, ¬ Reachable (peEdges host) (.entry .crossMain) (.beStaticSym isa)) ∧
    (∀ os, ¬ Reachable (peEdges host) (.entry .crossMain) (.osStaticSym os)) :=
  ⟨Reachable.step (v := .crossDynamicDispatch) (by simp [peEdges]) (Reachable.step (v := .zabiDynLoader) (by simp [peEdges]) (Reachable.refl _)),
   fun _ hr => reachable_preserves_invariant CrossSafe (crossSafe_closed host) hr trivial,
   fun _ hr => reachable_preserves_invariant CrossSafe (crossSafe_closed host) hr trivial⟩
theorem zediMain_zero_backends (host : HostProfile) (n : SymNode) (hr : Reachable (peEdges host) (.entry .zediMain) n) : ¬ isCompilerBackendOrLoader n := by
  have hs := reachable_preserves_invariant ZediSafe (zediSafe_closed host) hr trivial; cases n <;> simp [ZediSafe, isCompilerBackendOrLoader] at hs ⊢
theorem zedshMain_zero_backends (host : HostProfile) (n : SymNode) (hr : Reachable (peEdges host) (.entry .zedshMain) n) : ¬ isCompilerBackendOrLoader n := by
  have hs := reachable_preserves_invariant ZedshSafe (zedshSafe_closed host) hr trivial; cases n <;> simp [ZedshSafe, isCompilerBackendOrLoader] at hs ⊢
theorem four_binaries_entrypoint_isolated (host : HostProfile) (b1 b2 : Binary) (hne : b1 ≠ b2) :
    ¬ Reachable (peEdges host) (.entry (binaryEntrypoint b1)) (.entry (binaryEntrypoint b2)) := by
  intro hr; cases b1 with
  | zedc => have hs := reachable_preserves_invariant (HostSafe host) (hostSafe_closed host) hr trivial; cases b2 <;> simp [binaryEntrypoint, HostSafe] at hne hs
  | zedcCross => have hs := reachable_preserves_invariant CrossSafe (crossSafe_closed host) hr trivial; cases b2 <;> simp [binaryEntrypoint, CrossSafe] at hne hs
  | zedi => have hs := reachable_preserves_invariant ZediSafe (zediSafe_closed host) hr trivial; cases b2 <;> simp [binaryEntrypoint, ZediSafe] at hne hs
  | zedsh => have hs := reachable_preserves_invariant ZedshSafe (zedshSafe_closed host) hr trivial; cases b2 <;> simp [binaryEntrypoint, ZedshSafe] at hne hs

/-! ## Section 3: Executable Bounded-Fuel BFS Tree-Shaker Soundness -/
def shakeExpand (edges : SymNode → List SymNode) (frontier : List SymNode) : List SymNode :=
  frontier.foldr (fun u acc => u :: edges u ++ acc) []
def shakeFuel (edges : SymNode → List SymNode) : Nat → List SymNode → List SymNode
  | 0, acc => acc | n + 1, acc => shakeFuel edges n (shakeExpand edges acc)
theorem mem_shakeExpand_sound {edges : SymNode → List SymNode} {root : SymNode} {xs : List SymNode}
    (hxs : ∀ x ∈ xs, Reachable edges root x) : ∀ y ∈ shakeExpand edges xs, Reachable edges root y := by
  induction xs with
  | nil => intro y hy; simp [shakeExpand] at hy
  | cons u tl ih =>
      intro y hy; simp only [shakeExpand, List.foldr_cons, List.mem_cons, List.mem_append] at hy
      have hu := hxs u (List.mem_cons_self ..)
      rcases hy with (rfl | hmem) | hrest
      · exact hu
      · exact reachable_trans hu (Reachable.step hmem (Reachable.refl _))
      · exact ih (fun x hx => hxs x (List.mem_cons_of_mem u hx)) y hrest
theorem shakeFuel_sound (edges : SymNode → List SymNode) (fuel : Nat) (root : SymNode) :
    ∀ y ∈ shakeFuel edges fuel [root], Reachable edges root y := by
  have aux : ∀ (k : Nat) (xs : List SymNode), (∀ x ∈ xs, Reachable edges root x) → ∀ y ∈ shakeFuel edges k xs, Reachable edges root y := by
    intro k; induction k with
    | zero => intro xs hxs y hy; exact hxs y hy
    | succ k ih => intro xs hxs y hy; exact ih _ (mem_shakeExpand_sound hxs) y hy
  exact aux fuel [root] (fun x hx => by simp at hx; subst hx; exact Reachable.refl x)
theorem hostMain_executable_treeShake_no_foreign_symbols (host : HostProfile) (fuel : Nat)
    (n : SymNode) (hn : n ∈ shakeFuel (peEdges host) fuel [.entry .hostMain]) :
    ¬ isForeignBeSym host n ∧ ¬ isForeignOsSym host n ∧ n ≠ .zabiDynLoader ∧ ¬ isZediOrZedshSym n := by
  have hr := shakeFuel_sound (peEdges host) fuel (.entry .hostMain) n hn
  exact ⟨hostMain_treeShake_zero_foreign_be host n hr, hostMain_treeShake_zero_foreign_os host n hr,
         fun heq => hostMain_treeShake_zero_zabi_loader host (heq ▸ hr), hostMain_treeShake_zero_zedi_zedsh host n hr⟩

/-! ## Section 4: `zedc-cross` Orthogonal `libzed_be_* x libzed_os_*` ZABI v1 Resolution -/
abbrev ZABI_V1 : Nat := 1
abbrev CtxId := Nat
structure ZabiV1Header where
  abiVersion : Nat
  ctxId : CtxId
  deriving DecidableEq, Repr
def zabiHeaderValid (expectedCtx : CtxId) (h : ZabiV1Header) : Bool := (h.abiVersion == ZABI_V1) && (h.ctxId == expectedCtx)
def beLibName : IsaBackend → String
  | .native .x86_64 => "libzed_be_x64" | .native .aarch64 => "libzed_be_arm64"
  | .native .riscv64 => "libzed_be_riscv64" | .native .wasm32 => "libzed_be_wasm"
  | .armCortexM => "libzed_be_cortex_m" | .rv32imac => "libzed_be_rv32imac"
  | .kintex7Fpga => "libzed_be_kintex7" | .ptxGpu => "libzed_be_ptx" | .spirvGpu => "libzed_be_spirv"
def osLibName : OsKind → String
  | .linux => "libzed_os_linux" | .macos => "libzed_os_macos" | .windows => "libzed_os_windows" | .wasi => "libzed_os_wasi"
theorem beLibName_injective {a b : IsaBackend} (h : beLibName a = beLibName b) : a = b := by
  cases a with
  | native ia => cases b with
    | native ib => cases ia <;> cases ib <;> first | rfl | simp [beLibName] at h
    | _ => cases ia <;> simp [beLibName] at h
  | _ => cases b with
    | native ib => cases ib <;> simp [beLibName] at h
    | _ => first | rfl | simp [beLibName] at h
theorem osLibName_injective {a b : OsKind} (h : osLibName a = osLibName b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [osLibName] at h
theorem beLibName_ne_osLibName (b : IsaBackend) (o : OsKind) : beLibName b ≠ osLibName o := by
  cases b with | native ib => cases ib <;> cases o <;> simp [beLibName, osLibName] | _ => cases o <;> simp [beLibName, osLibName]
def isaSupportsClass : IsaBackend → TargetClass → Bool
  | .native _, .hosted | .native _, .standalone | .armCortexM, .bareMetalMcu | .rv32imac, .bareMetalMcu
  | .kintex7Fpga, .fpga | .ptxGpu, .gpu | .spirvGpu, .gpu => true | _, _ => false
def osCompatibleWithIsa : IsaBackend → OsKind → Bool
  | .native .x86_64, .linux | .native .x86_64, .macos | .native .x86_64, .windows
  | .native .aarch64, .linux | .native .aarch64, .macos | .native .aarch64, .windows
  | .native .riscv64, .linux | .native .wasm32, .wasi => true | _, _ => false
structure TargetSpec where
  tclass : TargetClass
  isa : IsaBackend
  os : Option OsKind
  deriving DecidableEq, Repr
def validTargetSpec (t : TargetSpec) : Bool :=
  isaSupportsClass t.isa t.tclass &&
  match t.tclass, t.os with | .hosted, some o => osCompatibleWithIsa t.isa o | .hosted, none => false | _, none => true | _, some _ => false
structure ResolvedZabiMatrix where
  beLib : String
  osLib : Option String
  ctxId : CtxId
  deriving DecidableEq, Repr
def resolveZabiMatrix (ctx : CtxId) (t : TargetSpec) (beHdr : ZabiV1Header) (osHdr : Option ZabiV1Header) : Option ResolvedZabiMatrix :=
  if !validTargetSpec t || !zabiHeaderValid ctx beHdr then none
  else match t.os, osHdr with
    | some o, some oh => if zabiHeaderValid ctx oh then some { beLib := beLibName t.isa, osLib := some (osLibName o), ctxId := ctx } else none
    | none, none => some { beLib := beLibName t.isa, osLib := none, ctxId := ctx }
    | _, _ => none
theorem resolveZabiMatrix_hosted_exact (ctx : CtxId) (isa : IsaBackend) (o : OsKind) (beHdr osHdr : ZabiV1Header)
    (hvalid : validTargetSpec { tclass := .hosted, isa := isa, os := some o } = true)
    (hbe : zabiHeaderValid ctx beHdr = true) (hos : zabiHeaderValid ctx osHdr = true) :
    resolveZabiMatrix ctx { tclass := .hosted, isa := isa, os := some o } beHdr (some osHdr) =
      some { beLib := beLibName isa, osLib := some (osLibName o), ctxId := ctx } := by simp [resolveZabiMatrix, hvalid, hbe, hos]
theorem resolveZabiMatrix_bare_zero_os (ctx : CtxId) (t : TargetSpec) (beHdr : ZabiV1Header)
    (osHdr : Option ZabiV1Header) (res : ResolvedZabiMatrix) (hbare : t.tclass ≠ .hosted)
    (hres : resolveZabiMatrix ctx t beHdr osHdr = some res) :
    res.beLib = beLibName t.isa ∧ res.osLib = none ∧ t.os = none := by
  unfold resolveZabiMatrix at hres; cases hv : validTargetSpec t with
  | false => simp [hv] at hres
  | true => cases hbh : zabiHeaderValid ctx beHdr with
    | false => simp [hv, hbh] at hres
    | true => cases htos : t.os with
      | some o => unfold validTargetSpec at hv; cases htc : t.tclass <;> simp [htc, htos] at hbare hv
      | none => cases hos : osHdr with
        | some _ => simp [hv, hbh, htos, hos] at hres
        | none => simp [hv, hbh, htos, hos] at hres; subst hres; exact ⟨rfl, rfl, rfl⟩
inductive ZabiSymbolClass where | beEmit | osIntrinsic deriving DecidableEq, Repr
def symbolOwnerAxis : ZabiSymbolClass → Bool | .beEmit => true | .osIntrinsic => false
def providerCount (res : ResolvedZabiMatrix) (sym : ZabiSymbolClass) : Nat :=
  (if symbolOwnerAxis sym then 1 else 0) + (match res.osLib with | some _ => if !symbolOwnerAxis sym then 1 else 0 | none => 0)
theorem zabi_symbol_no_collision (res : ResolvedZabiMatrix) (sym : ZabiSymbolClass) : providerCount res sym ≤ 1 := by
  rcases res with ⟨_, os, _⟩; cases sym <;> cases os <;> simp [providerCount, symbolOwnerAxis]
theorem zabi_hosted_total_unique (res : ResolvedZabiMatrix) (ol : String) (hos : res.osLib = some ol) (sym : ZabiSymbolClass) : providerCount res sym = 1 := by cases sym <;> simp [providerCount, symbolOwnerAxis, hos]
theorem zabi_bare_os_intrinsic_fail_closed (res : ResolvedZabiMatrix) (hos : res.osLib = none) : providerCount res .osIntrinsic = 0 := by simp [providerCount, symbolOwnerAxis, hos]

/-! ## Section 5: Perceus Refcount Invariants Across ZABI v1 Dylib Boundaries -/
inductive DylibBoundary where | crossHost | beDylib (isa : IsaBackend) | osDylib (os : OsKind) deriving DecidableEq, Repr
abbrev ObjId := Nat
structure Slot where
  live : Bool
  rc : Nat
  deriving DecidableEq, Repr
def liveRc (s : Slot) : Nat := if s.live then s.rc else 0
def totalLiveRc : List Slot → Nat | [] => 0 | s :: rest => liveRc s + totalLiveRc rest
def countPred (p : α → Bool) : List α → Nat | [] => 0 | x :: xs => (if p x then 1 else 0) + countPred p xs
def countOwned (xs : List (DylibBoundary × ObjId)) (o : ObjId) : Nat := countPred (fun e => e.2 == o) xs
def countOwnedAt (xs : List (DylibBoundary × ObjId)) (d : DylibBoundary) (o : ObjId) : Nat := countPred (fun e => e.1 == d && e.2 == o) xs
def countBorrows (bs : List (DylibBoundary × DylibBoundary × ObjId)) (o : ObjId) : Nat := countPred (fun e => e.2.2 == o) bs
def countBorrowsFrom (bs : List (DylibBoundary × DylibBoundary × ObjId)) (d : DylibBoundary) (o : ObjId) : Nat := countPred (fun e => e.1 == d && e.2.2 == o) bs
def removeOne [BEq α] (target : α) : List α → Option (List α)
  | [] => none | x :: xs => if x == target then some xs else (removeOne target xs).map (x :: ·)
structure PerceusState where
  ctxId : CtxId
  headers : DylibBoundary → ZabiV1Header
  slots : List Slot
  owned : List (DylibBoundary × ObjId)
  borrows : List (DylibBoundary × DylibBoundary × ObjId)
abbrev boundaryValid (s : PerceusState) (d : DylibBoundary) : Prop := zabiHeaderValid s.ctxId (s.headers d) = true
structure PerceusInv (s : PerceusState) : Prop where
  exactRC : ∀ o : ObjId, (match s.slots[o]? with | some sl => liveRc sl | none => 0) = countOwned s.owned o
  freeClean : ∀ (o : ObjId) (sl : Slot), s.slots[o]? = some sl → sl.live = false → sl.rc = 0
  livePos : ∀ (o : ObjId) (sl : Slot), s.slots[o]? = some sl → sl.live = true → sl.rc ≥ 1
  borrowBacked : ∀ (d : DylibBoundary) (o : ObjId), countBorrowsFrom s.borrows d o > 0 → countOwnedAt s.owned d o ≥ 1
theorem countOwned_cons (d : DylibBoundary) (a : ObjId) (xs : List (DylibBoundary × ObjId)) (o : ObjId) : countOwned ((d, a) :: xs) o = (if a == o then 1 else 0) + countOwned xs o := rfl
theorem countOwnedAt_cons (d1 d2 : DylibBoundary) (a : ObjId) (xs : List (DylibBoundary × ObjId)) (o : ObjId) : countOwnedAt ((d1, a) :: xs) d2 o = (if (d1 == d2 && a == o) then 1 else 0) + countOwnedAt xs d2 o := rfl
theorem countPred_mono {p q : α → Bool} (h : ∀ x, p x = true → q x = true) (xs : List α) : countPred p xs ≤ countPred q xs := by
  induction xs with | nil => simp [countPred] | cons x _ ih =>
    simp only [countPred]; cases hp : p x with | false => simp; omega | true => rw [h x hp]; simp; omega
theorem countPred_removeOne [BEq α] [LawfulBEq α] {p : α → Bool} {a : α} {xs ys : List α} (h : removeOne a xs = some ys) :
    countPred p xs = countPred p ys + (if p a then 1 else 0) := by
  induction xs generalizing ys with
  | nil => simp [removeOne] at h
  | cons x tl ih =>
      simp only [removeOne] at h; split at h
      · rename_i heq; have hxa : x = a := beq_iff_eq.mp heq; subst hxa; injection h with hys; subst hys; simp [countPred]; omega
      · cases hrem : removeOne a tl with
        | none => simp [hrem] at h | some tl' => simp [hrem] at h; subst h; have := ih hrem; simp only [countPred]; omega
theorem countOwnedAt_le_countOwned (xs : List (DylibBoundary × ObjId)) (d : DylibBoundary) (o : ObjId) : countOwnedAt xs d o ≤ countOwned xs o :=
  countPred_mono (fun _ h => by simp at h; exact beq_iff_eq.mpr h.2) xs
theorem countBorrows_pos_iff (bs : List (DylibBoundary × DylibBoundary × ObjId)) (o : ObjId) : countBorrows bs o > 0 ↔ ∃ d, countBorrowsFrom bs d o > 0 := by
  induction bs with
  | nil => simp [countBorrows, countBorrowsFrom, countPred]
  | cons hd tl ih =>
      rcases hd with ⟨c, e, x⟩; constructor
      · intro h; by_cases hxo : x = o
        · subst hxo; exact ⟨c, by simp [countBorrowsFrom, countPred]; omega⟩
        · simp [countBorrows, countPred, hxo] at h; obtain ⟨d, hd'⟩ := ih.mp h; exact ⟨d, by simp only [countBorrowsFrom, countPred] at hd' ⊢; omega⟩
      · rintro ⟨d, hd'⟩; by_cases hxo : x = o
        · subst hxo; simp [countBorrows, countPred]; omega
        · simp [countBorrowsFrom, countPred, hxo] at hd'; have htl := ih.mpr ⟨d, hd'⟩; simp only [countBorrows, countPred] at htl ⊢; omega
theorem getElem?_append_singleton {α : Type} (xs : List α) (a : α) (i : Nat) :
    (xs ++ [a])[i]? = if i < xs.length then xs[i]? else if i = xs.length then some a else none := by
  by_cases hlt : i < xs.length
  · simp [hlt, List.getElem?_append_left hlt]
  · simp only [hlt, ↓reduceIte]; rw [List.getElem?_append_right (Nat.le_of_not_lt hlt)]
    by_cases heq : i = xs.length
    · subst heq; simp
    · simp only [heq, ↓reduceIte]; exact List.getElem?_eq_none (by simp; omega)
theorem lt_length_of_getElem?_some {α : Type} {xs : List α} {i : Nat} {a : α} (h : xs[i]? = some a) : i < xs.length := by
  by_cases hlt : i < xs.length
  · exact hlt
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at h; cases h
theorem borrowBacked_removeOne {owned owned' : List (DylibBoundary × ObjId)}
    {borrows : List (DylibBoundary × DylibBoundary × ObjId)} {d : DylibBoundary} {o : ObjId}
    (hbb : ∀ d' o', countBorrowsFrom borrows d' o' > 0 → countOwnedAt owned d' o' ≥ 1)
    (hrem : removeOne (d, o) owned = some owned') (hnb : countBorrowsFrom borrows d o = 0 ∨ countOwnedAt owned' d o ≥ 1) :
    ∀ d' o', countBorrowsFrom borrows d' o' > 0 → countOwnedAt owned' d' o' ≥ 1 := by
  intro d' o' hb
  by_cases hdo : d' = d ∧ o' = o
  · rcases hdo with ⟨rfl, rfl⟩; exact hnb.elim (fun h0 => by omega) id
  · have hc := countPred_removeOne (p := fun e : DylibBoundary × ObjId => e.1 == d' && e.2 == o') hrem
    have hfls : ((d, o).1 == d' && (d, o).2 == o') = false := by
      cases hd : (d == d') <;> cases ho : (o == o') <;> simp at hd ho ⊢; exact False.elim (hdo ⟨hd.symm, ho.symm⟩)
    have h0 := hbb d' o' hb; unfold countOwnedAt at h0 ⊢; rw [hfls] at hc; simp at hc; omega
theorem slotSet_clean_live {slots : List Slot} {o : ObjId} (newSl : Slot) (holt : o < slots.length)
    (hfc : ∀ (o' : ObjId) (sl' : Slot), slots[o']? = some sl' → sl'.live = false → sl'.rc = 0)
    (hlp : ∀ (o' : ObjId) (sl' : Slot), slots[o']? = some sl' → sl'.live = true → sl'.rc ≥ 1)
    (hnewFc : newSl.live = false → newSl.rc = 0) (hnewLp : newSl.live = true → newSl.rc ≥ 1) :
    (∀ (o' : ObjId) (sl' : Slot), (slots.set o newSl)[o']? = some sl' → sl'.live = false → sl'.rc = 0) ∧
    (∀ (o' : ObjId) (sl' : Slot), (slots.set o newSl)[o']? = some sl' → sl'.live = true → sl'.rc ≥ 1) := by
  refine ⟨fun o' sl' hg hd => ?_, fun o' sl' hg hl => ?_⟩
  · by_cases heq : o' = o
    · subst heq; rw [List.getElem?_set_self holt] at hg; injection hg with h; subst h; exact hnewFc hd
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hg; exact hfc o' sl' hg hd
  · by_cases heq : o' = o
    · subst heq; rw [List.getElem?_set_self holt] at hg; injection hg with h; subst h; exact hnewLp hl
    · rw [List.getElem?_set_ne (Ne.symm heq)] at hg; exact hlp o' sl' hg hl
inductive PerceusStep : PerceusState → PerceusState → Prop where
  | alloc {s : PerceusState} (d : DylibBoundary) (hval : boundaryValid s d) :
      PerceusStep s { s with slots := s.slots ++ [{ live := true, rc := 1 }], owned := (d, s.slots.length) :: s.owned }
  | dup {s : PerceusState} (d : DylibBoundary) (o : ObjId) (sl : Slot) (hval : boundaryValid s d) (hsl : s.slots[o]? = some sl) (hlive : sl.live = true) :
      PerceusStep s { s with slots := s.slots.set o { sl with rc := sl.rc + 1 }, owned := (d, o) :: s.owned }
  | transfer {s : PerceusState} (d1 d2 : DylibBoundary) (o : ObjId) (owned' : List (DylibBoundary × ObjId))
      (hval1 : boundaryValid s d1) (hval2 : boundaryValid s d2) (hrem : removeOne (d1, o) s.owned = some owned')
      (hnb : countBorrowsFrom s.borrows d1 o = 0 ∨ countOwnedAt owned' d1 o ≥ 1) : PerceusStep s { s with owned := (d2, o) :: owned' }
  | borrowEnter {s : PerceusState} (d1 d2 : DylibBoundary) (o : ObjId) (hval1 : boundaryValid s d1) (hval2 : boundaryValid s d2)
      (hown : countOwnedAt s.owned d1 o ≥ 1) : PerceusStep s { s with borrows := (d1, d2, o) :: s.borrows }
  | borrowExit {s : PerceusState} (d1 d2 : DylibBoundary) (o : ObjId) (bs' : List (DylibBoundary × DylibBoundary × ObjId))
      (hrem : removeOne (d1, d2, o) s.borrows = some bs') : PerceusStep s { s with borrows := bs' }
  | dropDec {s : PerceusState} (d : DylibBoundary) (o : ObjId) (sl : Slot) (owned' : List (DylibBoundary × ObjId))
      (hval : boundaryValid s d) (hsl : s.slots[o]? = some sl) (hlive : sl.live = true) (hgt : sl.rc > 1)
      (hrem : removeOne (d, o) s.owned = some owned') (hnb : countBorrowsFrom s.borrows d o = 0 ∨ countOwnedAt owned' d o ≥ 1) :
      PerceusStep s { s with slots := s.slots.set o { sl with rc := sl.rc - 1 }, owned := owned' }
  | dropFree {s : PerceusState} (d : DylibBoundary) (o : ObjId) (sl : Slot) (owned' : List (DylibBoundary × ObjId))
      (hval : boundaryValid s d) (hsl : s.slots[o]? = some sl) (hlive : sl.live = true) (hrc1 : sl.rc = 1)
      (hrem : removeOne (d, o) s.owned = some owned') (hnb : countBorrows s.borrows o = 0) :
      PerceusStep s { s with slots := s.slots.set o { live := false, rc := 0 }, owned := owned' }
inductive PerceusSteps : PerceusState → PerceusState → Prop where
  | refl (s : PerceusState) : PerceusSteps s s
  | step {s1 s2 s3 : PerceusState} : PerceusStep s1 s2 → PerceusSteps s2 s3 → PerceusSteps s1 s3
theorem perceusStep_preserves_inv {s1 s2 : PerceusState} (hinv : PerceusInv s1) (hstep : PerceusStep s1 s2) : PerceusInv s2 := by
  cases hstep with
  | alloc d _ =>
      refine ⟨?_, ?_, ?_, fun d' o hb => by dsimp only at hb ⊢; rw [countOwnedAt_cons]; have := hinv.borrowBacked d' o hb; omega⟩
      · intro o; dsimp only; rw [getElem?_append_singleton, countOwned_cons]; have hex := hinv.exactRC o
        by_cases hlt : o < s1.slots.length
        · have hne : (s1.slots.length == o) = false := beq_false_of_ne (Nat.ne_of_gt hlt)
          simp only [hlt, ↓reduceIte, hne, Bool.false_eq_true, Nat.zero_add]; exact hex
        · by_cases heq : o = s1.slots.length
          · subst heq; rw [List.getElem?_eq_none (Nat.le_refl _)] at hex; simp only [hlt, ↓reduceIte, liveRc, beq_self_eq_true] at hex ⊢; omega
          · rw [List.getElem?_eq_none (Nat.le_of_not_lt hlt)] at hex; have hne : (s1.slots.length == o) = false := beq_false_of_ne (Ne.symm heq)
            simp only [hlt, heq, ↓reduceIte, hne, Bool.false_eq_true, Nat.zero_add] at hex ⊢; exact hex
      · intro o sl hget hdead; dsimp only at hget; rw [getElem?_append_singleton] at hget
        by_cases hlt : o < s1.slots.length
        · simp only [hlt, ↓reduceIte] at hget; exact hinv.freeClean o sl hget hdead
        · by_cases heq : o = s1.slots.length
          · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq] at hget; subst hget; simp at hdead
          · simp only [hlt, heq, ↓reduceIte] at hget; cases hget
      · intro o sl hget hlive; dsimp only at hget; rw [getElem?_append_singleton] at hget
        by_cases hlt : o < s1.slots.length
        · simp only [hlt, ↓reduceIte] at hget; exact hinv.livePos o sl hget hlive
        · by_cases heq : o = s1.slots.length
          · subst heq; simp only [Nat.lt_irrefl, ↓reduceIte, Option.some.injEq] at hget; subst hget; simp
          · simp only [hlt, heq, ↓reduceIte] at hget; cases hget
  | dup d o sl _ hsl hlive =>
      have holt := lt_length_of_getElem?_some hsl
      have ⟨hfc, hlp⟩ := slotSet_clean_live { sl with rc := sl.rc + 1 } holt hinv.freeClean hinv.livePos (fun hd => by simp [hlive] at hd) (fun _ => by dsimp; omega)
      refine ⟨?_, hfc, hlp, fun d' o' hb => by dsimp only at hb ⊢; rw [countOwnedAt_cons]; have := hinv.borrowBacked d' o' hb; omega⟩
      intro o'; dsimp only; rw [countOwned_cons]; have hex := hinv.exactRC o'
      by_cases heq : o' = o
      · subst heq; rw [List.getElem?_set_self holt]; rw [hsl] at hex; simp only [liveRc, hlive, ↓reduceIte, beq_self_eq_true] at hex ⊢; omega
      · rw [List.getElem?_set_ne (Ne.symm heq)]; have hne : (o == o') = false := beq_false_of_ne (Ne.symm heq); simp only [hne, Bool.false_eq_true, ↓reduceIte, Nat.zero_add]; exact hex
  | transfer d1 d2 o owned' _ _ hrem hnb =>
      refine ⟨?_, hinv.freeClean, hinv.livePos, fun d' o' hb => by dsimp only at hb ⊢; rw [countOwnedAt_cons]; have := borrowBacked_removeOne hinv.borrowBacked hrem hnb d' o' hb; omega⟩
      intro o'; dsimp only; rw [countOwned_cons]; have hex := hinv.exactRC o'
      have hc := countPred_removeOne (p := fun e : DylibBoundary × ObjId => e.2 == o') hrem
      change countOwned s1.owned o' = countOwned owned' o' + (if (o == o') = true then 1 else 0) at hc; omega
  | borrowEnter d1 d2 o _ _ hown =>
      refine ⟨hinv.exactRC, hinv.freeClean, hinv.livePos, ?_⟩; intro d' o' hb; dsimp only at hb ⊢
      by_cases hdo : d' = d1 ∧ o' = o
      · rcases hdo with ⟨rfl, rfl⟩; exact hown
      · have hfls : (d1 == d' && o == o') = false := by cases hd : (d1 == d') <;> cases ho : (o == o') <;> simp at hd ho ⊢; exact False.elim (hdo ⟨hd.symm, ho.symm⟩)
        simp [countBorrowsFrom, countPred, hfls] at hb; exact hinv.borrowBacked d' o' hb
  | borrowExit d1 d2 o bs' hrem =>
      refine ⟨hinv.exactRC, hinv.freeClean, hinv.livePos, ?_⟩; intro d' o' hb; dsimp only at hb ⊢
      have hc := countPred_removeOne (p := fun e : DylibBoundary × DylibBoundary × ObjId => e.1 == d' && e.2.2 == o') hrem
      exact hinv.borrowBacked d' o' (by unfold countBorrowsFrom at hb ⊢; omega)
  | dropDec d o sl owned' _ hsl hlive hgt hrem hnb =>
      have holt := lt_length_of_getElem?_some hsl
      have ⟨hfc, hlp⟩ := slotSet_clean_live { sl with rc := sl.rc - 1 } holt hinv.freeClean hinv.livePos (fun hd => by simp [hlive] at hd) (fun _ => by dsimp; omega)
      refine ⟨?_, hfc, hlp, borrowBacked_removeOne hinv.borrowBacked hrem hnb⟩
      intro o'; dsimp only; have hex := hinv.exactRC o'
      have hc := countPred_removeOne (p := fun e : DylibBoundary × ObjId => e.2 == o') hrem
      change countOwned s1.owned o' = countOwned owned' o' + (if (o == o') = true then 1 else 0) at hc
      by_cases heq : o' = o
      · subst heq; rw [List.getElem?_set_self holt]; rw [hsl] at hex; simp only [liveRc, hlive, ↓reduceIte, beq_self_eq_true] at hex hc ⊢; omega
      · rw [List.getElem?_set_ne (Ne.symm heq)]; have hne : (o == o') = false := beq_false_of_ne (Ne.symm heq); simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc; omega
  | dropFree d o sl owned' _ hsl hlive hrc1 hrem hnb =>
      have holt := lt_length_of_getElem?_some hsl
      have ⟨hfc, hlp⟩ := slotSet_clean_live { live := false, rc := 0 } holt hinv.freeClean hinv.livePos (fun _ => rfl) (fun hl => by simp at hl)
      refine ⟨?_, hfc, hlp, borrowBacked_removeOne hinv.borrowBacked hrem
        (Or.inl (Nat.eq_zero_of_not_pos (fun hpos => by have := (countBorrows_pos_iff s1.borrows o).mpr ⟨d, hpos⟩; omega)))⟩
      intro o'; dsimp only; have hex := hinv.exactRC o'
      have hc := countPred_removeOne (p := fun e : DylibBoundary × ObjId => e.2 == o') hrem
      change countOwned s1.owned o' = countOwned owned' o' + (if (o == o') = true then 1 else 0) at hc
      by_cases heq : o' = o
      · subst heq; rw [List.getElem?_set_self holt]; rw [hsl] at hex; simp only [liveRc, hlive, hrc1, Bool.false_eq_true, ↓reduceIte, beq_self_eq_true] at hex hc ⊢; omega
      · rw [List.getElem?_set_ne (Ne.symm heq)]; have hne : (o == o') = false := beq_false_of_ne (Ne.symm heq); simp only [hne, Bool.false_eq_true, ↓reduceIte] at hc; omega
theorem perceusSteps_preserves_inv {s1 s2 : PerceusState} (hinv : PerceusInv s1) (hsteps : PerceusSteps s1 s2) : PerceusInv s2 := by
  induction hsteps with | refl _ => exact hinv | step h _ ih => exact ih (perceusStep_preserves_inv hinv h)
theorem perceus_no_uaf_during_borrow (s : PerceusState) (hinv : PerceusInv s) (o : ObjId) (hb : countBorrows s.borrows o > 0) :
    ∃ sl : Slot, s.slots[o]? = some sl ∧ sl.live = true ∧ sl.rc ≥ 1 := by
  obtain ⟨d, hd⟩ := (countBorrows_pos_iff s.borrows o).mp hb
  have htot := Nat.le_trans (hinv.borrowBacked d o hd) (countOwnedAt_le_countOwned s.owned d o)
  have hex := hinv.exactRC o; cases hget : s.slots[o]? with
  | none => simp only [hget] at hex; omega
  | some sl => simp only [hget, liveRc] at hex; cases hlv : sl.live with
    | false => simp only [hlv, Bool.false_eq_true, ↓reduceIte] at hex; omega | true => exact ⟨sl, rfl, hlv, hinv.livePos o sl hget hlv⟩
theorem totalLiveRc_zero_of_all_zero : ∀ (slots : List Slot), (∀ (i : Nat) (sl : Slot), slots[i]? = some sl → liveRc sl = 0) → totalLiveRc slots = 0
  | [], _ => rfl
  | sl :: rest, hall => by have h0 := hall 0 sl rfl; have hr := totalLiveRc_zero_of_all_zero rest (fun i sl' hi => hall (i + 1) sl' hi); rw [totalLiveRc, h0, hr]
theorem perceus_zero_leak_on_empty_roots (s : PerceusState) (hinv : PerceusInv s) (hempty : s.owned = []) :
    (∀ (o : ObjId) (sl : Slot), s.slots[o]? = some sl → sl.live = false ∧ sl.rc = 0) ∧ totalLiveRc s.slots = 0 := by
  have hall : ∀ (o : ObjId) (sl : Slot), s.slots[o]? = some sl → sl.live = false ∧ sl.rc = 0 := by
    intro o sl hget; have hex := hinv.exactRC o; simp only [hget, hempty, countOwned, countPred, liveRc] at hex
    cases hlv : sl.live with
    | false => exact ⟨rfl, hinv.freeClean o sl hget hlv⟩
    | true => have := hinv.livePos o sl hget hlv; simp only [hlv, ↓reduceIte] at hex; omega
  refine ⟨hall, totalLiveRc_zero_of_all_zero s.slots (fun i sl hi => ?_)⟩; obtain ⟨hlv, _⟩ := hall i sl hi; simp [liveRc, hlv]
theorem perceus_transfer_conserves_total_rc (s : PerceusState) (d2 : DylibBoundary) (o : ObjId) (owned' : List (DylibBoundary × ObjId)) : totalLiveRc ({ s with owned := (d2, o) :: owned' } : PerceusState).slots = totalLiveRc s.slots := rfl

/-! ## Section 6: End-to-End Unified Soundness & Negative Controls -/
theorem w109_four_main_tree_shake_zabi_perceus_sound
    (host : HostProfile) (fuel : Nat) (ctx : CtxId) (s0 sN : PerceusState) (hinv0 : PerceusInv s0) (hsteps : PerceusSteps s0 sN) :
    (∀ n ∈ shakeFuel (peEdges host) fuel [.entry .hostMain],
      ¬ isForeignBeSym host n ∧ ¬ isForeignOsSym host n ∧ n ≠ .zabiDynLoader ∧ ¬ isZediOrZedshSym n) ∧
    (∀ b1 b2, b1 ≠ b2 → ¬ Reachable (peEdges host) (.entry (binaryEntrypoint b1)) (.entry (binaryEntrypoint b2))) ∧
    (∀ isa o beHdr osHdr, validTargetSpec { tclass := .hosted, isa := isa, os := some o } = true →
      zabiHeaderValid ctx beHdr = true → zabiHeaderValid ctx osHdr = true →
      resolveZabiMatrix ctx { tclass := .hosted, isa := isa, os := some o } beHdr (some osHdr) =
        some { beLib := beLibName isa, osLib := some (osLibName o), ctxId := ctx }) ∧
    PerceusInv sN :=
  ⟨fun n hn => hostMain_executable_treeShake_no_foreign_symbols host fuel n hn,
   fun b1 b2 hne => four_binaries_entrypoint_isolated host b1 b2 hne,
   fun isa o beHdr osHdr hv hbe hos => resolveZabiMatrix_hosted_exact ctx isa o beHdr osHdr hv hbe hos,
   perceusSteps_preserves_inv hinv0 hsteps⟩
theorem neg_control_raw_leaks_foreign_and_loader :
    Reachable rawEdges (.entry .hostMain) (.beStaticSym .kintex7Fpga) ∧ Reachable rawEdges (.entry .hostMain) .zabiDynLoader :=
  ⟨Reachable.step (v := .hostStaticDispatch) (by simp [rawEdges]) (Reachable.step (v := .beStaticSym .kintex7Fpga) (by simp [rawEdges]) (Reachable.refl _)),
   Reachable.step (v := .hostStaticDispatch) (by simp [rawEdges]) (Reachable.step (v := .zabiDynLoader) (by simp [rawEdges]) (Reachable.refl _))⟩
theorem neg_control_zabi_bad_version_rejected (ctx : CtxId) (t : TargetSpec) (osHdr : Option ZabiV1Header) : resolveZabiMatrix ctx t { abiVersion := 2, ctxId := ctx } osHdr = none := by simp [resolveZabiMatrix, zabiHeaderValid, ZABI_V1]
theorem neg_control_mcu_with_os_rejected (ctx : CtxId) (beHdr osHdr : ZabiV1Header) : resolveZabiMatrix ctx { tclass := .bareMetalMcu, isa := .armCortexM, os := some .linux } beHdr (some osHdr) = none := by simp [resolveZabiMatrix, validTargetSpec]
end ZedVerify.W109FourMainTreeShakeNoLeakSound
