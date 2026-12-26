/-
  Zero-Trust Lean 4 Formal Verification (`w96_lean_04_zabi_be_os_orthog`)
  Repository: ZedPL/zedc
  Module: verify/lean/zed_zabi_be_os_orthogonal.lean

  Soundness of orthogonal `libzed_be_<isa> × libzed_os_<os>` target linking:
    - Every valid hosted target binds strictly one ISA backend (`libzed_be_<isa>`)
      and strictly one compatible OS intrinsic library (`libzed_os_<os>`).
    - Every valid bare-metal MCU, FPGA, GPU, or standalone target strictly binds
      `os = none` and zero OS intrinsic libraries (`countOs = 0`).
    - Canonical library names are injective per axis and disjoint across axes.
    - Symbol ownership across `{core, be, os}` is pairwise disjoint, guaranteeing
      zero duplicate symbol definitions (`providerCount ≤ 1`), unique total resolution
      on hosted targets, and fail-closed unresolvability of OS intrinsics on bare-metal.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/zed_zabi_be_os_orthogonal.lean
-/

namespace ZedVerify.ZabiBeOsOrthogonal

/-! ## Part 1: Orthogonal Target Axes, Naming & Compatibility -/

/-- ISA backend library axis (`libzed_be_<isa>`). -/
inductive IsaBackend where
  | x86_64 | aarch64 | riscv64 | wasm32
  | armCortexM | avr8 | xtensa
  | kintex7Fpga
  | ptxGpu | spirvGpu | metalAirGpu
  deriving DecidableEq, Repr

/-- OS intrinsic library axis (`libzed_os_<os>`). -/
inductive OsIntrinsic where
  | linux | macos | windows | freebsd | wasip1
  deriving DecidableEq, Repr

/-- Execution environment class separating hosted from bare-metal targets. -/
inductive TargetClass where
  | hosted | bareMetalMcu | fpga | gpu | standalone
  deriving DecidableEq, Repr

/-- True iff the target class is non-hosted (MCU, FPGA, GPU, or standalone). -/
def isBareClass : TargetClass → Bool
  | .hosted => false
  | .bareMetalMcu | .fpga | .gpu | .standalone => true

/-- Target specification pairing execution class, ISA backend, and optional OS layer. -/
structure TargetSpec where
  tclass : TargetClass
  isa : IsaBackend
  os : Option OsIntrinsic
  deriving DecidableEq, Repr

/-- Canonical `libzed_be_<isa>` artifact name. -/
def beLibName : IsaBackend → String
  | .x86_64 => "libzed_be_x86_64" | .aarch64 => "libzed_be_aarch64"
  | .riscv64 => "libzed_be_riscv64" | .wasm32 => "libzed_be_wasm32"
  | .armCortexM => "libzed_be_cortex_m" | .avr8 => "libzed_be_avr8"
  | .xtensa => "libzed_be_xtensa" | .kintex7Fpga => "libzed_be_kintex7"
  | .ptxGpu => "libzed_be_ptx" | .spirvGpu => "libzed_be_spirv"
  | .metalAirGpu => "libzed_be_metal_air"

/-- Canonical `libzed_os_<os>` artifact name. -/
def osLibName : OsIntrinsic → String
  | .linux => "libzed_os_linux" | .macos => "libzed_os_macos"
  | .windows => "libzed_os_windows" | .freebsd => "libzed_os_freebsd"
  | .wasip1 => "libzed_os_wasip1"

theorem beLibName_injective {a b : IsaBackend} (h : beLibName a = beLibName b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [beLibName] at h

theorem osLibName_injective {a b : OsIntrinsic} (h : osLibName a = osLibName b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [osLibName] at h

theorem beLibName_ne_osLibName (b : IsaBackend) (o : OsIntrinsic) :
    beLibName b ≠ osLibName o := by
  cases b <;> cases o <;> simp [beLibName, osLibName]

/-- Whether an ISA backend supports a given execution environment class. -/
def isaSupportsClass (isa : IsaBackend) (tc : TargetClass) : Bool :=
  match isa, tc with
  | .x86_64, .hosted | .x86_64, .standalone => true
  | .aarch64, .hosted | .aarch64, .standalone => true
  | .riscv64, .hosted | .riscv64, .standalone => true
  | .wasm32, .hosted | .wasm32, .standalone => true
  | .armCortexM, .bareMetalMcu | .avr8, .bareMetalMcu | .xtensa, .bareMetalMcu => true
  | .kintex7Fpga, .fpga => true
  | .ptxGpu, .gpu | .spirvGpu, .gpu | .metalAirGpu, .gpu => true
  | _, _ => false

/-- Whether an OS intrinsic library is ABI-compatible with an ISA backend. -/
def osCompatibleWithIsa (isa : IsaBackend) (os : OsIntrinsic) : Bool :=
  match isa, os with
  | .x86_64, .linux | .x86_64, .macos | .x86_64, .windows | .x86_64, .freebsd => true
  | .aarch64, .linux | .aarch64, .macos | .aarch64, .windows | .aarch64, .freebsd => true
  | .riscv64, .linux | .riscv64, .freebsd => true
  | .wasm32, .wasip1 => true
  | _, _ => false

theorem osCompatible_implies_hosted_isa {isa : IsaBackend} {os : OsIntrinsic}
    (h : osCompatibleWithIsa isa os = true) : isaSupportsClass isa .hosted = true := by
  cases isa <;> cases os <;> simp [osCompatibleWithIsa, isaSupportsClass] at h ⊢

/-! ## Part 2: Link Units, Cardinality Counters & Target Validation -/

/-- A linked static/intrinsic library unit in a target link plan. -/
inductive LinkUnit where
  | core | be (isa : IsaBackend) | os (sys : OsIntrinsic)
  deriving DecidableEq, Repr

/-- Ordered list of units bound by the target linker. -/
structure LinkPlan where
  units : List LinkUnit
  deriving DecidableEq, Repr

def extractBe : List LinkUnit → List IsaBackend
  | [] => []
  | .be isa :: rest => isa :: extractBe rest
  | _ :: rest => extractBe rest

def extractOs : List LinkUnit → List OsIntrinsic
  | [] => []
  | .os sys :: rest => sys :: extractOs rest
  | _ :: rest => extractOs rest

def countCore : List LinkUnit → Nat
  | [] => 0
  | .core :: rest => countCore rest + 1
  | _ :: rest => countCore rest

def countBe : List LinkUnit → Nat
  | [] => 0
  | .be _ :: rest => countBe rest + 1
  | _ :: rest => countBe rest

def countOs : List LinkUnit → Nat
  | [] => 0
  | .os _ :: rest => countOs rest + 1
  | _ :: rest => countOs rest

theorem countBe_eq_extractBe_length (l : List LinkUnit) : countBe l = (extractBe l).length := by
  induction l with | nil => rfl | cons u r ih => cases u <;> simp [countBe, extractBe, ih]

theorem countOs_eq_extractOs_length (l : List LinkUnit) : countOs l = (extractOs l).length := by
  induction l with | nil => rfl | cons u r ih => cases u <;> simp [countOs, extractOs, ih]

theorem mem_extractBe_iff (l : List LinkUnit) (b : IsaBackend) :
    b ∈ extractBe l ↔ LinkUnit.be b ∈ l := by
  induction l with
  | nil => simp [extractBe]
  | cons u r ih =>
    cases u with
    | core => simp [extractBe, ih]
    | be b' => simp only [extractBe, List.mem_cons, ih, LinkUnit.be.injEq]
    | os _ => simp [extractBe, ih]

theorem mem_extractOs_iff (l : List LinkUnit) (o : OsIntrinsic) :
    o ∈ extractOs l ↔ LinkUnit.os o ∈ l := by
  induction l with
  | nil => simp [extractOs]
  | cons u r ih =>
    cases u with
    | core => simp [extractOs, ih]
    | be _ => simp [extractOs, ih]
    | os o' => simp only [extractOs, List.mem_cons, ih, LinkUnit.os.injEq]

/-- Propositional well-formedness invariant for orthogonal target binding. -/
def TargetValid (t : TargetSpec) : Prop :=
  isaSupportsClass t.isa t.tclass = true ∧
  match t.tclass with
  | .hosted => ∃ o, t.os = some o ∧ osCompatibleWithIsa t.isa o = true
  | .bareMetalMcu | .fpga | .gpu | .standalone => t.os = none

/-- Executable fail-closed target validator. -/
def validateTarget (t : TargetSpec) : Bool :=
  if isaSupportsClass t.isa t.tclass then
    match t.tclass, t.os with
    | .hosted, some o => osCompatibleWithIsa t.isa o
    | .hosted, none => false
    | .bareMetalMcu, none | .fpga, none | .gpu, none | .standalone, none => true
    | _, some _ => false
  else false

theorem validateTarget_eq_true_iff (t : TargetSpec) : validateTarget t = true ↔ TargetValid t := by
  rcases t with ⟨tc, isa, os⟩
  unfold validateTarget TargetValid
  cases hsup : isaSupportsClass isa tc
  · simp
  · cases tc <;> cases os <;> simp

/-- Deterministic orthogonal linker constructing `libzed_core × libzed_be_<isa> × libzed_os_<os>?`. -/
def buildLinkPlan (t : TargetSpec) : Option LinkPlan :=
  if validateTarget t then
    match t.os with
    | some o => some { units := [.core, .be t.isa, .os o] }
    | none => some { units := [.core, .be t.isa] }
  else none

/-! ## Part 3: Core Orthogonality & Exact-Binding Soundness Theorems -/

theorem buildLinkPlan_some_implies_valid {t : TargetSpec} {p : LinkPlan}
    (h : buildLinkPlan t = some p) : TargetValid t := by
  unfold buildLinkPlan at h
  cases hv : validateTarget t
  · simp [hv] at h
  · exact (validateTarget_eq_true_iff t).mp hv

/-- Every valid hosted target binds strictly one ISA backend and strictly one OS library. -/
theorem hosted_binds_exact_one_be_one_os {t : TargetSpec} {p : LinkPlan}
    (ht : t.tclass = .hosted) (h : buildLinkPlan t = some p) :
    countCore p.units = 1 ∧ countBe p.units = 1 ∧ countOs p.units = 1 ∧
    ∃ o, t.os = some o ∧ osCompatibleWithIsa t.isa o = true ∧
      extractBe p.units = [t.isa] ∧ extractOs p.units = [o] := by
  have hval := buildLinkPlan_some_implies_valid h
  have hv := (validateTarget_eq_true_iff t).mpr hval
  rcases hval with ⟨_, hrest⟩; rw [ht] at hrest
  rcases hrest with ⟨o, hos, hcompat⟩
  unfold buildLinkPlan at h
  simp only [hv, hos, ↓reduceIte, Option.some.injEq] at h; subst h
  exact ⟨rfl, rfl, rfl, o, hos, hcompat, rfl, rfl⟩

/-- Every valid MCU, FPGA, GPU, or standalone target strictly binds `os = none` and 0 OS libs. -/
theorem bare_targets_bind_os_none {t : TargetSpec} {p : LinkPlan}
    (hb : isBareClass t.tclass = true) (h : buildLinkPlan t = some p) :
    t.os = none ∧ countCore p.units = 1 ∧ countBe p.units = 1 ∧ countOs p.units = 0 ∧
    extractBe p.units = [t.isa] ∧ extractOs p.units = [] ∧
    ∀ o, LinkUnit.os o ∉ p.units := by
  have hval := buildLinkPlan_some_implies_valid h
  have hv := (validateTarget_eq_true_iff t).mpr hval
  have hos : t.os = none := by
    rcases hval with ⟨_, hrest⟩
    cases htc : t.tclass <;> simp [htc, isBareClass] at hb hrest
    all_goals exact hrest
  unfold buildLinkPlan at h
  simp only [hv, hos, ↓reduceIte, Option.some.injEq] at h; subst h
  refine ⟨hos, rfl, rfl, rfl, rfl, rfl, fun o hmem => ?_⟩
  simp at hmem

/-- Exact equivalence between OS library cardinality and hosted vs. bare-metal target class. -/
theorem link_plan_os_cardinality_iff {t : TargetSpec} {p : LinkPlan}
    (h : buildLinkPlan t = some p) :
    (countOs p.units = 1 ↔ t.tclass = .hosted) ∧
    (countOs p.units = 0 ↔ isBareClass t.tclass = true) := by
  cases htc : t.tclass with
  | hosted =>
    have ⟨_, _, hos, _⟩ := hosted_binds_exact_one_be_one_os htc h
    simp [hos, isBareClass]
  | bareMetalMcu | fpga | gpu | standalone =>
    have hb : isBareClass t.tclass = true := by simp [htc, isBareClass]
    have ⟨_, _, _, hos, _, _, _⟩ := bare_targets_bind_os_none hb h
    simp [hos, isBareClass]

/-- A generated link plan uniquely determines both orthogonal coordinates `(isa, os)`. -/
theorem orthogonal_product_injective {t1 t2 : TargetSpec} {p1 p2 : LinkPlan}
    (h1 : buildLinkPlan t1 = some p1) (h2 : buildLinkPlan t2 = some p2) (heq : p1 = p2) :
    t1.isa = t2.isa ∧ t1.os = t2.os := by
  have hv1 := (validateTarget_eq_true_iff t1).mpr (buildLinkPlan_some_implies_valid h1)
  have hv2 := (validateTarget_eq_true_iff t2).mpr (buildLinkPlan_some_implies_valid h2)
  unfold buildLinkPlan at h1 h2
  simp only [hv1, ↓reduceIte] at h1; simp only [hv2, ↓reduceIte] at h2
  cases ho1 : t1.os <;> cases ho2 : t2.os <;> simp only [ho1, ho2, Option.some.injEq] at h1 h2
  · subst h1 h2; have hc := congrArg LinkPlan.units heq; simp at hc; exact ⟨hc, rfl⟩
  · subst h1 h2; have hc := congrArg LinkPlan.units heq; simp at hc
  · subst h1 h2; have hc := congrArg LinkPlan.units heq; simp at hc
  · subst h1 h2; have hc := congrArg LinkPlan.units heq; simp at hc
    exact ⟨hc.1, congrArg some hc.2⟩

/-- Orthogonality of OS axis swap: changing OS preserves the bound ISA backend unit verbatim. -/
theorem orthogonal_os_axis_swap {isa : IsaBackend} {o1 o2 : OsIntrinsic} {p1 p2 : LinkPlan}
    (h1 : buildLinkPlan { tclass := .hosted, isa := isa, os := some o1 } = some p1)
    (h2 : buildLinkPlan { tclass := .hosted, isa := isa, os := some o2 } = some p2) :
    extractBe p1.units = extractBe p2.units ∧
    extractOs p1.units = [o1] ∧ extractOs p2.units = [o2] := by
  have ⟨_, _, _, _, h1o, _, h1be, h1os⟩ := hosted_binds_exact_one_be_one_os rfl h1
  have ⟨_, _, _, _, h2o, _, h2be, h2os⟩ := hosted_binds_exact_one_be_one_os rfl h2
  cases h1o; cases h2o; exact ⟨by rw [h1be, h2be], h1os, h2os⟩

/-- Orthogonality of ISA axis swap: changing ISA preserves the bound OS library verbatim. -/
theorem orthogonal_isa_axis_swap {b1 b2 : IsaBackend} {o : OsIntrinsic} {p1 p2 : LinkPlan}
    (h1 : buildLinkPlan { tclass := .hosted, isa := b1, os := some o } = some p1)
    (h2 : buildLinkPlan { tclass := .hosted, isa := b2, os := some o } = some p2) :
    extractOs p1.units = extractOs p2.units ∧
    extractBe p1.units = [b1] ∧ extractBe p2.units = [b2] := by
  have ⟨_, _, _, _, h1o, _, h1be, h1os⟩ := hosted_binds_exact_one_be_one_os rfl h1
  have ⟨_, _, _, _, h2o, _, h2be, h2os⟩ := hosted_binds_exact_one_be_one_os rfl h2
  cases h1o; cases h2o; exact ⟨by rw [h1os, h2os], h1be, h2be⟩

/-! ## Part 4: Disjoint Symbol Ownership, Zero Duplicate Symbols & Verifier Gate -/

/-- Disjoint symbol namespaces across core, ISA backend, and OS intrinsic libraries. -/
inductive SymbolKind where
  | coreSym (id : Nat) | isaIntrinsic (id : Nat) | osIntrinsic (id : Nat)
  deriving DecidableEq, Repr

/-- Whether a link unit defines a symbol in a given namespace. -/
def provides : LinkUnit → SymbolKind → Bool
  | .core, .coreSym _ | .be _, .isaIntrinsic _ | .os _, .osIntrinsic _ => true
  | _, _ => false

theorem provides_disjoint_be_os (b : IsaBackend) (o : OsIntrinsic) (s : SymbolKind) :
    ¬ (provides (.be b) s = true ∧ provides (.os o) s = true) := by cases s <;> simp [provides]
theorem provides_disjoint_core_be (b : IsaBackend) (s : SymbolKind) :
    ¬ (provides .core s = true ∧ provides (.be b) s = true) := by cases s <;> simp [provides]
theorem provides_disjoint_core_os (o : OsIntrinsic) (s : SymbolKind) :
    ¬ (provides .core s = true ∧ provides (.os o) s = true) := by cases s <;> simp [provides]

/-- Number of linked units defining symbol `s`. -/
def providerCount : List LinkUnit → SymbolKind → Nat
  | [], _ => 0
  | u :: rest, s => (if provides u s then 1 else 0) + providerCount rest s

theorem providerCount_core (l : List LinkUnit) (k : Nat) :
    providerCount l (.coreSym k) = countCore l := by
  induction l with | nil => rfl | cons u r ih => cases u <;> simp [providerCount, provides, countCore, ih, Nat.add_comm]

theorem providerCount_isa (l : List LinkUnit) (k : Nat) :
    providerCount l (.isaIntrinsic k) = countBe l := by
  induction l with | nil => rfl | cons u r ih => cases u <;> simp [providerCount, provides, countBe, ih, Nat.add_comm]

theorem providerCount_os (l : List LinkUnit) (k : Nat) :
    providerCount l (.osIntrinsic k) = countOs l := by
  induction l with | nil => rfl | cons u r ih => cases u <;> simp [providerCount, provides, countOs, ih, Nat.add_comm]

/-- A link plan has zero duplicate symbol definitions across all namespaces. -/
def NoDuplicateSymbols (p : LinkPlan) : Prop :=
  ∀ s : SymbolKind, providerCount p.units s ≤ 1

/-- Independent fail-closed verifier gate for any externally constructed `LinkPlan`. -/
def verifyLinkPlan (t : TargetSpec) (p : LinkPlan) : Bool :=
  validateTarget t && (countCore p.units == 1) && (extractBe p.units == [t.isa]) &&
  match t.os with | some o => extractOs p.units == [o] | none => extractOs p.units == []

theorem buildLinkPlan_passes_verify {t : TargetSpec} {p : LinkPlan}
    (h : buildLinkPlan t = some p) : verifyLinkPlan t p = true := by
  have hv := (validateTarget_eq_true_iff t).mpr (buildLinkPlan_some_implies_valid h)
  unfold buildLinkPlan at h; simp only [hv, ↓reduceIte] at h
  cases ho : t.os with
  | none => simp only [ho, Option.some.injEq] at h; subst h; simp [verifyLinkPlan, hv, ho, countCore, extractBe, extractOs]
  | some o => simp only [ho, Option.some.injEq] at h; subst h; simp [verifyLinkPlan, hv, ho, countCore, extractBe, extractOs]

/-- Soundness of the independent verifier gate: every accepted plan has zero duplicate symbols,
    exact hosted `(1 BE, 1 OS)` binding, and exact bare-metal `(1 BE, 0 OS)` binding. -/
theorem verifyLinkPlan_sound {t : TargetSpec} {p : LinkPlan}
    (h : verifyLinkPlan t p = true) :
    TargetValid t ∧ NoDuplicateSymbols p ∧ countBe p.units = 1 ∧
    (t.tclass = .hosted → countOs p.units = 1 ∧
      ∀ s : SymbolKind, providerCount p.units s = 1) ∧
    (isBareClass t.tclass = true → t.os = none ∧ countOs p.units = 0 ∧
      (∀ k, providerCount p.units (.coreSym k) = 1) ∧
      (∀ k, providerCount p.units (.isaIntrinsic k) = 1) ∧
      (∀ k, providerCount p.units (.osIntrinsic k) = 0)) := by
  unfold verifyLinkPlan at h; simp only [Bool.and_eq_true, beq_iff_eq] at h
  rcases h with ⟨⟨⟨hv, hcore⟩, hbe⟩, hos⟩
  have hval : TargetValid t := (validateTarget_eq_true_iff t).mp hv
  have hbeCnt : countBe p.units = 1 := by rw [countBe_eq_extractBe_length, hbe]; rfl
  have hosLe : countOs p.units ≤ 1 := by
    rw [countOs_eq_extractOs_length]
    cases hto : t.os <;> simp [hto] at hos <;> simp [hos]
  have hnodup : NoDuplicateSymbols p := by
    intro s; cases s with
    | coreSym k => rw [providerCount_core, hcore]; exact Nat.le_refl 1
    | isaIntrinsic k => rw [providerCount_isa, hbeCnt]; exact Nat.le_refl 1
    | osIntrinsic k => rw [providerCount_os]; exact hosLe
  refine ⟨hval, hnodup, hbeCnt, ?_, ?_⟩
  · intro htc
    rcases hval with ⟨_, hrest⟩; rw [htc] at hrest
    rcases hrest with ⟨o, hto, _⟩; simp only [hto] at hos
    have hosCnt : countOs p.units = 1 := by rw [countOs_eq_extractOs_length, beq_iff_eq.mp hos]; rfl
    refine ⟨hosCnt, fun s => ?_⟩
    cases s with
    | coreSym k => rw [providerCount_core, hcore]
    | isaIntrinsic k => rw [providerCount_isa, hbeCnt]
    | osIntrinsic k => rw [providerCount_os, hosCnt]
  · intro hb
    have hto : t.os = none := by
      rcases hval with ⟨_, hrest⟩
      cases htc : t.tclass <;> simp [htc, isBareClass] at hb hrest
      all_goals exact hrest
    simp only [hto] at hos
    have hosCnt : countOs p.units = 0 := by rw [countOs_eq_extractOs_length, beq_iff_eq.mp hos]; rfl
    exact ⟨hto, hosCnt, fun k => by rw [providerCount_core, hcore],
      fun k => by rw [providerCount_isa, hbeCnt], fun k => by rw [providerCount_os, hosCnt]⟩

/-- Corollary: `buildLinkPlan` always produces a duplicate-free link plan. -/
theorem buildLinkPlan_no_duplicate_symbols {t : TargetSpec} {p : LinkPlan}
    (h : buildLinkPlan t = some p) : NoDuplicateSymbols p :=
  (verifyLinkPlan_sound (buildLinkPlan_passes_verify h)).2.1

/-! ## Part 5: Fail-Closed Negative Controls (Concrete Counterexamples) -/

theorem neg_hosted_missing_os_rejected :
    buildLinkPlan { tclass := .hosted, isa := .x86_64, os := none } = none := rfl
theorem neg_mcu_with_os_rejected :
    buildLinkPlan { tclass := .bareMetalMcu, isa := .armCortexM, os := some .linux } = none := rfl
theorem neg_fpga_with_os_rejected :
    buildLinkPlan { tclass := .fpga, isa := .kintex7Fpga, os := some .linux } = none := rfl
theorem neg_gpu_with_os_rejected :
    buildLinkPlan { tclass := .gpu, isa := .ptxGpu, os := some .linux } = none := rfl
theorem neg_standalone_with_os_rejected :
    buildLinkPlan { tclass := .standalone, isa := .x86_64, os := some .linux } = none := rfl
theorem neg_incompatible_os_isa_rejected :
    buildLinkPlan { tclass := .hosted, isa := .riscv64, os := some .macos } = none ∧
    buildLinkPlan { tclass := .hosted, isa := .wasm32, os := some .linux } = none := ⟨rfl, rfl⟩
theorem neg_duplicate_be_plan_rejected :
    let t : TargetSpec := { tclass := .hosted, isa := .x86_64, os := some .linux }
    let bad : LinkPlan := { units := [.core, .be .x86_64, .be .aarch64, .os .linux] }
    verifyLinkPlan t bad = false ∧ providerCount bad.units (.isaIntrinsic 0) = 2 := ⟨rfl, rfl⟩
theorem neg_duplicate_os_plan_rejected :
    let t : TargetSpec := { tclass := .hosted, isa := .x86_64, os := some .linux }
    let bad : LinkPlan := { units := [.core, .be .x86_64, .os .linux, .os .macos] }
    verifyLinkPlan t bad = false ∧ providerCount bad.units (.osIntrinsic 0) = 2 := ⟨rfl, rfl⟩
theorem neg_bare_plan_smuggling_os_rejected :
    let t : TargetSpec := { tclass := .bareMetalMcu, isa := .armCortexM, os := none }
    let bad : LinkPlan := { units := [.core, .be .armCortexM, .os .linux] }
    verifyLinkPlan t bad = false := rfl

/-! ## Part 6: Executable `rfl` Witnesses -/

example : buildLinkPlan { tclass := .hosted, isa := .x86_64, os := some .linux } =
    some { units := [.core, .be .x86_64, .os .linux] } := rfl
example : buildLinkPlan { tclass := .hosted, isa := .aarch64, os := some .macos } =
    some { units := [.core, .be .aarch64, .os .macos] } := rfl
example : buildLinkPlan { tclass := .hosted, isa := .wasm32, os := some .wasip1 } =
    some { units := [.core, .be .wasm32, .os .wasip1] } := rfl
example : buildLinkPlan { tclass := .bareMetalMcu, isa := .armCortexM, os := none } =
    some { units := [.core, .be .armCortexM] } := rfl
example : buildLinkPlan { tclass := .fpga, isa := .kintex7Fpga, os := none } =
    some { units := [.core, .be .kintex7Fpga] } := rfl
example : buildLinkPlan { tclass := .gpu, isa := .ptxGpu, os := none } =
    some { units := [.core, .be .ptxGpu] } := rfl
example : buildLinkPlan { tclass := .standalone, isa := .riscv64, os := none } =
    some { units := [.core, .be .riscv64] } := rfl

end ZedVerify.ZabiBeOsOrthogonal
