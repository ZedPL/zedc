/-
  Zero-Trust Lean 4 Formal Verification (`w98_lean_05_be_os_orthogonality`)
  Repository: ZedPL/zedc
  Module: verify/lean/be_os_orthogonality_proof.lean

  Formal proof of `libzed_be_<isa>` x `Option libzed_os_<os>` orthogonality
  for ZedPL v0.9.1 ZABI v1 dynamic libraries, modular backends, and two-binary
  packaging:
    1. Axis injectivity and cross-axis disjointness of `libzed_be_<isa>` and
       `libzed_os_<os>` artifact names.
    2. Hosted targets require strictly one ISA backend (`countBe = 1`) and
       strictly one compatible OS library (`countOs = 1`).
    3. Bare-metal, hardware (FPGA/GPU), and standalone targets strictly require
       `os = none` and zero OS libraries (`countOs = 0`).
    4. Product-space orthogonality: swapping the ISA axis or OS axis changes
       only the corresponding module in the assembled link bundle.
    5. Factorization avoids `M * N` duplication: `M + N < M * N` for all
       `M, N >= 3`, with exact savings and monotonicity theorems.
    6. Fail-closed rejection and counterexample theorems covering missing OS on
       hosted targets, forbidden OS on bare-metal/hardware/standalone targets,
       incompatible ISA/OS pairs, ZABI version mismatch, and malformed bundle
       cardinalities (`countBe = 0`, `countBe >= 2`, `countOs >= 2`).

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/be_os_orthogonality_proof.lean
-/

namespace ZedVerify.BeOsOrthogonalityProof

/-! ## Part 1: ZABI v1 Orthogonal Axes & Artifact Naming -/

/-- Canonical ZABI v1 major version constant. -/
abbrev ZABI_V1_MAJOR : Nat := 1

/-- ISA backend library axis (`libzed_be_<isa>`). -/
inductive Isa where
  | x86_64
  | aarch64
  | riscv64
  | wasm32
  | armCortexM
  | avr8
  | xtensa
  | fpgaKintex7
  | gpuPtx
  | gpuSpirv
  | gpuMetalAir
  deriving DecidableEq, Repr

/-- OS intrinsic library axis (`libzed_os_<os>`). -/
inductive Os where
  | linux
  | macos
  | windows
  | freebsd
  | wasip1
  deriving DecidableEq, Repr

/-- Target execution environment separating hosted from non-hosted targets. -/
inductive TargetKind where
  | hosted
  | bareMetal
  | hardwareFpga
  | hardwareGpu
  | standalone
  deriving DecidableEq, Repr

/-- True iff the target kind is bare-metal, hardware (FPGA/GPU), or standalone. -/
def isNonHosted : TargetKind → Bool
  | .hosted => false
  | .bareMetal | .hardwareFpga | .hardwareGpu | .standalone => true

/-- Canonical `libzed_be_<isa>` dynamic/modular artifact name. -/
def beArtifactName : Isa → String
  | .x86_64      => "libzed_be_x86_64"
  | .aarch64     => "libzed_be_aarch64"
  | .riscv64     => "libzed_be_riscv64"
  | .wasm32      => "libzed_be_wasm32"
  | .armCortexM  => "libzed_be_cortex_m"
  | .avr8        => "libzed_be_avr8"
  | .xtensa      => "libzed_be_xtensa"
  | .fpgaKintex7 => "libzed_be_kintex7"
  | .gpuPtx      => "libzed_be_ptx"
  | .gpuSpirv    => "libzed_be_spirv"
  | .gpuMetalAir => "libzed_be_metal_air"

/-- Canonical `libzed_os_<os>` dynamic/modular artifact name. -/
def osArtifactName : Os → String
  | .linux   => "libzed_os_linux"
  | .macos   => "libzed_os_macos"
  | .windows => "libzed_os_windows"
  | .freebsd => "libzed_os_freebsd"
  | .wasip1  => "libzed_os_wasip1"

/-- Theorem 1: `libzed_be_<isa>` artifact naming is injective. -/
theorem beArtifactName_injective {a b : Isa} (h : beArtifactName a = beArtifactName b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | simp [beArtifactName] at h

/-- Theorem 2: `libzed_os_<os>` artifact naming is injective. -/
theorem osArtifactName_injective {a b : Os} (h : osArtifactName a = osArtifactName b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | simp [osArtifactName] at h

/-- Theorem 3: `libzed_be_<isa>` and `libzed_os_<os>` namespaces are strictly disjoint. -/
theorem be_os_artifact_names_disjoint (i : Isa) (o : Os) :
    beArtifactName i ≠ osArtifactName o := by
  cases i <;> cases o <;> simp [beArtifactName, osArtifactName]

/-! ## Part 2: Compatibility, Target Specification & Modular Link Bundles -/

/-- Whether an ISA backend supports a given execution environment kind. -/
def isaSupportsKind (isa : Isa) (k : TargetKind) : Bool :=
  match isa, k with
  | .x86_64, .hosted | .x86_64, .standalone => true
  | .aarch64, .hosted | .aarch64, .standalone => true
  | .riscv64, .hosted | .riscv64, .standalone => true
  | .wasm32, .hosted | .wasm32, .standalone => true
  | .armCortexM, .bareMetal | .avr8, .bareMetal | .xtensa, .bareMetal => true
  | .fpgaKintex7, .hardwareFpga => true
  | .gpuPtx, .hardwareGpu | .gpuSpirv, .hardwareGpu | .gpuMetalAir, .hardwareGpu => true
  | _, _ => false

/-- Whether an OS library is ABI-compatible with an ISA backend under ZABI v1. -/
def isaOsCompatible (isa : Isa) (os : Os) : Bool :=
  match isa, os with
  | .x86_64, .linux | .x86_64, .macos | .x86_64, .windows | .x86_64, .freebsd => true
  | .aarch64, .linux | .aarch64, .macos | .aarch64, .windows | .aarch64, .freebsd => true
  | .riscv64, .linux | .riscv64, .freebsd => true
  | .wasm32, .wasip1 => true
  | _, _ => false

/-- Any ISA compatible with an OS must support hosted execution. -/
theorem isaOsCompatible_implies_hosted {isa : Isa} {os : Os}
    (h : isaOsCompatible isa os = true) : isaSupportsKind isa .hosted = true := by
  cases isa <;> cases os <;> simp [isaOsCompatible, isaSupportsKind] at h ⊢

/-- Target specification in the orthogonal `Isa × Option Os` product space. -/
structure TargetTriple where
  zabiMajor : Nat
  kind : TargetKind
  isa : Isa
  os : Option Os
  deriving DecidableEq, Repr

/-- Modular library unit in the assembled ZABI v1 link bundle. -/
inductive LibModule where
  | be (isa : Isa)
  | os (sys : Os)
  deriving DecidableEq, Repr

/-- Assembled modular library bundle for a target. -/
structure LinkBundle where
  modules : List LibModule
  deriving DecidableEq, Repr

/-- Count of `libzed_be_<isa>` backend modules in a link bundle. -/
def countBe : List LibModule → Nat
  | [] => 0
  | .be _ :: rest => countBe rest + 1
  | .os _ :: rest => countBe rest

/-- Count of `libzed_os_<os>` OS modules in a link bundle. -/
def countOs : List LibModule → Nat
  | [] => 0
  | .be _ :: rest => countOs rest
  | .os _ :: rest => countOs rest + 1

/-- Total length of a module list equals `countBe + countOs`. -/
theorem length_eq_countBe_add_countOs (ms : List LibModule) :
    ms.length = countBe ms + countOs ms := by
  induction ms with
  | nil => rfl
  | cons m rest ih =>
    cases m <;> simp [countBe, countOs, ih] <;> omega

/-- Propositional well-formedness contract for orthogonal `Isa × Option Os` binding. -/
def ValidTarget (t : TargetTriple) : Prop :=
  t.zabiMajor = ZABI_V1_MAJOR ∧
  isaSupportsKind t.isa t.kind = true ∧
  match t.kind with
  | .hosted => ∃ o, t.os = some o ∧ isaOsCompatible t.isa o = true
  | .bareMetal | .hardwareFpga | .hardwareGpu | .standalone => t.os = none

/-- Executable fail-closed target validator. -/
def checkTarget (t : TargetTriple) : Bool :=
  if t.zabiMajor == ZABI_V1_MAJOR then
    if isaSupportsKind t.isa t.kind then
      match t.kind, t.os with
      | .hosted, some o => isaOsCompatible t.isa o
      | .hosted, none => false
      | .bareMetal, none | .hardwareFpga, none | .hardwareGpu, none | .standalone, none => true
      | _, some _ => false
    else false
  else false

/-- Theorem 4: Executable validator is sound and complete with respect to `ValidTarget`. -/
theorem checkTarget_iff_ValidTarget (t : TargetTriple) :
    checkTarget t = true ↔ ValidTarget t := by
  rcases t with ⟨ver, k, isa, os⟩
  unfold checkTarget ValidTarget
  by_cases hver : ver = ZABI_V1_MAJOR
  · subst hver
    simp only [beq_self_eq_true, ↓reduceIte, true_and]
    cases hsup : isaSupportsKind isa k
    · simp
    · cases k <;> cases os <;> simp
  · have hbeq : (ver == ZABI_V1_MAJOR) = false := beq_false_of_ne hver
    simp [hbeq, hver]

/-- Deterministic modular bundle assembler for `libzed_be_<isa> × Option libzed_os_<os>`. -/
def assembleBundle (t : TargetTriple) : Option LinkBundle :=
  if checkTarget t then
    match t.os with
    | some o => some { modules := [.be t.isa, .os o] }
    | none => some { modules := [.be t.isa] }
  else none

/-! ## Part 3: Core Orthogonality & Exact-Cardinality Safety Theorems -/

theorem assembleBundle_some_implies_valid {t : TargetTriple} {b : LinkBundle}
    (h : assembleBundle t = some b) : ValidTarget t := by
  unfold assembleBundle at h
  cases hc : checkTarget t
  · simp [hc] at h
  · exact (checkTarget_iff_ValidTarget t).mp hc

/-- Theorem 5: Every valid hosted target requires strictly one ISA backend and one OS library. -/
theorem hosted_exact_one_be_and_one_os {t : TargetTriple} {b : LinkBundle}
    (hk : t.kind = .hosted) (h : assembleBundle t = some b) :
    countBe b.modules = 1 ∧ countOs b.modules = 1 ∧ b.modules.length = 2 ∧
    ∃ o, t.os = some o ∧ isaOsCompatible t.isa o = true ∧
      b.modules = [.be t.isa, .os o] := by
  have hval := assembleBundle_some_implies_valid h
  have hchk := (checkTarget_iff_ValidTarget t).mpr hval
  rcases hval with ⟨_, _, hkind⟩
  rw [hk] at hkind
  rcases hkind with ⟨o, hos, hcompat⟩
  unfold assembleBundle at h
  simp only [hchk, hos, ↓reduceIte, Option.some.injEq] at h
  subst h
  exact ⟨rfl, rfl, rfl, o, hos, hcompat, rfl⟩

/-- Theorem 6: Every bare-metal, FPGA, GPU, or standalone target requires `os = none` and 0 OS libs. -/
theorem nonhosted_requires_os_none {t : TargetTriple} {b : LinkBundle}
    (hnh : isNonHosted t.kind = true) (h : assembleBundle t = some b) :
    t.os = none ∧ countBe b.modules = 1 ∧ countOs b.modules = 0 ∧
    b.modules = [.be t.isa] ∧ ∀ o, LibModule.os o ∉ b.modules := by
  have hval := assembleBundle_some_implies_valid h
  have hchk := (checkTarget_iff_ValidTarget t).mpr hval
  have hos : t.os = none := by
    rcases hval with ⟨_, _, hkind⟩
    cases hk : t.kind <;> simp [hk, isNonHosted] at hnh hkind
    all_goals exact hkind
  unfold assembleBundle at h
  simp only [hchk, hos, ↓reduceIte, Option.some.injEq] at h
  subst h
  refine ⟨hos, rfl, rfl, rfl, fun o hmem => ?_⟩
  simp at hmem

/-- Theorem 7: Exact biconditional between OS module cardinality and target kind. -/
theorem bundle_os_cardinality_biconditional {t : TargetTriple} {b : LinkBundle}
    (h : assembleBundle t = some b) :
    (countOs b.modules = 1 ↔ t.kind = .hosted) ∧
    (countOs b.modules = 0 ↔ isNonHosted t.kind = true) := by
  cases hk : t.kind with
  | hosted =>
    have ⟨_, hcos, _⟩ := hosted_exact_one_be_and_one_os hk h
    simp [hcos, isNonHosted]
  | bareMetal | hardwareFpga | hardwareGpu | standalone =>
    have hnh : isNonHosted t.kind = true := by simp [hk, isNonHosted]
    have ⟨_, _, hcos, _⟩ := nonhosted_requires_os_none hnh h
    simp [hcos, isNonHosted]

/-- Theorem 8: Product-space orthogonality — assembled bundles uniquely determine `(isa, os)`. -/
theorem assembleBundle_orthogonal_axes {t₁ t₂ : TargetTriple} {b : LinkBundle}
    (h₁ : assembleBundle t₁ = some b) (h₂ : assembleBundle t₂ = some b) :
    t₁.isa = t₂.isa ∧ t₁.os = t₂.os := by
  have hc₁ : checkTarget t₁ = true :=
    (checkTarget_iff_ValidTarget t₁).mpr (assembleBundle_some_implies_valid h₁)
  have hc₂ : checkTarget t₂ = true :=
    (checkTarget_iff_ValidTarget t₂).mpr (assembleBundle_some_implies_valid h₂)
  unfold assembleBundle at h₁ h₂
  simp only [hc₁, ↓reduceIte] at h₁
  simp only [hc₂, ↓reduceIte] at h₂
  cases ho₁ : t₁.os <;> cases ho₂ : t₂.os <;> simp [ho₁] at h₁ <;> simp [ho₂] at h₂
  · rw [← h₁] at h₂
    simp only [LinkBundle.mk.injEq, List.cons.injEq, LibModule.be.injEq, and_true] at h₂
    exact ⟨h₂.symm, rfl⟩
  · rw [← h₁] at h₂
    simp at h₂
  · rw [← h₁] at h₂
    simp at h₂
  · rw [← h₁] at h₂
    simp only [LinkBundle.mk.injEq, List.cons.injEq, LibModule.be.injEq,
      LibModule.os.injEq, and_true] at h₂
    exact ⟨h₂.1.symm, congrArg some h₂.2.symm⟩

/-! ## Part 4: Factorization Avoids `M * N` Duplication -/

/-- Artifact count under monolithic paired builds (`libzed_<isa>_<os>`). -/
def monolithicCount (M N : Nat) : Nat := M * N

/-- Artifact count under orthogonal factored builds (`libzed_be_<isa>` + `libzed_os_<os>`). -/
def factoredCount (M N : Nat) : Nat := M + N

/-- Theorem 9: Factorizing strictly avoids `M * N` duplication for all `M, N ≥ 3`. -/
theorem factorization_strictly_avoids_duplication (M N : Nat) (hM : M ≥ 3) (hN : N ≥ 3) :
    M + N < M * N := by
  have h1 : 3 * N ≤ M * N := Nat.mul_le_mul_right N hM
  have h2 : M * 3 ≤ M * N := Nat.mul_le_mul_left M hN
  omega

/-- Theorem 10: Exact duplication-avoidance margin `(M - 1) * (N - 1) - 1` and lower bound `≥ 3`. -/
theorem factorization_exact_savings (M N : Nat) (hM : M ≥ 3) (hN : N ≥ 3) :
    monolithicCount M N - factoredCount M N = (M - 1) * (N - 1) - 1 ∧
    monolithicCount M N - factoredCount M N ≥ 3 := by
  unfold monolithicCount factoredCount
  obtain ⟨m, rfl⟩ : ∃ m, M = m + 3 := ⟨M - 3, by omega⟩
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 3 := ⟨N - 3, by omega⟩
  have hmul1 : (m + 3) * (n + 3) = m * n + 3 * m + 3 * n + 9 := by
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  have hmul2 : (m + 3 - 1) * (n + 3 - 1) = m * n + 2 * m + 2 * n + 4 := by
    have hm : m + 3 - 1 = m + 2 := by omega
    have hn : n + 3 - 1 = n + 2 := by omega
    rw [hm, hn]
    simp only [Nat.add_mul, Nat.mul_add]
    omega
  constructor <;> omega

/-- Theorem 11: Adding a new ISA or OS grows factored libraries by +1 vs monolithic +N / +M. -/
theorem factorization_incremental_advantage (M N : Nat) (hM : M ≥ 2) (hN : N ≥ 2) :
    factoredCount (M + 1) N - factoredCount M N = 1 ∧
    monolithicCount (M + 1) N - monolithicCount M N = N ∧
    factoredCount M (N + 1) - factoredCount M N = 1 ∧
    monolithicCount M (N + 1) - monolithicCount M N = M ∧
    1 < N ∧ 1 < M := by
  unfold factoredCount monolithicCount
  have h1 : (M + 1) * N = M * N + N := by simp [Nat.add_mul]
  have h2 : M * (N + 1) = M * N + M := by simp [Nat.mul_add]
  omega

/-- Theorem 12: Concrete ZedPL v0.9.1 matrix reduction (hosted 4×5 and full 11×5). -/
theorem zedpl_matrix_strict_reduction :
    factoredCount 4 5 < monolithicCount 4 5 ∧
    monolithicCount 4 5 - factoredCount 4 5 = 11 ∧
    factoredCount 11 5 < monolithicCount 11 5 ∧
    monolithicCount 11 5 - factoredCount 11 5 = 39 := by
  decide

/-! ## Part 5: Counterexample & Fail-Closed Rejection Theorems -/

/-- Theorem 13: Any hosted target missing an OS library (`os = none`) is rejected. -/
theorem reject_hosted_missing_os (t : TargetTriple)
    (hk : t.kind = .hosted) (hos : t.os = none) :
    assembleBundle t = none := by
  rcases t with ⟨ver, k, isa, os⟩
  simp only at hk hos
  subst hk; subst hos
  unfold assembleBundle checkTarget
  by_cases hver : ver = ZABI_V1_MAJOR
  · subst hver
    cases hsup : isaSupportsKind isa .hosted <;> simp
  · simp [beq_false_of_ne hver]

/-- Theorem 14: Any bare-metal, FPGA, GPU, or standalone target with `os = some o` is rejected. -/
theorem reject_nonhosted_with_os (t : TargetTriple) (o : Os)
    (hnh : isNonHosted t.kind = true) (hos : t.os = some o) :
    assembleBundle t = none := by
  rcases t with ⟨ver, k, isa, os⟩
  simp only at hnh hos
  subst hos
  unfold assembleBundle checkTarget
  by_cases hver : ver = ZABI_V1_MAJOR
  · subst hver
    cases k <;> simp [isNonHosted] at hnh <;>
      cases hsup : isaSupportsKind isa _ <;> simp
  · simp [beq_false_of_ne hver]

/-- Theorem 15: Any incompatible `(isa, os)` pair on a hosted target is rejected. -/
theorem reject_incompatible_isa_os (t : TargetTriple) (o : Os)
    (hk : t.kind = .hosted) (hos : t.os = some o)
    (hbad : isaOsCompatible t.isa o = false) :
    assembleBundle t = none := by
  rcases t with ⟨ver, k, isa, os⟩
  simp only at hk hos hbad
  subst hk; subst hos
  unfold assembleBundle checkTarget
  by_cases hver : ver = ZABI_V1_MAJOR
  · subst hver
    cases hsup : isaSupportsKind isa .hosted <;> simp [hbad]
  · simp [beq_false_of_ne hver]

/-- Theorem 16: Any non-ZABI-v1 target version is rejected fail-closed. -/
theorem reject_wrong_zabi_version (t : TargetTriple)
    (hver : t.zabiMajor ≠ ZABI_V1_MAJOR) :
    assembleBundle t = none := by
  unfold assembleBundle checkTarget
  simp [beq_false_of_ne hver]

/-- Theorem 17: No assembled bundle can have missing ISA, duplicate ISA, or duplicate OS. -/
theorem reject_malformed_bundle_cardinality {t : TargetTriple} {b : LinkBundle}
    (h : assembleBundle t = some b) :
    countBe b.modules ≠ 0 ∧ countBe b.modules < 2 ∧ countOs b.modules < 2 := by
  cases hk : t.kind with
  | hosted =>
    have ⟨hbe, hos, _⟩ := hosted_exact_one_be_and_one_os hk h
    omega
  | bareMetal | hardwareFpga | hardwareGpu | standalone =>
    have hnh : isNonHosted t.kind = true := by simp [hk, isNonHosted]
    have ⟨_, hbe, hos, _⟩ := nonhosted_requires_os_none hnh h
    omega

/-- Theorem 18: Concrete counterexample refutations and positive witness checks. -/
theorem concrete_counterexamples_and_witnesses :
    -- Counterexample 1: hosted x86_64 missing OS library is rejected
    assembleBundle { zabiMajor := 1, kind := .hosted, isa := .x86_64, os := none } = none ∧
    -- Counterexample 2: bare-metal Cortex-M attaching Linux OS library is rejected
    assembleBundle
      { zabiMajor := 1, kind := .bareMetal, isa := .armCortexM, os := some .linux } = none ∧
    -- Counterexample 3: FPGA Kintex-7 attaching Linux OS library is rejected
    assembleBundle
      { zabiMajor := 1, kind := .hardwareFpga, isa := .fpgaKintex7, os := some .linux } = none ∧
    -- Counterexample 4: GPU PTX attaching Windows OS library is rejected
    assembleBundle
      { zabiMajor := 1, kind := .hardwareGpu, isa := .gpuPtx, os := some .windows } = none ∧
    -- Counterexample 5: standalone aarch64 attaching macOS OS library is rejected
    assembleBundle
      { zabiMajor := 1, kind := .standalone, isa := .aarch64, os := some .macos } = none ∧
    -- Counterexample 6: incompatible hosted pair wasm32 + linux is rejected
    assembleBundle
      { zabiMajor := 1, kind := .hosted, isa := .wasm32, os := some .linux } = none ∧
    -- Counterexample 7: ZABI v2 mismatch is rejected
    assembleBundle
      { zabiMajor := 2, kind := .hosted, isa := .x86_64, os := some .linux } = none ∧
    -- Positive witness 1: hosted aarch64 + macos binds exact 1 BE + 1 OS
    assembleBundle { zabiMajor := 1, kind := .hosted, isa := .aarch64, os := some .macos } =
      some { modules := [.be .aarch64, .os .macos] } ∧
    -- Positive witness 2: bare-metal Cortex-M binds exact 1 BE + 0 OS
    assembleBundle { zabiMajor := 1, kind := .bareMetal, isa := .armCortexM, os := none } =
      some { modules := [.be .armCortexM] } := by
  decide

end ZedVerify.BeOsOrthogonalityProof
