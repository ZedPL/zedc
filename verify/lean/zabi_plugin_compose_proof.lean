/-
  Zero-Trust Lean 4 Formal Verification (`w99_lean_10_zabi_plugin_compose`)
  Repository: ZedPL/zedc
  Module: verify/lean/zabi_plugin_compose_proof.lean

  Formal proof of `zedc-cross` ZABI v1 plugin composition determinism and
  capability confinement for ZedPL v0.9.1:
    Composing `libzed_be_<isa>` with `Option libzed_os_<os>` yields a unique,
    deterministic target compilation pipeline with strict capability confinement:
      1. Axis injectivity and cross-axis disjointness of `libzed_be_<isa>` and
         `libzed_os_<os>` plugin artifact names.
      2. Capability lattice (`CapSet`) with separate backend-codegen and
         OS-intrinsic privilege ceilings and an unconditional `hostEscape = false`
         confinement invariant.
      3. Functional composition (`composePlugins`) and declarative relational
         specification (`ValidComposition`) with exact equivalence, determinism,
         and pipeline uniqueness.
      4. Strict capability confinement: composed pipelines never escalate beyond
         `targetCapCeiling spec`, backend plugins carry zero OS capabilities, OS
         plugins carry zero backend codegen capabilities, and non-hosted targets
         (bare-metal, FPGA, GPU, standalone) carry zero OS capabilities and zero
         OS bridge stages.
      5. Canonical pipeline stage structure for hosted (5 stages, 1 OS bridge)
         and non-hosted (4 stages, 0 OS bridges) targets, plus spec injectivity.
      6. Registry-order invariance: resolving and composing unique plugins from
         a `zedc-cross` plugin registry is invariant to plugin load order.
      7. Fail-closed rejection theorems and concrete counterexamples covering
         host-escape attempts, cross-axis capability smuggling, non-hosted OS
         attachment, ZABI major version mismatch, incompatible `(isa, os)` pairs,
         and duplicate registry entries.
      8. Zero-trust kernel axiom audits (`#guard_msgs in #print axioms`).

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/zabi_plugin_compose_proof.lean
-/

namespace ZedVerify.ZabiPluginComposeProof

/-! ## Part 1: ZABI v1 Axes, Artifact Naming & Target Compatibility -/

/-- Canonical ZABI v1 major version constant. -/
abbrev ZABI_V1_MAJOR : Nat := 1

/-- Modular ISA backend plugin axis (`libzed_be_<isa>`). -/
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

/-- Modular OS-intrinsic plugin axis (`libzed_os_<os>`). -/
inductive Os where
  | linux
  | macos
  | windows
  | freebsd
  | wasip1
  deriving DecidableEq, Repr

/-- Target execution environment class separating hosted from non-hosted targets. -/
inductive TargetKind where
  | hosted
  | bareMetal
  | hardwareFpga
  | hardwareGpu
  | standalone
  deriving DecidableEq, Repr

/-- True iff the target kind requires `Option.none` on the OS plugin axis. -/
def isNonHosted : TargetKind → Bool
  | .hosted => false
  | .bareMetal | .hardwareFpga | .hardwareGpu | .standalone => true

/-- Canonical `libzed_be_<isa>` plugin artifact stem. -/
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

/-- Canonical `libzed_os_<os>` plugin artifact stem. -/
def osArtifactName : Os → String
  | .linux   => "libzed_os_linux"
  | .macos   => "libzed_os_macos"
  | .windows => "libzed_os_windows"
  | .freebsd => "libzed_os_freebsd"
  | .wasip1  => "libzed_os_wasip1"

/-- Whether an ISA backend supports a given execution environment kind. -/
def isaSupportsKind (isa : Isa) (k : TargetKind) : Bool :=
  match isa, k with
  | .x86_64, .hosted | .x86_64, .standalone => true
  | .aarch64, .hosted | .aarch64, .standalone => true
  | .riscv64, .hosted | .riscv64, .standalone => true
  | .wasm32, .hosted | .wasm32, .standalone => true
  | .armCortexM, .bareMetal => true
  | .avr8, .bareMetal => true
  | .xtensa, .bareMetal => true
  | .fpgaKintex7, .hardwareFpga => true
  | .gpuPtx, .hardwareGpu => true
  | .gpuSpirv, .hardwareGpu => true
  | .gpuMetalAir, .hardwareGpu => true
  | _, _ => false

/-- Valid hosted `(Isa, Os)` pairs supported by `zedc-cross`. -/
def isaOsCompatible (isa : Isa) (os : Os) : Bool :=
  match isa, os with
  | .x86_64, .linux | .x86_64, .macos | .x86_64, .windows | .x86_64, .freebsd => true
  | .aarch64, .linux | .aarch64, .macos | .aarch64, .windows | .aarch64, .freebsd => true
  | .riscv64, .linux | .riscv64, .freebsd => true
  | .wasm32, .wasip1 => true
  | _, _ => false

/-- Theorem 1: `libzed_be_<isa>` artifact naming is injective. -/
theorem beArtifactName_injective {a b : Isa} (h : beArtifactName a = beArtifactName b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | simp [beArtifactName] at h

/-- Theorem 2: `libzed_os_<os>` artifact naming is injective. -/
theorem osArtifactName_injective {a b : Os} (h : osArtifactName a = osArtifactName b) :
    a = b := by
  cases a <;> cases b <;> first | rfl | simp [osArtifactName] at h

/-- Theorem 3: `libzed_be_<isa>` and `libzed_os_<os>` artifact namespaces are disjoint. -/
theorem be_os_artifact_names_disjoint (i : Isa) (o : Os) :
    beArtifactName i ≠ osArtifactName o := by
  cases i <;> cases o <;> simp [beArtifactName, osArtifactName]

/-! ## Part 2: Capability Confinement Lattice -/

/-- Fine-grained capability profile for `zedc-cross` plugins and target pipelines.
    Backend codegen capabilities (`be*`) and OS-intrinsic capabilities (`os*`) are
    strictly separated, and `hostEscape` represents unauthorized host-side access
    that is unconditionally forbidden in confined pipelines. -/
structure CapSet where
  beIrLower   : Bool
  beCodeEmit  : Bool
  beObjFormat : Bool
  osSyscall   : Bool
  osFs        : Bool
  osNet       : Bool
  osProc      : Bool
  hostEscape  : Bool
  deriving DecidableEq, Repr

/-- Empty capability set (no capabilities granted). -/
def CapSet.empty : CapSet :=
  { beIrLower := false, beCodeEmit := false, beObjFormat := false,
    osSyscall := false, osFs := false, osNet := false, osProc := false,
    hostEscape := false }

/-- Pointwise capability union. -/
def CapSet.union (a b : CapSet) : CapSet :=
  { beIrLower   := a.beIrLower   || b.beIrLower
  , beCodeEmit  := a.beCodeEmit  || b.beCodeEmit
  , beObjFormat := a.beObjFormat || b.beObjFormat
  , osSyscall   := a.osSyscall   || b.osSyscall
  , osFs        := a.osFs        || b.osFs
  , osNet       := a.osNet       || b.osNet
  , osProc      := a.osProc      || b.osProc
  , hostEscape  := a.hostEscape  || b.hostEscape }

/-- Pointwise capability intersection (attenuation / confinement). -/
def CapSet.inter (a b : CapSet) : CapSet :=
  { beIrLower   := a.beIrLower   && b.beIrLower
  , beCodeEmit  := a.beCodeEmit  && b.beCodeEmit
  , beObjFormat := a.beObjFormat && b.beObjFormat
  , osSyscall   := a.osSyscall   && b.osSyscall
  , osFs        := a.osFs        && b.osFs
  , osNet       := a.osNet       && b.osNet
  , osProc      := a.osProc      && b.osProc
  , hostEscape  := a.hostEscape  && b.hostEscape }

/-- Pointwise Boolean implication (`a ⊆ b`). -/
def boolLe (a b : Bool) : Bool := (!a) || b

/-- Decidable capability inclusion (`a ⊆ b`). -/
def CapSet.subset (a b : CapSet) : Bool :=
  boolLe a.beIrLower   b.beIrLower   &&
  boolLe a.beCodeEmit  b.beCodeEmit  &&
  boolLe a.beObjFormat b.beObjFormat &&
  boolLe a.osSyscall   b.osSyscall   &&
  boolLe a.osFs        b.osFs        &&
  boolLe a.osNet       b.osNet       &&
  boolLe a.osProc      b.osProc      &&
  boolLe a.hostEscape  b.hostEscape

/-- True iff no OS-intrinsic capability is present. -/
def CapSet.isOsFree (c : CapSet) : Bool :=
  !c.osSyscall && !c.osFs && !c.osNet && !c.osProc

/-- True iff no backend-codegen capability is present. -/
def CapSet.isBeFree (c : CapSet) : Bool :=
  !c.beIrLower && !c.beCodeEmit && !c.beObjFormat

/-- Maximum capabilities permitted for a `libzed_be_<isa>` backend plugin. -/
def beCapCeiling : Isa → CapSet
  | .fpgaKintex7 | .gpuPtx | .gpuSpirv | .gpuMetalAir =>
    { beIrLower := true, beCodeEmit := true, beObjFormat := true,
      osSyscall := false, osFs := false, osNet := false, osProc := false,
      hostEscape := false }
  | .x86_64 | .aarch64 | .riscv64 | .wasm32 | .armCortexM | .avr8 | .xtensa =>
    { beIrLower := true, beCodeEmit := true, beObjFormat := true,
      osSyscall := false, osFs := false, osNet := false, osProc := false,
      hostEscape := false }

/-- Maximum capabilities permitted for a `libzed_os_<os>` OS-intrinsic plugin.
    Note: `wasip1` is sandboxed and has no raw `osProc` spawn capability. -/
def osCapCeiling : Os → CapSet
  | .linux | .macos | .windows | .freebsd =>
    { beIrLower := false, beCodeEmit := false, beObjFormat := false,
      osSyscall := true, osFs := true, osNet := true, osProc := true,
      hostEscape := false }
  | .wasip1 =>
    { beIrLower := false, beCodeEmit := false, beObjFormat := false,
      osSyscall := true, osFs := true, osNet := true, osProc := false,
      hostEscape := false }

/-- Target specification for `zedc-cross` plugin composition. -/
structure TargetSpec where
  kind : TargetKind
  isa  : Isa
  os   : Option Os
  deriving DecidableEq, Repr

/-- Maximum confined capability ceiling for a target specification. -/
def targetCapCeiling (spec : TargetSpec) : CapSet :=
  match spec.kind, spec.os with
  | .hosted, some o => CapSet.union (beCapCeiling spec.isa) (osCapCeiling o)
  | _, _            => beCapCeiling spec.isa

private theorem boolLe_inter_self {a b : Bool} (h : boolLe a b = true) :
    (a && b) = a := by
  cases a <;> cases b <;> simp [boolLe] at h ⊢

private theorem boolLe_union {a b c d : Bool}
    (h1 : boolLe a c = true) (h2 : boolLe b d = true) :
    boolLe (a || b) (c || d) = true := by
  cases a <;> cases b <;> cases c <;> cases d <;> simp [boolLe] at h1 h2 ⊢

/-- Lemma: If `a ⊆ b`, then attenuating `a` by `b` is exact (`a ∩ b = a`). -/
theorem capSet_inter_eq_left_of_subset {a b : CapSet} (h : CapSet.subset a b = true) :
    CapSet.inter a b = a := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  simp only [CapSet.subset, Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩, h6⟩, h7⟩, h8⟩ := h
  simp only [CapSet.inter,
    boolLe_inter_self h1, boolLe_inter_self h2, boolLe_inter_self h3,
    boolLe_inter_self h4, boolLe_inter_self h5, boolLe_inter_self h6,
    boolLe_inter_self h7, boolLe_inter_self h8]

/-- Lemma: Capability inclusion is preserved under union. -/
theorem capSet_subset_union_mono {a b c d : CapSet}
    (h1 : CapSet.subset a c = true) (h2 : CapSet.subset b d = true) :
    CapSet.subset (CapSet.union a b) (CapSet.union c d) = true := by
  rcases a with ⟨a1, a2, a3, a4, a5, a6, a7, a8⟩
  rcases b with ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  rcases c with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  rcases d with ⟨d1, d2, d3, d4, d5, d6, d7, d8⟩
  simp only [CapSet.subset, Bool.and_eq_true] at h1 h2 ⊢
  obtain ⟨⟨⟨⟨⟨⟨⟨ha1, ha2⟩, ha3⟩, ha4⟩, ha5⟩, ha6⟩, ha7⟩, ha8⟩ := h1
  obtain ⟨⟨⟨⟨⟨⟨⟨hb1, hb2⟩, hb3⟩, hb4⟩, hb5⟩, hb6⟩, hb7⟩, hb8⟩ := h2
  exact ⟨⟨⟨⟨⟨⟨⟨boolLe_union ha1 hb1, boolLe_union ha2 hb2⟩, boolLe_union ha3 hb3⟩,
    boolLe_union ha4 hb4⟩, boolLe_union ha5 hb5⟩, boolLe_union ha6 hb6⟩,
    boolLe_union ha7 hb7⟩, boolLe_union ha8 hb8⟩

/-- Lemma: Every `beCapCeiling` has `isOsFree = true` and `hostEscape = false`. -/
theorem beCapCeiling_osFree_and_confined (isa : Isa) :
    (beCapCeiling isa).isOsFree = true ∧ (beCapCeiling isa).hostEscape = false := by
  cases isa <;> decide

/-- Lemma: Every `osCapCeiling` has `isBeFree = true` and `hostEscape = false`. -/
theorem osCapCeiling_beFree_and_confined (os : Os) :
    (osCapCeiling os).isBeFree = true ∧ (osCapCeiling os).hostEscape = false := by
  cases os <;> decide

/-- Lemma: Any capability set within `beCapCeiling isa` has zero OS capabilities
    and zero host escape. -/
theorem subset_beCapCeiling_osFree {c : CapSet} {isa : Isa}
    (h : CapSet.subset c (beCapCeiling isa) = true) :
    c.isOsFree = true ∧ c.hostEscape = false := by
  rcases c with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  cases isa <;>
    simp only [CapSet.subset, beCapCeiling, boolLe, Bool.and_eq_true] at h <;>
    cases c4 <;> cases c5 <;> cases c6 <;> cases c7 <;> cases c8 <;>
    simp [CapSet.isOsFree] at h ⊢

/-- Lemma: Any capability set within `osCapCeiling os` has zero backend capabilities
    and zero host escape. -/
theorem subset_osCapCeiling_beFree {c : CapSet} {os : Os}
    (h : CapSet.subset c (osCapCeiling os) = true) :
    c.isBeFree = true ∧ c.hostEscape = false := by
  rcases c with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  cases os <;>
    simp only [CapSet.subset, osCapCeiling, boolLe, Bool.and_eq_true] at h <;>
    cases c1 <;> cases c2 <;> cases c3 <;> cases c8 <;>
    simp [CapSet.isBeFree] at h ⊢

/-- Lemma: Right identity of `CapSet.empty` under `CapSet.union`. -/
theorem capSet_union_empty_right (c : CapSet) :
    CapSet.union c CapSet.empty = c := by
  rcases c with ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩
  simp [CapSet.union, CapSet.empty]

/-! ## Part 3: ZABI v1 Plugin Descriptors & Target Pipeline Model -/

/-- Loaded `libzed_be_<isa>` backend plugin descriptor. -/
structure BePlugin where
  zabiMajor    : Nat
  isa          : Isa
  artifact     : String
  abiHash      : Nat
  declaredCaps : CapSet
  emitStageId  : Nat
  deriving DecidableEq, Repr

/-- Loaded `libzed_os_<os>` OS-intrinsic plugin descriptor. -/
structure OsPlugin where
  zabiMajor      : Nat
  os             : Os
  artifact       : String
  abiHash        : Nat
  declaredCaps   : CapSet
  runtimeStageId : Nat
  deriving DecidableEq, Repr

/-- Deterministic stage within a composed `zedc-cross` compilation pipeline. -/
inductive PipelineStage where
  | frontendZir
  | beLower (isa : Isa) (stageId : Nat)
  | osIntrinsicBridge (os : Os) (stageId : Nat)
  | beEmit (isa : Isa) (artifact : String)
  | linkPackage (isa : Isa) (os : Option Os)
  deriving DecidableEq, Repr

/-- Composed, capability-confined target pipeline produced by `zedc-cross`. -/
structure TargetPipeline where
  spec           : TargetSpec
  beArtifact     : String
  osArtifact     : Option String
  stages         : List PipelineStage
  effectiveCaps  : CapSet
  pipelineDigest : Nat
  deriving DecidableEq, Repr

/-- Fail-closed composition and registry resolution error codes. -/
inductive ComposeErr where
  | errZabiVersionMismatch
  | errArtifactNameMismatch
  | errIsaMismatch
  | errOsMismatch
  | errUnsupportedTargetKind
  | errMissingOsForHosted
  | errForbiddenOsForNonHosted
  | errIncompatibleIsaOs
  | errBeCapabilityViolation
  | errOsCapabilityViolation
  | errHostEscapeForbidden
  | errPluginNotFound
  | errDuplicatePlugin
  deriving DecidableEq, Repr

/-- Deterministic composition digest mixing ZABI version, backend ABI hash,
    and optional OS ABI hash. -/
def computePipelineDigest (beHash : Nat) (osHash : Option Nat) : Nat :=
  match osHash with
  | none   => ZABI_V1_MAJOR * 65537 + beHash * 257
  | some h => ZABI_V1_MAJOR * 65537 + beHash * 257 + h * 17 + 1

/-- Count how many `osIntrinsicBridge` stages appear in a pipeline stage list. -/
def countOsBridgeStages : List PipelineStage → Nat
  | [] => 0
  | .osIntrinsicBridge _ _ :: rest => 1 + countOsBridgeStages rest
  | _ :: rest => countOsBridgeStages rest

/-- Count how many `beLower` stages appear in a pipeline stage list. -/
def countBeLowerStages : List PipelineStage → Nat
  | [] => 0
  | .beLower _ _ :: rest => 1 + countBeLowerStages rest
  | _ :: rest => countBeLowerStages rest

/-- Count how many `beEmit` stages appear in a pipeline stage list. -/
def countBeEmitStages : List PipelineStage → Nat
  | [] => 0
  | .beEmit _ _ :: rest => 1 + countBeEmitStages rest
  | _ :: rest => countBeEmitStages rest

/-- Executable fail-closed `zedc-cross` plugin composer:
    composes `libzed_be_<isa>` with `Option libzed_os_<os>` for `spec`. -/
def composePlugins (spec : TargetSpec) (be : BePlugin) (osOpt : Option OsPlugin) :
    Except ComposeErr TargetPipeline :=
  if be.zabiMajor != ZABI_V1_MAJOR then
    .error .errZabiVersionMismatch
  else if be.isa != spec.isa then
    .error .errIsaMismatch
  else if be.artifact != beArtifactName spec.isa then
    .error .errArtifactNameMismatch
  else if !isaSupportsKind spec.isa spec.kind then
    .error .errUnsupportedTargetKind
  else if be.declaredCaps.hostEscape then
    .error .errHostEscapeForbidden
  else if !CapSet.subset be.declaredCaps (beCapCeiling spec.isa) then
    .error .errBeCapabilityViolation
  else
    match spec.kind with
    | .hosted =>
      match spec.os, osOpt with
      | none, _ | _, none =>
        .error .errMissingOsForHosted
      | some expectedOs, some osPlug =>
        if osPlug.zabiMajor != ZABI_V1_MAJOR then
          .error .errZabiVersionMismatch
        else if osPlug.os != expectedOs then
          .error .errOsMismatch
        else if osPlug.artifact != osArtifactName expectedOs then
          .error .errArtifactNameMismatch
        else if !isaOsCompatible spec.isa expectedOs then
          .error .errIncompatibleIsaOs
        else if osPlug.declaredCaps.hostEscape then
          .error .errHostEscapeForbidden
        else if !CapSet.subset osPlug.declaredCaps (osCapCeiling expectedOs) then
          .error .errOsCapabilityViolation
        else
          let combined := CapSet.union be.declaredCaps osPlug.declaredCaps
          let confined := CapSet.inter combined (targetCapCeiling spec)
          .ok
            { spec := spec
            , beArtifact := beArtifactName spec.isa
            , osArtifact := some (osArtifactName expectedOs)
            , stages :=
                [ .frontendZir
                , .beLower spec.isa be.emitStageId
                , .osIntrinsicBridge expectedOs osPlug.runtimeStageId
                , .beEmit spec.isa (beArtifactName spec.isa)
                , .linkPackage spec.isa (some expectedOs)
                ]
            , effectiveCaps := confined
            , pipelineDigest := computePipelineDigest be.abiHash (some osPlug.abiHash)
            }
    | .bareMetal | .hardwareFpga | .hardwareGpu | .standalone =>
      match spec.os, osOpt with
      | none, none =>
        let confined := CapSet.inter be.declaredCaps (targetCapCeiling spec)
        .ok
          { spec := spec
          , beArtifact := beArtifactName spec.isa
          , osArtifact := none
          , stages :=
              [ .frontendZir
              , .beLower spec.isa be.emitStageId
              , .beEmit spec.isa (beArtifactName spec.isa)
              , .linkPackage spec.isa none
              ]
          , effectiveCaps := confined
          , pipelineDigest := computePipelineDigest be.abiHash none
          }
      | _, _ =>
        .error .errForbiddenOsForNonHosted

/-- Declarative relational specification of valid `zedc-cross` plugin composition. -/
inductive ValidComposition (spec : TargetSpec) (be : BePlugin) :
    Option OsPlugin → TargetPipeline → Prop where
  | hosted
      (osPlug : OsPlugin) (expectedOs : Os)
      (hKind : spec.kind = .hosted)
      (hSpecOs : spec.os = some expectedOs)
      (hBeVer : be.zabiMajor = ZABI_V1_MAJOR)
      (hBeIsa : be.isa = spec.isa)
      (hBeArt : be.artifact = beArtifactName spec.isa)
      (hSup : isaSupportsKind spec.isa .hosted = true)
      (hBeNoEsc : be.declaredCaps.hostEscape = false)
      (hBeCap : CapSet.subset be.declaredCaps (beCapCeiling spec.isa) = true)
      (hOsVer : osPlug.zabiMajor = ZABI_V1_MAJOR)
      (hOsMatch : osPlug.os = expectedOs)
      (hOsArt : osPlug.artifact = osArtifactName expectedOs)
      (hCompat : isaOsCompatible spec.isa expectedOs = true)
      (hOsNoEsc : osPlug.declaredCaps.hostEscape = false)
      (hOsCap : CapSet.subset osPlug.declaredCaps (osCapCeiling expectedOs) = true) :
      ValidComposition spec be (some osPlug)
        { spec := spec
        , beArtifact := beArtifactName spec.isa
        , osArtifact := some (osArtifactName expectedOs)
        , stages :=
            [ .frontendZir
            , .beLower spec.isa be.emitStageId
            , .osIntrinsicBridge expectedOs osPlug.runtimeStageId
            , .beEmit spec.isa (beArtifactName spec.isa)
            , .linkPackage spec.isa (some expectedOs)
            ]
        , effectiveCaps :=
            CapSet.inter (CapSet.union be.declaredCaps osPlug.declaredCaps) (targetCapCeiling spec)
        , pipelineDigest := computePipelineDigest be.abiHash (some osPlug.abiHash)
        }
  | nonHosted
      (hNonHosted : isNonHosted spec.kind = true)
      (hSpecOs : spec.os = none)
      (hBeVer : be.zabiMajor = ZABI_V1_MAJOR)
      (hBeIsa : be.isa = spec.isa)
      (hBeArt : be.artifact = beArtifactName spec.isa)
      (hSup : isaSupportsKind spec.isa spec.kind = true)
      (hBeNoEsc : be.declaredCaps.hostEscape = false)
      (hBeCap : CapSet.subset be.declaredCaps (beCapCeiling spec.isa) = true) :
      ValidComposition spec be none
        { spec := spec
        , beArtifact := beArtifactName spec.isa
        , osArtifact := none
        , stages :=
            [ .frontendZir
            , .beLower spec.isa be.emitStageId
            , .beEmit spec.isa (beArtifactName spec.isa)
            , .linkPackage spec.isa none
            ]
        , effectiveCaps := CapSet.inter be.declaredCaps (targetCapCeiling spec)
        , pipelineDigest := computePipelineDigest be.abiHash none
        }

/-! ## Part 4: Determinism, Soundness, Completeness & Uniqueness Theorems -/

/-- Theorem 4: Functional determinism of `composePlugins`. -/
theorem composePlugins_deterministic
    {spec : TargetSpec} {be : BePlugin} {osOpt : Option OsPlugin}
    {p1 p2 : TargetPipeline}
    (h1 : composePlugins spec be osOpt = .ok p1)
    (h2 : composePlugins spec be osOpt = .ok p2) :
    p1 = p2 := by
  rw [h1] at h2
  injection h2

/-- Theorem 5: Soundness and completeness — `composePlugins spec be osOpt = .ok pipe`
    holds if and only if `ValidComposition spec be osOpt pipe`. -/
theorem validComposition_iff_composePlugins
    (spec : TargetSpec) (be : BePlugin) (osOpt : Option OsPlugin) (pipe : TargetPipeline) :
    ValidComposition spec be osOpt pipe ↔ composePlugins spec be osOpt = .ok pipe := by
  constructor
  · intro h
    cases h with
    | hosted osPlug expectedOs hKind hSpecOs hBeVer hBeIsa hBeArt hSup hBeNoEsc
        hBeCap hOsVer hOsMatch hOsArt hCompat hOsNoEsc hOsCap =>
      unfold composePlugins
      simp [hKind, hSpecOs, hBeVer, hBeIsa, hBeArt, hSup, hBeNoEsc, hBeCap,
            hOsVer, hOsMatch, hOsArt, hCompat, hOsNoEsc, hOsCap]
    | nonHosted hNonHosted hSpecOs hBeVer hBeIsa hBeArt hSup hBeNoEsc hBeCap =>
      cases hk : spec.kind with
      | hosted => simp [hk, isNonHosted] at hNonHosted
      | bareMetal | hardwareFpga | hardwareGpu | standalone =>
        rw [hk] at hSup
        unfold composePlugins
        simp [hk, hSpecOs, hBeVer, hBeIsa, hBeArt, hSup, hBeNoEsc, hBeCap]
  · intro h
    unfold composePlugins at h
    by_cases hBeVer : be.zabiMajor = ZABI_V1_MAJOR
    · by_cases hBeIsa : be.isa = spec.isa
      · by_cases hBeArt : be.artifact = beArtifactName spec.isa
        · by_cases hSup : isaSupportsKind spec.isa spec.kind = true
          · by_cases hBeEsc : be.declaredCaps.hostEscape = false
            · by_cases hBeCap : CapSet.subset be.declaredCaps (beCapCeiling spec.isa) = true
              · rcases spec with ⟨k, isa, os⟩
                simp only at hBeIsa hBeArt hSup hBeCap h
                cases k with
                | hosted =>
                  cases os with
                  | none =>
                    simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap] at h
                  | some expectedOs =>
                    cases osOpt with
                    | none =>
                      simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap] at h
                    | some osPlug =>
                      by_cases hOsVer : osPlug.zabiMajor = ZABI_V1_MAJOR
                      · by_cases hOsMatch : osPlug.os = expectedOs
                        · by_cases hOsArt : osPlug.artifact = osArtifactName expectedOs
                          · by_cases hCompat : isaOsCompatible isa expectedOs = true
                            · by_cases hOsEsc : osPlug.declaredCaps.hostEscape = false
                              · by_cases hOsCap :
                                    CapSet.subset osPlug.declaredCaps (osCapCeiling expectedOs) = true
                                · simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap,
                                        hOsVer, hOsMatch, hOsArt, hCompat, hOsEsc, hOsCap] at h
                                  subst h
                                  exact ValidComposition.hosted
                                    osPlug expectedOs rfl rfl hBeVer hBeIsa hBeArt hSup
                                    hBeEsc hBeCap hOsVer hOsMatch hOsArt hCompat hOsEsc hOsCap
                                · simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap,
                                        hOsVer, hOsMatch, hOsArt, hCompat, hOsEsc, hOsCap] at h
                              · have hOsEscT : osPlug.declaredCaps.hostEscape = true := by
                                  cases h0 : osPlug.declaredCaps.hostEscape <;> simp_all
                                simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap,
                                      hOsVer, hOsMatch, hOsArt, hCompat, hOsEscT] at h
                            · simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap,
                                    hOsVer, hOsMatch, hOsArt, hCompat] at h
                          · simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap,
                                  hOsVer, hOsMatch, hOsArt] at h
                        · simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap,
                                hOsVer, hOsMatch] at h
                      · simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap, hOsVer] at h
                | bareMetal | hardwareFpga | hardwareGpu | standalone =>
                  cases os with
                  | some _ =>
                    simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap] at h
                  | none =>
                    cases osOpt with
                    | some _ =>
                      simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap] at h
                    | none =>
                      simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap] at h
                      subst h
                      exact ValidComposition.nonHosted
                        rfl rfl hBeVer hBeIsa hBeArt hSup hBeEsc hBeCap
              · simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEsc, hBeCap] at h
            · have hBeEscT : be.declaredCaps.hostEscape = true := by
                cases h0 : be.declaredCaps.hostEscape <;> simp_all
              simp [hBeVer, hBeIsa, hBeArt, hSup, hBeEscT] at h
          · simp [hBeVer, hBeIsa, hBeArt, hSup] at h
        · simp [hBeVer, hBeIsa, hBeArt] at h
      · simp [hBeVer, hBeIsa] at h
    · simp [hBeVer] at h

/-- Theorem 6: Relational uniqueness — any two valid compositions of the same
    `(spec, be, osOpt)` yield the exact same `TargetPipeline`. -/
theorem validComposition_unique
    {spec : TargetSpec} {be : BePlugin} {osOpt : Option OsPlugin}
    {p1 p2 : TargetPipeline}
    (h1 : ValidComposition spec be osOpt p1)
    (h2 : ValidComposition spec be osOpt p2) :
    p1 = p2 := by
  have hc1 := (validComposition_iff_composePlugins spec be osOpt p1).mp h1
  have hc2 := (validComposition_iff_composePlugins spec be osOpt p2).mp h2
  exact composePlugins_deterministic hc1 hc2

/-! ## Part 5: Capability Confinement & Privilege Separation Theorems -/

/-- Theorem 7: Capability confinement — every composed pipeline's effective
    capabilities are strictly contained in `targetCapCeiling spec`, forbid
    `hostEscape`, and equal the exact union of declared plugin capabilities
    (no silent escalation). -/
theorem compose_capability_confinement
    {spec : TargetSpec} {be : BePlugin} {osOpt : Option OsPlugin} {pipe : TargetPipeline}
    (h : composePlugins spec be osOpt = .ok pipe) :
    CapSet.subset pipe.effectiveCaps (targetCapCeiling spec) = true ∧
    pipe.effectiveCaps.hostEscape = false ∧
    pipe.effectiveCaps =
      CapSet.union be.declaredCaps ((osOpt.map (·.declaredCaps)).getD CapSet.empty) := by
  have hv := (validComposition_iff_composePlugins spec be osOpt pipe).mpr h
  cases hv with
  | hosted osPlug expectedOs hKind hSpecOs _ _ _ _ hBeNoEsc hBeCap _ _ _ _ hOsNoEsc hOsCap =>
    have hCeil : targetCapCeiling spec = CapSet.union (beCapCeiling spec.isa) (osCapCeiling expectedOs) := by
      simp [targetCapCeiling, hKind, hSpecOs]
    have hSub : CapSet.subset (CapSet.union be.declaredCaps osPlug.declaredCaps)
        (targetCapCeiling spec) = true := by
      rw [hCeil]
      exact capSet_subset_union_mono hBeCap hOsCap
    have hExact : CapSet.inter (CapSet.union be.declaredCaps osPlug.declaredCaps)
        (targetCapCeiling spec) = CapSet.union be.declaredCaps osPlug.declaredCaps :=
      capSet_inter_eq_left_of_subset hSub
    refine ⟨?_, ?_, ?_⟩
    · simp only [hExact]
      exact hSub
    · rw [hExact]
      simp only [CapSet.union, hBeNoEsc, hOsNoEsc, Bool.or_false]
    · simp only [hExact, Option.map_some, Option.getD_some]
  | nonHosted hNonHosted _ _ _ _ _ hBeNoEsc hBeCap =>
    have hCeil : targetCapCeiling spec = beCapCeiling spec.isa := by
      cases hk : spec.kind <;> simp [hk, isNonHosted, targetCapCeiling] at hNonHosted ⊢
    have hSub : CapSet.subset be.declaredCaps (targetCapCeiling spec) = true := by
      rw [hCeil]
      exact hBeCap
    have hExact : CapSet.inter be.declaredCaps (targetCapCeiling spec) = be.declaredCaps :=
      capSet_inter_eq_left_of_subset hSub
    refine ⟨?_, ?_, ?_⟩
    · simp only [hExact]
      exact hSub
    · simp only [hExact, hBeNoEsc]
    · simp only [hExact, Option.map_none, Option.getD_none, capSet_union_empty_right]

/-- Theorem 8: Strict cross-axis privilege separation — in any valid composition,
    the backend plugin holds zero OS capabilities and any attached OS plugin holds
    zero backend-codegen capabilities. -/
theorem be_os_capability_separation
    {spec : TargetSpec} {be : BePlugin} {osOpt : Option OsPlugin} {pipe : TargetPipeline}
    (h : composePlugins spec be osOpt = .ok pipe) :
    be.declaredCaps.isOsFree = true ∧
    (∀ osPlug, osOpt = some osPlug → osPlug.declaredCaps.isBeFree = true) := by
  have hv := (validComposition_iff_composePlugins spec be osOpt pipe).mpr h
  cases hv with
  | hosted osPlug _ _ _ _ _ _ _ _ hBeCap _ _ _ _ _ hOsCap =>
    refine ⟨(subset_beCapCeiling_osFree hBeCap).1, ?_⟩
    intro op hop
    injection hop with heq
    subst heq
    exact (subset_osCapCeiling_beFree hOsCap).1
  | nonHosted _ _ _ _ _ _ _ hBeCap =>
    refine ⟨(subset_beCapCeiling_osFree hBeCap).1, ?_⟩
    intro _ hop
    cases hop

/-- Theorem 9: Non-hosted capability & stage confinement — every bare-metal, FPGA,
    GPU, or standalone pipeline has zero OS capabilities, `osArtifact = none`,
    exactly 4 canonical stages, and 0 OS-intrinsic bridge stages. -/
theorem nonhosted_pipeline_confinement
    {spec : TargetSpec} {be : BePlugin} {osOpt : Option OsPlugin} {pipe : TargetPipeline}
    (hnh : isNonHosted spec.kind = true)
    (h : composePlugins spec be osOpt = .ok pipe) :
    pipe.osArtifact = none ∧
    pipe.effectiveCaps.isOsFree = true ∧
    pipe.stages.length = 4 ∧
    countBeLowerStages pipe.stages = 1 ∧
    countOsBridgeStages pipe.stages = 0 ∧
    countBeEmitStages pipe.stages = 1 := by
  have hv := (validComposition_iff_composePlugins spec be osOpt pipe).mpr h
  cases hv with
  | hosted _ _ hKind =>
    simp [hKind, isNonHosted] at hnh
  | nonHosted _ _ _ _ _ _ _ hBeCap =>
    have hCeil : targetCapCeiling spec = beCapCeiling spec.isa := by
      cases hk : spec.kind <;> simp [hk, isNonHosted, targetCapCeiling] at hnh ⊢
    have hExact : CapSet.inter be.declaredCaps (targetCapCeiling spec) = be.declaredCaps := by
      rw [hCeil]
      exact capSet_inter_eq_left_of_subset hBeCap
    refine ⟨rfl, ?_, rfl, rfl, rfl, rfl⟩
    simp only [hExact]
    exact (subset_beCapCeiling_osFree hBeCap).1

/-- Theorem 10: Hosted canonical pipeline shape — every hosted pipeline binds
    exact canonical `libzed_be_<isa>` and `libzed_os_<os>` artifacts, has 5 stages
    with exact stage multiplicities `(1 beLower, 1 osIntrinsicBridge, 1 beEmit)`,
    and preserves `beArtifact ≠ osArtifact`. -/
theorem hosted_pipeline_canonical_shape
    {spec : TargetSpec} {be : BePlugin} {osOpt : Option OsPlugin} {pipe : TargetPipeline}
    (hk : spec.kind = .hosted)
    (h : composePlugins spec be osOpt = .ok pipe) :
    ∃ o : Os,
      spec.os = some o ∧
      pipe.beArtifact = beArtifactName spec.isa ∧
      pipe.osArtifact = some (osArtifactName o) ∧
      beArtifactName spec.isa ≠ osArtifactName o ∧
      pipe.stages.length = 5 ∧
      countBeLowerStages pipe.stages = 1 ∧
      countOsBridgeStages pipe.stages = 1 ∧
      countBeEmitStages pipe.stages = 1 := by
  have hv := (validComposition_iff_composePlugins spec be osOpt pipe).mpr h
  cases hv with
  | hosted _ expectedOs _ hSpecOs _ _ _ _ _ _ _ _ _ _ _ _ =>
    exact ⟨expectedOs, hSpecOs, rfl, rfl, be_os_artifact_names_disjoint spec.isa expectedOs,
      rfl, rfl, rfl, rfl⟩
  | nonHosted hnh =>
    simp [hk, isNonHosted] at hnh

/-- Theorem 11: Pipeline spec injectivity — distinct target specs cannot compose
    to the same `TargetPipeline`. -/
theorem pipeline_spec_injective
    {s1 s2 : TargetSpec} {be1 be2 : BePlugin} {os1 os2 : Option OsPlugin}
    {p1 p2 : TargetPipeline}
    (h1 : composePlugins s1 be1 os1 = .ok p1)
    (h2 : composePlugins s2 be2 os2 = .ok p2)
    (hp : p1 = p2) :
    s1 = s2 := by
  have hv1 := (validComposition_iff_composePlugins s1 be1 os1 p1).mpr h1
  have hv2 := (validComposition_iff_composePlugins s2 be2 os2 p2).mpr h2
  have hs1 : p1.spec = s1 := by cases hv1 <;> rfl
  have hs2 : p2.spec = s2 := by cases hv2 <;> rfl
  rw [← hs1, hp, hs2]

/-! ## Part 6: Registry Resolution & Load-Order Invariance -/

/-- Checked unique lookup of a `libzed_be_<isa>` plugin in a registry. -/
def lookupBeUnique (reg : List BePlugin) (isa : Isa) : Except ComposeErr BePlugin :=
  match reg.filter (fun p => p.isa == isa) with
  | []  => .error .errPluginNotFound
  | [p] => .ok p
  | _   => .error .errDuplicatePlugin

/-- Checked unique lookup of a `libzed_os_<os>` plugin in a registry. -/
def lookupOsUnique (reg : List OsPlugin) (os : Os) : Except ComposeErr OsPlugin :=
  match reg.filter (fun p => p.os == os) with
  | []  => .error .errPluginNotFound
  | [p] => .ok p
  | _   => .error .errDuplicatePlugin

/-- End-to-end `zedc-cross` registry resolution and plugin composition. -/
def resolveAndCompose (beReg : List BePlugin) (osReg : List OsPlugin) (spec : TargetSpec) :
    Except ComposeErr TargetPipeline := do
  let be ← lookupBeUnique beReg spec.isa
  let osOpt ←
    match spec.kind, spec.os with
    | .hosted, some o =>
      let osPlug ← lookupOsUnique osReg o
      pure (some osPlug)
    | .hosted, none =>
      .error .errMissingOsForHosted
    | _, none =>
      pure none
    | _, some _ =>
      .error .errForbiddenOsForNonHosted
  composePlugins spec be osOpt

/-- Theorem 12: Registry load-order invariance — if two plugin registries expose
    the same unique matching `BePlugin` and `OsPlugin` (regardless of registry
    ordering or unrelated sibling plugins), `resolveAndCompose` yields the exact
    same result. -/
theorem resolveAndCompose_order_invariant
    {beReg1 beReg2 : List BePlugin} {osReg1 osReg2 : List OsPlugin} {spec : TargetSpec}
    (hBe : lookupBeUnique beReg1 spec.isa = lookupBeUnique beReg2 spec.isa)
    (hOs : ∀ o, spec.os = some o → lookupOsUnique osReg1 o = lookupOsUnique osReg2 o) :
    resolveAndCompose beReg1 osReg1 spec = resolveAndCompose beReg2 osReg2 spec := by
  unfold resolveAndCompose
  rw [hBe]
  cases hBeRes : lookupBeUnique beReg2 spec.isa with
  | error e => rfl
  | ok be =>
    cases hk : spec.kind with
    | hosted =>
      cases hos : spec.os with
      | none => rfl
      | some o =>
        have hOsEq := hOs o hos
        simp only [Bind.bind, Except.bind, Pure.pure, Except.pure, hOsEq]
    | bareMetal | hardwareFpga | hardwareGpu | standalone =>
      cases hos : spec.os <;> rfl

/-! ## Part 7: Fail-Closed Rejection & Negative Counterexample Theorems -/

/-- Theorem 13: Any backend plugin declaring `hostEscape = true` is rejected fail-closed. -/
theorem reject_be_host_escape (spec : TargetSpec) (be : BePlugin) (osOpt : Option OsPlugin)
    (hEsc : be.declaredCaps.hostEscape = true) :
    ∀ pipe, composePlugins spec be osOpt ≠ .ok pipe := by
  intro pipe h
  have hv := (validComposition_iff_composePlugins spec be osOpt pipe).mpr h
  cases hv with
  | hosted _ _ _ _ _ _ _ _ hNoEsc =>
    rw [hEsc] at hNoEsc
    exact Bool.noConfusion hNoEsc
  | nonHosted _ _ _ _ _ _ hNoEsc =>
    rw [hEsc] at hNoEsc
    exact Bool.noConfusion hNoEsc

/-- Theorem 14: Any backend plugin attempting to claim any OS capability
    (`isOsFree = false`) is rejected fail-closed. -/
theorem reject_be_claiming_os_caps (spec : TargetSpec) (be : BePlugin) (osOpt : Option OsPlugin)
    (hBad : be.declaredCaps.isOsFree = false) :
    ∀ pipe, composePlugins spec be osOpt ≠ .ok pipe := by
  intro pipe h
  have ⟨hFree, _⟩ := be_os_capability_separation h
  rw [hBad] at hFree
  exact Bool.noConfusion hFree

/-- Theorem 15: Any OS plugin attempting to claim any backend-codegen capability
    (`isBeFree = false`) is rejected fail-closed. -/
theorem reject_os_claiming_be_caps (spec : TargetSpec) (be : BePlugin) (osPlug : OsPlugin)
    (hBad : osPlug.declaredCaps.isBeFree = false) :
    ∀ pipe, composePlugins spec be (some osPlug) ≠ .ok pipe := by
  intro pipe h
  have ⟨_, hOsFree⟩ := be_os_capability_separation h
  have hFree := hOsFree osPlug rfl
  rw [hBad] at hFree
  exact Bool.noConfusion hFree

/-- Theorem 16: Any non-hosted target supplied with an OS plugin (`some osPlug`)
    is rejected fail-closed. -/
theorem reject_nonhosted_with_os_plugin (spec : TargetSpec) (be : BePlugin) (osPlug : OsPlugin)
    (hnh : isNonHosted spec.kind = true) :
    ∀ pipe, composePlugins spec be (some osPlug) ≠ .ok pipe := by
  intro pipe h
  have hv := (validComposition_iff_composePlugins spec be (some osPlug) pipe).mpr h
  cases hv with
  | hosted _ _ hKind =>
    simp [hKind, isNonHosted] at hnh

/-- Theorem 17: Any ZABI version mismatch (`be.zabiMajor ≠ 1`) or incompatible
    hosted `(isa, os)` pair is rejected fail-closed. -/
theorem reject_wrong_zabi_or_incompatible_pair
    (spec : TargetSpec) (be : BePlugin) (osOpt : Option OsPlugin) :
    (be.zabiMajor ≠ ZABI_V1_MAJOR → composePlugins spec be osOpt = .error .errZabiVersionMismatch) ∧
    (∀ o, spec.kind = .hosted → spec.os = some o → isaOsCompatible spec.isa o = false →
      ∀ pipe, composePlugins spec be osOpt ≠ .ok pipe) := by
  constructor
  · intro hne
    unfold composePlugins
    simp [bne_iff_ne, hne]
  · intro o hk hos hbad pipe h
    have hv := (validComposition_iff_composePlugins spec be osOpt pipe).mpr h
    cases hv with
    | hosted _ expectedOs _ hSpecOs _ _ _ _ _ _ _ _ _ hCompat =>
      rw [hos] at hSpecOs
      injection hSpecOs with ho
      subst ho
      rw [hbad] at hCompat
      exact Bool.noConfusion hCompat
    | nonHosted hnh =>
      simp [hk, isNonHosted] at hnh

/-! ## Part 8: Concrete Positive Witnesses & Negative Counterexamples -/

/-- Canonical well-formed backend plugin constructor for concrete verification. -/
def mkValidBe (isa : Isa) (hash stageId : Nat) : BePlugin :=
  { zabiMajor := ZABI_V1_MAJOR
  , isa := isa
  , artifact := beArtifactName isa
  , abiHash := hash
  , declaredCaps := beCapCeiling isa
  , emitStageId := stageId
  }

/-- Canonical well-formed OS plugin constructor for concrete verification. -/
def mkValidOs (os : Os) (hash stageId : Nat) : OsPlugin :=
  { zabiMajor := ZABI_V1_MAJOR
  , os := os
  , artifact := osArtifactName os
  , abiHash := hash
  , declaredCaps := osCapCeiling os
  , runtimeStageId := stageId
  }

/-- Theorem 18: Concrete positive witnesses and negative counterexamples
    verified directly by kernel reduction (`rfl`). -/
theorem concrete_witnesses_and_counterexamples :
    -- Positive witness 1: hosted x86_64 + linux composes to 5-stage confined pipeline
    (match composePlugins
        { kind := .hosted, isa := .x86_64, os := some .linux }
        (mkValidBe .x86_64 101 1)
        (some (mkValidOs .linux 202 2)) with
      | .ok p => p.beArtifact == "libzed_be_x86_64" &&
                 p.osArtifact == some "libzed_os_linux" &&
                 p.stages.length == 5 &&
                 !p.effectiveCaps.hostEscape
      | .error _ => false) = true ∧
    -- Positive witness 2: hosted wasm32 + wasip1 confines osProc = false
    (match composePlugins
        { kind := .hosted, isa := .wasm32, os := some .wasip1 }
        (mkValidBe .wasm32 303 3)
        (some (mkValidOs .wasip1 404 4)) with
      | .ok p => p.effectiveCaps.osSyscall && !p.effectiveCaps.osProc && !p.effectiveCaps.hostEscape
      | .error _ => false) = true ∧
    -- Positive witness 3: bare-metal Cortex-M + none composes to 4-stage OS-free pipeline
    (match composePlugins
        { kind := .bareMetal, isa := .armCortexM, os := none }
        (mkValidBe .armCortexM 505 5)
        none with
      | .ok p => p.osArtifact == none && p.stages.length == 4 && p.effectiveCaps.isOsFree
      | .error _ => false) = true ∧
    -- Counterexample 1: backend plugin attempting hostEscape is rejected
    composePlugins
      { kind := .hosted, isa := .x86_64, os := some .linux }
      { mkValidBe .x86_64 101 1 with
          declaredCaps := { beCapCeiling .x86_64 with hostEscape := true } }
      (some (mkValidOs .linux 202 2)) = .error .errHostEscapeForbidden ∧
    -- Counterexample 2: backend plugin smuggling osSyscall is rejected
    composePlugins
      { kind := .bareMetal, isa := .armCortexM, os := none }
      { mkValidBe .armCortexM 505 5 with
          declaredCaps := { beCapCeiling .armCortexM with osSyscall := true } }
      none = .error .errBeCapabilityViolation ∧
    -- Counterexample 3: OS plugin smuggling beCodeEmit is rejected
    composePlugins
      { kind := .hosted, isa := .aarch64, os := some .macos }
      (mkValidBe .aarch64 606 6)
      (some { mkValidOs .macos 707 7 with
                declaredCaps := { osCapCeiling .macos with beCodeEmit := true } }) =
      .error .errOsCapabilityViolation ∧
    -- Counterexample 4: bare-metal FPGA attaching Linux OS plugin is rejected
    composePlugins
      { kind := .hardwareFpga, isa := .fpgaKintex7, os := none }
      (mkValidBe .fpgaKintex7 808 8)
      (some (mkValidOs .linux 202 2)) = .error .errForbiddenOsForNonHosted ∧
    -- Counterexample 5: incompatible hosted pair wasm32 + linux is rejected
    composePlugins
      { kind := .hosted, isa := .wasm32, os := some .linux }
      (mkValidBe .wasm32 303 3)
      (some (mkValidOs .linux 202 2)) = .error .errIncompatibleIsaOs ∧
    -- Counterexample 6: duplicate backend plugin in registry is rejected
    resolveAndCompose
      [mkValidBe .x86_64 101 1, mkValidBe .x86_64 999 9]
      [mkValidOs .linux 202 2]
      { kind := .hosted, isa := .x86_64, os := some .linux } = .error .errDuplicatePlugin :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Part 9: Zero-Trust Kernel Axiom Audits -/

/-- info: 'ZedVerify.ZabiPluginComposeProof.beArtifactName_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms beArtifactName_injective

/-- info: 'ZedVerify.ZabiPluginComposeProof.osArtifactName_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms osArtifactName_injective

/--
info: 'ZedVerify.ZabiPluginComposeProof.be_os_artifact_names_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms be_os_artifact_names_disjoint

/--
info: 'ZedVerify.ZabiPluginComposeProof.composePlugins_deterministic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms composePlugins_deterministic

/--
info: 'ZedVerify.ZabiPluginComposeProof.validComposition_iff_composePlugins' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms validComposition_iff_composePlugins

/-- info: 'ZedVerify.ZabiPluginComposeProof.validComposition_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms validComposition_unique

/--
info: 'ZedVerify.ZabiPluginComposeProof.compose_capability_confinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms compose_capability_confinement

/--
info: 'ZedVerify.ZabiPluginComposeProof.be_os_capability_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms be_os_capability_separation

/--
info: 'ZedVerify.ZabiPluginComposeProof.nonhosted_pipeline_confinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms nonhosted_pipeline_confinement

/--
info: 'ZedVerify.ZabiPluginComposeProof.hosted_pipeline_canonical_shape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms hosted_pipeline_canonical_shape

/-- info: 'ZedVerify.ZabiPluginComposeProof.pipeline_spec_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms pipeline_spec_injective

/--
info: 'ZedVerify.ZabiPluginComposeProof.resolveAndCompose_order_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms resolveAndCompose_order_invariant

/-- info: 'ZedVerify.ZabiPluginComposeProof.reject_be_host_escape' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reject_be_host_escape

/-- info: 'ZedVerify.ZabiPluginComposeProof.reject_be_claiming_os_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reject_be_claiming_os_caps

/-- info: 'ZedVerify.ZabiPluginComposeProof.reject_os_claiming_be_caps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms reject_os_claiming_be_caps

/--
info: 'ZedVerify.ZabiPluginComposeProof.reject_nonhosted_with_os_plugin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reject_nonhosted_with_os_plugin

/--
info: 'ZedVerify.ZabiPluginComposeProof.reject_wrong_zabi_or_incompatible_pair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms reject_wrong_zabi_or_incompatible_pair

/--
info: 'ZedVerify.ZabiPluginComposeProof.concrete_witnesses_and_counterexamples' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms concrete_witnesses_and_counterexamples

end ZedVerify.ZabiPluginComposeProof
