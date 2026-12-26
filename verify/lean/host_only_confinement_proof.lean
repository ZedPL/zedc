/-
  Zero-Trust Lean 4 Formal Verification (`w98_lean_06_host_only_confinement`)
  Repository: ZedPL/zedc (ZedPL v0.9.1 — ZABI v1 / Modular Backends / Two-Binary Packaging)
  Module: verify/lean/host_only_confinement_proof.lean

  Formalizes and proves host-only `zedc` confinement under ZedPL v0.9.1's
  two-binary packaging (`zedc` host-only vs. `zedc-cross` modular ZABI v1
  plugin host):
    1. Host platform & target triple model covering all hosted native platforms
       (`x86_64`, `aarch64`, `riscv64` across Linux/macOS/Windows/FreeBSD),
       the `wasm32` host platform (wasm-from-wasm standalone + WASI Preview 1/2),
       and cross-only targets (MCU, FPGA, GPU).
    2. Statically linked host target sets (`hostTargetSet`) with non-emptiness,
       ISA confinement (`targetIsa t = hostIsa h`), and strict pairwise
       disjointness across distinct host platforms.
    3. Two-binary packaging (`zedcHostOnly` vs. `zedcCross`) and fail-closed
       host-only compilation dispatch (`zedcCompile`):
         - `zedc` accepts target `t` if and only if `t ∈ hostTargetSet h`.
         - `zedc` rejects every foreign target `t ∉ hostTargetSet h` with
           `E_HOST_ONLY_COMPILER`.
         - Untrusted dynamic plugin lists cannot widen `zedc`'s accepted set
           (`zedc_plugin_list_invariant`), and dynamic ZABI v1 plugin loading
           is unconditionally rejected in host-only `zedc`.
         - Every cross-only target (MCU, FPGA, GPU) is rejected on every host
           platform (including `wasm32`) with `E_HOST_ONLY_COMPILER`.
    4. Exact `wasm32` host confinement theorem (`wasm32_host_confinement_exact`),
       batch compilation confinement, strict separation between `zedc` and
       `zedc-cross`, concrete positive/rejection witnesses, and a negative-control
       counterexample proving dynamic plugin fallback breaks confinement.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/host_only_confinement_proof.lean
-/

namespace ZedVerify.HostOnlyConfinement

/-! ## Section 1: Host Platforms, Target Triples & Static Host Target Sets -/

/-- ISA backend axis (`libzed_be_<isa>`). -/
inductive IsaBackend where
  | x86_64
  | aarch64
  | riscv64
  | wasm32
  | armCortexM
  | avr8
  | xtensa
  | kintex7Fpga
  | ptxGpu
  | spirvGpu
  | metalAirGpu
  deriving DecidableEq, Repr

/-- OS intrinsic library axis (`libzed_os_<os>`). -/
inductive OsIntrinsic where
  | linux
  | macos
  | windows
  | freebsd
  | wasip1
  | wasip2
  deriving DecidableEq, Repr

/-- Every host platform on which the host-only `zedc` binary runs,
    including the self-hosted `wasm32` host. -/
inductive HostPlatform where
  | x86_64Linux
  | x86_64Macos
  | x86_64Windows
  | x86_64Freebsd
  | aarch64Linux
  | aarch64Macos
  | aarch64Windows
  | aarch64Freebsd
  | riscv64Linux
  | riscv64Freebsd
  | wasm32
  deriving DecidableEq, Repr

/-- All compilation target triples recognized by the ZedPL v0.9.1 toolchain. -/
inductive TargetTriple where
  | x86_64Linux
  | x86_64Macos
  | x86_64Windows
  | x86_64Freebsd
  | aarch64Linux
  | aarch64Macos
  | aarch64Windows
  | aarch64Freebsd
  | riscv64Linux
  | riscv64Freebsd
  | wasm32Standalone
  | wasm32Wasip1
  | wasm32Wasip2
  | armCortexM
  | avr8
  | xtensa
  | kintex7Fpga
  | ptxGpu
  | spirvGpu
  | metalAirGpu
  deriving DecidableEq, Repr

/-- The single ISA backend statically linked into `zedc` for host platform `h`. -/
def hostIsa : HostPlatform → IsaBackend
  | .x86_64Linux | .x86_64Macos | .x86_64Windows | .x86_64Freebsd => .x86_64
  | .aarch64Linux | .aarch64Macos | .aarch64Windows | .aarch64Freebsd => .aarch64
  | .riscv64Linux | .riscv64Freebsd => .riscv64
  | .wasm32 => .wasm32

/-- The ISA backend required to codegen target triple `t`. -/
def targetIsa : TargetTriple → IsaBackend
  | .x86_64Linux | .x86_64Macos | .x86_64Windows | .x86_64Freebsd => .x86_64
  | .aarch64Linux | .aarch64Macos | .aarch64Windows | .aarch64Freebsd => .aarch64
  | .riscv64Linux | .riscv64Freebsd => .riscv64
  | .wasm32Standalone | .wasm32Wasip1 | .wasm32Wasip2 => .wasm32
  | .armCortexM => .armCortexM
  | .avr8 => .avr8
  | .xtensa => .xtensa
  | .kintex7Fpga => .kintex7Fpga
  | .ptxGpu => .ptxGpu
  | .spirvGpu => .spirvGpu
  | .metalAirGpu => .metalAirGpu

/-- Optional OS intrinsic library required by target triple `t`. -/
def targetOs : TargetTriple → Option OsIntrinsic
  | .x86_64Linux | .aarch64Linux | .riscv64Linux => some .linux
  | .x86_64Macos | .aarch64Macos => some .macos
  | .x86_64Windows | .aarch64Windows => some .windows
  | .x86_64Freebsd | .aarch64Freebsd | .riscv64Freebsd => some .freebsd
  | .wasm32Wasip1 => some .wasip1
  | .wasm32Wasip2 => some .wasip2
  | .wasm32Standalone
  | .armCortexM | .avr8 | .xtensa
  | .kintex7Fpga
  | .ptxGpu | .spirvGpu | .metalAirGpu => none

/-- Statically linked host target set baked into the host-only `zedc` binary
    for host platform `h`. Native hosts accept strictly their own host triple;
    the `wasm32` host statically links `libzed_be_wasm32` and accepts the
    `wasm32` family (standalone, WASI Preview 1, WASI Preview 2). -/
def hostTargetSet : HostPlatform → List TargetTriple
  | .x86_64Linux    => [.x86_64Linux]
  | .x86_64Macos    => [.x86_64Macos]
  | .x86_64Windows  => [.x86_64Windows]
  | .x86_64Freebsd  => [.x86_64Freebsd]
  | .aarch64Linux   => [.aarch64Linux]
  | .aarch64Macos   => [.aarch64Macos]
  | .aarch64Windows => [.aarch64Windows]
  | .aarch64Freebsd => [.aarch64Freebsd]
  | .riscv64Linux   => [.riscv64Linux]
  | .riscv64Freebsd => [.riscv64Freebsd]
  | .wasm32         => [.wasm32Standalone, .wasm32Wasip1, .wasm32Wasip2]

/-- Targets that have no corresponding `HostPlatform` and require `zedc-cross`. -/
def isCrossOnlyTarget : TargetTriple → Bool
  | .armCortexM | .avr8 | .xtensa
  | .kintex7Fpga
  | .ptxGpu | .spirvGpu | .metalAirGpu => true
  | _ => false

/-- Boolean membership test for the statically linked host target set. -/
def isHostTarget (h : HostPlatform) (t : TargetTriple) : Bool :=
  (hostTargetSet h).contains t

/-- Boolean predicate identifying any target foreign to host platform `h`. -/
def isForeignTarget (h : HostPlatform) (t : TargetTriple) : Bool :=
  !(isHostTarget h t)

theorem isHostTarget_eq_true_iff (h : HostPlatform) (t : TargetTriple) :
    isHostTarget h t = true ↔ t ∈ hostTargetSet h := by
  simp [isHostTarget]

theorem isForeignTarget_eq_true_iff (h : HostPlatform) (t : TargetTriple) :
    isForeignTarget h t = true ↔ t ∉ hostTargetSet h := by
  simp [isForeignTarget, isHostTarget]

/-! ## Section 2: Structural Properties of Statically Linked Host Target Sets -/

/-- Theorem 1: Every host platform (including `wasm32`) has a non-empty
    statically linked host target set. -/
theorem hostTargetSet_nonempty (h : HostPlatform) : hostTargetSet h ≠ [] := by
  cases h <;> simp [hostTargetSet]

/-- Theorem 2: Every target in `hostTargetSet h` requires strictly the host's
    own statically linked ISA backend (`targetIsa t = hostIsa h`). -/
theorem hostTargetSet_isa_confined (h : HostPlatform) (t : TargetTriple)
    (hm : t ∈ hostTargetSet h) : targetIsa t = hostIsa h := by
  cases h <;> simp [hostTargetSet] at hm
  all_goals
    try (subst hm; rfl)
    try (rcases hm with rfl | rfl | rfl <;> rfl)

/-- Theorem 3: Distinct host platforms have pairwise disjoint host target sets;
    no target triple belongs to two different host platforms. -/
theorem hostTargetSet_pairwise_disjoint (h₁ h₂ : HostPlatform) (hne : h₁ ≠ h₂)
    (t : TargetTriple) (hm₁ : t ∈ hostTargetSet h₁) : t ∉ hostTargetSet h₂ := by
  cases h₁ <;> cases h₂
  all_goals first
    | exact absurd rfl hne
    | (simp [hostTargetSet] at hm₁ ⊢
       try (subst hm₁; decide)
       try (rcases hm₁ with rfl | rfl | rfl <;> decide))

/-- Theorem 4: No cross-only target (MCU, FPGA, GPU) ever belongs to any host
    platform's statically linked target set. -/
theorem crossOnly_not_in_hostTargetSet (h : HostPlatform) (t : TargetTriple)
    (hcross : isCrossOnlyTarget t = true) : t ∉ hostTargetSet h := by
  cases h <;> cases t <;> simp [isCrossOnlyTarget, hostTargetSet] at hcross ⊢

/-! ## Section 3: Two-Binary Packaging (`zedc` vs `zedc-cross`) & Dispatch -/

/-- ZedPL v0.9.1 two-binary packaging flavors. -/
inductive BinaryFlavor where
  /-- Host-only `zedc`: statically links strictly the host backend; dynamic
      ZABI v1 plugin loading is disabled at compile/link time. -/
  | zedcHostOnly
  /-- Full cross compiler `zedc-cross`: dynamically loads verified ZABI v1
      backend plugins (`libzed_be_<isa>` / `libzed_os_<os>`). -/
  | zedcCross
  deriving DecidableEq, Repr

/-- Static link & capability configuration of a packaged compiler binary. -/
structure CompilerBinary where
  host : HostPlatform
  flavor : BinaryFlavor
  linkedTargets : List TargetTriple
  linkedIsas : List IsaBackend
  dynamicPluginLoaderEnabled : Bool
  deriving DecidableEq, Repr

/-- Canonical host-only `zedc` binary constructed for host platform `h`. -/
def buildHostOnlyZedc (h : HostPlatform) : CompilerBinary :=
  { host := h
    flavor := .zedcHostOnly
    linkedTargets := hostTargetSet h
    linkedIsas := [hostIsa h]
    dynamicPluginLoaderEnabled := false }

/-- Canonical `zedc-cross` binary constructed for host platform `h`. -/
def buildZedcCross (h : HostPlatform) : CompilerBinary :=
  { host := h
    flavor := .zedcCross
    linkedTargets := hostTargetSet h
    linkedIsas := [hostIsa h]
    dynamicPluginLoaderEnabled := true }

/-- Invariant defining a well-formed host-only `zedc` binary for host `h`. -/
structure HostOnlyConfinementSpec (b : CompilerBinary) (h : HostPlatform) : Prop where
  host_eq : b.host = h
  flavor_eq : b.flavor = .zedcHostOnly
  targets_eq : b.linkedTargets = hostTargetSet h
  isas_eq : b.linkedIsas = [hostIsa h]
  plugins_disabled : b.dynamicPluginLoaderEnabled = false

theorem buildHostOnlyZedc_satisfies_spec (h : HostPlatform) :
    HostOnlyConfinementSpec (buildHostOnlyZedc h) h :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Fail-closed compiler diagnostic errors for target dispatch and plugin loading. -/
inductive CompileError where
  | E_HOST_ONLY_COMPILER (host : HostPlatform) (requested : TargetTriple)
  | E_PLUGIN_FORBIDDEN_IN_HOST_ONLY (host : HostPlatform) (isa : IsaBackend)
  | E_BACKEND_NOT_LINKED (host : HostPlatform) (requested : TargetTriple)
  deriving DecidableEq, Repr

/-- Successful compilation artifact metadata emitted by the compiler. -/
structure CompiledArtifact where
  host : HostPlatform
  target : TargetTriple
  isa : IsaBackend
  usedDynamicPlugin : Bool
  deriving DecidableEq, Repr

/-- Result of target dispatch in `zedc` or `zedc-cross`. -/
inductive CompileResult where
  | accepted (artifact : CompiledArtifact)
  | rejected (err : CompileError)
  deriving DecidableEq, Repr

/-- Dynamic ZABI v1 plugin loader gate for a packaged compiler binary.
    Host-only `zedc` unconditionally denies every plugin load attempt. -/
def loadBackendPlugin (b : CompilerBinary) (isa : IsaBackend) :
    Except CompileError IsaBackend :=
  if b.dynamicPluginLoaderEnabled then
    .ok isa
  else
    .error (.E_PLUGIN_FORBIDDEN_IN_HOST_ONLY b.host isa)

/-- General compiler dispatch parameterized by binary packaging and externally
    supplied ZABI v1 backend plugins (e.g., via CLI or `ZED_BACKEND_PATH`).
    In `.zedcHostOnly` mode, the compiler checks strictly `b.linkedTargets`
    and rejects every other target with `E_HOST_ONLY_COMPILER`, ignoring any
    external plugin list. -/
def compileWithBinary (b : CompilerBinary) (t : TargetTriple)
    (availablePlugins : List IsaBackend) : CompileResult :=
  match b.flavor with
  | .zedcHostOnly =>
    if b.linkedTargets.contains t then
      .accepted
        { host := b.host
          target := t
          isa := targetIsa t
          usedDynamicPlugin := false }
    else
      .rejected (.E_HOST_ONLY_COMPILER b.host t)
  | .zedcCross =>
    if b.linkedTargets.contains t then
      .accepted
        { host := b.host
          target := t
          isa := targetIsa t
          usedDynamicPlugin := false }
    else if b.dynamicPluginLoaderEnabled && availablePlugins.contains (targetIsa t) then
      .accepted
        { host := b.host
          target := t
          isa := targetIsa t
          usedDynamicPlugin := true }
    else
      .rejected (.E_BACKEND_NOT_LINKED b.host t)

/-- Host-only `zedc` entry point for host platform `h`. -/
def zedcCompile (h : HostPlatform) (t : TargetTriple)
    (extraPlugins : List IsaBackend) : CompileResult :=
  compileWithBinary (buildHostOnlyZedc h) t extraPlugins

/-- Full `zedc-cross` entry point for host platform `h`. -/
def zedcCrossCompile (h : HostPlatform) (t : TargetTriple)
    (availablePlugins : List IsaBackend) : CompileResult :=
  compileWithBinary (buildZedcCross h) t availablePlugins

/-! ## Section 4: Core Host-Only Confinement Theorems -/

/-- Theorem 5 (Core Bi-Implication): For every host platform `h` (including
    `wasm32`), every target `t`, and any list of external plugins, `zedc`
    accepts `t` if and only if `t` belongs to `hostTargetSet h`. -/
theorem zedc_accepts_iff_mem_hostTargetSet (h : HostPlatform) (t : TargetTriple)
    (plugins : List IsaBackend) :
    (∃ a, zedcCompile h t plugins = .accepted a) ↔ t ∈ hostTargetSet h := by
  by_cases hmem : t ∈ hostTargetSet h
  · simp [zedcCompile, compileWithBinary, buildHostOnlyZedc, hmem]
  · simp [zedcCompile, compileWithBinary, buildHostOnlyZedc, hmem]

/-- Theorem 6 (Core Fail-Closed Rejection): For every host platform `h`
    (including `wasm32`), `zedc` rejects every foreign target
    (`t ∉ hostTargetSet h`) with `E_HOST_ONLY_COMPILER`. -/
theorem zedc_rejects_foreign_with_E_HOST_ONLY_COMPILER (h : HostPlatform)
    (t : TargetTriple) (plugins : List IsaBackend)
    (hforeign : t ∉ hostTargetSet h) :
    zedcCompile h t plugins = .rejected (.E_HOST_ONLY_COMPILER h t) := by
  simp [zedcCompile, compileWithBinary, buildHostOnlyZedc, hforeign]

/-- Theorem 7 (Exact Rejection Characterization): `zedc` returns
    `E_HOST_ONLY_COMPILER` if and only if `t ∉ hostTargetSet h`. -/
theorem zedc_rejects_iff_not_mem_hostTargetSet (h : HostPlatform) (t : TargetTriple)
    (plugins : List IsaBackend) :
    zedcCompile h t plugins = .rejected (.E_HOST_ONLY_COMPILER h t) ↔
      t ∉ hostTargetSet h := by
  constructor
  · intro hrej hmem
    have hacc := (zedc_accepts_iff_mem_hostTargetSet h t plugins).mpr hmem
    rcases hacc with ⟨a, ha⟩
    rw [ha] at hrej
    cases hrej
  · exact zedc_rejects_foreign_with_E_HOST_ONLY_COMPILER h t plugins

/-- Theorem 8 (Total Fail-Closed Partition & Static ISA Guarantee): Every call
    to `zedc` either produces an artifact for a host target using strictly the
    host's statically linked ISA without dynamic plugins, or fails closed with
    `E_HOST_ONLY_COMPILER`. -/
theorem zedc_total_partition (h : HostPlatform) (t : TargetTriple)
    (plugins : List IsaBackend) :
    (∃ a, zedcCompile h t plugins = .accepted a ∧
          a.host = h ∧
          a.target = t ∧
          t ∈ hostTargetSet h ∧
          a.isa = hostIsa h ∧
          a.usedDynamicPlugin = false) ∨
    (zedcCompile h t plugins = .rejected (.E_HOST_ONLY_COMPILER h t) ∧
          t ∉ hostTargetSet h) := by
  by_cases hmem : t ∈ hostTargetSet h
  · left
    refine ⟨{ host := h, target := t, isa := targetIsa t, usedDynamicPlugin := false }, ?_,
            rfl, rfl, hmem, hostTargetSet_isa_confined h t hmem, rfl⟩
    simp [zedcCompile, compileWithBinary, buildHostOnlyZedc, hmem]
  · right
    exact ⟨zedc_rejects_foreign_with_E_HOST_ONLY_COMPILER h t plugins hmem, hmem⟩

/-- Theorem 9 (Plugin Non-Interference): Supplying arbitrary external plugin
    lists (`ZED_BACKEND_PATH`, `--plugin`, etc.) has zero effect on `zedc`
    dispatch. -/
theorem zedc_plugin_list_invariant (h : HostPlatform) (t : TargetTriple)
    (p₁ p₂ : List IsaBackend) :
    zedcCompile h t p₁ = zedcCompile h t p₂ := by
  rfl

/-- Theorem 10 (Unconditional Dynamic Plugin Denial): Attempting to load any
    ZABI v1 backend plugin in host-only `zedc` fails closed with
    `E_PLUGIN_FORBIDDEN_IN_HOST_ONLY`. -/
theorem zedc_dynamic_plugin_load_always_denied (h : HostPlatform) (isa : IsaBackend) :
    loadBackendPlugin (buildHostOnlyZedc h) isa =
      .error (.E_PLUGIN_FORBIDDEN_IN_HOST_ONLY h isa) := by
  rfl

/-- Theorem 11 (Cross-Only Target Rejection): Every MCU, FPGA, and GPU target
    is unconditionally rejected with `E_HOST_ONLY_COMPILER` on every host
    platform (including `wasm32`). -/
theorem zedc_cross_only_targets_always_rejected (h : HostPlatform) (t : TargetTriple)
    (plugins : List IsaBackend) (hcross : isCrossOnlyTarget t = true) :
    zedcCompile h t plugins = .rejected (.E_HOST_ONLY_COMPILER h t) := by
  exact zedc_rejects_foreign_with_E_HOST_ONLY_COMPILER h t plugins
    (crossOnly_not_in_hostTargetSet h t hcross)

/-- Theorem 12 (Exact `wasm32` Host Confinement): The `wasm32` host-only `zedc`
    binary accepts `t` if and only if `t` is `wasm32Standalone`, `wasm32Wasip1`,
    or `wasm32Wasip2` (wasm-from-wasm), and rejects every other target with
    `E_HOST_ONLY_COMPILER`. -/
theorem wasm32_host_confinement_exact (t : TargetTriple) (plugins : List IsaBackend) :
    (∃ a, zedcCompile .wasm32 t plugins = .accepted a) ↔
      (t = .wasm32Standalone ∨ t = .wasm32Wasip1 ∨ t = .wasm32Wasip2) := by
  rw [zedc_accepts_iff_mem_hostTargetSet]
  simp [hostTargetSet]

/-- Theorem 13 (General Spec Confinement): Any `CompilerBinary` satisfying
    `HostOnlyConfinementSpec b h` behaves identically to `zedcCompile h`. -/
theorem spec_binary_confinement (b : CompilerBinary) (h : HostPlatform)
    (hspec : HostOnlyConfinementSpec b h) (t : TargetTriple)
    (plugins : List IsaBackend) :
    compileWithBinary b t plugins = zedcCompile h t plugins := by
  unfold zedcCompile compileWithBinary buildHostOnlyZedc
  rw [hspec.flavor_eq, hspec.targets_eq, hspec.host_eq]

/-- Theorem 14 (Two-Binary Separation): Every target accepted by host-only
    `zedc` is also accepted by `zedc-cross` without dynamic plugins, AND for
    every host platform `h` there exists a foreign target accepted by
    `zedc-cross` (with its ZABI v1 plugin) that `zedc` rejects with
    `E_HOST_ONLY_COMPILER`. -/
theorem zedc_strictly_confined_within_zedcCross (h : HostPlatform) :
    (∀ t a plugins, zedcCompile h t plugins = .accepted a →
      zedcCrossCompile h t plugins = .accepted a) ∧
    (∃ t plugins a,
      zedcCompile h t plugins = .rejected (.E_HOST_ONLY_COMPILER h t) ∧
      zedcCrossCompile h t plugins = .accepted a ∧
      a.usedDynamicPlugin = true) := by
  constructor
  · intro t a plugins hacc
    have hmem : t ∈ hostTargetSet h :=
      (zedc_accepts_iff_mem_hostTargetSet h t plugins).mp ⟨a, hacc⟩
    simp [zedcCompile, compileWithBinary, buildHostOnlyZedc, hmem] at hacc
    simp [zedcCrossCompile, compileWithBinary, buildZedcCross, hmem, hacc]
  · refine ⟨.ptxGpu, [.ptxGpu],
      { host := h, target := .ptxGpu, isa := .ptxGpu, usedDynamicPlugin := true }, ?_, ?_, rfl⟩
    · exact zedc_cross_only_targets_always_rejected h .ptxGpu [.ptxGpu] rfl
    · have hnot : .ptxGpu ∉ hostTargetSet h := crossOnly_not_in_hostTargetSet h .ptxGpu rfl
      simp [zedcCrossCompile, compileWithBinary, buildZedcCross, hnot, targetIsa]

/-! ## Section 5: Batch Compilation Confinement -/

/-- Collect all artifacts accepted by host-only `zedc` over a batch of targets. -/
def acceptedBatch (h : HostPlatform) (ts : List TargetTriple)
    (plugins : List IsaBackend) : List CompiledArtifact :=
  ts.filterMap fun t =>
    match zedcCompile h t plugins with
    | .accepted a => some a
    | .rejected _ => none

/-- Theorem 15 (Batch Confinement): Every artifact emitted across an arbitrary
    batch of target requests belongs to `hostTargetSet h`, uses `hostIsa h`,
    and never loads a dynamic plugin. -/
theorem acceptedBatch_all_host_confined (h : HostPlatform) (ts : List TargetTriple)
    (plugins : List IsaBackend) (a : CompiledArtifact)
    (ha : a ∈ acceptedBatch h ts plugins) :
    a.host = h ∧ a.target ∈ hostTargetSet h ∧ a.isa = hostIsa h ∧
      a.usedDynamicPlugin = false := by
  induction ts with
  | nil => simp [acceptedBatch] at ha
  | cons t rest ih =>
    simp only [acceptedBatch, List.filterMap_cons] at ha
    rcases zedc_total_partition h t plugins with ⟨a₀, hacc, hhost, htgt, hmem, hisa, hplug⟩ | ⟨hrej, _⟩
    · rw [hacc] at ha
      simp only [List.mem_cons] at ha
      rcases ha with rfl | hrest
      · exact ⟨hhost, htgt ▸ hmem, hisa, hplug⟩
      · exact ih hrest
    · rw [hrej] at ha
      exact ih ha

/-! ## Section 6: Positive Witnesses, Concrete Rejections & Negative Control -/

/-- Positive witness: `x86_64Linux` host accepts `x86_64Linux` statically. -/
theorem witness_x86_64Linux_self_accepted :
    zedcCompile .x86_64Linux .x86_64Linux [] =
      .accepted { host := .x86_64Linux, target := .x86_64Linux,
                  isa := .x86_64, usedDynamicPlugin := false } := by
  rfl

/-- Positive witness: `wasm32` host accepts standalone, WASI Preview 1, and
    WASI Preview 2 (wasm-from-wasm) statically. -/
theorem witness_wasm32_family_accepted :
    (∃ a₁, zedcCompile .wasm32 .wasm32Standalone [] = .accepted a₁) ∧
    (∃ a₂, zedcCompile .wasm32 .wasm32Wasip1 [] = .accepted a₂) ∧
    (∃ a₃, zedcCompile .wasm32 .wasm32Wasip2 [] = .accepted a₃) := by
  exact ⟨⟨_, rfl⟩, ⟨_, rfl⟩, ⟨_, rfl⟩⟩

/-- Concrete rejection: `x86_64Linux` host rejects `aarch64Macos` with
    `E_HOST_ONLY_COMPILER`, even when `aarch64` plugin is supplied. -/
theorem reject_x86_64Linux_to_aarch64Macos :
    zedcCompile .x86_64Linux .aarch64Macos [.aarch64] =
      .rejected (.E_HOST_ONLY_COMPILER .x86_64Linux .aarch64Macos) := by
  rfl

/-- Concrete rejection: `x86_64Linux` host rejects `wasm32Wasip1` with
    `E_HOST_ONLY_COMPILER`. -/
theorem reject_x86_64Linux_to_wasm32Wasip1 :
    zedcCompile .x86_64Linux .wasm32Wasip1 [.wasm32] =
      .rejected (.E_HOST_ONLY_COMPILER .x86_64Linux .wasm32Wasip1) := by
  rfl

/-- Concrete rejection: `wasm32` host rejects `x86_64Linux` with
    `E_HOST_ONLY_COMPILER`. -/
theorem reject_wasm32_to_x86_64Linux :
    zedcCompile .wasm32 .x86_64Linux [.x86_64] =
      .rejected (.E_HOST_ONLY_COMPILER .wasm32 .x86_64Linux) := by
  rfl

/-- Concrete rejection: `wasm32` host rejects `ptxGpu` with
    `E_HOST_ONLY_COMPILER`. -/
theorem reject_wasm32_to_ptxGpu :
    zedcCompile .wasm32 .ptxGpu [.ptxGpu] =
      .rejected (.E_HOST_ONLY_COMPILER .wasm32 .ptxGpu) := by
  rfl

/-- Concrete rejection: `aarch64Macos` host rejects `armCortexM` with
    `E_HOST_ONLY_COMPILER`, even when `armCortexM` plugin is supplied. -/
theorem reject_aarch64Macos_to_armCortexM :
    zedcCompile .aarch64Macos .armCortexM [.armCortexM] =
      .rejected (.E_HOST_ONLY_COMPILER .aarch64Macos .armCortexM) := by
  rfl

/-- Negative-control model: an unsound `zedc` build that accidentally leaves
    dynamic ZABI v1 plugin fallback enabled when `t ∉ hostTargetSet h`. -/
def unsoundLeakyZedc (h : HostPlatform) (t : TargetTriple)
    (extraPlugins : List IsaBackend) : CompileResult :=
  if (hostTargetSet h).contains t then
    .accepted { host := h, target := t, isa := targetIsa t, usedDynamicPlugin := false }
  else if extraPlugins.contains (targetIsa t) then
    .accepted { host := h, target := t, isa := targetIsa t, usedDynamicPlugin := true }
  else
    .rejected (.E_HOST_ONLY_COMPILER h t)

/-- Theorem 16 (Negative-Control Counterexample): Allowing dynamic plugin
    fallback in `zedc` strictly violates host-only confinement — foreign target
    `aarch64Linux` is accepted on host `wasm32` instead of being rejected with
    `E_HOST_ONLY_COMPILER`. -/
theorem neg_leaky_plugin_fallback_violates_confinement :
    ∃ (h : HostPlatform) (t : TargetTriple) (plugins : List IsaBackend) (a : CompiledArtifact),
      t ∉ hostTargetSet h ∧
      unsoundLeakyZedc h t plugins = .accepted a ∧
      a.isa ≠ hostIsa h := by
  refine ⟨.wasm32, .aarch64Linux, [.aarch64],
    { host := .wasm32, target := .aarch64Linux, isa := .aarch64, usedDynamicPlugin := true },
    ?_, rfl, ?_⟩
  · simp [hostTargetSet]
  · decide

end ZedVerify.HostOnlyConfinement
