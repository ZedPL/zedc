/-
  Zero-Trust Lean 4 Formal Verification (`w101_27_lean_host_only_gate`)
  Repository: ZedPL/zedc (Two-Binary `zedc` / `zedc-cross` Target Gate)
  Module: verify/lean/W101_HostOnlyTargetGate.lean

  Formalizes and machine-checks the two-binary `zedc` (host-only static) vs.
  `zedc-cross` (orthogonal `ZABI v1` dynlib matrix) target gate:
    1. `zedc` accepts target `t` on host `h` iff `target == host` (including
       `zedc.wasm` accepting iff `target` is `wasm32`, i.e., `wasm32Wasi` or
       `wasm32Standalone`), failing closed with `E_HOST_ONLY_COMPILER` on every
       foreign or bare-metal target regardless of dynamic plugin availability.
    2. `zedc-cross` accepts target `t` iff its required ISA/accelerator backend
       plugin `libzed_be_*` loads cleanly and — whenever `targetOsPlugin t = some os`
       — its required OS-intrinsic plugin `libzed_os_*` also loads cleanly,
       whereas bare-metal MCU targets require `no-os` (`targetOsPlugin t = none`)
       and succeed iff `libzed_be_mcu` loads cleanly even when all OS plugins fail.
    3. Concrete positive/rejection witnesses, negative-control counterexamples,
       and `#guard_msgs in #print axioms` zero-trust kernel checks.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W101_HostOnlyTargetGate.lean
-/

namespace ZedVerify.W101HostOnlyTargetGate

/-! ## Section 1: Host Profiles, Full Targets & Orthogonal Plugin Axes -/

/-- Static host compiler profile baked into a `zedc` binary or `zedc.wasm`. -/
inductive HostProfile where
  | x86_64Linux | aarch64Linux | aarch64Macos | x86_64Macos
  | x86_64Windows | aarch64Windows | wasm32
  deriving DecidableEq, Repr

/-- Complete compilation target matrix (`zed/selfhost/zedc_full/target_types.zed`). -/
inductive FullTarget where
  | x64LinuxElf | arm64LinuxElf | riscv64LinuxElf
  | x64MacosMacho | arm64MacosMacho
  | x64WindowsPe | arm64WindowsPe
  | wasm32Wasi | wasm32Standalone
  | fpgaKintex7 | hdlSystemVerilog | hdlFirrtl
  | gpuCuda | gpuSpirv
  | mcuCortexM0 | mcuCortexM4NoFpu | mcuRv32imac
  deriving DecidableEq, Repr

/-- Canonical ISA / accelerator backend dynlib axis (`libzed_be_*`). -/
inductive BePlugin where
  | beX64 | beArm64 | beRiscv64 | beWasm | beKintex7 | bePtx | beSpirv | beMcu
  deriving DecidableEq, Repr

/-- Canonical OS-intrinsic dynlib axis (`libzed_os_*`). -/
inductive OsPlugin where
  | osLinux | osMacos | osWindows | osWasi
  deriving DecidableEq, Repr

/-- Predicate characterizing `wasm32` compilation targets. -/
def isWasm32Target : FullTarget → Bool
  | .wasm32Wasi | .wasm32Standalone => true
  | _ => false

/-- Predicate characterizing bare-metal MCU compilation targets. -/
def isMcuTarget : FullTarget → Bool
  | .mcuCortexM0 | .mcuCortexM4NoFpu | .mcuRv32imac => true
  | _ => false

/-- Maps each hosted target to its unique `HostProfile`; cross-only targets map to `none`. -/
def targetHostProfile? : FullTarget → Option HostProfile
  | .x64LinuxElf => some .x86_64Linux
  | .arm64LinuxElf => some .aarch64Linux
  | .arm64MacosMacho => some .aarch64Macos
  | .x64MacosMacho => some .x86_64Macos
  | .x64WindowsPe => some .x86_64Windows
  | .arm64WindowsPe => some .aarch64Windows
  | .wasm32Wasi | .wasm32Standalone => some .wasm32
  | .riscv64LinuxElf | .fpgaKintex7 | .hdlSystemVerilog | .hdlFirrtl
  | .gpuCuda | .gpuSpirv | .mcuCortexM0 | .mcuCortexM4NoFpu | .mcuRv32imac => none

/-- Static host confinement predicate (`host_only_dispatch.zed::target_matches_host`). -/
def targetMatchesHost (h : HostProfile) (t : FullTarget) : Bool :=
  match h, t with
  | .x86_64Linux, .x64LinuxElf => true
  | .aarch64Linux, .arm64LinuxElf => true
  | .aarch64Macos, .arm64MacosMacho => true
  | .x86_64Macos, .x64MacosMacho => true
  | .x86_64Windows, .x64WindowsPe => true
  | .aarch64Windows, .arm64WindowsPe => true
  | .wasm32, .wasm32Wasi => true
  | .wasm32, .wasm32Standalone => true
  | _, _ => false

/-- Orthogonal ISA/accelerator backend plugin required for `t` (`cross_dynlib_dispatch.zed`). -/
def targetBePlugin : FullTarget → BePlugin
  | .x64LinuxElf | .x64MacosMacho | .x64WindowsPe => .beX64
  | .arm64LinuxElf | .arm64MacosMacho | .arm64WindowsPe => .beArm64
  | .riscv64LinuxElf => .beRiscv64
  | .wasm32Wasi | .wasm32Standalone => .beWasm
  | .fpgaKintex7 | .hdlSystemVerilog | .hdlFirrtl => .beKintex7
  | .gpuCuda => .bePtx
  | .gpuSpirv => .beSpirv
  | .mcuCortexM0 | .mcuCortexM4NoFpu | .mcuRv32imac => .beMcu

/-- Orthogonal OS-intrinsic plugin required for `t`, or `none` (`no-os`) for bare-metal. -/
def targetOsPlugin : FullTarget → Option OsPlugin
  | .x64LinuxElf | .arm64LinuxElf | .riscv64LinuxElf => some .osLinux
  | .x64MacosMacho | .arm64MacosMacho => some .osMacos
  | .x64WindowsPe | .arm64WindowsPe => some .osWindows
  | .wasm32Wasi => some .osWasi
  | .wasm32Standalone | .fpgaKintex7 | .hdlSystemVerilog | .hdlFirrtl
  | .gpuCuda | .gpuSpirv | .mcuCortexM0 | .mcuCortexM4NoFpu | .mcuRv32imac => none

/-! ## Section 2: Two-Binary Target Gate Semantics -/

/-- Release compiler binary selector. -/
inductive BinaryKind where
  | zedc | zedcCross
  deriving DecidableEq, Repr

/-- Result of attempting to load and verify a `ZABI v1` dynamic plugin. -/
inductive PluginLoadStatus where
  | loaded | missing | badAbiVersion | badBlake3Digest
  deriving DecidableEq, Repr

/-- Dynamic plugin loader state available to `zedc-cross` at runtime. -/
structure DynlibRegistry where
  loadBe : BePlugin → PluginLoadStatus
  loadOs : OsPlugin → PluginLoadStatus

/-- Fail-closed target-gate rejection errors. -/
inductive GateError where
  | hostOnlyCompiler (host : HostProfile) (target : FullTarget)
  | bePluginFailed (be : BePlugin) (status : PluginLoadStatus)
  | osPluginFailed (os : OsPlugin) (status : PluginLoadStatus)
  deriving DecidableEq, Repr

/-- Certified compilation plan produced when the target gate accepts. -/
inductive GatePlan where
  | staticHost (host : HostProfile) (target : FullTarget)
  | crossDynlib (target : FullTarget) (be : BePlugin) (os : Option OsPlugin)
  deriving DecidableEq, Repr

/-- Outcome of running a compiler target gate. -/
inductive GateResult where
  | accepted (plan : GatePlan)
  | rejected (err : GateError)
  deriving DecidableEq, Repr

/-- Host-only static `zedc` target gate (ignores dynamic plugins completely). -/
def gateZedc (h : HostProfile) (t : FullTarget) (_reg : DynlibRegistry) : GateResult :=
  if targetMatchesHost h t then
    .accepted (.staticHost h t)
  else
    .rejected (.hostOnlyCompiler h t)

/-- Orthogonal `ZABI v1` dynamic matrix `zedc-cross` target gate. -/
def gateZedcCross (reg : DynlibRegistry) (t : FullTarget) : GateResult :=
  match reg.loadBe (targetBePlugin t) with
  | .loaded =>
      match targetOsPlugin t with
      | none => .accepted (.crossDynlib t (targetBePlugin t) none)
      | some os =>
          match reg.loadOs os with
          | .loaded => .accepted (.crossDynlib t (targetBePlugin t) (some os))
          | st => .rejected (.osPluginFailed os st)
  | st => .rejected (.bePluginFailed (targetBePlugin t) st)

/-- Unified two-binary target gate dispatcher. -/
def runTargetGate (bin : BinaryKind) (h : HostProfile) (reg : DynlibRegistry)
    (t : FullTarget) : GateResult :=
  match bin with
  | .zedc => gateZedc h t reg
  | .zedcCross => gateZedcCross reg t

/-- Acceptance predicate on `GateResult`. -/
def GateResult.isAccepted : GateResult → Prop
  | .accepted _ => True
  | .rejected _ => False

/-- Predicate: the required backend plugin for `t` loaded cleanly. -/
def bePluginClean (reg : DynlibRegistry) (t : FullTarget) : Prop :=
  reg.loadBe (targetBePlugin t) = .loaded

/-- Predicate: either `t` is bare-metal (`no-os`), or its required OS plugin loaded cleanly. -/
def osPluginSatisfied (reg : DynlibRegistry) (t : FullTarget) : Prop :=
  match targetOsPlugin t with
  | none => True
  | some os => reg.loadOs os = .loaded

/-! ## Section 3: Host-Only `zedc` Confinement & `zedc.wasm` Theorems -/

/-- Exact equivalence between `targetMatchesHost` and `targetHostProfile? t = some h`. -/
theorem targetMatchesHost_iff_targetHostProfile (h : HostProfile) (t : FullTarget) :
    targetMatchesHost h t = true ↔ targetHostProfile? t = some h := by
  cases h <;> cases t <;> simp [targetMatchesHost, targetHostProfile?]

/-- Theorem 1 (`zedc` accepts iff `target == host`):
    Host-only `zedc` accepts target `t` on host `h` if and only if `t`'s host profile
    equals `h`, regardless of any dynamic plugins present in `reg`. -/
theorem zedc_accepts_iff_target_eq_host (h : HostProfile) (t : FullTarget)
    (reg : DynlibRegistry) :
    (gateZedc h t reg).isAccepted ↔ targetHostProfile? t = some h := by
  unfold gateZedc
  by_cases hm : targetMatchesHost h t = true
  · simp [hm, GateResult.isAccepted, (targetMatchesHost_iff_targetHostProfile h t).mp hm]
  · have hne : targetHostProfile? t ≠ some h := fun heq =>
      hm ((targetMatchesHost_iff_targetHostProfile h t).mpr heq)
    simp [hm, GateResult.isAccepted, hne]

/-- Theorem 2 (`zedc.wasm` accepts iff `target == wasm32`):
    The WebAssembly host-only binary `zedc.wasm` accepts `t` if and only if `t` is a
    `wasm32` target (`wasm32Wasi` or `wasm32Standalone`). -/
theorem zedc_wasm_accepts_iff_wasm32 (t : FullTarget) (reg : DynlibRegistry) :
    (gateZedc .wasm32 t reg).isAccepted ↔ isWasm32Target t = true := by
  rw [zedc_accepts_iff_target_eq_host]
  cases t <;> simp [targetHostProfile?, isWasm32Target]

/-- Theorem 3 (Fail-closed `E_HOST_ONLY_COMPILER` rejection):
    Every foreign or cross-only target is rejected by `zedc` with `hostOnlyCompiler h t`. -/
theorem zedc_rejects_foreign_target (h : HostProfile) (t : FullTarget)
    (reg : DynlibRegistry) (hForeign : targetHostProfile? t ≠ some h) :
    gateZedc h t reg = .rejected (.hostOnlyCompiler h t) := by
  have hm : targetMatchesHost h t = false := by
    cases hmatch : targetMatchesHost h t
    · rfl
    · exact False.elim (hForeign ((targetMatchesHost_iff_targetHostProfile h t).mp hmatch))
  simp [gateZedc, hm]

/-- Theorem 4 (Dynamic plugin invariance):
    `zedc`'s target gate is strictly invariant under arbitrary changes to `DynlibRegistry`. -/
theorem zedc_ignores_dynlib_registry (h : HostProfile) (t : FullTarget)
    (reg₁ reg₂ : DynlibRegistry) :
    gateZedc h t reg₁ = gateZedc h t reg₂ := by
  rfl

/-- Theorem 5 (Host partition disjointness):
    No target is accepted by two distinct host profiles in `zedc`. -/
theorem zedc_host_partition_disjoint (h₁ h₂ : HostProfile) (t : FullTarget)
    (reg₁ reg₂ : DynlibRegistry)
    (hacc₁ : (gateZedc h₁ t reg₁).isAccepted)
    (hacc₂ : (gateZedc h₂ t reg₂).isAccepted) :
    h₁ = h₂ := by
  rw [zedc_accepts_iff_target_eq_host] at hacc₁ hacc₂
  rw [hacc₁] at hacc₂
  exact Option.some.inj hacc₂

/-- Theorem 6 (MCU confinement):
    Every bare-metal MCU target is unconditionally rejected by `zedc` on every host. -/
theorem zedc_rejects_all_mcu (h : HostProfile) (t : FullTarget) (reg : DynlibRegistry)
    (hMcu : isMcuTarget t = true) :
    gateZedc h t reg = .rejected (.hostOnlyCompiler h t) := by
  apply zedc_rejects_foreign_target
  cases t <;> simp_all [isMcuTarget, targetHostProfile?]

/-! ## Section 4: Orthogonal Dynlib Matrix `zedc-cross` Theorems -/

/-- Theorem 7 (`zedc-cross` accepts iff required `be` and `os` plugins load cleanly):
    `zedc-cross` accepts `t` if and only if `targetBePlugin t` loads cleanly AND either
    `t` is bare-metal (`targetOsPlugin t = none`) or `targetOsPlugin t = some os` loads cleanly. -/
theorem zedcCross_accepts_iff_plugins_loaded (reg : DynlibRegistry) (t : FullTarget) :
    (gateZedcCross reg t).isAccepted ↔ bePluginClean reg t ∧ osPluginSatisfied reg t := by
  unfold gateZedcCross bePluginClean osPluginSatisfied
  cases hbe : reg.loadBe (targetBePlugin t) with
  | loaded =>
      cases hos : targetOsPlugin t with
      | none => simp [GateResult.isAccepted]
      | some os =>
          cases hload : reg.loadOs os <;> simp [GateResult.isAccepted, hload]
  | missing | badAbiVersion | badBlake3Digest =>
      simp [GateResult.isAccepted]

/-- Theorem 8 (OS-hosted targets require BOTH `be` and `os` plugins):
    Whenever `targetOsPlugin t = some os`, `zedc-cross` accepts iff both `loadBe` and
    `loadOs` return `.loaded`. -/
theorem zedcCross_hosted_iff_both_plugins (reg : DynlibRegistry) (t : FullTarget)
    (os : OsPlugin) (hos : targetOsPlugin t = some os) :
    (gateZedcCross reg t).isAccepted ↔
      reg.loadBe (targetBePlugin t) = .loaded ∧ reg.loadOs os = .loaded := by
  rw [zedcCross_accepts_iff_plugins_loaded]
  simp [bePluginClean, osPluginSatisfied, hos]

/-- Lemma: Every MCU target maps to `(beMcu, no-os)`. -/
theorem mcu_requires_beMcu_and_no_os (t : FullTarget) (hMcu : isMcuTarget t = true) :
    targetBePlugin t = .beMcu ∧ targetOsPlugin t = none := by
  cases t <;> simp_all [isMcuTarget, targetBePlugin, targetOsPlugin]

/-- Theorem 9 (MCU `no-os` acceptance):
    For any MCU target, `zedc-cross` accepts if and only if `beMcu` loads cleanly,
    with zero dependency on any OS plugin. -/
theorem zedcCross_mcu_accepts_iff_beMcu_no_os (reg : DynlibRegistry) (t : FullTarget)
    (hMcu : isMcuTarget t = true) :
    (gateZedcCross reg t).isAccepted ↔ reg.loadBe .beMcu = .loaded := by
  obtain ⟨hbe, hos⟩ := mcu_requires_beMcu_and_no_os t hMcu
  rw [zedcCross_accepts_iff_plugins_loaded]
  simp [bePluginClean, osPluginSatisfied, hbe, hos]

/-- Theorem 10 (MCU invariance under OS plugin failures):
    Changing `loadOs` arbitrarily never affects `zedc-cross` on MCU targets. -/
theorem zedcCross_mcu_ignores_os_registry (reg₁ reg₂ : DynlibRegistry) (t : FullTarget)
    (hMcu : isMcuTarget t = true) (hBeEq : reg₁.loadBe .beMcu = reg₂.loadBe .beMcu) :
    gateZedcCross reg₁ t = gateZedcCross reg₂ t := by
  obtain ⟨hbe, hos⟩ := mcu_requires_beMcu_and_no_os t hMcu
  unfold gateZedcCross
  simp [hbe, hos, hBeEq]

/-- Theorem 11 (Fail-closed backend plugin error):
    If `targetBePlugin t` fails to load, `zedc-cross` rejects with `bePluginFailed`. -/
theorem zedcCross_rejects_on_be_failure (reg : DynlibRegistry) (t : FullTarget)
    (hFail : reg.loadBe (targetBePlugin t) ≠ .loaded) :
    gateZedcCross reg t =
      .rejected (.bePluginFailed (targetBePlugin t) (reg.loadBe (targetBePlugin t))) := by
  unfold gateZedcCross
  cases hbe : reg.loadBe (targetBePlugin t) with
  | loaded => exact False.elim (hFail hbe)
  | missing | badAbiVersion | badBlake3Digest => rfl

/-- Theorem 12 (Fail-closed OS plugin error):
    If `targetBePlugin t` loads cleanly but required `os` fails, `zedc-cross` rejects
    with `osPluginFailed`. -/
theorem zedcCross_rejects_on_os_failure (reg : DynlibRegistry) (t : FullTarget)
    (os : OsPlugin) (hBe : reg.loadBe (targetBePlugin t) = .loaded)
    (hos : targetOsPlugin t = some os) (hOsFail : reg.loadOs os ≠ .loaded) :
    gateZedcCross reg t = .rejected (.osPluginFailed os (reg.loadOs os)) := by
  unfold gateZedcCross
  rw [hBe, hos]
  cases hload : reg.loadOs os with
  | loaded => exact False.elim (hOsFail hload)
  | missing | badAbiVersion | badBlake3Digest => simp [hload]

/-- Theorem 13 (Host independence of `zedc-cross`):
    `zedc-cross` produces identical gate decisions regardless of the host profile. -/
theorem zedcCross_host_independent (h₁ h₂ : HostProfile) (reg : DynlibRegistry)
    (t : FullTarget) :
    runTargetGate .zedcCross h₁ reg t = runTargetGate .zedcCross h₂ reg t := by
  rfl

/-- Theorem 14 (Master Two-Binary Target Gate Specification):
    Characterizes acceptance across both `zedc` and `zedc-cross` in one theorem. -/
theorem two_binary_target_gate_sound (bin : BinaryKind) (h : HostProfile)
    (reg : DynlibRegistry) (t : FullTarget) :
    (runTargetGate bin h reg t).isAccepted ↔
      match bin with
      | .zedc => targetHostProfile? t = some h
      | .zedcCross => bePluginClean reg t ∧ osPluginSatisfied reg t := by
  cases bin with
  | zedc => exact zedc_accepts_iff_target_eq_host h t reg
  | zedcCross => exact zedcCross_accepts_iff_plugins_loaded reg t

/-! ## Section 5: Concrete Witnesses & Negative-Control Counterexamples -/

/-- Registry where every plugin fails to load. -/
def emptyRegistry : DynlibRegistry :=
  { loadBe := fun _ => .missing, loadOs := fun _ => .missing }

/-- Registry where only `beMcu` loads cleanly and every OS plugin is missing. -/
def mcuOnlyRegistry : DynlibRegistry :=
  { loadBe := fun | .beMcu => .loaded | _ => .missing
    loadOs := fun _ => .missing }

/-- Positive witness: `zedc` on `x86_64Linux` accepts `x64LinuxElf` even with zero dynlibs. -/
theorem witness_zedc_native_linux_accepts :
    gateZedc .x86_64Linux .x64LinuxElf emptyRegistry =
      .accepted (.staticHost .x86_64Linux .x64LinuxElf) := by
  rfl

/-- Positive witness: `zedc.wasm` accepts both `wasm32Wasi` and `wasm32Standalone`. -/
theorem witness_zedc_wasm_accepts_both :
    gateZedc .wasm32 .wasm32Wasi emptyRegistry =
        .accepted (.staticHost .wasm32 .wasm32Wasi) ∧
      gateZedc .wasm32 .wasm32Standalone emptyRegistry =
        .accepted (.staticHost .wasm32 .wasm32Standalone) := by
  exact ⟨rfl, rfl⟩

/-- Positive witness: `zedc-cross` accepts MCU `mcuRv32imac` with `no-os` when all OS libs fail. -/
theorem witness_zedcCross_mcu_no_os_accepts :
    gateZedcCross mcuOnlyRegistry .mcuRv32imac =
      .accepted (.crossDynlib .mcuRv32imac .beMcu none) := by
  rfl

/-- Negative-control 1: An unsound `zedc` that falls back to `reg.loadBe` violates
    host-only confinement on `zedc.wasm` (accepting foreign `x64LinuxElf`). -/
def unsoundLeakyZedc (h : HostProfile) (t : FullTarget) (reg : DynlibRegistry) : GateResult :=
  if targetMatchesHost h t then
    .accepted (.staticHost h t)
  else
    match reg.loadBe (targetBePlugin t) with
    | .loaded => .accepted (.crossDynlib t (targetBePlugin t) (targetOsPlugin t))
    | _ => .rejected (.hostOnlyCompiler h t)

theorem neg_leaky_zedc_breaks_wasm_confinement :
    ∃ (t : FullTarget) (reg : DynlibRegistry),
      isWasm32Target t = false ∧ (unsoundLeakyZedc .wasm32 t reg).isAccepted := by
  refine ⟨.x64LinuxElf, { loadBe := fun _ => .loaded, loadOs := fun _ => .missing }, rfl, ?_⟩
  simp [unsoundLeakyZedc, targetMatchesHost, GateResult.isAccepted]

/-- Negative-control 2: An unsound `zedc-cross` that ignores `loadOs` accepts `arm64LinuxElf`
    even when `libzed_os_linux` fails ABI verification. -/
def unsoundSkipOsCross (reg : DynlibRegistry) (t : FullTarget) : GateResult :=
  match reg.loadBe (targetBePlugin t) with
  | .loaded => .accepted (.crossDynlib t (targetBePlugin t) (targetOsPlugin t))
  | st => .rejected (.bePluginFailed (targetBePlugin t) st)

theorem neg_skip_os_cross_accepts_broken_os_plugin :
    ∃ (reg : DynlibRegistry) (t : FullTarget) (os : OsPlugin),
      targetOsPlugin t = some os ∧
      reg.loadOs os = .badAbiVersion ∧
      (unsoundSkipOsCross reg t).isAccepted := by
  refine ⟨{ loadBe := fun _ => .loaded, loadOs := fun _ => .badAbiVersion },
    .arm64LinuxElf, .osLinux, rfl, rfl, ?_⟩
  simp [unsoundSkipOsCross, GateResult.isAccepted]

/-- Negative-control 3: An unsound `zedc-cross` that demands an OS plugin for every target
    wrongly rejects bare-metal `mcuCortexM0` even when `libzed_be_mcu` loads cleanly. -/
def unsoundAlwaysRequireOsCross (reg : DynlibRegistry) (t : FullTarget) : GateResult :=
  match reg.loadBe (targetBePlugin t), targetOsPlugin t with
  | .loaded, some os =>
      match reg.loadOs os with
      | .loaded => .accepted (.crossDynlib t (targetBePlugin t) (some os))
      | st => .rejected (.osPluginFailed os st)
  | .loaded, none => .rejected (.osPluginFailed .osLinux .missing)
  | st, _ => .rejected (.bePluginFailed (targetBePlugin t) st)

theorem neg_require_os_breaks_mcu_no_os :
    ∃ (t : FullTarget),
      isMcuTarget t = true ∧
      mcuOnlyRegistry.loadBe .beMcu = .loaded ∧
      ¬ (unsoundAlwaysRequireOsCross mcuOnlyRegistry t).isAccepted := by
  refine ⟨.mcuCortexM0, rfl, rfl, ?_⟩
  simp [unsoundAlwaysRequireOsCross, mcuOnlyRegistry, targetBePlugin, targetOsPlugin,
    GateResult.isAccepted]

/-! ## Section 6: Zero-Trust Kernel Axiom Audit -/

/-- info: 'ZedVerify.W101HostOnlyTargetGate.zedc_accepts_iff_target_eq_host' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedc_accepts_iff_target_eq_host

/-- info: 'ZedVerify.W101HostOnlyTargetGate.zedc_wasm_accepts_iff_wasm32' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedc_wasm_accepts_iff_wasm32

/-- info: 'ZedVerify.W101HostOnlyTargetGate.zedcCross_accepts_iff_plugins_loaded' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedcCross_accepts_iff_plugins_loaded

/-- info: 'ZedVerify.W101HostOnlyTargetGate.zedcCross_mcu_accepts_iff_beMcu_no_os' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedcCross_mcu_accepts_iff_beMcu_no_os

/-- info: 'ZedVerify.W101HostOnlyTargetGate.two_binary_target_gate_sound' depends on axioms: [propext] -/
#guard_msgs in #print axioms two_binary_target_gate_sound

/-- info: 'ZedVerify.W101HostOnlyTargetGate.neg_leaky_zedc_breaks_wasm_confinement' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_leaky_zedc_breaks_wasm_confinement

/-- info: 'ZedVerify.W101HostOnlyTargetGate.neg_skip_os_cross_accepts_broken_os_plugin' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_skip_os_cross_accepts_broken_os_plugin

/-- info: 'ZedVerify.W101HostOnlyTargetGate.neg_require_os_breaks_mcu_no_os' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_require_os_breaks_mcu_no_os

end ZedVerify.W101HostOnlyTargetGate
