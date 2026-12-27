/-
  Zero-Trust Lean 4 Formal Verification (`w101_27_lean_host_only_gate`)
  Repository: ZedPL/zedc (Four Standalone `main` Binaries: Per-Binary CLI Option Sets,
  Structural Host-Only `zedc` / `zedc.wasm`, and `zedc-cross` Orthogonal `ZABI v1` Matrix)
  Module: verify/lean/W101_HostOnlyTargetGate.lean

  Formalizes and machine-checks the four-binary `zedpl` architecture (`zedc`,
  `zedc-cross`, `zedi`, `zedsh`) with distinct per-binary CLI option sets,
  structural host-only compilation (zero foreign-target runtime error gates),
  and orthogonal `ZABI v1` dynlib loading in `zedc-cross`:
    1. Each of the four binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) has a
       distinct standalone `main` entrypoint and its own minimal CLI flag set:
         - Host-only `zedc` (`host_main.zed`) does NOT include `--target`,
           `--backend-dir`, `--list-backends`, `--part`, `--emit`,
           `--standalone`, or `--wasi` — passing any of them returns
           `.unrecognized 2 flag` (standard CLI usage exit code `2`).
         - `zedc-cross` (`cross_main.zed`) owns the multi-target CLI flags and
           excludes `zedi`/`zedsh` flags.
         - `zedi` (`zedi_main.zed`) and `zedsh` (`zedsh_main.zed`) own their
           own REPL/shell flag sets and exclude all cross-target flags and each
           other's exclusive flags.
    2. Host-only `zedc` compiles unconditionally for its baked `HostProfile`
       (and `zedc.wasm` compiles unconditionally to WASM32 parameterized solely
       by `wasi : Bool`, with zero target-slug parameter), strictly ignoring
       dynamic plugin registries and never emitting any foreign or MCU target.
    3. `zedc-cross` accepts target `t` iff its required ISA/accelerator backend
       plugin `libzed_be_*` loads cleanly and — whenever `targetOsPlugin t = some os`
       — its required OS-intrinsic plugin `libzed_os_*` also loads cleanly,
       whereas bare-metal MCU targets require `no-os` (`targetOsPlugin t = none`)
       and succeed iff `libzed_be_mcu` loads cleanly even when all OS plugins fail.
    4. Concrete positive/rejection witnesses, negative-control counterexamples,
       and `#guard_msgs in #print axioms` zero-trust kernel checks.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W101_HostOnlyTargetGate.lean
    bash scripts/check_lean_proofs.sh verify/lean/W101_HostOnlyTargetGate.lean
-/

namespace ZedVerify.W101HostOnlyTargetGate

/-! ## Section 1: Host Profiles, Full Targets, Orthogonal Plugin Axes & 4-Binary CLI -/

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

/-- The unique target compiled by host-only `zedc` on host `h` (with `wasi : Bool`
    selecting WASI vs standalone strictly for `zedc.wasm`). -/
def hostOnlyTarget (h : HostProfile) (wasi : Bool) : FullTarget :=
  match h with
  | .x86_64Linux    => .x64LinuxElf
  | .aarch64Linux   => .arm64LinuxElf
  | .aarch64Macos   => .arm64MacosMacho
  | .x86_64Macos    => .x64MacosMacho
  | .x86_64Windows  => .x64WindowsPe
  | .aarch64Windows => .arm64WindowsPe
  | .wasm32         => if wasi then .wasm32Wasi else .wasm32Standalone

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

/-! ## Section 2: Four Standalone Binaries, Per-Binary CLI Flags & Compilation Semantics -/

/-- The four genuinely separate standalone toolchain binaries. -/
inductive BinaryKind where
  | zedc
  | zedcCross
  | zedi
  | zedsh
  deriving DecidableEq, Repr

/-- CLI flag universe across the four standalone binaries. -/
inductive CliFlag where
  | flagVersion
  | flagHelp
  | flagJson
  | flagOutput
  | flagStrip
  | flagTarget
  | flagBackendDir
  | flagListBackends
  | flagPart
  | flagEmit
  | flagStandalone
  | flagWasi
  | flagEvalE
  | flagBatch
  | flagShellC
  | flagInteractive
  | flagLogin
  | flagInterp
  deriving DecidableEq, Repr

/-- Predicate characterizing cross-compiler-only flags. -/
def isCrossFlag : CliFlag → Bool
  | .flagTarget | .flagBackendDir | .flagListBackends
  | .flagPart | .flagEmit | .flagStandalone | .flagWasi => true
  | _ => false

/-- Exact CLI flag set defined inside each standalone binary's `main`. -/
def binaryCliFlags : BinaryKind → List CliFlag
  | .zedc =>
      [.flagVersion, .flagHelp, .flagJson, .flagOutput, .flagStrip]
  | .zedcCross =>
      [ .flagVersion, .flagHelp, .flagJson, .flagOutput, .flagStrip
      , .flagTarget, .flagBackendDir, .flagListBackends
      , .flagPart, .flagEmit, .flagStandalone, .flagWasi ]
  | .zedi =>
      [.flagVersion, .flagHelp, .flagJson, .flagEvalE, .flagBatch, .flagInterp]
  | .zedsh =>
      [.flagVersion, .flagHelp, .flagJson, .flagShellC, .flagInteractive, .flagLogin, .flagInterp]

/-- Outcome of parsing a CLI flag in a specific standalone binary. -/
inductive CliFlagOutcome where
  | accepted (flag : CliFlag)
  | unrecognized (exitCode : Nat) (flag : CliFlag)
  deriving DecidableEq, Repr

/-- Per-binary CLI flag parser: any flag not defined in `binaryCliFlags bin`
    fails with standard usage exit code `2`. -/
def parseCliFlag (bin : BinaryKind) (flag : CliFlag) : CliFlagOutcome :=
  if (binaryCliFlags bin).contains flag then
    .accepted flag
  else
    .unrecognized 2 flag

/-- Result of attempting to load and verify a `ZABI v1` dynamic plugin. -/
inductive PluginLoadStatus where
  | loaded | missing | badAbiVersion | badBlake3Digest
  deriving DecidableEq, Repr

/-- Dynamic plugin loader state available to `zedc-cross` at runtime. -/
structure DynlibRegistry where
  loadBe : BePlugin → PluginLoadStatus
  loadOs : OsPlugin → PluginLoadStatus

/-- Fail-closed `zedc-cross` dynamic plugin loader errors. -/
inductive CrossGateError where
  | bePluginFailed (be : BePlugin) (status : PluginLoadStatus)
  | osPluginFailed (os : OsPlugin) (status : PluginLoadStatus)
  deriving DecidableEq, Repr

/-- Certified compilation plan emitted by host-only `zedc` (unconditional, zero dynlibs). -/
structure StaticHostPlan where
  host : HostProfile
  target : FullTarget
  usedDynlib : Bool
  deriving DecidableEq, Repr

/-- Certified compilation plan emitted by `zedc-cross` after verifying orthogonal plugins. -/
structure CrossDynlibPlan where
  target : FullTarget
  be : BePlugin
  os : Option OsPlugin
  deriving DecidableEq, Repr

/-- Outcome of running the `zedc-cross` dynamic backend target gate. -/
inductive CrossGateResult where
  | accepted (plan : CrossDynlibPlan)
  | rejected (err : CrossGateError)
  deriving DecidableEq, Repr

/-- Host-only static `zedc` planner: takes NO target-slug parameter, ignores
    `DynlibRegistry`, and always emits strictly `hostOnlyTarget h wasi`. -/
def planHostOnlyZedc (h : HostProfile) (wasi : Bool) (_reg : DynlibRegistry) : StaticHostPlan :=
  { host := h, target := hostOnlyTarget h wasi, usedDynlib := false }

/-- Orthogonal `ZABI v1` dynamic matrix `zedc-cross` target gate. -/
def gateZedcCross (reg : DynlibRegistry) (t : FullTarget) : CrossGateResult :=
  match reg.loadBe (targetBePlugin t) with
  | .loaded =>
      match targetOsPlugin t with
      | none => .accepted { target := t, be := targetBePlugin t, os := none }
      | some os =>
          match reg.loadOs os with
          | .loaded => .accepted { target := t, be := targetBePlugin t, os := some os }
          | st => .rejected (.osPluginFailed os st)
  | st => .rejected (.bePluginFailed (targetBePlugin t) st)

/-- Acceptance predicate on `CrossGateResult`. -/
def CrossGateResult.isAccepted : CrossGateResult → Prop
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

/-! ## Section 3: Per-Binary CLI Separation & Structural Host-Only Theorems -/

/-- Theorem 1 (Host-Only `zedc` Rejects All Cross Flags as Unrecognized Usage Exit 2):
    `--target`, `--backend-dir`, `--list-backends`, `--part`, `--emit`,
    `--standalone`, and `--wasi` are absent from `zedc`'s CLI option set. -/
theorem zedc_rejects_cross_flags_exit2 (f : CliFlag) (hCross : isCrossFlag f = true) :
    parseCliFlag .zedc f = .unrecognized 2 f := by
  cases f <;> simp [isCrossFlag, parseCliFlag, binaryCliFlags] at hCross ⊢

/-- Theorem 2 (`zedc-cross` Accepts All Cross Flags and Rejects `zedi`/`zedsh` Flags):
    Cross-target flags belong exclusively to `zedc-cross`. -/
theorem zedcCross_owns_cross_flags_and_excludes_peers :
    (∀ f, isCrossFlag f = true → parseCliFlag .zedcCross f = .accepted f) ∧
    parseCliFlag .zedcCross .flagEvalE = .unrecognized 2 .flagEvalE ∧
    parseCliFlag .zedcCross .flagShellC = .unrecognized 2 .flagShellC := by
  refine ⟨?_, rfl, rfl⟩
  intro f hCross
  cases f <;> simp [isCrossFlag, parseCliFlag, binaryCliFlags] at hCross ⊢

/-- Theorem 3 (`zedi` and `zedsh` Reject All Cross Flags & Are Mutually Disjoint):
    Neither `zedi` nor `zedsh` exposes cross-compiler options, `zedi` rejects `-c`,
    and `zedsh` rejects `-e` and `--batch`. -/
theorem zedi_zedsh_cli_separation :
    (∀ f, isCrossFlag f = true →
      parseCliFlag .zedi f = .unrecognized 2 f ∧
      parseCliFlag .zedsh f = .unrecognized 2 f) ∧
    parseCliFlag .zedi .flagShellC = .unrecognized 2 .flagShellC ∧
    parseCliFlag .zedsh .flagEvalE = .unrecognized 2 .flagEvalE ∧
    parseCliFlag .zedsh .flagBatch = .unrecognized 2 .flagBatch := by
  refine ⟨?_, rfl, rfl, rfl⟩
  intro f hCross
  cases f <;> simp [isCrossFlag, parseCliFlag, binaryCliFlags] at hCross ⊢

/-- Theorem 4 (Host-Only `zedc` Always Targets `h` Statically):
    For every host `h`, `wasi` mode, and arbitrary `DynlibRegistry`, `planHostOnlyZedc`
    emits a target whose host profile is `some h` with `usedDynlib = false`. -/
theorem hostOnlyZedc_always_matches_host (h : HostProfile) (wasi : Bool)
    (reg : DynlibRegistry) :
    targetHostProfile? (planHostOnlyZedc h wasi reg).target = some h ∧
    (planHostOnlyZedc h wasi reg).usedDynlib = false := by
  cases h <;> cases wasi <;> simp [planHostOnlyZedc, hostOnlyTarget, targetHostProfile?]

/-- Theorem 5 (`zedc.wasm` Unconditional WASM32 Emission):
    `zedc.wasm` takes only `wasi : Bool` (zero target-slug dispatch) and emits
    `.wasm32Wasi` iff `wasi = true` and `.wasm32Standalone` iff `wasi = false`. -/
theorem zedc_wasm_unconditional_wasm32 (wasi : Bool) (reg : DynlibRegistry) :
    isWasm32Target (planHostOnlyZedc .wasm32 wasi reg).target = true ∧
    ((planHostOnlyZedc .wasm32 wasi reg).target = .wasm32Wasi ↔ wasi = true) ∧
    ((planHostOnlyZedc .wasm32 wasi reg).target = .wasm32Standalone ↔ wasi = false) := by
  cases wasi <;> simp [planHostOnlyZedc, hostOnlyTarget, isWasm32Target]

/-- Theorem 6 (Dynamic Plugin Invariance of Host-Only `zedc`):
    `planHostOnlyZedc` is strictly invariant under arbitrary `DynlibRegistry` changes. -/
theorem zedc_ignores_dynlib_registry (h : HostProfile) (wasi : Bool)
    (reg₁ reg₂ : DynlibRegistry) :
    planHostOnlyZedc h wasi reg₁ = planHostOnlyZedc h wasi reg₂ := by
  rfl

/-- Theorem 7 (Host Partition Disjointness):
    Distinct host profiles never emit the same target from `planHostOnlyZedc`. -/
theorem zedc_host_partition_disjoint (h₁ h₂ : HostProfile) (w₁ w₂ : Bool)
    (reg₁ reg₂ : DynlibRegistry)
    (heq : (planHostOnlyZedc h₁ w₁ reg₁).target = (planHostOnlyZedc h₂ w₂ reg₂).target) :
    h₁ = h₂ := by
  have hp₁ := (hostOnlyZedc_always_matches_host h₁ w₁ reg₁).1
  have hp₂ := (hostOnlyZedc_always_matches_host h₂ w₂ reg₂).1
  rw [heq] at hp₁
  rw [hp₁] at hp₂
  exact Option.some.inj hp₂

/-- Theorem 8 (MCU Structural Exclusion from Host-Only `zedc`):
    Host-only `zedc` never emits any bare-metal MCU target on any host. -/
theorem zedc_never_emits_mcu (h : HostProfile) (wasi : Bool) (reg : DynlibRegistry) :
    isMcuTarget (planHostOnlyZedc h wasi reg).target = false := by
  cases h <;> cases wasi <;> rfl

/-! ## Section 4: Orthogonal Dynlib Matrix `zedc-cross` Theorems -/

/-- Theorem 9 (`zedc-cross` accepts iff required `be` and `os` plugins load cleanly):
    `zedc-cross` accepts `t` if and only if `targetBePlugin t` loads cleanly AND either
    `t` is bare-metal (`targetOsPlugin t = none`) or `targetOsPlugin t = some os` loads cleanly. -/
theorem zedcCross_accepts_iff_plugins_loaded (reg : DynlibRegistry) (t : FullTarget) :
    (gateZedcCross reg t).isAccepted ↔ bePluginClean reg t ∧ osPluginSatisfied reg t := by
  unfold gateZedcCross bePluginClean osPluginSatisfied
  cases hbe : reg.loadBe (targetBePlugin t) with
  | loaded =>
      cases hos : targetOsPlugin t with
      | none => simp [CrossGateResult.isAccepted]
      | some os =>
          cases hload : reg.loadOs os <;> simp [CrossGateResult.isAccepted, hload]
  | missing | badAbiVersion | badBlake3Digest =>
      simp [CrossGateResult.isAccepted]

/-- Theorem 10 (OS-hosted targets require BOTH `be` and `os` plugins):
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

/-- Theorem 11 (MCU `no-os` acceptance):
    For any MCU target, `zedc-cross` accepts if and only if `beMcu` loads cleanly,
    with zero dependency on any OS plugin. -/
theorem zedcCross_mcu_accepts_iff_beMcu_no_os (reg : DynlibRegistry) (t : FullTarget)
    (hMcu : isMcuTarget t = true) :
    (gateZedcCross reg t).isAccepted ↔ reg.loadBe .beMcu = .loaded := by
  obtain ⟨hbe, hos⟩ := mcu_requires_beMcu_and_no_os t hMcu
  rw [zedcCross_accepts_iff_plugins_loaded]
  simp [bePluginClean, osPluginSatisfied, hbe, hos]

/-- Theorem 12 (MCU invariance under OS plugin failures):
    Changing `loadOs` arbitrarily never affects `zedc-cross` on MCU targets. -/
theorem zedcCross_mcu_ignores_os_registry (reg₁ reg₂ : DynlibRegistry) (t : FullTarget)
    (hMcu : isMcuTarget t = true) (hBeEq : reg₁.loadBe .beMcu = reg₂.loadBe .beMcu) :
    gateZedcCross reg₁ t = gateZedcCross reg₂ t := by
  obtain ⟨hbe, hos⟩ := mcu_requires_beMcu_and_no_os t hMcu
  unfold gateZedcCross
  simp [hbe, hos, hBeEq]

/-- Theorem 13 (Fail-closed backend plugin error):
    If `targetBePlugin t` fails to load, `zedc-cross` rejects with `bePluginFailed`. -/
theorem zedcCross_rejects_on_be_failure (reg : DynlibRegistry) (t : FullTarget)
    (hFail : reg.loadBe (targetBePlugin t) ≠ .loaded) :
    gateZedcCross reg t =
      .rejected (.bePluginFailed (targetBePlugin t) (reg.loadBe (targetBePlugin t))) := by
  unfold gateZedcCross
  cases hbe : reg.loadBe (targetBePlugin t) with
  | loaded => exact False.elim (hFail hbe)
  | missing | badAbiVersion | badBlake3Digest => rfl

/-- Theorem 14 (Fail-closed OS plugin error):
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

/-! ## Section 5: Concrete Witnesses & Negative-Control Counterexamples -/

/-- Registry where every plugin fails to load. -/
def emptyRegistry : DynlibRegistry :=
  { loadBe := fun _ => .missing, loadOs := fun _ => .missing }

/-- Registry where only `beMcu` loads cleanly and every OS plugin is missing. -/
def mcuOnlyRegistry : DynlibRegistry :=
  { loadBe := fun | .beMcu => .loaded | _ => .missing
    loadOs := fun _ => .missing }

/-- Positive witness: `zedc` on `x86_64Linux` emits `x64LinuxElf` with zero dynlibs
    and rejects `--target` as an unrecognized CLI option (exit code 2). -/
theorem witness_zedc_native_linux :
    planHostOnlyZedc .x86_64Linux false emptyRegistry =
      { host := .x86_64Linux, target := .x64LinuxElf, usedDynlib := false } ∧
    parseCliFlag .zedc .flagTarget = .unrecognized 2 .flagTarget := by
  exact ⟨rfl, rfl⟩

/-- Positive witness: `zedc.wasm` emits both `wasm32Wasi` (`wasi = true`) and
    `wasm32Standalone` (`wasi = false`) unconditionally with zero dynlibs. -/
theorem witness_zedc_wasm_both_modes :
    planHostOnlyZedc .wasm32 true emptyRegistry =
      { host := .wasm32, target := .wasm32Wasi, usedDynlib := false } ∧
    planHostOnlyZedc .wasm32 false emptyRegistry =
      { host := .wasm32, target := .wasm32Standalone, usedDynlib := false } := by
  exact ⟨rfl, rfl⟩

/-- Positive witness: `zedc-cross` accepts MCU `mcuRv32imac` with `no-os` when all OS libs fail. -/
theorem witness_zedcCross_mcu_no_os_accepts :
    gateZedcCross mcuOnlyRegistry .mcuRv32imac =
      .accepted { target := .mcuRv32imac, be := .beMcu, os := none } := by
  rfl

/-- Negative-control 1: An unsound `zedc` CLI that exposes `--target` leaks cross
    flags into the host-only binary. -/
def unsoundLeakyZedcFlags : List CliFlag := .flagTarget :: binaryCliFlags .zedc

theorem neg_leaky_zedc_cli_exposes_target_flag :
    ∃ f, isCrossFlag f = true ∧ f ∈ unsoundLeakyZedcFlags := by
  exact ⟨.flagTarget, rfl, by simp [unsoundLeakyZedcFlags]⟩

/-- Negative-control 2: An unsound `zedc-cross` that ignores `loadOs` accepts `arm64LinuxElf`
    even when `libzed_os_linux` fails ABI verification. -/
def unsoundSkipOsCross (reg : DynlibRegistry) (t : FullTarget) : CrossGateResult :=
  match reg.loadBe (targetBePlugin t) with
  | .loaded => .accepted { target := t, be := targetBePlugin t, os := targetOsPlugin t }
  | st => .rejected (.bePluginFailed (targetBePlugin t) st)

theorem neg_skip_os_cross_accepts_broken_os_plugin :
    ∃ (reg : DynlibRegistry) (t : FullTarget) (os : OsPlugin),
      targetOsPlugin t = some os ∧
      reg.loadOs os = .badAbiVersion ∧
      (unsoundSkipOsCross reg t).isAccepted := by
  refine ⟨{ loadBe := fun _ => .loaded, loadOs := fun _ => .badAbiVersion },
    .arm64LinuxElf, .osLinux, rfl, rfl, ?_⟩
  simp [unsoundSkipOsCross, CrossGateResult.isAccepted]

/-- Negative-control 3: An unsound `zedc-cross` that demands an OS plugin for every target
    wrongly rejects bare-metal `mcuCortexM0` even when `libzed_be_mcu` loads cleanly. -/
def unsoundAlwaysRequireOsCross (reg : DynlibRegistry) (t : FullTarget) : CrossGateResult :=
  match reg.loadBe (targetBePlugin t), targetOsPlugin t with
  | .loaded, some os =>
      match reg.loadOs os with
      | .loaded => .accepted { target := t, be := targetBePlugin t, os := some os }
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
    CrossGateResult.isAccepted]

/-! ## Section 6: Zero-Trust Kernel Axiom Audit -/

/-- info: 'ZedVerify.W101HostOnlyTargetGate.zedc_rejects_cross_flags_exit2' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedc_rejects_cross_flags_exit2

/-- info: 'ZedVerify.W101HostOnlyTargetGate.hostOnlyZedc_always_matches_host' depends on axioms: [propext] -/
#guard_msgs in #print axioms hostOnlyZedc_always_matches_host

/-- info: 'ZedVerify.W101HostOnlyTargetGate.zedc_wasm_unconditional_wasm32' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedc_wasm_unconditional_wasm32

/-- info: 'ZedVerify.W101HostOnlyTargetGate.zedcCross_accepts_iff_plugins_loaded' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedcCross_accepts_iff_plugins_loaded

/-- info: 'ZedVerify.W101HostOnlyTargetGate.zedcCross_mcu_accepts_iff_beMcu_no_os' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedcCross_mcu_accepts_iff_beMcu_no_os

/-- info: 'ZedVerify.W101HostOnlyTargetGate.neg_leaky_zedc_cli_exposes_target_flag' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_leaky_zedc_cli_exposes_target_flag

/-- info: 'ZedVerify.W101HostOnlyTargetGate.neg_skip_os_cross_accepts_broken_os_plugin' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_skip_os_cross_accepts_broken_os_plugin

/-- info: 'ZedVerify.W101HostOnlyTargetGate.neg_require_os_breaks_mcu_no_os' depends on axioms: [propext] -/
#guard_msgs in #print axioms neg_require_os_breaks_mcu_no_os

end ZedVerify.W101HostOnlyTargetGate
