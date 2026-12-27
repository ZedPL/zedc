/-
  Zero-Trust Lean 4 Formal Verification (`w98_lean_06_host_only_confinement`)
  Repository: ZedPL/zedc (Four Standalone `main` Binaries, Per-Binary CLI Option Sets,
  and Partial-Evaluation / Tree-Shaken Structural Confinement)
  Module: verify/lean/host_only_confinement_proof.lean

  Formalizes and proves structural confinement across ZedPL's four genuinely
  separate standalone `main` binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`),
  where each binary defines its own minimal CLI option set in its own `main`
  entrypoint and includes strictly what it needs via compile-time partial
  evaluation (PE) and dead-code tree-shaking:
    1. Host platform & target triple model covering all hosted native platforms
       (`x86_64`, `aarch64`, `riscv64` across Linux/macOS/Windows/FreeBSD),
       the `wasm32` host platform (`zedc.wasm`), and cross-only targets
       (MCU, FPGA, GPU), with non-empty, ISA-confined, pairwise-disjoint host
       target sets.
    2. Four disjoint standalone `main` entrypoints (`host_main.zed`,
       `cross_main.zed`, `zedi_main.zed`, `zedsh_main.zed`) with injective
       binary-to-entrypoint mapping (zero `argv[0]` symlink dispatch).
    3. Distinct per-binary CLI option sets:
         - Host-only `zedc` (`host_main.zed`) has NO `--target`,
           `--backend-dir`, `--list-backends`, `--part`, `--emit`,
           `--standalone`, or `--wasi` options; passing any of them is simply
           an unrecognized CLI option returning usage exit code `2`.
         - `zedc-cross` (`cross_main.zed`) owns the multi-target CLI option set
           and excludes `zedi` / `zedsh` options.
         - `zedi` (`zedi_main.zed`) owns REPL/interpreter options (`-e`,
           `--batch`, `--interp`, editor) and excludes compiler cross options
           and `zedsh`-only options.
         - `zedsh` (`zedsh_main.zed`) owns shell options (`-c`, `-i`, `-l`,
           `--interp`) and excludes compiler cross options and `zedi`-only
           options.
    4. Partial-evaluation + tree-shaken dependency closure theorems:
         - `zedc` links strictly `hostIsa h` (zero foreign ISA backends, zero
           `ZABI v1` dynamic loader, zero `zedi`, zero `zedsh`).
         - `zedc-cross` links `hostIsa h` + the `ZABI v1` dynamic loader (zero
           `zedi`, zero `zedsh`).
         - `zedi` and `zedsh` exclude all AOT/cross compiler backends, the
           `ZABI v1` loader, LSP/MCP, and each other.
    5. Structural host-only compilation soundness: host-only `zedc` compiles
       unconditionally to `hostTargetSet h` with `isa = hostIsa h` and
       `usedDynamicPlugin = false` (no foreign-target runtime dispatch at all),
       strictly invariant under arbitrary external plugin lists, paired with
       concrete witnesses, negative controls, and `#guard_msgs in #print axioms`
       zero-trust kernel checks.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/host_only_confinement_proof.lean
    bash scripts/check_lean_proofs.sh verify/lean/host_only_confinement_proof.lean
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
    including the self-hosted `wasm32` host (`zedc.wasm`). -/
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

/-- All compilation target triples recognized by `zedc-cross`. -/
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

/-- The single ISA backend compiled into `zedc` for host platform `h`. -/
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

/-- Statically compiled host target set for host platform `h`.
    Native hosts compile strictly for their own host triple;
    `wasm32` (`zedc.wasm`) compiles unconditionally to WASM32. -/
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

/-- Targets that have no corresponding `HostPlatform` and exist only in `zedc-cross`. -/
def isCrossOnlyTarget : TargetTriple → Bool
  | .armCortexM | .avr8 | .xtensa
  | .kintex7Fpga
  | .ptxGpu | .spirvGpu | .metalAirGpu => true
  | _ => false

/-- Theorem 1: Every host platform (including `wasm32`) has a non-empty host target set. -/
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

/-- Theorem 3: Distinct host platforms have pairwise disjoint host target sets. -/
theorem hostTargetSet_pairwise_disjoint (h₁ h₂ : HostPlatform) (hne : h₁ ≠ h₂)
    (t : TargetTriple) (hm₁ : t ∈ hostTargetSet h₁) : t ∉ hostTargetSet h₂ := by
  cases h₁ <;> cases h₂
  all_goals first
    | exact absurd rfl hne
    | (simp [hostTargetSet] at hm₁ ⊢
       try (subst hm₁; decide)
       try (rcases hm₁ with rfl | rfl | rfl <;> decide))

/-- Theorem 4: No cross-only target (MCU, FPGA, GPU) ever belongs to any host
    platform's statically compiled target set. -/
theorem crossOnly_not_in_hostTargetSet (h : HostPlatform) (t : TargetTriple)
    (hcross : isCrossOnlyTarget t = true) : t ∉ hostTargetSet h := by
  cases h <;> cases t <;> simp [isCrossOnlyTarget, hostTargetSet] at hcross ⊢

/-! ## Section 2: Four Standalone `main` Binaries, Entrypoints & CLI Option Sets -/

/-- The four genuinely separate standalone toolchain binaries shipped by `zedpl`. -/
inductive StandaloneBinary where
  | zedc
  | zedcCross
  | zedi
  | zedsh
  deriving DecidableEq, Repr

/-- Dedicated pure-Zed `main` source entrypoint for each standalone binary. -/
inductive MainEntrypoint where
  | hostMain   -- `zed/selfhost/zedc_full/host_main.zed`
  | crossMain  -- `zed/selfhost/zedc_full/cross_main.zed`
  | zediMain   -- `zed/selfhost/zedc_full/zedi_main.zed`
  | zedshMain  -- `zed/selfhost/zedc_full/zedsh_main.zed`
  deriving DecidableEq, Repr

/-- Canonical mapping from each packaged binary to its dedicated `main` file. -/
def entrypointOf : StandaloneBinary → MainEntrypoint
  | .zedc      => .hostMain
  | .zedcCross => .crossMain
  | .zedi      => .zediMain
  | .zedsh     => .zedshMain

/-- Theorem 5 (Disjoint Standalone Entrypoints): Each of the four binaries has
    its own distinct `main` entrypoint (zero `argv[0]` symlink sharing). -/
theorem entrypointOf_injective {b₁ b₂ : StandaloneBinary}
    (h : entrypointOf b₁ = entrypointOf b₂) : b₁ = b₂ := by
  cases b₁ <;> cases b₂ <;> simp [entrypointOf] at h ⊢

/-- Universe of CLI options across the `zedpl` toolchain. -/
inductive CliOption where
  | optVersion
  | optHelp
  | optJson
  | optOutput
  | optStrip
  | optDenyWarnings
  | optLsp
  | optMcp
  | optTarget
  | optBackendDir
  | optListBackends
  | optPart
  | optEmit
  | optStandalone
  | optWasi
  | optEvalE
  | optBatch
  | optReplEditor
  | optShellC
  | optInteractive
  | optLogin
  | optInterp
  deriving DecidableEq, Repr

/-- Predicate identifying cross-compiler-only CLI options. -/
def isCrossOnlyCliOption : CliOption → Bool
  | .optTarget | .optBackendDir | .optListBackends
  | .optPart | .optEmit | .optStandalone | .optWasi => true
  | _ => false

/-- Exact per-binary CLI option set defined inside each standalone `main`. -/
def cliOptionSet : StandaloneBinary → List CliOption
  | .zedc =>
      [ .optVersion, .optHelp, .optJson
      , .optOutput, .optStrip, .optDenyWarnings
      , .optLsp, .optMcp ]
  | .zedcCross =>
      [ .optVersion, .optHelp, .optJson
      , .optOutput, .optStrip, .optDenyWarnings
      , .optTarget, .optBackendDir, .optListBackends
      , .optPart, .optEmit, .optStandalone, .optWasi ]
  | .zedi =>
      [ .optVersion, .optHelp, .optJson
      , .optEvalE, .optBatch, .optReplEditor, .optInterp ]
  | .zedsh =>
      [ .optVersion, .optHelp, .optJson
      , .optShellC, .optInteractive, .optLogin, .optInterp ]

/-- POSIX/Zed standard CLI usage error exit code for unrecognized options. -/
def USAGE_EXIT_CODE : Nat := 2

/-- Result of parsing a CLI option against a binary's own option table. -/
inductive CliParseResult where
  | recognized (opt : CliOption)
  | unrecognizedOption (exitCode : Nat) (opt : CliOption)
  deriving DecidableEq, Repr

/-- Per-binary CLI option parser defined in each standalone `main`.
    Any option absent from `cliOptionSet b` is simply an unrecognized CLI
    option returning usage exit code `2`. -/
def parseCliOption (b : StandaloneBinary) (opt : CliOption) : CliParseResult :=
  if (cliOptionSet b).contains opt then
    .recognized opt
  else
    .unrecognizedOption USAGE_EXIT_CODE opt

/-- Theorem 6 (Host-Only `zedc` Has Zero Cross CLI Options):
    Every cross-target option (`--target`, `--backend-dir`, `--list-backends`,
    `--part`, `--emit`, `--standalone`, `--wasi`) is absent from `zedc`'s CLI
    option set and parses as `.unrecognizedOption 2 opt`. -/
theorem zedc_rejects_all_cross_cli_options_as_usage_exit2 (opt : CliOption)
    (hcross : isCrossOnlyCliOption opt = true) :
    opt ∉ cliOptionSet .zedc ∧
    parseCliOption .zedc opt = .unrecognizedOption 2 opt := by
  cases opt <;> simp [isCrossOnlyCliOption, cliOptionSet, parseCliOption, USAGE_EXIT_CODE] at hcross ⊢

/-- Theorem 7 (`zedc-cross` Owns Every Cross CLI Option):
    Every cross-target CLI option is recognized by `zedc-cross`. -/
theorem zedcCross_recognizes_all_cross_cli_options (opt : CliOption)
    (hcross : isCrossOnlyCliOption opt = true) :
    parseCliOption .zedcCross opt = .recognized opt := by
  cases opt <;> simp [isCrossOnlyCliOption, cliOptionSet, parseCliOption] at hcross ⊢

/-- Theorem 8 (`zedi` and `zedsh` Exclude All Cross CLI Options and Each Other's Flags):
    Neither `zedi` nor `zedsh` accepts any cross-target flag, `zedi` rejects `-c`,
    and `zedsh` rejects `-e`. -/
theorem zedi_and_zedsh_cli_disjoint :
    (∀ opt, isCrossOnlyCliOption opt = true →
      parseCliOption .zedi opt = .unrecognizedOption 2 opt ∧
      parseCliOption .zedsh opt = .unrecognizedOption 2 opt) ∧
    parseCliOption .zedi .optShellC = .unrecognizedOption 2 .optShellC ∧
    parseCliOption .zedsh .optEvalE = .unrecognizedOption 2 .optEvalE := by
  refine ⟨?_, rfl, rfl⟩
  intro opt hcross
  cases opt <;> simp [isCrossOnlyCliOption, cliOptionSet, parseCliOption, USAGE_EXIT_CODE] at hcross ⊢

/-! ## Section 3: Partial-Evaluation + Tree-Shaken Dependency Closures -/

/-- Coarse-grained compiler/runtime subsystems subject to `S0` PE + tree-shaking. -/
inductive Subsystem where
  | compilerFrontEnd
  | hostBackend (isa : IsaBackend)
  | foreignBackend (isa : IsaBackend)
  | zabiDynlibLoader
  | lspMcpServer
  | replInterpreter
  | shellRuntime
  deriving DecidableEq, Repr

/-- Exact dependency closure retained after compile-time partial evaluation and
    dead-code tree-shaking for each of the four standalone `main` binaries on host `h`. -/
def treeShakenClosure (h : HostPlatform) : StandaloneBinary → List Subsystem
  | .zedc      => [.compilerFrontEnd, .hostBackend (hostIsa h), .lspMcpServer]
  | .zedcCross => [.compilerFrontEnd, .hostBackend (hostIsa h), .zabiDynlibLoader]
  | .zedi      => [.compilerFrontEnd, .replInterpreter]
  | .zedsh     => [.compilerFrontEnd, .shellRuntime]

/-- Theorem 9 (Host-Only `zedc` Tree-Shaken Structural Confinement):
    On every host `h`, `zedc` links strictly `hostIsa h` and contains:
      - zero foreign backends (`foreignBackend isa` for any `isa`),
      - zero other host backends (`hostBackend isa` iff `isa = hostIsa h`),
      - zero `ZABI v1` dynamic loader,
      - zero `zedi` REPL interpreter, and
      - zero `zedsh` shell runtime. -/
theorem zedc_tree_shaken_structural_confinement (h : HostPlatform) (isa : IsaBackend) :
    (.hostBackend isa ∈ treeShakenClosure h .zedc ↔ isa = hostIsa h) ∧
    .foreignBackend isa ∉ treeShakenClosure h .zedc ∧
    .zabiDynlibLoader ∉ treeShakenClosure h .zedc ∧
    .replInterpreter ∉ treeShakenClosure h .zedc ∧
    .shellRuntime ∉ treeShakenClosure h .zedc := by
  simp [treeShakenClosure]

/-- Theorem 10 (`zedc-cross` Tree-Shaken Separation):
    `zedc-cross` retains the `ZABI v1` dynamic loader and excludes `zedi`, `zedsh`,
    and statically linked foreign backends. -/
theorem zedcCross_tree_shaken_minimal (h : HostPlatform) (isa : IsaBackend) :
    .zabiDynlibLoader ∈ treeShakenClosure h .zedcCross ∧
    .foreignBackend isa ∉ treeShakenClosure h .zedcCross ∧
    .replInterpreter ∉ treeShakenClosure h .zedcCross ∧
    .shellRuntime ∉ treeShakenClosure h .zedcCross := by
  simp [treeShakenClosure]

/-- Theorem 11 (`zedi` Tree-Shaken Minimality):
    `zedi` retains `.replInterpreter` and excludes every AOT/cross backend,
    the `ZABI v1` loader, `zedsh`, and LSP/MCP. -/
theorem zedi_tree_shaken_minimal (h : HostPlatform) (isa : IsaBackend) :
    .replInterpreter ∈ treeShakenClosure h .zedi ∧
    .hostBackend isa ∉ treeShakenClosure h .zedi ∧
    .foreignBackend isa ∉ treeShakenClosure h .zedi ∧
    .zabiDynlibLoader ∉ treeShakenClosure h .zedi ∧
    .shellRuntime ∉ treeShakenClosure h .zedi ∧
    .lspMcpServer ∉ treeShakenClosure h .zedi := by
  simp [treeShakenClosure]

/-- Theorem 12 (`zedsh` Tree-Shaken Minimality):
    `zedsh` retains `.shellRuntime` and excludes every AOT/cross backend,
    the `ZABI v1` loader, `zedi`, and LSP/MCP. -/
theorem zedsh_tree_shaken_minimal (h : HostPlatform) (isa : IsaBackend) :
    .shellRuntime ∈ treeShakenClosure h .zedsh ∧
    .hostBackend isa ∉ treeShakenClosure h .zedsh ∧
    .foreignBackend isa ∉ treeShakenClosure h .zedsh ∧
    .zabiDynlibLoader ∉ treeShakenClosure h .zedsh ∧
    .replInterpreter ∉ treeShakenClosure h .zedsh ∧
    .lspMcpServer ∉ treeShakenClosure h .zedsh := by
  simp [treeShakenClosure]

/-! ## Section 4: Structural Host Compilation & Cross-Compiler Separation -/

/-- Host-only compilation artifact emitted by `zedc` (`host_main.zed`) or `zedc.wasm`. -/
structure CompiledArtifact where
  host : HostPlatform
  target : TargetTriple
  isa : IsaBackend
  usedDynamicPlugin : Bool
  deriving DecidableEq, Repr

/-- The unique target emitted by host-only `zedc` for host `h` (with `wasi : Bool`
    selecting WASI Preview 1 vs standalone strictly when `h = .wasm32`).
    Notice there is NO target-slug parameter at all. -/
def hostCompiledTarget (h : HostPlatform) (wasi : Bool) : TargetTriple :=
  match h with
  | .x86_64Linux    => .x86_64Linux
  | .x86_64Macos    => .x86_64Macos
  | .x86_64Windows  => .x86_64Windows
  | .x86_64Freebsd  => .x86_64Freebsd
  | .aarch64Linux   => .aarch64Linux
  | .aarch64Macos   => .aarch64Macos
  | .aarch64Windows => .aarch64Windows
  | .aarch64Freebsd => .aarch64Freebsd
  | .riscv64Linux   => .riscv64Linux
  | .riscv64Freebsd => .riscv64Freebsd
  | .wasm32         => if wasi then .wasm32Wasip1 else .wasm32Standalone

/-- Total structural host-only compilation in `zedc`: always emits for
    `hostCompiledTarget h wasi` using `hostIsa h`, never loads dynamic plugins,
    and ignores arbitrary external plugin lists. -/
def zedcCompileHost (h : HostPlatform) (wasi : Bool)
    (_externalPlugins : List IsaBackend) : CompiledArtifact :=
  { host := h
    target := hostCompiledTarget h wasi
    isa := hostIsa h
    usedDynamicPlugin := false }

/-- Cross-compiler dispatch errors in `zedc-cross` (`cross_main.zed`). -/
inductive CrossCompileError where
  | backendPluginNotFound (host : HostPlatform) (requested : TargetTriple)
  deriving DecidableEq, Repr

/-- Result of target compilation in `zedc-cross`. -/
inductive CrossCompileResult where
  | accepted (artifact : CompiledArtifact)
  | rejected (err : CrossCompileError)
  deriving DecidableEq, Repr

/-- Multi-target compilation in `zedc-cross` using `hostTargetSet h` statically
    and dynamically loaded `ZABI v1` backend plugins for foreign targets. -/
def zedcCrossCompile (h : HostPlatform) (t : TargetTriple)
    (availablePlugins : List IsaBackend) : CrossCompileResult :=
  if (hostTargetSet h).contains t then
    .accepted
      { host := h
        target := t
        isa := targetIsa t
        usedDynamicPlugin := false }
  else if availablePlugins.contains (targetIsa t) then
    .accepted
      { host := h
        target := t
        isa := targetIsa t
        usedDynamicPlugin := true }
  else
    .rejected (.backendPluginNotFound h t)

/-- Theorem 13 (Structural Host Confinement by Construction):
    Every artifact produced by `zedcCompileHost h wasi plugins` belongs to
    `hostTargetSet h`, uses strictly `hostIsa h`, matches `targetIsa`, and
    never loads a dynamic plugin. -/
theorem zedcCompileHost_always_confined (h : HostPlatform) (wasi : Bool)
    (plugins : List IsaBackend) :
    let a := zedcCompileHost h wasi plugins
    a.host = h ∧
    a.target ∈ hostTargetSet h ∧
    a.isa = hostIsa h ∧
    targetIsa a.target = hostIsa h ∧
    a.usedDynamicPlugin = false := by
  cases h <;> cases wasi <;> simp [zedcCompileHost, hostCompiledTarget, hostTargetSet, targetIsa, hostIsa]

/-- Theorem 14 (External Plugin Non-Interference):
    Supplying arbitrary external plugin lists has zero effect on `zedcCompileHost`. -/
theorem zedcCompileHost_plugin_invariant (h : HostPlatform) (wasi : Bool)
    (p₁ p₂ : List IsaBackend) :
    zedcCompileHost h wasi p₁ = zedcCompileHost h wasi p₂ := by
  rfl

/-- Theorem 15 (Exact `zedc.wasm` Unconditional WASM32 Emission):
    `zedc.wasm` compiles unconditionally to `.wasm32Wasip1` (`wasi = true`) or
    `.wasm32Standalone` (`wasi = false`) with zero target-slug dispatch. -/
theorem zedc_wasm_unconditional_wasm32 (wasi : Bool) (plugins : List IsaBackend) :
    (zedcCompileHost .wasm32 wasi plugins).isa = .wasm32 ∧
    ((zedcCompileHost .wasm32 wasi plugins).target = .wasm32Wasip1 ↔ wasi = true) ∧
    ((zedcCompileHost .wasm32 wasi plugins).target = .wasm32Standalone ↔ wasi = false) := by
  cases wasi <;> simp [zedcCompileHost, hostCompiledTarget, hostIsa]

/-- Theorem 16 (Cross-Only Targets Never Emitted by Host `zedc`):
    No host platform + `wasi` mode ever produces a cross-only target (MCU/FPGA/GPU). -/
theorem zedcCompileHost_never_emits_crossOnly (h : HostPlatform) (wasi : Bool)
    (plugins : List IsaBackend) :
    isCrossOnlyTarget (zedcCompileHost h wasi plugins).target = false := by
  cases h <;> cases wasi <;> rfl

/-- Theorem 17 (Strict Separation Between `zedc` and `zedc-cross`):
    Every artifact produced by `zedcCompileHost` is also accepted statically by
    `zedcCrossCompile`, AND for every host `h` there exists a cross-only target
    (`ptxGpu`) accepted by `zedc-cross` (via its `ZABI v1` plugin) that no
    invocation of `zedcCompileHost h` can ever emit. -/
theorem zedc_strictly_confined_within_zedcCross (h : HostPlatform) :
    (∀ wasi plugins,
      zedcCrossCompile h (hostCompiledTarget h wasi) plugins =
        .accepted (zedcCompileHost h wasi plugins)) ∧
    (∃ t plugins a,
      zedcCrossCompile h t plugins = .accepted a ∧
      a.usedDynamicPlugin = true ∧
      ∀ wasi p, (zedcCompileHost h wasi p).target ≠ t) := by
  constructor
  · intro wasi plugins
    have hconf := zedcCompileHost_always_confined h wasi plugins
    have hmem : hostCompiledTarget h wasi ∈ hostTargetSet h := hconf.2.1
    have hisa : targetIsa (hostCompiledTarget h wasi) = hostIsa h := hconf.2.2.2.1
    simp [zedcCrossCompile, zedcCompileHost, hmem, hisa]
  · refine ⟨.ptxGpu, [.ptxGpu],
      { host := h, target := .ptxGpu, isa := .ptxGpu, usedDynamicPlugin := true }, ?_, rfl, ?_⟩
    · have hnot : .ptxGpu ∉ hostTargetSet h := crossOnly_not_in_hostTargetSet h .ptxGpu rfl
      simp [zedcCrossCompile, hnot, targetIsa]
    · intro wasi p heq
      have hfalse := zedcCompileHost_never_emits_crossOnly h wasi p
      rw [heq] at hfalse
      cases hfalse

/-! ## Section 5: Positive Witnesses & Negative Controls -/

/-- Positive witness: `x86_64Linux` `zedc` emits `x86_64Linux` statically and rejects
    `--target` as unrecognized option (usage exit code 2). -/
theorem witness_zedc_x86_64Linux :
    zedcCompileHost .x86_64Linux false [] =
      { host := .x86_64Linux, target := .x86_64Linux,
        isa := .x86_64, usedDynamicPlugin := false } ∧
    parseCliOption .zedc .optTarget = .unrecognizedOption 2 .optTarget ∧
    parseCliOption .zedc .optBackendDir = .unrecognizedOption 2 .optBackendDir ∧
    parseCliOption .zedc .optListBackends = .unrecognizedOption 2 .optListBackends := by
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Negative control 1: An unsound `zedc` parser that leaves `--target` in `zedc`'s
    CLI option set breaks CLI option separation. -/
def unsoundZedcCliWithTarget : List CliOption :=
  .optTarget :: cliOptionSet .zedc

theorem neg_leaking_target_option_breaks_cli_separation :
    ∃ opt, isCrossOnlyCliOption opt = true ∧ opt ∈ unsoundZedcCliWithTarget := by
  exact ⟨.optTarget, rfl, by simp [unsoundZedcCliWithTarget]⟩

/-- Negative control 2: Skipping PE + tree-shaking leaves foreign backends and
    `zedi`/`zedsh` inside `zedc`'s closure, breaking structural confinement. -/
def unsoundUntreeShakenZedc (h : HostPlatform) : List Subsystem :=
  .foreignBackend .ptxGpu :: .replInterpreter :: .shellRuntime :: treeShakenClosure h .zedc

theorem neg_untreeshaken_zedc_leaks_foreign_backend_and_peers (h : HostPlatform) :
    .foreignBackend .ptxGpu ∈ unsoundUntreeShakenZedc h ∧
    .replInterpreter ∈ unsoundUntreeShakenZedc h ∧
    .shellRuntime ∈ unsoundUntreeShakenZedc h := by
  simp [unsoundUntreeShakenZedc]

/-! ## Section 6: Zero-Trust Kernel Axiom Audit -/

/-- info: 'ZedVerify.HostOnlyConfinement.entrypointOf_injective' depends on axioms: [propext] -/
#guard_msgs in #print axioms entrypointOf_injective

/-- info: 'ZedVerify.HostOnlyConfinement.zedc_rejects_all_cross_cli_options_as_usage_exit2' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedc_rejects_all_cross_cli_options_as_usage_exit2

/-- info: 'ZedVerify.HostOnlyConfinement.zedc_tree_shaken_structural_confinement' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedc_tree_shaken_structural_confinement

/-- info: 'ZedVerify.HostOnlyConfinement.zedi_tree_shaken_minimal' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedi_tree_shaken_minimal

/-- info: 'ZedVerify.HostOnlyConfinement.zedsh_tree_shaken_minimal' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedsh_tree_shaken_minimal

/-- info: 'ZedVerify.HostOnlyConfinement.zedcCompileHost_always_confined' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedcCompileHost_always_confined

/-- info: 'ZedVerify.HostOnlyConfinement.zedc_wasm_unconditional_wasm32' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedc_wasm_unconditional_wasm32

/-- info: 'ZedVerify.HostOnlyConfinement.zedc_strictly_confined_within_zedcCross' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedc_strictly_confined_within_zedcCross

end ZedVerify.HostOnlyConfinement
