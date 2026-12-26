/-
  Zero-Trust Lean 4 Formal Verification (`w98_lean_10_wasm_selfhost_closure`)
  Repository: ZedPL/zedc
  Module: verify/lean/wasm_selfhost_closure_proof.lean

  Formalizes ZedPL v0.9.1 ZABI v1 two-binary WASM packaging and self-hosting closure:
    1. `zedc.wasm` targets `wasm32` (`standalone` + `wasip1`) with strictly zero
       external backend or OS plugin dependencies (`externalDeps = []`).
    2. Iterated `n`-stage self-hosting bootstrap closure: `zedc.wasm` compiles itself
       across arbitrary sequences of `standalone` and `wasip1` targets while
       accumulating strictly zero external dependencies at every stage.
    3. `zedc-cross.wasm` composes `libzed_be_<isa>.wasm × Option libzed_os_<os>.wasm`
       via ZABI v1 manifests across all valid hosted, WASM, bare-metal MCU, FPGA,
       and GPU targets with exact cardinality, injectivity, and strict subsumption
       over `zedc.wasm`.
    4. Fail-closed negative-control theorems proving rejection of non-WASM ISAs on
       `zedc.wasm`, incompatible ISA×OS pairings, hosted ISAs without an OS,
       bare-metal/FPGA/GPU targets with an OS, mismatched/wrong-version ZABI v1
       manifests, and a broken self-host counterexample with external deps.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/wasm_selfhost_closure_proof.lean
-/

namespace ZedVerify.WasmSelfhostClosure

/-! ## Section 1: Target Architecture, OS Layer, and Canonical WASM Module Names -/

/-- Supported ZedPL v0.9.1 ISA backends (`libzed_be_<isa>.wasm`). -/
inductive IsaBackend where
  | wasm32
  | x86_64
  | aarch64
  | riscv64
  | armCortexM
  | avr8
  | xtensa
  | kintex7Fpga
  | ptxGpu
  | spirvGpu
  | metalAirGpu
  deriving DecidableEq, Repr

/-- Supported ZedPL v0.9.1 OS intrinsic layers (`libzed_os_<os>.wasm`). -/
inductive OsLayer where
  | linux
  | macos
  | windows
  | freebsd
  | wasip1
  deriving DecidableEq, Repr

/-- Execution class of an ISA backend with respect to OS requirement. -/
inductive IsaOsPolicy where
  | hostedRequired   -- x86_64, aarch64, riscv64: must bind a compatible OS
  | wasmOptional     -- wasm32: binds `none` (standalone) or `some .wasip1`
  | bareForbidden    -- MCU, FPGA, GPU: must bind `none`
  deriving DecidableEq, Repr

/-- Determine the OS binding policy for each ISA backend. -/
def isaOsPolicy : IsaBackend → IsaOsPolicy
  | .wasm32 => .wasmOptional
  | .x86_64 | .aarch64 | .riscv64 => .hostedRequired
  | .armCortexM | .avr8 | .xtensa
  | .kintex7Fpga
  | .ptxGpu | .spirvGpu | .metalAirGpu => .bareForbidden

/-- The two WASM32 runtime modes supported natively by `zedc.wasm`. -/
inductive WasmRuntimeMode where
  | standalone
  | wasip1
  deriving DecidableEq, Repr

/-- A concrete compilation target pairing an ISA backend and optional OS layer. -/
structure TargetSpec where
  isa : IsaBackend
  os : Option OsLayer
  deriving DecidableEq, Repr

/-- Lift a `WasmRuntimeMode` into its concrete `TargetSpec`. -/
def wasmTargetOfMode : WasmRuntimeMode → TargetSpec
  | .standalone => { isa := .wasm32, os := none }
  | .wasip1 => { isa := .wasm32, os := some .wasip1 }

/-- Whether a given OS intrinsic layer is ABI-compatible with an ISA backend. -/
def osCompatible (isa : IsaBackend) (os : OsLayer) : Bool :=
  match isa, os with
  | .wasm32, .wasip1 => true
  | .x86_64, .linux | .x86_64, .macos | .x86_64, .windows | .x86_64, .freebsd => true
  | .aarch64, .linux | .aarch64, .macos | .aarch64, .windows | .aarch64, .freebsd => true
  | .riscv64, .linux | .riscv64, .freebsd => true
  | _, _ => false

/-- Executable fail-closed target validator matching ZABI v1 orthogonality rules. -/
def isValidTarget (t : TargetSpec) : Bool :=
  match isaOsPolicy t.isa, t.os with
  | .wasmOptional, none => true
  | .wasmOptional, some o => osCompatible t.isa o
  | .hostedRequired, some o => osCompatible t.isa o
  | .hostedRequired, none => false
  | .bareForbidden, none => true
  | .bareForbidden, some _ => false

/-- Canonical `libzed_be_<isa>.wasm` plugin filename. -/
def beWasmName : IsaBackend → String
  | .wasm32 => "libzed_be_wasm32.wasm"
  | .x86_64 => "libzed_be_x86_64.wasm"
  | .aarch64 => "libzed_be_aarch64.wasm"
  | .riscv64 => "libzed_be_riscv64.wasm"
  | .armCortexM => "libzed_be_cortex_m.wasm"
  | .avr8 => "libzed_be_avr8.wasm"
  | .xtensa => "libzed_be_xtensa.wasm"
  | .kintex7Fpga => "libzed_be_kintex7.wasm"
  | .ptxGpu => "libzed_be_ptx.wasm"
  | .spirvGpu => "libzed_be_spirv.wasm"
  | .metalAirGpu => "libzed_be_metal_air.wasm"

/-- Canonical `libzed_os_<os>.wasm` plugin filename. -/
def osWasmName : OsLayer → String
  | .linux => "libzed_os_linux.wasm"
  | .macos => "libzed_os_macos.wasm"
  | .windows => "libzed_os_windows.wasm"
  | .freebsd => "libzed_os_freebsd.wasm"
  | .wasip1 => "libzed_os_wasip1.wasm"

theorem beWasmName_injective {a b : IsaBackend} (h : beWasmName a = beWasmName b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [beWasmName] at h

theorem osWasmName_injective {a b : OsLayer} (h : osWasmName a = osWasmName b) : a = b := by
  cases a <;> cases b <;> first | rfl | simp [osWasmName] at h

theorem beWasmName_ne_osWasmName (b : IsaBackend) (o : OsLayer) :
    beWasmName b ≠ osWasmName o := by
  cases b <;> cases o <;> simp [beWasmName, osWasmName]

/-! ## Section 2: Two-Binary WASM Packaging (`zedc.wasm` vs `zedc-cross.wasm`) -/

/-- The two packaged WASM compiler binaries in ZedPL v0.9.1. -/
inductive CompilerBinary where
  | zedcWasm       -- Self-hosting single-binary compiler (`zedc.wasm`)
  | zedcCrossWasm  -- Modular cross-compiler (`zedc-cross.wasm`)
  deriving DecidableEq, Repr

/-- Canonical filename of each WASM compiler binary. -/
def compilerBinaryName : CompilerBinary → String
  | .zedcWasm => "zedc.wasm"
  | .zedcCrossWasm => "zedc-cross.wasm"

/-- An external ZABI v1 WASM plugin module loaded dynamically by `zedc-cross.wasm`. -/
inductive ExternalPlugin where
  | beWasm (isa : IsaBackend)
  | osWasm (os : OsLayer)
  deriving DecidableEq, Repr

/-- Canonical filename of an external WASM plugin. -/
def pluginFileName : ExternalPlugin → String
  | .beWasm isa => beWasmName isa
  | .osWasm os => osWasmName os

theorem pluginFileName_injective {p q : ExternalPlugin}
    (h : pluginFileName p = pluginFileName q) : p = q := by
  cases p with
  | beWasm a =>
    cases q with
    | beWasm b => exact congrArg ExternalPlugin.beWasm (beWasmName_injective h)
    | osWasm o => exact absurd h (beWasmName_ne_osWasmName a o)
  | osWasm o =>
    cases q with
    | beWasm a => exact absurd h.symm (beWasmName_ne_osWasmName a o)
    | osWasm o' => exact congrArg ExternalPlugin.osWasm (osWasmName_injective h)

theorem pluginFileName_ne_compilerBinaryName (p : ExternalPlugin) (c : CompilerBinary) :
    pluginFileName p ≠ compilerBinaryName c := by
  cases p with
  | beWasm isa => cases isa <;> cases c <;> simp [pluginFileName, beWasmName, compilerBinaryName]
  | osWasm os => cases os <;> cases c <;> simp [pluginFileName, osWasmName, compilerBinaryName]

/-- Resolved compilation link bundle recording the binary, target, and external WASM plugins. -/
structure LinkBundle where
  binary : CompilerBinary
  target : TargetSpec
  externalDeps : List ExternalPlugin
  deriving DecidableEq, Repr

/-- Count of external `libzed_be_*.wasm` dependencies in a plugin list. -/
def countBeDeps : List ExternalPlugin → Nat
  | [] => 0
  | .beWasm _ :: rest => countBeDeps rest + 1
  | .osWasm _ :: rest => countBeDeps rest

/-- Count of external `libzed_os_*.wasm` dependencies in a plugin list. -/
def countOsDeps : List ExternalPlugin → Nat
  | [] => 0
  | .beWasm _ :: rest => countOsDeps rest
  | .osWasm _ :: rest => countOsDeps rest + 1

/-- Total external plugin dependencies in a list equals backend count + OS count. -/
theorem length_eq_countBe_add_countOs (deps : List ExternalPlugin) :
    deps.length = countBeDeps deps + countOsDeps deps := by
  induction deps with
  | nil => rfl
  | cons p rest ih =>
    cases p with
    | beWasm _ =>
      simp only [List.length_cons, countBeDeps, countOsDeps, ih]
      omega
    | osWasm _ =>
      simp only [List.length_cons, countBeDeps, countOsDeps, ih]
      omega

/-- Deterministic target-and-plugin resolver for `zedc.wasm` and `zedc-cross.wasm`.
    - `zedc.wasm`: accepts ONLY valid `wasm32` targets (`standalone` or `wasip1`)
      with strictly zero external plugin dependencies (`externalDeps = []`).
    - `zedc-cross.wasm`: accepts ANY valid target `t`, composing
      `libzed_be_<isa>.wasm` with `Option libzed_os_<os>.wasm`. -/
def resolveInvocation (bin : CompilerBinary) (t : TargetSpec) : Option LinkBundle :=
  if isValidTarget t then
    match bin with
    | .zedcWasm =>
      match t.isa with
      | .wasm32 => some { binary := .zedcWasm, target := t, externalDeps := [] }
      | _ => none
    | .zedcCrossWasm =>
      match t.os with
      | none => some { binary := .zedcCrossWasm, target := t, externalDeps := [.beWasm t.isa] }
      | some o =>
        some { binary := .zedcCrossWasm, target := t, externalDeps := [.beWasm t.isa, .osWasm o] }
  else
    none

/-! ## Section 3: Core `zedc.wasm` Zero-Dependency & Exact Acceptance Theorems -/

/-- Theorem 1: Every target accepted by `zedc.wasm` is `wasm32` (`standalone` or `wasip1`)
    and requires strictly zero external backend or OS plugin dependencies. -/
theorem zedc_wasm_zero_external_deps {t : TargetSpec} {b : LinkBundle}
    (h : resolveInvocation .zedcWasm t = some b) :
    b.binary = .zedcWasm ∧
    b.target = t ∧
    b.externalDeps = [] ∧
    countBeDeps b.externalDeps = 0 ∧
    countOsDeps b.externalDeps = 0 ∧
    t.isa = .wasm32 ∧
    (t.os = none ∨ t.os = some .wasip1) := by
  rcases t with ⟨isa, os⟩
  unfold resolveInvocation at h
  cases hval : isValidTarget ⟨isa, os⟩
  · simp [hval] at h
  · simp only [hval, ↓reduceIte] at h
    cases isa with
    | wasm32 =>
      simp only [Option.some.injEq] at h
      subst h
      cases os with
      | none => exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inl rfl⟩
      | some o =>
        cases o <;> simp [isValidTarget, isaOsPolicy, osCompatible] at hval
        exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, Or.inr rfl⟩
    | x86_64 | aarch64 | riscv64 | armCortexM | avr8 | xtensa
    | kintex7Fpga | ptxGpu | spirvGpu | metalAirGpu =>
      simp at h

/-- Theorem 2: Exact bi-implication characterizing the targets accepted by `zedc.wasm`. -/
theorem zedc_wasm_accepts_iff_wasm32_modes (t : TargetSpec) :
    (∃ b, resolveInvocation .zedcWasm t = some b) ↔
    (t = wasmTargetOfMode .standalone ∨ t = wasmTargetOfMode .wasip1) := by
  constructor
  · intro ⟨b, hb⟩
    have ⟨_, _, _, _, _, hisa, hos⟩ := zedc_wasm_zero_external_deps hb
    rcases t with ⟨isa, os⟩
    simp only at hisa hos
    subst hisa
    rcases hos with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
  · intro hmode
    rcases hmode with rfl | rfl
    · exact ⟨{ binary := .zedcWasm, target := wasmTargetOfMode .standalone, externalDeps := [] },
             rfl⟩
    · exact ⟨{ binary := .zedcWasm, target := wasmTargetOfMode .wasip1, externalDeps := [] },
             rfl⟩

/-- Theorem 3: `zedc.wasm` natively targets both `wasm32-standalone` and `wasm32-wasip1`
    with zero external dependencies. -/
theorem zedc_wasm_supports_both_wasm_modes (mode : WasmRuntimeMode) :
    resolveInvocation .zedcWasm (wasmTargetOfMode mode) =
      some { binary := .zedcWasm, target := wasmTargetOfMode mode, externalDeps := [] } := by
  cases mode <;> rfl

/-! ## Section 4: `zedc.wasm` Self-Hosting Bootstrap Closure -/

/-- State of a self-hosting bootstrap chain for `zedc.wasm`. -/
structure BootstrapState where
  stage : Nat
  currentMode : WasmRuntimeMode
  binary : CompilerBinary
  accumulatedExternalDeps : Nat
  deriving DecidableEq, Repr

/-- Initial stage-0 compiler state (`zedc.wasm` in a chosen WASM runtime mode). -/
def initialSelfhostState (mode : WasmRuntimeMode) : BootstrapState :=
  { stage := 0, currentMode := mode, binary := .zedcWasm, accumulatedExternalDeps := 0 }

/-- Execute one self-hosting bootstrap step: the current compiler compiles itself for
    `nextMode`, succeeding iff `resolveInvocation` succeeds, and accumulating any
    external plugin dependencies required by that step. -/
def selfhostStep (st : BootstrapState) (nextMode : WasmRuntimeMode) : Option BootstrapState :=
  match resolveInvocation st.binary (wasmTargetOfMode nextMode) with
  | none => none
  | some bundle =>
    some {
      stage := st.stage + 1
      currentMode := nextMode
      binary := st.binary
      accumulatedExternalDeps := st.accumulatedExternalDeps + bundle.externalDeps.length
    }

/-- Execute an arbitrary multi-stage bootstrap trace `modes : List WasmRuntimeMode`. -/
def runBootstrapTrace (st : BootstrapState) : List WasmRuntimeMode → Option BootstrapState
  | [] => some st
  | m :: rest =>
    match selfhostStep st m with
    | none => none
    | some st' => runBootstrapTrace st' rest

/-- Single-step self-hosting invariant for `zedc.wasm`: always succeeds, preserves
    `binary = .zedcWasm`, increments `stage`, and adds `0` external dependencies. -/
theorem zedc_wasm_selfhost_step_closed (st : BootstrapState) (nextMode : WasmRuntimeMode)
    (hbin : st.binary = .zedcWasm) :
    selfhostStep st nextMode =
      some {
        stage := st.stage + 1
        currentMode := nextMode
        binary := .zedcWasm
        accumulatedExternalDeps := st.accumulatedExternalDeps
      } := by
  unfold selfhostStep
  rw [hbin, zedc_wasm_supports_both_wasm_modes]
  simp

/-- Theorem 4 (Multi-Stage Self-Hosting Closure): For ANY starting `WasmRuntimeMode`
    and ANY finite sequence of target modes (`standalone` / `wasip1` in any order),
    `zedc.wasm` completes the entire `n`-stage bootstrap chain with strictly zero
    accumulated external backend or OS dependencies. -/
theorem zedc_wasm_selfhost_closure_trace
    (initMode : WasmRuntimeMode) (trace : List WasmRuntimeMode) :
    ∃ finalSt,
      runBootstrapTrace (initialSelfhostState initMode) trace = some finalSt ∧
      finalSt.stage = trace.length ∧
      finalSt.binary = .zedcWasm ∧
      finalSt.accumulatedExternalDeps = 0 := by
  suffices hgen : ∀ (st : BootstrapState) (tr : List WasmRuntimeMode),
      st.binary = .zedcWasm →
      st.accumulatedExternalDeps = 0 →
      ∃ finalSt,
        runBootstrapTrace st tr = some finalSt ∧
        finalSt.stage = st.stage + tr.length ∧
        finalSt.binary = .zedcWasm ∧
        finalSt.accumulatedExternalDeps = 0 by
    have ⟨f, hrun, hst, hbin, hdeps⟩ := hgen (initialSelfhostState initMode) trace rfl rfl
    refine ⟨f, hrun, ?_, hbin, hdeps⟩
    simp [initialSelfhostState] at hst
    exact hst
  intro st tr
  induction tr generalizing st with
  | nil =>
    intro hbin hdeps
    exact ⟨st, rfl, by simp, hbin, hdeps⟩
  | cons m rest ih =>
    intro hbin hdeps
    have hstep := zedc_wasm_selfhost_step_closed st m hbin
    simp only [runBootstrapTrace, hstep]
    let nextSt : BootstrapState := {
      stage := st.stage + 1
      currentMode := m
      binary := .zedcWasm
      accumulatedExternalDeps := st.accumulatedExternalDeps
    }
    have ⟨f, hrun, hst, hfbin, hfdeps⟩ := ih nextSt rfl hdeps
    refine ⟨f, hrun, ?_, hfbin, hfdeps⟩
    simp only [nextSt, List.length_cons] at hst ⊢
    omega

/-- Cross-mode self-hosting closure: `zedc.wasm` in `standalone` can build `wasip1`,
    and `zedc.wasm` in `wasip1` can build `standalone`, each with zero external deps. -/
theorem zedc_wasm_cross_mode_selfhost_roundtrip :
    runBootstrapTrace (initialSelfhostState .standalone) [.wasip1, .standalone] =
      some {
        stage := 2
        currentMode := .standalone
        binary := .zedcWasm
        accumulatedExternalDeps := 0
      } := rfl

/-! ## Section 5: `zedc-cross.wasm` Modular Composition (`libzed_be_*.wasm × Option libzed_os_*.wasm`) -/

/-- Structured view of the `libzed_be_*.wasm × Option libzed_os_*.wasm` product. -/
structure CrossPluginComposition where
  bePlugin : IsaBackend
  osPlugin : Option OsLayer
  deriving DecidableEq, Repr

/-- Flatten a `CrossPluginComposition` into its ordered external plugin list. -/
def CrossPluginComposition.toPluginList (c : CrossPluginComposition) : List ExternalPlugin :=
  match c.osPlugin with
  | none => [.beWasm c.bePlugin]
  | some o => [.beWasm c.bePlugin, .osWasm o]

/-- Theorem 5: Exact `libzed_be_*.wasm × Option libzed_os_*.wasm` decomposition of
    every resolved `zedc-cross.wasm` invocation. -/
theorem zedc_cross_exact_be_x_opt_os {t : TargetSpec} {b : LinkBundle}
    (h : resolveInvocation .zedcCrossWasm t = some b) :
    isValidTarget t = true ∧
    b.binary = .zedcCrossWasm ∧
    b.target = t ∧
    countBeDeps b.externalDeps = 1 ∧
    countOsDeps b.externalDeps ≤ 1 ∧
    ∃ comp : CrossPluginComposition,
      comp.bePlugin = t.isa ∧
      comp.osPlugin = t.os ∧
      b.externalDeps = comp.toPluginList := by
  unfold resolveInvocation at h
  cases hval : isValidTarget t
  · simp [hval] at h
  · simp only [hval, ↓reduceIte] at h
    cases hos : t.os with
    | none =>
      simp only [hos, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl, Nat.zero_le 1, ⟨t.isa, none⟩, rfl, rfl, rfl⟩
    | some o =>
      simp only [hos, Option.some.injEq] at h
      subst h
      exact ⟨rfl, rfl, rfl, rfl, Nat.le_refl 1, ⟨t.isa, some o⟩, rfl, rfl, rfl⟩

/-- Theorem 6: On hosted ISAs (`x86_64`, `aarch64`, `riscv64`), `zedc-cross.wasm`
    strictly composes 1 backend plugin and 1 compatible OS plugin (`length = 2`). -/
theorem zedc_cross_hosted_binds_exact_pair {t : TargetSpec} {b : LinkBundle}
    (hpol : isaOsPolicy t.isa = .hostedRequired)
    (h : resolveInvocation .zedcCrossWasm t = some b) :
    countBeDeps b.externalDeps = 1 ∧
    countOsDeps b.externalDeps = 1 ∧
    b.externalDeps.length = 2 ∧
    ∃ o, t.os = some o ∧ osCompatible t.isa o = true ∧
      b.externalDeps = [.beWasm t.isa, .osWasm o] := by
  have ⟨hval, _, _, _, _, comp, hbe, hos, hlist⟩ := zedc_cross_exact_be_x_opt_os h
  cases htos : t.os with
  | none =>
    simp [isValidTarget, hpol, htos] at hval
  | some o =>
    have hcompat : osCompatible t.isa o = true := by
      simpa [isValidTarget, hpol, htos] using hval
    have hcomp_os : comp.osPlugin = some o := hos.trans htos
    have hdeps : b.externalDeps = [.beWasm t.isa, .osWasm o] := by
      rw [hlist, CrossPluginComposition.toPluginList, hcomp_os, hbe]
    rw [hdeps]
    exact ⟨rfl, rfl, rfl, o, rfl, hcompat, rfl⟩

/-- Theorem 7: On bare-metal MCU, FPGA, and GPU ISAs, `zedc-cross.wasm` strictly
    composes 1 backend plugin and 0 OS plugins (`os = none`, `length = 1`). -/
theorem zedc_cross_bare_binds_zero_os {t : TargetSpec} {b : LinkBundle}
    (hpol : isaOsPolicy t.isa = .bareForbidden)
    (h : resolveInvocation .zedcCrossWasm t = some b) :
    t.os = none ∧
    countBeDeps b.externalDeps = 1 ∧
    countOsDeps b.externalDeps = 0 ∧
    b.externalDeps.length = 1 ∧
    b.externalDeps = [.beWasm t.isa] ∧
    ∀ o, ExternalPlugin.osWasm o ∉ b.externalDeps := by
  have ⟨hval, _, _, _, _, comp, hbe, hos, hlist⟩ := zedc_cross_exact_be_x_opt_os h
  cases htos : t.os with
  | some o =>
    simp [isValidTarget, hpol, htos] at hval
  | none =>
    have hcomp_os : comp.osPlugin = none := hos.trans htos
    have hdeps : b.externalDeps = [.beWasm t.isa] := by
      rw [hlist, CrossPluginComposition.toPluginList, hcomp_os, hbe]
    rw [hdeps]
    refine ⟨rfl, rfl, rfl, rfl, rfl, fun o hmem => ?_⟩
    simp at hmem

/-- Theorem 8: `zedc-cross.wasm` strictly subsumes `zedc.wasm` — every target
    accepted by `zedc.wasm` is also accepted by `zedc-cross.wasm`, and there exist
    valid targets (e.g., `x86_64-linux`) accepted by `zedc-cross.wasm` but rejected
    by `zedc.wasm`. -/
theorem zedc_cross_strictly_subsumes_zedc_wasm :
    (∀ t, (∃ b, resolveInvocation .zedcWasm t = some b) →
          (∃ b', resolveInvocation .zedcCrossWasm t = some b')) ∧
    (∃ t, (∃ b', resolveInvocation .zedcCrossWasm t = some b') ∧
          resolveInvocation .zedcWasm t = none) := by
  constructor
  · intro t ht
    rw [zedc_wasm_accepts_iff_wasm32_modes] at ht
    rcases ht with rfl | rfl
    · exact ⟨{ binary := .zedcCrossWasm, target := wasmTargetOfMode .standalone,
               externalDeps := [.beWasm .wasm32] }, rfl⟩
    · exact ⟨{ binary := .zedcCrossWasm, target := wasmTargetOfMode .wasip1,
               externalDeps := [.beWasm .wasm32, .osWasm .wasip1] }, rfl⟩
  · refine ⟨{ isa := .x86_64, os := some .linux }, ?_, rfl⟩
    exact ⟨{ binary := .zedcCrossWasm, target := { isa := .x86_64, os := some .linux },
             externalDeps := [.beWasm .x86_64, .osWasm .linux] }, rfl⟩

/-- Theorem 9: Injectivity of `zedc-cross.wasm` plugin composition — distinct valid
    targets never collide on the same external plugin list. -/
theorem zedc_cross_plugin_list_injective {t₁ t₂ : TargetSpec} {b₁ b₂ : LinkBundle}
    (h₁ : resolveInvocation .zedcCrossWasm t₁ = some b₁)
    (h₂ : resolveInvocation .zedcCrossWasm t₂ = some b₂)
    (hdeps : b₁.externalDeps = b₂.externalDeps) :
    t₁ = t₂ := by
  have ⟨_, _, _, _, _, c₁, hbe₁, hos₁, hlist₁⟩ := zedc_cross_exact_be_x_opt_os h₁
  have ⟨_, _, _, _, _, c₂, hbe₂, hos₂, hlist₂⟩ := zedc_cross_exact_be_x_opt_os h₂
  rw [hlist₁, hlist₂] at hdeps
  rcases t₁ with ⟨isa₁, os₁⟩
  rcases t₂ with ⟨isa₂, os₂⟩
  simp only at hbe₁ hos₁ hbe₂ hos₂
  cases hc₁ : c₁.osPlugin <;> cases hc₂ : c₂.osPlugin <;>
    simp [CrossPluginComposition.toPluginList, hc₁, hc₂] at hdeps
  · have hisa : isa₁ = isa₂ := by rw [← hbe₁, ← hbe₂, hdeps]
    have hos : os₁ = os₂ := by rw [← hos₁, ← hos₂, hc₁, hc₂]
    subst hisa; subst hos; rfl
  · rcases hdeps with ⟨hisa_eq, hos_eq⟩
    have hisa : isa₁ = isa₂ := by rw [← hbe₁, ← hbe₂, hisa_eq]
    have hos : os₁ = os₂ := by rw [← hos₁, ← hos₂, hc₁, hc₂, hos_eq]
    subst hisa; subst hos; rfl

/-! ## Section 6: ZABI v1 Manifest Verification for `zedc-cross.wasm` -/

/-- ZABI v1 plugin manifest exported by each `libzed_be_*.wasm` or `libzed_os_*.wasm`. -/
structure ZabiManifest where
  abiVersion : Nat
  fileName : String
  plugin : ExternalPlugin
  deriving DecidableEq, Repr

/-- A manifest is valid ZABI v1 iff `abiVersion = 1` and its filename matches its canonical plugin. -/
def isValidZabiV1Manifest (m : ZabiManifest) : Bool :=
  (m.abiVersion == 1) && (m.fileName == pluginFileName m.plugin)

/-- Verify that a loaded list of ZABI v1 manifests exactly satisfies a `LinkBundle`. -/
def verifyBundleManifests (b : LinkBundle) (manifests : List ZabiManifest) : Bool :=
  manifests.all isValidZabiV1Manifest &&
  (manifests.map ZabiManifest.plugin == b.externalDeps)

/-- Canonical manifest builder for a plugin. -/
def canonicalManifest (p : ExternalPlugin) : ZabiManifest :=
  { abiVersion := 1, fileName := pluginFileName p, plugin := p }

/-- Theorem 10: Every link bundle verifies against its canonical ZABI v1 manifests,
    and every resolved `zedc.wasm` bundle verifies against the empty manifest list. -/
theorem canonical_manifests_verify_bundle (b : LinkBundle) :
    verifyBundleManifests b (b.externalDeps.map canonicalManifest) = true := by
  have hall : ∀ ps : List ExternalPlugin,
      (ps.map canonicalManifest).all isValidZabiV1Manifest = true := by
    intro ps
    induction ps with
    | nil => rfl
    | cons p rest ih =>
      simp [canonicalManifest, isValidZabiV1Manifest, ih]
  have hmap : (b.externalDeps.map canonicalManifest).map ZabiManifest.plugin = b.externalDeps := by
    induction b.externalDeps with
    | nil => rfl
    | cons p rest ih => simp [canonicalManifest, ih]
  unfold verifyBundleManifests
  rw [hall b.externalDeps, hmap]
  simp

theorem zedc_wasm_verifies_empty_manifests {t : TargetSpec} {b : LinkBundle}
    (h : resolveInvocation .zedcWasm t = some b) :
    verifyBundleManifests b [] = true := by
  have ⟨_, _, hdeps, _, _, _, _⟩ := zedc_wasm_zero_external_deps h
  simp [verifyBundleManifests, hdeps]

/-! ## Section 7: Negative Controls & Fail-Closed Rejection Theorems -/

/-- Negative Control 1: `zedc.wasm` rejects every non-`wasm32` ISA backend regardless of OS. -/
theorem neg_zedc_wasm_rejects_non_wasm_isa {isa : IsaBackend} (hne : isa ≠ .wasm32)
    (os : Option OsLayer) :
    resolveInvocation .zedcWasm { isa := isa, os := os } = none := by
  cases isa with
  | wasm32 => exact absurd rfl hne
  | x86_64 | aarch64 | riscv64 | armCortexM | avr8 | xtensa
  | kintex7Fpga | ptxGpu | spirvGpu | metalAirGpu =>
    unfold resolveInvocation
    cases isValidTarget { isa := _, os := os } <;> rfl

/-- Negative Control 2: `zedc.wasm` rejects `wasm32` paired with any non-WASI OS (e.g., Linux). -/
theorem neg_zedc_wasm_rejects_incompatible_os :
    resolveInvocation .zedcWasm { isa := .wasm32, os := some .linux } = none ∧
    resolveInvocation .zedcWasm { isa := .wasm32, os := some .macos } = none ∧
    resolveInvocation .zedcWasm { isa := .wasm32, os := some .windows } = none ∧
    resolveInvocation .zedcWasm { isa := .wasm32, os := some .freebsd } = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative Control 3: `zedc-cross.wasm` rejects hosted ISAs missing an OS layer. -/
theorem neg_zedc_cross_rejects_hosted_without_os :
    resolveInvocation .zedcCrossWasm { isa := .x86_64, os := none } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .aarch64, os := none } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .riscv64, os := none } = none :=
  ⟨rfl, rfl, rfl⟩

/-- Negative Control 4: `zedc-cross.wasm` rejects bare-metal MCU, FPGA, and GPU targets
    when an OS layer is attached. -/
theorem neg_zedc_cross_rejects_bare_with_os (o : OsLayer) :
    resolveInvocation .zedcCrossWasm { isa := .armCortexM, os := some o } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .avr8, os := some o } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .xtensa, os := some o } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .kintex7Fpga, os := some o } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .ptxGpu, os := some o } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .spirvGpu, os := some o } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .metalAirGpu, os := some o } = none := by
  cases o <;> exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Negative Control 5: `zedc-cross.wasm` rejects incompatible hosted ISA × OS pairings. -/
theorem neg_zedc_cross_rejects_incompatible_pairs :
    resolveInvocation .zedcCrossWasm { isa := .riscv64, os := some .macos } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .riscv64, os := some .windows } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .x86_64, os := some .wasip1 } = none ∧
    resolveInvocation .zedcCrossWasm { isa := .aarch64, os := some .wasip1 } = none :=
  ⟨rfl, rfl, rfl, rfl⟩

/-- Negative Control 6: ZABI manifest verification rejects wrong ABI version (`abiVersion = 2`)
    and spoofed/mismatched filenames. -/
theorem neg_zabi_manifest_rejects_bad_version_and_filename :
    let b : LinkBundle := {
      binary := .zedcCrossWasm
      target := { isa := .aarch64, os := some .macos }
      externalDeps := [.beWasm .aarch64, .osWasm .macos]
    }
    let badVersion : ZabiManifest := {
      abiVersion := 2
      fileName := "libzed_be_aarch64.wasm"
      plugin := .beWasm .aarch64
    }
    let badFile : ZabiManifest := {
      abiVersion := 1
      fileName := "libzed_be_x86_64.wasm"
      plugin := .beWasm .aarch64
    }
    verifyBundleManifests b [badVersion, canonicalManifest (.osWasm .macos)] = false ∧
    verifyBundleManifests b [badFile, canonicalManifest (.osWasm .macos)] = false ∧
    verifyBundleManifests b [canonicalManifest (.beWasm .aarch64)] = false :=
  ⟨rfl, rfl, rfl⟩

/-- Negative Control 7: Counterexample showing that running `zedc-cross.wasm` in a
    self-hosting step DOES incur external plugin dependencies (`accumulatedExternalDeps > 0`),
    confirming why `zedc.wasm` (not `zedc-cross.wasm`) achieves zero-dependency closure. -/
theorem neg_zedc_cross_not_zero_dep_selfhost :
    let crossStart : BootstrapState := {
      stage := 0
      currentMode := .standalone
      binary := .zedcCrossWasm
      accumulatedExternalDeps := 0
    }
    ∃ st', selfhostStep crossStart .wasip1 = some st' ∧ st'.accumulatedExternalDeps = 2 := by
  exact ⟨{ stage := 1, currentMode := .wasip1, binary := .zedcCrossWasm,
           accumulatedExternalDeps := 2 }, rfl, rfl⟩

end ZedVerify.WasmSelfhostClosure
