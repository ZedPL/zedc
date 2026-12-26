/-
  Wave 98 — Autonomous Zero-Trust Lean 4.36 Formal Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/cross_target_pair_sound_proof.lean

  Formalizes ZedPL v0.9.1 ZABI v1 cross-target pair resolution totality,
  determinism, well-typedness, and fail-closed rejection for modular backends
  and two-binary orthogonal packaging (`libzed_be_<isa>` x `libzed_os_<os>`):
    1. Complete `FullTarget` catalog (all 17 targets from `zedc_full/target_types.zed`),
       `BackendIsa` (9 ISAs), `OsAbi` (4 hosted/WASI OS ABIs, wrapped in `Option OsAbi`
       where `none` represents `libzed_os_none` bare-metal / freestanding / standalone),
       `TargetClass`, `HostOs`, and `ResolveErr`.
    2. Exact relational and functional cross-target pair resolution mapping every
       valid `FullTarget` uniquely to a well-typed `(BackendIsa, Option OsAbi)` pair.
    3. Binding-table totality and uniqueness proofs guaranteeing zero missing and
       zero ambiguous bindings across `allFullTargets`.
    4. Exact cardinality partition of the `(BackendIsa, Option OsAbi)` matrix
       (`45 = 17 + 28` full matrix; `40 = 16 + 24` matching `zabi_be_os_split_matrix.zed`).
    5. Stem and slug bijection proofs (`libzed_be_<isa>`, `libzed_os_<os>`, host
       `.so`/`.dylib`/`.dll` filename disjointness) and hosted-target injectivity.
    6. Fail-closed negative controls and counterexample theorems rejecting illegal
       ISA/OS combinations, standalone-Wasm with non-`none` OS, swapped stems,
       unknown slugs, ambiguous binding tables, and missing target bindings.
    7. Zero-trust kernel axiom audits (`#guard_msgs in #print axioms`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/cross_target_pair_sound_proof.lean
-/

namespace ZedVerify.CrossTargetPairSound

/-! ## Section 1: Core Target, Backend ISA, OS ABI & Dylib Types -/

/-- Unified target architecture and container selector across ZedPL pure-Zed backends
    (mirrors `FullTarget` in `zed/selfhost/zedc_full/target_types.zed`). -/
inductive FullTarget where
  | x64LinuxElf
  | x64MacosMacho
  | x64WindowsPe
  | arm64LinuxElf
  | arm64MacosMacho
  | arm64WindowsPe
  | riscv64LinuxElf
  | wasm32Wasi
  | wasm32Standalone
  | gpuCuda
  | gpuSpirv
  | hdlSystemVerilog
  | hdlFirrtl
  | mcuCortexM0
  | mcuCortexM4NoFpu
  | mcuRv32imac
  | fpgaKintex7
  deriving DecidableEq, Repr

/-- Exhaustive canonical enumeration of all 17 `FullTarget` variants. -/
def allFullTargets : List FullTarget :=
  [ .x64LinuxElf
  , .x64MacosMacho
  , .x64WindowsPe
  , .arm64LinuxElf
  , .arm64MacosMacho
  , .arm64WindowsPe
  , .riscv64LinuxElf
  , .wasm32Wasi
  , .wasm32Standalone
  , .gpuCuda
  , .gpuSpirv
  , .hdlSystemVerilog
  , .hdlFirrtl
  , .mcuCortexM0
  , .mcuCortexM4NoFpu
  , .mcuRv32imac
  , .fpgaKintex7
  ]

/-- Modular backend instruction-set / target family (`libzed_be_<isa>`). -/
inductive BackendIsa where
  | x64
  | arm64
  | riscv64
  | wasm
  | kintex7
  | ptx
  | spirv
  | hdl
  | mcu
  deriving DecidableEq, Repr

/-- Exhaustive canonical enumeration of all 9 `BackendIsa` variants. -/
def allBackendIsas : List BackendIsa :=
  [.x64, .arm64, .riscv64, .wasm, .kintex7, .ptx, .spirv, .hdl, .mcu]

/-- The 8-ISA subset tracked in `zed/lib/dynlib/zabi_be_os_split_matrix.zed`. -/
def matrixBackendIsas : List BackendIsa :=
  [.x64, .arm64, .riscv64, .wasm, .kintex7, .ptx, .spirv, .mcu]

/-- Hosted or WASI OS-intrinsic ABI layer (`libzed_os_<os>`).
    `Option.none` represents `libzed_os_none` (bare-metal, freestanding, or standalone Wasm). -/
inductive OsAbi where
  | linux
  | macos
  | windows
  | wasi
  deriving DecidableEq, Repr

/-- Exhaustive canonical enumeration of all 5 `Option OsAbi` slots. -/
def allOptionOsAbis : List (Option OsAbi) :=
  [some .linux, some .macos, some .windows, some .wasi, none]

/-- A resolved cross-target modular backend and OS-intrinsic pair. -/
abbrev TargetPair := BackendIsa × Option OsAbi

/-- Coarse target execution class governing `os = none` bare-metal enforcement. -/
inductive TargetClass where
  | hostedCpu
  | wasmTarget
  | bareMetalMcu
  | fpgaTarget
  | gpuTarget
  | hdlTarget
  deriving DecidableEq, Repr

/-- Host operating system loading the two-binary compiler dylibs. -/
inductive HostOs where
  | hostLinux
  | hostMacos
  | hostWindows
  deriving DecidableEq, Repr

/-- Fail-closed error taxonomy for cross-target pair resolution and table validation. -/
inductive ResolveErr where
  | errBareMetalRequiresOsNone
  | errStandaloneWasmRequiresOsNone
  | errWasiRequiresWasmIsa
  | errWasmIncompatibleOs
  | errUnsupportedIsaOsPair
  | errUnknownTargetSlug
  | errInvalidDylibStem
  | errAmbiguousBinding
  | errMissingBinding
  deriving DecidableEq, Repr

/-- Explicit target request combining ISA, optional OS ABI, and standalone-Wasm flag. -/
structure TargetSpec where
  isa : BackendIsa
  os : Option OsAbi
  standaloneWasm : Bool
  deriving DecidableEq, Repr

/-- Fully resolved ZABI v1 two-binary modular binding (`libzed_be_<isa>` + `libzed_os_<os>`). -/
structure ResolvedBinding where
  isa : BackendIsa
  os : Option OsAbi
  targetClass : TargetClass
  backendStem : String
  osStem : String
  requiresOsNone : Bool
  abiVersion : Nat
  deriving DecidableEq, Repr

/-- ZABI v1 orthogonal dylib matrix wire ABI version. -/
def zabiMatrixAbiVersion : Nat := 1

/-! ## Section 2: Classification, Stems, Slugs & Validation Rules -/

/-- Classifies a `BackendIsa` into its coarse execution class. -/
def classifyIsa : BackendIsa → TargetClass
  | .x64 | .arm64 | .riscv64 => .hostedCpu
  | .wasm => .wasmTarget
  | .kintex7 => .fpgaTarget
  | .ptx | .spirv => .gpuTarget
  | .hdl => .hdlTarget
  | .mcu => .bareMetalMcu

/-- Returns `true` iff `isa` mandates `os = none` (bare-metal MCU, FPGA, GPU, or HDL). -/
def isaRequiresOsNone : BackendIsa → Bool
  | .kintex7 | .ptx | .spirv | .hdl | .mcu => true
  | .x64 | .arm64 | .riscv64 | .wasm => false

/-- Returns `true` iff `spec` mandates `os = none` (bare-metal/accel or standalone Wasm). -/
def specRequiresOsNone (spec : TargetSpec) : Bool :=
  isaRequiresOsNone spec.isa || (decide (spec.isa = .wasm) && spec.standaloneWasm)

/-- Canonical backend compiler dylib stem (`libzed_be_<isa>`). -/
def backendDylibStem : BackendIsa → String
  | .x64 => "libzed_be_x64"
  | .arm64 => "libzed_be_arm64"
  | .riscv64 => "libzed_be_riscv64"
  | .wasm => "libzed_be_wasm"
  | .kintex7 => "libzed_be_kintex7"
  | .ptx => "libzed_be_ptx"
  | .spirv => "libzed_be_spirv"
  | .hdl => "libzed_be_hdl"
  | .mcu => "libzed_be_mcu"

/-- Canonical OS-intrinsic dylib stem (`libzed_os_<os>` or `libzed_os_none`). -/
def osDylibStem : Option OsAbi → String
  | some .linux => "libzed_os_linux"
  | some .macos => "libzed_os_macos"
  | some .windows => "libzed_os_windows"
  | some .wasi => "libzed_os_wasi"
  | none => "libzed_os_none"

/-- Fail-closed parser for backend dylib stems. -/
def parseBackendDylibStem : String → Except ResolveErr BackendIsa
  | "libzed_be_x64" => .ok .x64
  | "libzed_be_arm64" => .ok .arm64
  | "libzed_be_riscv64" => .ok .riscv64
  | "libzed_be_wasm" => .ok .wasm
  | "libzed_be_kintex7" => .ok .kintex7
  | "libzed_be_ptx" => .ok .ptx
  | "libzed_be_spirv" => .ok .spirv
  | "libzed_be_hdl" => .ok .hdl
  | "libzed_be_mcu" => .ok .mcu
  | _ => .error .errInvalidDylibStem

/-- Fail-closed parser for OS-intrinsic dylib stems. -/
def parseOsDylibStem : String → Except ResolveErr (Option OsAbi)
  | "libzed_os_linux" => .ok (some .linux)
  | "libzed_os_macos" => .ok (some .macos)
  | "libzed_os_windows" => .ok (some .windows)
  | "libzed_os_wasi" => .ok (some .wasi)
  | "libzed_os_none" => .ok none
  | _ => .error .errInvalidDylibStem

/-- Host-platform shared-library extension. -/
def hostDylibExt : HostOs → String
  | .hostLinux => ".so"
  | .hostMacos => ".dylib"
  | .hostWindows => ".dll"

/-- Formats the two host shared-library filenames for a resolved `(BackendIsa, Option OsAbi)` pair. -/
def hostDylibFilenames (p : TargetPair) (h : HostOs) : String × String :=
  let ext := hostDylibExt h
  (backendDylibStem p.1 ++ ext, osDylibStem p.2 ++ ext)

/-- Canonical CLI slug for each `FullTarget` (mirrors `target_slug` in `target_types.zed`). -/
def targetSlug : FullTarget → String
  | .x64LinuxElf => "x86_64-linux"
  | .x64MacosMacho => "x86_64-macos"
  | .x64WindowsPe => "x86_64-windows"
  | .arm64LinuxElf => "aarch64-linux"
  | .arm64MacosMacho => "aarch64-macos"
  | .arm64WindowsPe => "aarch64-windows"
  | .riscv64LinuxElf => "riscv64-linux"
  | .wasm32Wasi => "wasm32-wasi"
  | .wasm32Standalone => "wasm32-standalone"
  | .gpuCuda => "gpu-cuda"
  | .gpuSpirv => "gpu-spirv"
  | .hdlSystemVerilog => "hdl-sv"
  | .hdlFirrtl => "hdl-firrtl"
  | .mcuCortexM0 => "mcu-cortex-m0"
  | .mcuCortexM4NoFpu => "mcu-cortex-m4"
  | .mcuRv32imac => "mcu-rv32imac"
  | .fpgaKintex7 => "kintex7"

/-- Fail-closed parser for canonical `FullTarget` slugs. -/
def parseTargetSlug : String → Except ResolveErr FullTarget
  | "x86_64-linux" => .ok .x64LinuxElf
  | "x86_64-macos" => .ok .x64MacosMacho
  | "x86_64-windows" => .ok .x64WindowsPe
  | "aarch64-linux" => .ok .arm64LinuxElf
  | "aarch64-macos" => .ok .arm64MacosMacho
  | "aarch64-windows" => .ok .arm64WindowsPe
  | "riscv64-linux" => .ok .riscv64LinuxElf
  | "wasm32-wasi" => .ok .wasm32Wasi
  | "wasm32-standalone" => .ok .wasm32Standalone
  | "gpu-cuda" => .ok .gpuCuda
  | "gpu-spirv" => .ok .gpuSpirv
  | "hdl-sv" => .ok .hdlSystemVerilog
  | "hdl-firrtl" => .ok .hdlFirrtl
  | "mcu-cortex-m0" => .ok .mcuCortexM0
  | "mcu-cortex-m4" => .ok .mcuCortexM4NoFpu
  | "mcu-rv32imac" => .ok .mcuRv32imac
  | "kintex7" => .ok .fpgaKintex7
  | _ => .error .errUnknownTargetSlug

/-- Fail-closed validator for a `TargetSpec` (mirrors `validate_target` in
    `zabi_be_os_split_matrix.zed`). -/
def validateTargetSpec (spec : TargetSpec) : Except ResolveErr TargetPair :=
  if spec.standaloneWasm && spec.isa != .wasm then
    .error .errUnsupportedIsaOsPair
  else if spec.isa == .wasm && spec.standaloneWasm && spec.os != none then
    .error .errStandaloneWasmRequiresOsNone
  else if isaRequiresOsNone spec.isa && spec.os != none then
    .error .errBareMetalRequiresOsNone
  else if spec.isa == .wasm && spec.os != some .wasi && spec.os != none then
    .error .errWasmIncompatibleOs
  else if spec.isa != .wasm && spec.os == some .wasi then
    .error .errWasiRequiresWasmIsa
  else if spec.isa == .riscv64 && (spec.os == some .macos || spec.os == some .windows) then
    .error .errUnsupportedIsaOsPair
  else
    .ok (spec.isa, spec.os)

/-- Fail-closed validator for a raw `(BackendIsa, Option OsAbi)` pair. -/
def validatePair (isa : BackendIsa) (os : Option OsAbi) : Except ResolveErr TargetPair :=
  validateTargetSpec ⟨isa, os, decide (isa = .wasm ∧ os = none)⟩

/-- Boolean well-typedness predicate for a `(BackendIsa, Option OsAbi)` pair. -/
def isValidPair (isa : BackendIsa) (os : Option OsAbi) : Bool :=
  match validatePair isa os with
  | .ok _ => true
  | .error _ => false

/-- Reverse-maps `(backendStem, osStem)` into a validated `(BackendIsa, Option OsAbi)` pair. -/
def parseDylibPair (beStem osStem : String) : Except ResolveErr TargetPair := do
  let isa ← parseBackendDylibStem beStem
  let os ← parseOsDylibStem osStem
  validatePair isa os

/-! ## Section 3: Cross-Target Pair Resolution & Binding Table Semantics -/

/-- Total deterministic cross-target pair resolver from `FullTarget` to
    `(BackendIsa, Option OsAbi)`. -/
def resolveTargetPair : FullTarget → TargetPair
  | .x64LinuxElf => (.x64, some .linux)
  | .x64MacosMacho => (.x64, some .macos)
  | .x64WindowsPe => (.x64, some .windows)
  | .arm64LinuxElf => (.arm64, some .linux)
  | .arm64MacosMacho => (.arm64, some .macos)
  | .arm64WindowsPe => (.arm64, some .windows)
  | .riscv64LinuxElf => (.riscv64, some .linux)
  | .wasm32Wasi => (.wasm, some .wasi)
  | .wasm32Standalone => (.wasm, none)
  | .gpuCuda => (.ptx, none)
  | .gpuSpirv => (.spirv, none)
  | .hdlSystemVerilog => (.hdl, none)
  | .hdlFirrtl => (.hdl, none)
  | .mcuCortexM0 => (.mcu, none)
  | .mcuCortexM4NoFpu => (.mcu, none)
  | .mcuRv32imac => (.mcu, none)
  | .fpgaKintex7 => (.kintex7, none)

/-- Canonical binding table enumerating all `(FullTarget, TargetPair)` bindings. -/
def targetBindingTable : List (FullTarget × TargetPair) :=
  allFullTargets.map (fun t => (t, resolveTargetPair t))

/-- Relational specification: `TargetPairRel t p` holds iff `(t, p)` is a binding
    in `targetBindingTable`. -/
def TargetPairRel (t : FullTarget) (p : TargetPair) : Prop :=
  (t, p) ∈ targetBindingTable

/-- Looks up `t` in an arbitrary binding table, failing closed on missing or ambiguous entries. -/
def lookupBindingChecked (tbl : List (FullTarget × TargetPair)) (t : FullTarget) :
    Except ResolveErr TargetPair :=
  match tbl.filter (fun e => decide (e.1 = t)) with
  | [] => .error .errMissingBinding
  | [(_, p)] => validatePair p.1 p.2
  | _ :: _ :: _ => .error .errAmbiguousBinding

/-- Validates an entire binding table against `allFullTargets`, rejecting any missing,
    ambiguous, or ill-typed binding. -/
def validateBindingTable (tbl : List (FullTarget × TargetPair)) : Except ResolveErr Unit :=
  allFullTargets.foldlM (fun _ t => do
    let _ ← lookupBindingChecked tbl t
    pure ()) ()

/-- Resolves a `FullTarget` into a complete validated `ResolvedBinding`. -/
def resolveBinding (t : FullTarget) : Except ResolveErr ResolvedBinding := do
  let p ← lookupBindingChecked targetBindingTable t
  let spec : TargetSpec := ⟨p.1, p.2, decide (p.1 = .wasm ∧ p.2 = none)⟩
  pure
    { isa := p.1
      os := p.2
      targetClass := classifyIsa p.1
      backendStem := backendDylibStem p.1
      osStem := osDylibStem p.2
      requiresOsNone := specRequiresOsNone spec
      abiVersion := zabiMatrixAbiVersion }

/-- End-to-end slug-to-binding resolution. -/
def resolveSlug (raw : String) : Except ResolveErr ResolvedBinding := do
  let t ← parseTargetSlug raw
  resolveBinding t

/-! ## Section 4: Totality, Determinism & Well-Typedness Soundness Theorems -/

/-- Theorem 1: `allFullTargets` exhaustively covers every `FullTarget` constructor. -/
theorem allFullTargets_complete (t : FullTarget) : t ∈ allFullTargets := by
  cases t <;> decide

/-- Theorem 2: `allFullTargets` has no duplicate `FullTarget` entries. -/
theorem allFullTargets_nodup : allFullTargets.Nodup := by
  decide

/-- Theorem 3: `validatePair` succeeds if and only if `isValidPair` returns `true`. -/
theorem validatePair_iff_isValidPair (isa : BackendIsa) (os : Option OsAbi) :
    (∃ p, validatePair isa os = .ok p) ↔ isValidPair isa os = true := by
  unfold isValidPair
  cases h : validatePair isa os with
  | ok p =>
      exact ⟨fun _ => rfl, fun _ => ⟨p, rfl⟩⟩
  | error e =>
      constructor
      · intro ⟨p, hp⟩; cases hp
      · intro hFalse; cases hFalse

/-- Theorem 4: Every `FullTarget` resolves to a well-typed `(BackendIsa, Option OsAbi)` pair. -/
theorem resolveTargetPair_well_typed (t : FullTarget) :
    validatePair (resolveTargetPair t).1 (resolveTargetPair t).2 = .ok (resolveTargetPair t) := by
  cases t <;> rfl

/-- Theorem 5: Every `FullTarget` satisfies `isValidPair` on its resolved pair. -/
theorem resolveTargetPair_isValidPair (t : FullTarget) :
    isValidPair (resolveTargetPair t).1 (resolveTargetPair t).2 = true := by
  cases t <;> rfl

/-- Theorem 6: Zero missing and zero ambiguous bindings — every `FullTarget` has
    exact multiplicity 1 in `targetBindingTable`. -/
theorem binding_table_exact_multiplicity (t : FullTarget) :
    (targetBindingTable.filter (fun e => decide (e.1 = t))).length = 1 := by
  cases t <;> decide

/-- Helper: membership in `targetBindingTable` forces `p = resolveTargetPair t`. -/
theorem targetPairRel_iff (t : FullTarget) (p : TargetPair) :
    TargetPairRel t p ↔ p = resolveTargetPair t := by
  unfold TargetPairRel targetBindingTable
  constructor
  · intro hMem
    rcases List.mem_map.mp hMem with ⟨t', _, hEq⟩
    cases hEq
    rfl
  · intro hEq
    subst hEq
    exact List.mem_map.mpr ⟨t, allFullTargets_complete t, rfl⟩

/-- Theorem 7 (Main Totality & Uniqueness Theorem): Every valid `FullTarget` maps
    uniquely to a well-typed `(BackendIsa, Option OsAbi)` pair with zero ambiguous
    or missing bindings. -/
theorem cross_target_pair_totality_and_uniqueness (t : FullTarget) :
    ∃ p : TargetPair,
      (TargetPairRel t p ∧ isValidPair p.1 p.2 = true) ∧
      ∀ p' : TargetPair, (TargetPairRel t p' ∧ isValidPair p'.1 p'.2 = true) → p' = p := by
  refine ⟨resolveTargetPair t, ?_, ?_⟩
  · exact ⟨(targetPairRel_iff t (resolveTargetPair t)).mpr rfl, resolveTargetPair_isValidPair t⟩
  · intro p' ⟨hRel, _⟩
    exact (targetPairRel_iff t p').mp hRel

/-- Theorem 8 (Determinism): Any two pairs bound to the same `FullTarget` are equal. -/
theorem cross_target_pair_deterministic (t : FullTarget) (p₁ p₂ : TargetPair)
    (h₁ : TargetPairRel t p₁) (h₂ : TargetPairRel t p₂) : p₁ = p₂ := by
  rw [(targetPairRel_iff t p₁).mp h₁, (targetPairRel_iff t p₂).mp h₂]

/-- Theorem 9: Checked table lookup is total and agrees with `resolveTargetPair`. -/
theorem lookupBindingChecked_total (t : FullTarget) :
    lookupBindingChecked targetBindingTable t = .ok (resolveTargetPair t) := by
  cases t <;> rfl

/-- Theorem 10: The canonical `targetBindingTable` passes whole-table validation. -/
theorem targetBindingTable_valid : validateBindingTable targetBindingTable = .ok () := by
  rfl

/-- Theorem 11: Full `resolveBinding` is total on all `FullTarget`s and produces ZABI v1
    metadata matching `resolveTargetPair`. -/
theorem resolveBinding_total_sound (t : FullTarget) :
    ∃ b : ResolvedBinding,
      resolveBinding t = .ok b ∧
      b.isa = (resolveTargetPair t).1 ∧
      b.os = (resolveTargetPair t).2 ∧
      b.abiVersion = zabiMatrixAbiVersion := by
  cases t <;> exact ⟨_, rfl, rfl, rfl, rfl⟩

/-- Theorem 12 (Hosted/WASI Injectivity): Distinct hosted or WASI `FullTarget`s never
    collide on their `(BackendIsa, Option OsAbi)` pair. -/
theorem hosted_and_wasi_targets_injective (t₁ t₂ : FullTarget)
    (hOs : (resolveTargetPair t₁).2.isSome = true)
    (hEq : resolveTargetPair t₁ = resolveTargetPair t₂) : t₁ = t₂ := by
  cases t₁ <;> cases t₂ <;> simp [resolveTargetPair] at hOs hEq <;> rfl

/-- Theorem 13 (Bare-Metal / Accelerator OS-None Invariant): Every target whose backend
    ISA is bare-metal, FPGA, GPU, or HDL resolves to `os = none`. -/
theorem bare_metal_accel_requires_os_none (t : FullTarget)
    (hBm : isaRequiresOsNone (resolveTargetPair t).1 = true) :
    (resolveTargetPair t).2 = none := by
  cases t <;> simp [resolveTargetPair, isaRequiresOsNone] at hBm ⊢

/-- Theorem 14 (WASI-Wasm Coupling): Only `.wasm` can validate with `some .wasi`. -/
theorem wasi_requires_wasm_isa (isa : BackendIsa) (p : TargetPair)
    (hOk : validatePair isa (some .wasi) = .ok p) :
    isa = .wasm ∧ p = (.wasm, some .wasi) := by
  cases isa <;> simp [validatePair, validateTargetSpec, isaRequiresOsNone] at hOk
  exact ⟨rfl, hOk.symm⟩

/-- Theorem 15 (Stem Bijection Roundtrip): Every valid `(BackendIsa, Option OsAbi)` pair
    roundtrips losslessly through `(backendDylibStem, osDylibStem)` and `parseDylibPair`. -/
theorem dylib_stem_roundtrip_sound (isa : BackendIsa) (os : Option OsAbi)
    (hValid : isValidPair isa os = true) :
    parseDylibPair (backendDylibStem isa) (osDylibStem os) = .ok (isa, os) := by
  cases isa <;> cases os with
  | none =>
      simp [isValidPair, validatePair, validateTargetSpec, isaRequiresOsNone] at hValid
      rfl
  | some abi =>
      cases abi <;>
        (try simp [isValidPair, validatePair, validateTargetSpec, isaRequiresOsNone] at hValid) <;>
        rfl

/-- Theorem 16 (Two-Binary Namespace Disjointness): Backend dylib stems and OS-intrinsic
    dylib stems are always strictly distinct. -/
theorem backend_and_os_stems_disjoint (isa : BackendIsa) (os : Option OsAbi) :
    backendDylibStem isa ≠ osDylibStem os := by
  cases isa <;> cases os with
  | none => decide
  | some abi => cases abi <;> decide

/-- Theorem 17 (Host Filename Disjointness): On every host OS (`.so`, `.dylib`, `.dll`),
    the resolved backend and OS-intrinsic filenames for any `FullTarget` are distinct. -/
theorem host_dylib_filenames_distinct (t : FullTarget) (h : HostOs) :
    (hostDylibFilenames (resolveTargetPair t) h).1 ≠
    (hostDylibFilenames (resolveTargetPair t) h).2 := by
  cases t <;> cases h <;> decide

/-- Theorem 18 (Slug Roundtrip Soundness): Every `FullTarget`'s canonical slug parses
    back to itself and resolves identically to `resolveBinding`. -/
theorem slug_roundtrip_sound (t : FullTarget) :
    parseTargetSlug (targetSlug t) = .ok t ∧ resolveSlug (targetSlug t) = resolveBinding t := by
  cases t <;> exact ⟨rfl, rfl⟩

/-- Exhaustive Cartesian cell list for a given ISA list and all 5 `Option OsAbi` values. -/
def cartesianCells (isas : List BackendIsa) : List TargetPair :=
  isas.flatMap (fun isa => allOptionOsAbis.map (fun os => (isa, os)))

/-- Theorem 19 (Exact Matrix Partition Cardinality):
    - The full `9 x 5 = 45` `(BackendIsa, Option OsAbi)` matrix partitions into
      exact `17` valid pairs and `28` rejected pairs.
    - The 8-ISA matrix from `zabi_be_os_split_matrix.zed` (`8 x 5 = 40`) partitions into
      exact `16` valid pairs and `24` rejected pairs. -/
theorem matrix_cardinality_exact :
    let fullCells := cartesianCells allBackendIsas
    let matCells := cartesianCells matrixBackendIsas
    fullCells.length = 45 ∧
    (fullCells.filter (fun p => isValidPair p.1 p.2)).length = 17 ∧
    (fullCells.filter (fun p => !isValidPair p.1 p.2)).length = 28 ∧
    matCells.length = 40 ∧
    (matCells.filter (fun p => isValidPair p.1 p.2)).length = 16 ∧
    (matCells.filter (fun p => !isValidPair p.1 p.2)).length = 24 := by
  decide

/-! ## Section 5: Fail-Closed Rejection & Counterexample Theorems (Negative Controls) -/

/-- Negative Control 1: Every bare-metal / FPGA / GPU / HDL ISA paired with any `some os`
    is rejected with `errBareMetalRequiresOsNone`. -/
theorem reject_bare_metal_with_any_os (isa : BackendIsa) (os : OsAbi)
    (hBm : isaRequiresOsNone isa = true) :
    validatePair isa (some os) = .error .errBareMetalRequiresOsNone := by
  cases isa <;> cases os <;> simp [isaRequiresOsNone] at hBm <;> rfl

/-- Negative Control 2: Wasm paired with Linux, macOS, or Windows is rejected with
    `errWasmIncompatibleOs`. -/
theorem reject_wasm_with_host_os :
    validatePair .wasm (some .linux) = .error .errWasmIncompatibleOs ∧
    validatePair .wasm (some .macos) = .error .errWasmIncompatibleOs ∧
    validatePair .wasm (some .windows) = .error .errWasmIncompatibleOs :=
  ⟨rfl, rfl, rfl⟩

/-- Negative Control 3: Hosted CPU ISAs (`x64`, `arm64`, `riscv64`) paired with WASI
    are rejected with `errWasiRequiresWasmIsa`. -/
theorem reject_hosted_cpu_with_wasi (isa : BackendIsa)
    (hHosted : classifyIsa isa = .hostedCpu) :
    validatePair isa (some .wasi) = .error .errWasiRequiresWasmIsa := by
  cases isa <;> simp [classifyIsa] at hHosted <;> rfl

/-- Negative Control 4: `riscv64` paired with macOS or Windows is rejected with
    `errUnsupportedIsaOsPair`. -/
theorem reject_riscv64_macos_windows :
    validatePair .riscv64 (some .macos) = .error .errUnsupportedIsaOsPair ∧
    validatePair .riscv64 (some .windows) = .error .errUnsupportedIsaOsPair :=
  ⟨rfl, rfl⟩

/-- Negative Control 5: Explicit standalone-Wasm spec with any `some os` is rejected
    with `errStandaloneWasmRequiresOsNone`. -/
theorem reject_standalone_wasm_with_os (os : OsAbi) :
    validateTargetSpec ⟨.wasm, some os, true⟩ = .error .errStandaloneWasmRequiresOsNone := by
  cases os <;> rfl

/-- Negative Control 6: Swapping backend and OS stems is always rejected with
    `errInvalidDylibStem`. -/
theorem reject_swapped_dylib_stems (isa : BackendIsa) (os : Option OsAbi) :
    parseDylibPair (osDylibStem os) (backendDylibStem isa) = .error .errInvalidDylibStem := by
  cases isa <;> cases os with
  | none => rfl
  | some abi => cases abi <;> rfl

/-- Negative Control 7: Unknown or empty target slugs fail closed with `errUnknownTargetSlug`. -/
theorem reject_unknown_target_slugs :
    resolveSlug "mips64-unknown-linux-gnu" = .error .errUnknownTargetSlug ∧
    resolveSlug "" = .error .errUnknownTargetSlug :=
  ⟨rfl, rfl⟩

/-- Counterexample 1: A corrupted binding table with an ambiguous duplicate binding for
    `x64LinuxElf` is rejected with `errAmbiguousBinding`. -/
theorem counterexample_ambiguous_binding_rejected :
    let ambiguousTable := (.x64LinuxElf, (.x64, some .macos)) :: targetBindingTable
    lookupBindingChecked ambiguousTable .x64LinuxElf = .error .errAmbiguousBinding ∧
    validateBindingTable ambiguousTable = .error .errAmbiguousBinding :=
  ⟨rfl, rfl⟩

/-- Counterexample 2: An incomplete binding table omitting `fpgaKintex7` is rejected
    with `errMissingBinding`. -/
theorem counterexample_missing_binding_rejected :
    let incompleteTable := targetBindingTable.filter (fun e => decide (e.1 ≠ .fpgaKintex7))
    lookupBindingChecked incompleteTable .fpgaKintex7 = .error .errMissingBinding ∧
    validateBindingTable incompleteTable = .error .errMissingBinding :=
  ⟨rfl, rfl⟩

/-! ## Section 6: Zero-Trust Kernel Axiom Audits -/

/-- info: 'ZedVerify.CrossTargetPairSound.cross_target_pair_totality_and_uniqueness' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cross_target_pair_totality_and_uniqueness

/-- info: 'ZedVerify.CrossTargetPairSound.cross_target_pair_deterministic' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms cross_target_pair_deterministic

/-- info: 'ZedVerify.CrossTargetPairSound.resolveTargetPair_well_typed' does not depend on any axioms -/
#guard_msgs in
#print axioms resolveTargetPair_well_typed

/-- info: 'ZedVerify.CrossTargetPairSound.binding_table_exact_multiplicity' does not depend on any axioms -/
#guard_msgs in
#print axioms binding_table_exact_multiplicity

/-- info: 'ZedVerify.CrossTargetPairSound.resolveBinding_total_sound' does not depend on any axioms -/
#guard_msgs in
#print axioms resolveBinding_total_sound

/-- info: 'ZedVerify.CrossTargetPairSound.hosted_and_wasi_targets_injective' depends on axioms: [propext] -/
#guard_msgs in
#print axioms hosted_and_wasi_targets_injective

/-- info: 'ZedVerify.CrossTargetPairSound.dylib_stem_roundtrip_sound' depends on axioms: [propext] -/
#guard_msgs in
#print axioms dylib_stem_roundtrip_sound

/-- info: 'ZedVerify.CrossTargetPairSound.matrix_cardinality_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms matrix_cardinality_exact

/-- info: 'ZedVerify.CrossTargetPairSound.reject_bare_metal_with_any_os' depends on axioms: [propext] -/
#guard_msgs in
#print axioms reject_bare_metal_with_any_os

/-- info: 'ZedVerify.CrossTargetPairSound.counterexample_ambiguous_binding_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms counterexample_ambiguous_binding_rejected

/-- info: 'ZedVerify.CrossTargetPairSound.counterexample_missing_binding_rejected' does not depend on any axioms -/
#guard_msgs in
#print axioms counterexample_missing_binding_rejected

end ZedVerify.CrossTargetPairSound
