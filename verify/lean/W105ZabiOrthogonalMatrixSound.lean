/-
  Zero-Trust Lean 4 Formal Verification (`w105_36_W105ZabiOrthogonalMatrixSound`)
  Repository: ZedPL/zedc (Orthogonal `libzed_be_<isa>` x `libzed_os_<os>` ZABI v1 Backend Matrix)
  Module: verify/lean/W105ZabiOrthogonalMatrixSound.lean

  Formalizes and machine-checks the orthogonal `libzed_be_<isa>` x `libzed_os_<os>` dynamic
  compiler backend matrix (`zed/lib/dynlib/zabi_be_os_split_matrix.zed`):
    1. Orthogonal Axis Domains & Bijective Naming:
       - 8 ISA/accelerator backend libraries (`libzed_be_{x64,arm64,riscv64,wasm,kintex7,ptx,spirv,mcu}`).
       - 4 hosted OS-intrinsic libraries (`libzed_os_{linux,macos,windows,wasi}`) plus `none` (no OS library).
       - Strict round-trip parsing, injectivity of canonical indices/slugs/stems, and complete
         namespace disjointness (`∀ isa os, backendDylibStem isa ≠ osDylibStem os`).
    2. Hosted Target Uniqueness:
       - Every hosted target (`{x64, arm64} x {linux, macos, windows}`, `riscv64 x linux`, `wasm x wasi`)
         resolves to a unique `(be, some os)` pair (`ExistsUnique`) with exact `libzed_be_<isa>` and
         `libzed_os_<os>` stems.
       - Distinct valid hosted targets resolve to distinct `(beStem, osStem)` pairs (zero aliasing).
       - A target resolves to `some os` in its OS-intrinsic slot if and only if it is one of the 8 hosted targets.
    3. Strict `(be, none)` Enforcement for Bare-Metal / FPGA / GPU / Standalone-WASM:
       - Every FPGA (`kintex7`), GPU (`ptx`, `spirv`), bare-metal MCU (`mcu`), and standalone-WASM
         (`wasm` with `standaloneWasm = true`) target resolves strictly to `(be, none)` with `osStem = none`,
         and fails closed on any hosted OS (`some h`).
       - Bare-metal CPU targets (`x64`, `arm64`, `riscv64` with `os = none`) likewise resolve strictly to `(be, none)`.
    4. Cross-Axis Fail-Closed Guards & Reverse-Parsing Bijection:
       - WASI requires the `wasm` ISA; `wasm` rejects native OSes (`linux`, `macos`, `windows`);
         `riscv64` rejects `macos` and `windows`; `standaloneWasm = true` requires `wasm`.
       - Reverse-parsing `(beStem, osStem)` recovers the exact `ResolvedPair` on every valid cell.
       - Host-platform filename formatting (`.so`, `.dylib`, `.dll`, `.wasm`) preserves injectivity
         and exact `none`-ness of the OS library slot.
    5. Exact 8 x 5 = 40 Cell Matrix Partition & Orthogonal Closure Bounds:
       - Exhaustive partition: `40 = 16 valid + 24 invalid`, and `16 valid = 8 hosted + 8 os-none`.
       - Deduplicated multi-target closure covers every target in any valid batch, loads at most
         `8 + 4 = 12` orthogonal dylibs (strictly fewer than 16 monolithic binaries), and loads
         strictly `0` OS-intrinsic dylibs for any pure bare-metal/FPGA/GPU/standalone-WASM batch.
    6. Target Triple Resolution & Negative-Control Counterexamples:
       - Canonical target triple parsing resolves every hosted triple to `(be, some os)` and every
         bare-metal/FPGA/GPU/standalone-WASM triple strictly to `(be, none)`.
       - Concrete negative controls verify every fail-closed guard is active and non-vacuous.

  Pure Lean 4 core + `Init` (zero imports, zero `sorry`, zero `admit`, zero `axiom`,
  zero `opaque`, zero `unsafe`, zero `partial`, zero `native_decide`, zero `#eval`, zero `#exit`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W105ZabiOrthogonalMatrixSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/W105ZabiOrthogonalMatrixSound.lean
-/

namespace ZedVerify.W105ZabiOrthogonalMatrixSound

/-- Pure-`Init` unique existence quantifier (`∃!`) with zero external dependencies. -/
def ExistsUnique {α : Sort u} (p : α → Prop) : Prop :=
  ∃ x, p x ∧ ∀ y, p y → y = x

/-! ## Section 1: Orthogonal ISA Backend & OS-Intrinsic Axis Domains -/

/-- Canonical 8-ISA / accelerator backend axis (`libzed_be_<isa>`). -/
inductive BackendIsa where
  | x64
  | arm64
  | riscv64
  | wasm
  | kintex7
  | ptx
  | spirv
  | mcu
  deriving DecidableEq, Repr

/-- Canonical 4 hosted OS-intrinsic libraries (`libzed_os_<os>`).
    Bare-metal, FPGA, GPU, and standalone-WASM targets use `Option.none` on this axis. -/
inductive HostedOs where
  | linux
  | macos
  | windows
  | wasi
  deriving DecidableEq, Repr

/-- Host operating system / runtime platform loading the orthogonal ZABI v1 libraries. -/
inductive HostPlatform where
  | hostLinux
  | hostMacos
  | hostWindows
  | hostWasm
  deriving DecidableEq, Repr

/-- Coarse execution class governing bare-metal / accelerator `os = none` enforcement. -/
inductive TargetClass where
  | hostedCpu
  | wasmTarget
  | bareMetalMcu
  | fpgaTarget
  | gpuTarget
  deriving DecidableEq, Repr

/-- Fail-closed validation and parsing error taxonomy for the orthogonal matrix. -/
inductive MatrixErr where
  | bareMetalRequiresOsNone
  | standaloneWasmRequiresOsNone
  | wasiRequiresWasmIsa
  | wasmIncompatibleOs
  | unsupportedIsaOsPair
  | unknownIsa
  | unknownOs
  | unknownTargetTriple
  | invalidDylibStem
  deriving DecidableEq, Repr

/-- All 8 backend ISAs in canonical matrix row order. -/
def allIsas : List BackendIsa :=
  [.x64, .arm64, .riscv64, .wasm, .kintex7, .ptx, .spirv, .mcu]

/-- All 4 hosted OS-intrinsic libraries in canonical column order. -/
def allHostedOs : List HostedOs :=
  [.linux, .macos, .windows, .wasi]

/-- All 5 OS-axis entries (`some linux`, `some macos`, `some windows`, `some wasi`, `none`). -/
def allTargetOs : List (Option HostedOs) :=
  [some .linux, some .macos, some .windows, some .wasi, none]

theorem allIsas_complete (isa : BackendIsa) : isa ∈ allIsas := by
  cases isa <;> simp [allIsas]

theorem allHostedOs_complete (os : HostedOs) : os ∈ allHostedOs := by
  cases os <;> simp [allHostedOs]

theorem allTargetOs_complete (os : Option HostedOs) : os ∈ allTargetOs := by
  cases os with
  | none => simp [allTargetOs]
  | some h => cases h <;> simp [allTargetOs]

/-- Canonical `0..7` index for `BackendIsa`. -/
def isaIndex : BackendIsa → Nat
  | .x64     => 0
  | .arm64   => 1
  | .riscv64 => 2
  | .wasm    => 3
  | .kintex7 => 4
  | .ptx     => 5
  | .spirv   => 6
  | .mcu     => 7

/-- Canonical `0..3` index for `HostedOs`. -/
def hostedOsIndex : HostedOs → Nat
  | .linux   => 0
  | .macos   => 1
  | .windows => 2
  | .wasi    => 3

theorem isaIndex_injective {a b : BackendIsa} (h : isaIndex a = isaIndex b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [isaIndex] at h)

theorem hostedOsIndex_injective {a b : HostedOs} (h : hostedOsIndex a = hostedOsIndex b) : a = b := by
  cases a <;> cases b <;> first | rfl | (simp [hostedOsIndex] at h)

theorem isaIndex_lt_8 (isa : BackendIsa) : isaIndex isa < 8 := by
  cases isa <;> decide

theorem hostedOsIndex_lt_4 (os : HostedOs) : hostedOsIndex os < 4 := by
  cases os <;> decide

/-- Canonical lowercase slug for `BackendIsa`. -/
def isaSlug : BackendIsa → String
  | .x64     => "x64"
  | .arm64   => "arm64"
  | .riscv64 => "riscv64"
  | .wasm    => "wasm"
  | .kintex7 => "kintex7"
  | .ptx     => "ptx"
  | .spirv   => "spirv"
  | .mcu     => "mcu"

/-- Canonical lowercase slug for `HostedOs`. -/
def hostedOsSlug : HostedOs → String
  | .linux   => "linux"
  | .macos   => "macos"
  | .windows => "windows"
  | .wasi    => "wasi"

/-- Fail-closed parser for canonical ISA slugs. -/
def parseIsa : String → Option BackendIsa
  | "x64"     => some .x64
  | "arm64"   => some .arm64
  | "riscv64" => some .riscv64
  | "wasm"    => some .wasm
  | "kintex7" => some .kintex7
  | "ptx"     => some .ptx
  | "spirv"   => some .spirv
  | "mcu"     => some .mcu
  | _         => none

/-- Fail-closed parser for canonical hosted OS slugs. -/
def parseHostedOs : String → Option HostedOs
  | "linux"   => some .linux
  | "macos"   => some .macos
  | "windows" => some .windows
  | "wasi"    => some .wasi
  | _         => none

/-- Canonical backend library stem `libzed_be_<isa>`. -/
def backendDylibStem (isa : BackendIsa) : String :=
  "libzed_be_" ++ isaSlug isa

/-- Canonical hosted OS-intrinsic library stem `libzed_os_<os>`. -/
def osDylibStem (os : HostedOs) : String :=
  "libzed_os_" ++ hostedOsSlug os

/-- Optional OS-intrinsic library stem: `some "libzed_os_<os>"` for hosted targets,
    `none` for bare-metal / FPGA / GPU / standalone-WASM targets. -/
def osPluginStem : Option HostedOs → Option String
  | some os => some (osDylibStem os)
  | none    => none

/-- Fail-closed parser for backend library stems `libzed_be_<isa>`. -/
def parseBackendDylibStem : String → Option BackendIsa
  | "libzed_be_x64"     => some .x64
  | "libzed_be_arm64"   => some .arm64
  | "libzed_be_riscv64" => some .riscv64
  | "libzed_be_wasm"    => some .wasm
  | "libzed_be_kintex7" => some .kintex7
  | "libzed_be_ptx"     => some .ptx
  | "libzed_be_spirv"   => some .spirv
  | "libzed_be_mcu"     => some .mcu
  | _                   => none

/-- Fail-closed parser for hosted OS-intrinsic library stems `libzed_os_<os>`. -/
def parseOsDylibStem : String → Option HostedOs
  | "libzed_os_linux"   => some .linux
  | "libzed_os_macos"   => some .macos
  | "libzed_os_windows" => some .windows
  | "libzed_os_wasi"    => some .wasi
  | _                   => none

theorem parseIsa_isaSlug (isa : BackendIsa) : parseIsa (isaSlug isa) = some isa := by
  cases isa <;> rfl

theorem parseHostedOs_hostedOsSlug (os : HostedOs) :
    parseHostedOs (hostedOsSlug os) = some os := by
  cases os <;> rfl

theorem isaSlug_injective {a b : BackendIsa} (h : isaSlug a = isaSlug b) : a = b := by
  have ha := parseIsa_isaSlug a
  have hb := parseIsa_isaSlug b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

theorem hostedOsSlug_injective {a b : HostedOs} (h : hostedOsSlug a = hostedOsSlug b) : a = b := by
  have ha := parseHostedOs_hostedOsSlug a
  have hb := parseHostedOs_hostedOsSlug b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

theorem parseBackendDylibStem_roundtrip (isa : BackendIsa) :
    parseBackendDylibStem (backendDylibStem isa) = some isa := by
  cases isa <;> rfl

theorem parseOsDylibStem_roundtrip (os : HostedOs) :
    parseOsDylibStem (osDylibStem os) = some os := by
  cases os <;> rfl

theorem backendDylibStem_injective {a b : BackendIsa}
    (h : backendDylibStem a = backendDylibStem b) : a = b := by
  have ha := parseBackendDylibStem_roundtrip a
  have hb := parseBackendDylibStem_roundtrip b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

theorem osDylibStem_injective {a b : HostedOs}
    (h : osDylibStem a = osDylibStem b) : a = b := by
  have ha := parseOsDylibStem_roundtrip a
  have hb := parseOsDylibStem_roundtrip b
  rw [h] at ha
  rw [ha] at hb
  exact Option.some.inj hb

theorem osPluginStem_injective {a b : Option HostedOs}
    (h : osPluginStem a = osPluginStem b) : a = b := by
  cases a with
  | none =>
    cases b with
    | none => rfl
    | some os => simp [osPluginStem] at h
  | some os₁ =>
    cases b with
    | none => simp [osPluginStem] at h
    | some os₂ =>
      simp only [osPluginStem] at h
      exact congrArg some (osDylibStem_injective (Option.some.inj h))

/-- Strict namespace separation: no `libzed_be_<isa>` stem ever collides with any `libzed_os_<os>` stem. -/
theorem backend_os_stem_disjoint (isa : BackendIsa) (os : HostedOs) :
    backendDylibStem isa ≠ osDylibStem os := by
  cases isa <;> cases os <;> decide

/-! ## Section 2: Target Classification, TargetSpec, and Orthogonal Matrix Resolution -/

/-- Classifies a backend ISA into its coarse execution class. -/
def targetClass : BackendIsa → TargetClass
  | .x64     => .hostedCpu
  | .arm64   => .hostedCpu
  | .riscv64 => .hostedCpu
  | .wasm    => .wasmTarget
  | .kintex7 => .fpgaTarget
  | .ptx     => .gpuTarget
  | .spirv   => .gpuTarget
  | .mcu     => .bareMetalMcu

/-- Returns `true` iff `isa` is a bare-metal MCU, FPGA, or GPU target that strictly mandates `os = none`. -/
def isaRequiresOsNone : BackendIsa → Bool
  | .kintex7 => true
  | .ptx     => true
  | .spirv   => true
  | .mcu     => true
  | _        => false

/-- Compilation target specification combining ISA, optional hosted OS layer, and standalone-WASM flag. -/
structure TargetSpec where
  isa : BackendIsa
  os : Option HostedOs
  standaloneWasm : Bool
  deriving DecidableEq, Repr

/-- Constructs the canonical `TargetSpec` for `(isa, os)`, setting `standaloneWasm = true`
    precisely for `(.wasm, none)`. -/
def targetSpecNew (isa : BackendIsa) (os : Option HostedOs) : TargetSpec :=
  { isa := isa, os := os, standaloneWasm := (isa == .wasm && os.isNone) }

/-- Constructs an explicit standalone-WASM `TargetSpec` (must pair with `os = none`). -/
def targetSpecStandaloneWasm (os : Option HostedOs) : TargetSpec :=
  { isa := .wasm, os := os, standaloneWasm := true }

/-- Returns `true` iff `spec` mandates `os = none` (bare-metal MCU, FPGA, GPU, or standalone WASM). -/
def targetRequiresOsNone (spec : TargetSpec) : Bool :=
  isaRequiresOsNone spec.isa || (spec.isa == .wasm && spec.standaloneWasm)

/-- Canonical ZABI v1 ABI version for orthogonal backend/OS library pairs. -/
def zabiMatrixAbiVersion : Nat := 1

/-- Resolved orthogonal `(be, os)` library pair emitted by the matrix resolver.
    Hosted targets carry `osLib = some os` and `osStem = some "libzed_os_<os>"`;
    bare-metal, FPGA, GPU, and standalone-WASM targets carry `osLib = none` and `osStem = none`. -/
structure ResolvedPair where
  beLib          : BackendIsa
  osLib          : Option HostedOs
  beStem         : String
  osStem         : Option String
  tClass         : TargetClass
  requiresOsNone : Bool
  abiVersion     : Nat
  deriving DecidableEq, Repr

/-- Fail-closed validator enforcing all orthogonal `libzed_be_<isa>` x `libzed_os_<os>` matrix rules. -/
def validateTarget (spec : TargetSpec) : Except MatrixErr TargetSpec :=
  if spec.standaloneWasm && spec.isa != .wasm then
    .error .unsupportedIsaOsPair
  else if spec.isa == .wasm && spec.standaloneWasm && spec.os.isSome then
    .error .standaloneWasmRequiresOsNone
  else if isaRequiresOsNone spec.isa && spec.os.isSome then
    .error .bareMetalRequiresOsNone
  else if spec.isa == .wasm && spec.os != some .wasi && spec.os != none then
    .error .wasmIncompatibleOs
  else if spec.isa != .wasm && spec.os == some .wasi then
    .error .wasiRequiresWasmIsa
  else if spec.isa == .riscv64 && (spec.os == some .macos || spec.os == some .windows) then
    .error .unsupportedIsaOsPair
  else
    .ok spec

/-- Resolves a `TargetSpec` into its exact orthogonal `(libzed_be_<isa>, Option libzed_os_<os>)` pair. -/
def resolveTarget (spec : TargetSpec) : Except MatrixErr ResolvedPair :=
  match validateTarget spec with
  | .error e => .error e
  | .ok ok =>
    .ok {
      beLib          := ok.isa
      osLib          := ok.os
      beStem         := backendDylibStem ok.isa
      osStem         := osPluginStem ok.os
      tClass         := targetClass ok.isa
      requiresOsNone := targetRequiresOsNone ok
      abiVersion     := zabiMatrixAbiVersion
    }

/-- Resolves an `(isa, os)` matrix cell using its canonical `TargetSpec`. -/
def resolveIsaOs (isa : BackendIsa) (os : Option HostedOs) : Except MatrixErr ResolvedPair :=
  resolveTarget (targetSpecNew isa os)

/-- Reverse-parses `(beStem, osStem)` back into a validated `ResolvedPair`, failing closed
    on unknown stems or illegal pairings. -/
def parseDylibPair (beStem : String) (osStem : Option String) : Except MatrixErr ResolvedPair :=
  match parseBackendDylibStem beStem with
  | none => .error .invalidDylibStem
  | some isa =>
    match osStem with
    | none => resolveIsaOs isa none
    | some osS =>
      match parseOsDylibStem osS with
      | none => .error .invalidDylibStem
      | some os => resolveIsaOs isa (some os)

/-! ## Section 3: Hosted Target Unique `(be, os)` Resolution Soundness -/

/-- Exact predicate characterizing the 8 valid hosted `(BackendIsa, HostedOs)` pairs. -/
def isHostedPair (isa : BackendIsa) (os : HostedOs) : Bool :=
  match isa, os with
  | .x64,     .linux   => true
  | .x64,     .macos   => true
  | .x64,     .windows => true
  | .arm64,   .linux   => true
  | .arm64,   .macos   => true
  | .arm64,   .windows => true
  | .riscv64, .linux   => true
  | .wasm,    .wasi    => true
  | _,        _        => false

/-- Every valid hosted `(isa, os)` target resolves cleanly to `(isa, some os)` with exact
    `libzed_be_<isa>` and `libzed_os_<os>` stems. -/
theorem hosted_pair_resolves_exact (isa : BackendIsa) (os : HostedOs)
    (h : isHostedPair isa os = true) :
    resolveIsaOs isa (some os) = .ok {
      beLib          := isa
      osLib          := some os
      beStem         := backendDylibStem isa
      osStem         := some (osDylibStem os)
      tClass         := targetClass isa
      requiresOsNone := false
      abiVersion     := zabiMatrixAbiVersion
    } := by
  cases isa <;> cases os <;> simp [isHostedPair] at h <;> rfl

/-- Uniqueness theorem: every valid hosted target `(isa, os)` resolves to a **unique**
    `(be, os') : BackendIsa × HostedOs` pair in the orthogonal matrix. -/
theorem hosted_target_resolves_unique_pair (isa : BackendIsa) (os : HostedOs)
    (h : isHostedPair isa os = true) :
    ExistsUnique (fun pair : BackendIsa × HostedOs =>
      ∃ rp : ResolvedPair,
        resolveIsaOs isa (some os) = .ok rp ∧
        rp.beLib = pair.1 ∧
        rp.osLib = some pair.2 ∧
        rp.beStem = backendDylibStem pair.1 ∧
        rp.osStem = some (osDylibStem pair.2)) := by
  refine ⟨(isa, os), ?_, ?_⟩
  · refine ⟨{
      beLib          := isa
      osLib          := some os
      beStem         := backendDylibStem isa
      osStem         := some (osDylibStem os)
      tClass         := targetClass isa
      requiresOsNone := false
      abiVersion     := zabiMatrixAbiVersion
    }, hosted_pair_resolves_exact isa os h, rfl, rfl, rfl, rfl⟩
  · rintro ⟨be', os'⟩ ⟨rp, hres, hbe, hos, _, _⟩
    rw [hosted_pair_resolves_exact isa os h] at hres
    have hrp := Except.ok.inj hres
    subst hrp
    simp only at hbe hos
    exact Prod.ext hbe.symm (Option.some.inj hos).symm

/-- Exact characterization: a matrix cell `(isa, os)` resolves to a hosted OS library `some h`
    if and only if `os = some h` and `isHostedPair isa h = true`. -/
theorem resolve_hosted_iff (isa : BackendIsa) (os : Option HostedOs) (h : HostedOs) :
    (∃ rp : ResolvedPair, resolveIsaOs isa os = .ok rp ∧ rp.osLib = some h) ↔
      (os = some h ∧ isHostedPair isa h = true) := by
  constructor
  · rintro ⟨rp, hres, hos⟩
    cases isa <;> cases os with
    | none =>
      simp [resolveIsaOs, resolveTarget, validateTarget, targetSpecNew, isaRequiresOsNone] at hres
      cases hres
      simp at hos
    | some o =>
      cases o <;> simp [resolveIsaOs, resolveTarget, validateTarget, targetSpecNew,
        isaRequiresOsNone] at hres
      all_goals
        cases hres
        simp only at hos
        have heq := Option.some.inj hos
        subst heq
        exact ⟨rfl, rfl⟩
  · rintro ⟨rfl, hhosted⟩
    exact ⟨_, hosted_pair_resolves_exact isa h hhosted, rfl⟩

/-- Zero-aliasing theorem: distinct valid hosted targets resolve to distinct `(beStem, osStem)` pairs. -/
theorem hosted_resolution_injective {isa₁ isa₂ : BackendIsa} {os₁ os₂ : HostedOs}
    {rp₁ rp₂ : ResolvedPair}
    (h₁ : resolveIsaOs isa₁ (some os₁) = .ok rp₁)
    (h₂ : resolveIsaOs isa₂ (some os₂) = .ok rp₂)
    (hstems : rp₁.beStem = rp₂.beStem ∧ rp₁.osStem = rp₂.osStem) :
    isa₁ = isa₂ ∧ os₁ = os₂ := by
  have hhost₁ : isHostedPair isa₁ os₁ = true :=
    ((resolve_hosted_iff isa₁ (some os₁) os₁).mp ⟨rp₁, h₁, by
      cases isa₁ <;> cases os₁ <;> simp [resolveIsaOs, resolveTarget, validateTarget,
        targetSpecNew, isaRequiresOsNone] at h₁ <;> cases h₁ <;> rfl⟩).2
  have hhost₂ : isHostedPair isa₂ os₂ = true :=
    ((resolve_hosted_iff isa₂ (some os₂) os₂).mp ⟨rp₂, h₂, by
      cases isa₂ <;> cases os₂ <;> simp [resolveIsaOs, resolveTarget, validateTarget,
        targetSpecNew, isaRequiresOsNone] at h₂ <;> cases h₂ <;> rfl⟩).2
  rw [hosted_pair_resolves_exact isa₁ os₁ hhost₁] at h₁
  rw [hosted_pair_resolves_exact isa₂ os₂ hhost₂] at h₂
  cases h₁
  cases h₂
  simp only at hstems
  exact ⟨backendDylibStem_injective hstems.1, osDylibStem_injective (Option.some.inj hstems.2)⟩

/-! ## Section 4: Strict `(be, none)` Enforcement for Bare-Metal / FPGA / GPU / Standalone-WASM -/

/-- Every FPGA (`kintex7`), GPU (`ptx`, `spirv`), and bare-metal MCU (`mcu`) ISA rejects
    every hosted OS `some os` fail-closed with `.bareMetalRequiresOsNone`. -/
theorem bare_fpga_gpu_rejects_hosted_os (isa : BackendIsa) (os : HostedOs)
    (hreq : isaRequiresOsNone isa = true) :
    resolveIsaOs isa (some os) = .error .bareMetalRequiresOsNone := by
  cases isa <;> simp [isaRequiresOsNone] at hreq
  all_goals cases os <;> rfl

/-- Every FPGA, GPU, and bare-metal MCU target resolves validly for `os = none`,
    yielding strictly `(isa, none)` with `osStem = none`. -/
theorem bare_fpga_gpu_resolves_os_none (isa : BackendIsa)
    (hreq : isaRequiresOsNone isa = true) :
    resolveIsaOs isa none = .ok {
      beLib          := isa
      osLib          := none
      beStem         := backendDylibStem isa
      osStem         := none
      tClass         := targetClass isa
      requiresOsNone := true
      abiVersion     := zabiMatrixAbiVersion
    } := by
  cases isa <;> simp [isaRequiresOsNone] at hreq <;> rfl

/-- Standalone WASM (`standaloneWasm = true`) rejects every hosted OS `some os`
    fail-closed with `.standaloneWasmRequiresOsNone`. -/
theorem standalone_wasm_rejects_hosted_os (os : HostedOs) :
    resolveTarget (targetSpecStandaloneWasm (some os)) = .error .standaloneWasmRequiresOsNone := by
  cases os <;> rfl

/-- Standalone WASM with `os = none` resolves strictly to `(.wasm, none)` with `osStem = none`. -/
theorem standalone_wasm_resolves_os_none :
    resolveTarget (targetSpecStandaloneWasm none) = .ok {
      beLib          := .wasm
      osLib          := none
      beStem         := "libzed_be_wasm"
      osStem         := none
      tClass         := .wasmTarget
      requiresOsNone := true
      abiVersion     := zabiMatrixAbiVersion
    } := rfl

/-- Unified strict `(be, none)` theorem: for ANY bare-metal MCU, FPGA (`kintex7`),
    GPU (`ptx`/`spirv`), or standalone-WASM target specification (`targetRequiresOsNone spec = true`),
    resolution succeeds if and only if `spec.os = none` (and `standaloneWasm` is only set on `wasm`),
    and whenever it succeeds it resolves strictly to `(spec.isa, none)` with `osStem = none`. -/
theorem bare_fpga_gpu_standalone_strictly_be_none (spec : TargetSpec)
    (hreq : targetRequiresOsNone spec = true) :
    (∀ rp : ResolvedPair, resolveTarget spec = .ok rp →
      spec.os = none ∧ rp.beLib = spec.isa ∧ rp.osLib = none ∧
      rp.beStem = backendDylibStem spec.isa ∧ rp.osStem = none) ∧
    (spec.os = none → (spec.standaloneWasm = true → spec.isa = .wasm) →
      ∃ rp : ResolvedPair, resolveTarget spec = .ok rp ∧
        rp.beLib = spec.isa ∧ rp.osLib = none ∧ rp.osStem = none) := by
  cases spec with
  | mk isa os sw =>
    constructor
    · intro rp hres
      cases isa <;> cases os <;> cases sw <;>
        simp [targetRequiresOsNone, isaRequiresOsNone] at hreq <;>
        simp [resolveTarget, validateTarget, isaRequiresOsNone, osPluginStem] at hres
      all_goals
        cases hres
        exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · intro hos hsw
      subst hos
      cases isa <;> cases sw <;>
        simp [targetRequiresOsNone, isaRequiresOsNone] at hreq
      all_goals
        first
        | exact ⟨_, rfl, rfl, rfl, rfl⟩
        | (have := hsw rfl; cases this)

/-- Every backend ISA supports bare-metal / OS-less resolution `(isa, none)` resolving strictly
    to `(isa, none)` with `osStem = none`. -/
theorem every_isa_os_none_resolves_strictly_be_none (isa : BackendIsa) :
    resolveIsaOs isa none = .ok {
      beLib          := isa
      osLib          := none
      beStem         := backendDylibStem isa
      osStem         := none
      tClass         := targetClass isa
      requiresOsNone := targetRequiresOsNone (targetSpecNew isa none)
      abiVersion     := zabiMatrixAbiVersion
    } := by
  cases isa <;> rfl

/-- Uniqueness for `(be, none)` targets: any target requiring `os = none` resolves to a unique
    backend library `be` and strictly `none` on the OS axis. -/
theorem non_hosted_unique_be_none (spec : TargetSpec)
    (hreq : targetRequiresOsNone spec = true) (hos : spec.os = none)
    (hsw : spec.standaloneWasm = true → spec.isa = .wasm) :
    ExistsUnique (fun be : BackendIsa =>
      ∃ rp : ResolvedPair,
        resolveTarget spec = .ok rp ∧
        rp.beLib = be ∧
        rp.osLib = none ∧
        rp.osStem = none) := by
  have ⟨honly, hex⟩ := bare_fpga_gpu_standalone_strictly_be_none spec hreq
  refine ⟨spec.isa, hex hos hsw, ?_⟩
  rintro be' ⟨rp, hres, hbe, _, _⟩
  have ⟨_, hbe_eq, _, _, _⟩ := honly rp hres
  exact hbe.symm.trans hbe_eq

/-! ## Section 5: Cross-Axis Fail-Closed Incompatibility & Orthogonality Bijection -/

/-- WASI is strictly confined to the `wasm` ISA: every hosted CPU ISA (`x64`, `arm64`, `riscv64`)
    paired with `wasi` fails closed with `.wasiRequiresWasmIsa`. -/
theorem wasi_requires_wasm_isa (isa : BackendIsa)
    (hcpu : targetClass isa = .hostedCpu) :
    resolveIsaOs isa (some .wasi) = .error .wasiRequiresWasmIsa := by
  cases isa <;> simp [targetClass] at hcpu <;> rfl

/-- The `wasm` ISA rejects all native desktop/server OSes (`linux`, `macos`, `windows`)
    fail-closed with `.wasmIncompatibleOs`. -/
theorem wasm_rejects_native_os (os : HostedOs) (hne : os ≠ .wasi) :
    resolveIsaOs .wasm (some os) = .error .wasmIncompatibleOs := by
  cases os
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hne

/-- `riscv64` rejects `macos` and `windows` fail-closed with `.unsupportedIsaOsPair`. -/
theorem riscv64_rejects_macos_windows (os : HostedOs) (h : os = .macos ∨ os = .windows) :
    resolveIsaOs .riscv64 (some os) = .error .unsupportedIsaOsPair := by
  rcases h with rfl | rfl <;> rfl

/-- Setting `standaloneWasm = true` on any non-WASM ISA fails closed with `.unsupportedIsaOsPair`. -/
theorem standalone_flag_requires_wasm (isa : BackendIsa) (os : Option HostedOs)
    (hne : isa ≠ .wasm) :
    resolveTarget { isa := isa, os := os, standaloneWasm := true } = .error .unsupportedIsaOsPair := by
  cases isa
  · rfl
  · rfl
  · rfl
  · exact absurd rfl hne
  · rfl
  · rfl
  · rfl
  · rfl

/-- Helper: whenever `validateTarget spec` succeeds, it returns `spec` unchanged. -/
theorem validateTarget_ok_eq {spec okSpec : TargetSpec}
    (h : validateTarget spec = .ok okSpec) : okSpec = spec := by
  cases spec with
  | mk isa os sw =>
    cases os with
    | none =>
      cases isa <;> cases sw <;> simp [validateTarget, isaRequiresOsNone] at h <;> exact h.symm
    | some o =>
      cases isa <;> cases o <;> cases sw <;> simp [validateTarget, isaRequiresOsNone] at h <;> exact h.symm

/-- Axis orthogonality: for any valid resolution, `beStem` depends exclusively on `spec.isa`
    (independent of `spec.os`), and `osStem` depends exclusively on `spec.os` (independent of `spec.isa`). -/
theorem resolution_axes_orthogonal (spec : TargetSpec) (rp : ResolvedPair)
    (hres : resolveTarget spec = .ok rp) :
    rp.beStem = backendDylibStem spec.isa ∧ rp.osStem = osPluginStem spec.os := by
  unfold resolveTarget at hres
  cases hval : validateTarget spec with
  | error e => rw [hval] at hres; cases hres
  | ok okSpec =>
    rw [hval] at hres
    have heq : okSpec = spec := validateTarget_ok_eq hval
    subst heq
    cases hres
    exact ⟨rfl, rfl⟩

/-- Exact reverse-parsing bijection: for every valid `(isa, os)` cell, reverse-parsing its
    emitted `(beStem, osStem)` via `parseDylibPair` recovers the identical `ResolvedPair`. -/
theorem parseDylibPair_roundtrip (isa : BackendIsa) (os : Option HostedOs) (rp : ResolvedPair)
    (hres : resolveIsaOs isa os = .ok rp) :
    parseDylibPair rp.beStem rp.osStem = .ok rp := by
  have ⟨hbe, hos⟩ := resolution_axes_orthogonal (targetSpecNew isa os) rp hres
  simp only [targetSpecNew] at hbe hos
  rw [hbe, hos]
  unfold parseDylibPair
  rw [parseBackendDylibStem_roundtrip isa]
  cases os with
  | none =>
    simp only [osPluginStem]
    exact hres
  | some h =>
    simp only [osPluginStem, parseOsDylibStem_roundtrip]
    exact hres

/-- Global injectivity across all 16 valid matrix cells: if two `(isa, os)` cells resolve to
    the same `(beStem, osStem)`, they are the exact same `(isa, os)` cell. -/
theorem resolveIsaOs_stems_injective {isa₁ isa₂ : BackendIsa} {os₁ os₂ : Option HostedOs}
    {rp₁ rp₂ : ResolvedPair}
    (h₁ : resolveIsaOs isa₁ os₁ = .ok rp₁)
    (h₂ : resolveIsaOs isa₂ os₂ = .ok rp₂)
    (hstems : rp₁.beStem = rp₂.beStem ∧ rp₁.osStem = rp₂.osStem) :
    isa₁ = isa₂ ∧ os₁ = os₂ := by
  have ⟨hbe₁, hos₁⟩ := resolution_axes_orthogonal (targetSpecNew isa₁ os₁) rp₁ h₁
  have ⟨hbe₂, hos₂⟩ := resolution_axes_orthogonal (targetSpecNew isa₂ os₂) rp₂ h₂
  rw [hbe₁, hbe₂] at hstems
  rw [hos₁, hos₂] at hstems
  exact ⟨backendDylibStem_injective hstems.1, osPluginStem_injective hstems.2⟩

/-! ## Section 6: Host-Platform Shared-Library Filename Soundness -/

/-- Host-platform dynamic library suffix (`.so`, `.dylib`, `.dll`, `.wasm`). -/
def hostDylibExt : HostPlatform → String
  | .hostLinux   => ".so"
  | .hostMacos   => ".dylib"
  | .hostWindows => ".dll"
  | .hostWasm    => ".wasm"

/-- Formats the host-platform `(backendFilename, Option osFilename)` pair for a `ResolvedPair`. -/
def hostDylibFilenames (rp : ResolvedPair) (host : HostPlatform) : String × Option String :=
  let ext := hostDylibExt host
  (rp.beStem ++ ext, rp.osStem.map (fun s => s ++ ext))

/-- Host filename formatting preserves exact `none`-ness of the OS library slot:
    bare-metal / FPGA / GPU / standalone-WASM targets produce `none` (no OS dylib loaded on any host). -/
theorem hostDylibFilenames_os_none_iff (rp : ResolvedPair) (host : HostPlatform) :
    (hostDylibFilenames rp host).2 = none ↔ rp.osStem = none := by
  cases h : rp.osStem with
  | none => simp [hostDylibFilenames, h]
  | some s => simp [hostDylibFilenames, h]

/-- Appending the same non-empty host extension preserves backend stem injectivity. -/
theorem backendFilename_injective (host : HostPlatform) {a b : BackendIsa}
    (h : backendDylibStem a ++ hostDylibExt host = backendDylibStem b ++ hostDylibExt host) :
    a = b := by
  cases host <;> cases a <;> cases b <;> first | rfl | (simp [backendDylibStem, isaSlug, hostDylibExt] at h)

/-- Appending the same host extension preserves hosted OS stem injectivity. -/
theorem osFilename_injective (host : HostPlatform) {a b : HostedOs}
    (h : osDylibStem a ++ hostDylibExt host = osDylibStem b ++ hostDylibExt host) :
    a = b := by
  cases host <;> cases a <;> cases b <;> first | rfl | (simp [osDylibStem, hostedOsSlug, hostDylibExt] at h)

/-- For any fixed host platform, distinct valid `(isa, os)` cells map to distinct
    `(backendFile, Option osFile)` filename pairs. -/
theorem hostDylibFilenames_injective (host : HostPlatform)
    {isa₁ isa₂ : BackendIsa} {os₁ os₂ : Option HostedOs} {rp₁ rp₂ : ResolvedPair}
    (h₁ : resolveIsaOs isa₁ os₁ = .ok rp₁)
    (h₂ : resolveIsaOs isa₂ os₂ = .ok rp₂)
    (hf : hostDylibFilenames rp₁ host = hostDylibFilenames rp₂ host) :
    isa₁ = isa₂ ∧ os₁ = os₂ := by
  have ⟨hbe₁, hos₁⟩ := resolution_axes_orthogonal (targetSpecNew isa₁ os₁) rp₁ h₁
  have ⟨hbe₂, hos₂⟩ := resolution_axes_orthogonal (targetSpecNew isa₂ os₂) rp₂ h₂
  unfold hostDylibFilenames at hf
  rw [hbe₁, hbe₂, hos₁, hos₂] at hf
  have hfst : backendDylibStem isa₁ ++ hostDylibExt host =
              backendDylibStem isa₂ ++ hostDylibExt host := congrArg Prod.fst hf
  have hsnd : (osPluginStem os₁).map (fun s => s ++ hostDylibExt host) =
              (osPluginStem os₂).map (fun s => s ++ hostDylibExt host) := congrArg Prod.snd hf
  refine ⟨backendFilename_injective host hfst, ?_⟩
  cases os₁ with
  | none =>
    cases os₂ with
    | none => rfl
    | some o₂ => simp [osPluginStem] at hsnd
  | some o₁ =>
    cases os₂ with
    | none => simp [osPluginStem] at hsnd
    | some o₂ =>
      simp only [osPluginStem, Option.map_some] at hsnd
      exact congrArg some (osFilename_injective host (Option.some.inj hsnd))

/-! ## Section 7: Exhaustive 8 x 5 = 40 Cell Matrix Cardinality & Partition Audit -/

/-- All 40 Cartesian `(BackendIsa, Option HostedOs)` cells in canonical order. -/
def allMatrixCells : List (BackendIsa × Option HostedOs) :=
  allIsas.flatMap (fun isa => allTargetOs.map (fun os => (isa, os)))

/-- Boolean legality predicate for a cell in the 8 x 5 matrix. -/
def isCellValid (cell : BackendIsa × Option HostedOs) : Bool :=
  match resolveIsaOs cell.1 cell.2 with
  | .ok _    => true
  | .error _ => false

/-- Boolean predicate identifying the hosted cells (`valid ∧ os.isSome`). -/
def isCellHostedValid (cell : BackendIsa × Option HostedOs) : Bool :=
  isCellValid cell && cell.2.isSome

/-- Boolean predicate identifying the valid `(be, none)` cells (`valid ∧ os.isNone`). -/
def isCellOsNoneValid (cell : BackendIsa × Option HostedOs) : Bool :=
  isCellValid cell && cell.2.isNone

def validMatrixCells : List (BackendIsa × Option HostedOs) :=
  allMatrixCells.filter isCellValid

def invalidMatrixCells : List (BackendIsa × Option HostedOs) :=
  allMatrixCells.filter (fun c => !isCellValid c)

def hostedMatrixCells : List (BackendIsa × Option HostedOs) :=
  allMatrixCells.filter isCellHostedValid

def osNoneValidMatrixCells : List (BackendIsa × Option HostedOs) :=
  allMatrixCells.filter isCellOsNoneValid

theorem allMatrixCells_length : allMatrixCells.length = 40 := by decide

theorem validMatrixCells_length : validMatrixCells.length = 16 := by decide

theorem invalidMatrixCells_length : invalidMatrixCells.length = 24 := by decide

theorem hostedMatrixCells_length : hostedMatrixCells.length = 8 := by decide

theorem osNoneValidMatrixCells_length : osNoneValidMatrixCells.length = 8 := by decide

/-- Exact matrix partition theorem: `40 = 16 valid + 24 invalid`, and
    `16 valid = 8 hosted (be, some os) + 8 bare-metal/accel/standalone (be, none)`. -/
theorem matrix_exact_partition :
    validMatrixCells.length + invalidMatrixCells.length = allMatrixCells.length ∧
    hostedMatrixCells.length + osNoneValidMatrixCells.length = validMatrixCells.length := by
  rw [allMatrixCells_length, validMatrixCells_length, invalidMatrixCells_length,
      hostedMatrixCells_length, osNoneValidMatrixCells_length]
  exact ⟨rfl, rfl⟩

/-! ## Section 8: Orthogonal Dylib Closure & Multiplicative-to-Additive Load Bound -/

/-- Inserts an element into a list only if not already present (preserves `Nodup`). -/
def insertUnique [DecidableEq α] (x : α) (xs : List α) : List α :=
  if x ∈ xs then xs else x :: xs

theorem mem_insertUnique [DecidableEq α] {x y : α} {xs : List α} :
    y ∈ insertUnique x xs ↔ y = x ∨ y ∈ xs := by
  unfold insertUnique
  split
  · rename_i hx
    constructor
    · intro hy; exact Or.inr hy
    · intro h; rcases h with rfl | hy
      · exact hx
      · exact hy
  · simp [List.mem_cons]

theorem nodup_insertUnique [DecidableEq α] {x : α} {xs : List α} (hnd : xs.Nodup) :
    (insertUnique x xs).Nodup := by
  unfold insertUnique
  split
  · exact hnd
  · rename_i hnot
    exact List.nodup_cons.mpr ⟨hnot, hnd⟩

/-- Deduplicated orthogonal dylib load plan across a batch of compilation targets. -/
structure DylibClosure where
  beLibs : List BackendIsa
  osLibs : List HostedOs
  deriving DecidableEq, Repr

/-- Computes the minimal deduplicated `(beLibs, osLibs)` closure for a list of `ResolvedPair`s.
    Targets with `osLib = none` contribute strictly zero OS-intrinsic libraries. -/
def buildClosure : List ResolvedPair → DylibClosure
  | [] => { beLibs := [], osLibs := [] }
  | rp :: rest =>
    let sub := buildClosure rest
    let be' := insertUnique rp.beLib sub.beLibs
    let os' := match rp.osLib with
      | none   => sub.osLibs
      | some o => insertUnique o sub.osLibs
    { beLibs := be', osLibs := os' }

theorem buildClosure_nodup (rps : List ResolvedPair) :
    (buildClosure rps).beLibs.Nodup ∧ (buildClosure rps).osLibs.Nodup := by
  induction rps with
  | nil => exact ⟨List.nodup_nil, List.nodup_nil⟩
  | cons rp rest ih =>
    simp only [buildClosure]
    refine ⟨nodup_insertUnique ih.1, ?_⟩
    cases rp.osLib with
    | none => exact ih.2
    | some o => exact nodup_insertUnique ih.2

/-- Closure completeness: every resolved target in a batch has its `beLib` loaded in `beLibs`,
    and if hosted (`osLib = some os`), has `os` loaded in `osLibs`. -/
theorem buildClosure_covers (rps : List ResolvedPair) (rp : ResolvedPair) (hmem : rp ∈ rps) :
    rp.beLib ∈ (buildClosure rps).beLibs ∧
    (∀ os : HostedOs, rp.osLib = some os → os ∈ (buildClosure rps).osLibs) := by
  induction rps with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [buildClosure]
    rcases List.mem_cons.mp hmem with rfl | htl
    · constructor
      · exact mem_insertUnique.mpr (Or.inl rfl)
      · intro os hos
        rw [hos]
        exact mem_insertUnique.mpr (Or.inl rfl)
    · have ⟨hbe, hos⟩ := ih htl
      constructor
      · exact mem_insertUnique.mpr (Or.inr hbe)
      · intro os hoso
        cases hd.osLib with
        | none => exact hos os hoso
        | some o => exact mem_insertUnique.mpr (Or.inr (hos os hoso))

/-- Pure bare-metal / FPGA / GPU / standalone-WASM batches load strictly ZERO `libzed_os_*` libraries. -/
theorem bare_metal_batch_zero_os_libs (rps : List ResolvedPair)
    (hall : ∀ rp ∈ rps, rp.osLib = none) :
    (buildClosure rps).osLibs = [] := by
  induction rps with
  | nil => rfl
  | cons hd tl ih =>
    have hhd : hd.osLib = none := hall hd (List.mem_cons_self ..)
    have htl : ∀ rp ∈ tl, rp.osLib = none := fun rp hrp => hall rp (List.mem_cons_of_mem hd hrp)
    simp only [buildClosure, hhd]
    exact ih htl

/-- Helper lemma: any duplicate-free list whose elements all belong to a finite universe `u`
    has length at most `u.length`. -/
private theorem nodup_length_le_of_subset [DecidableEq α] :
    ∀ {xs u : List α}, xs.Nodup → (∀ x ∈ xs, x ∈ u) → xs.length ≤ u.length
  | [], _, _, _ => Nat.zero_le _
  | x :: xs, u, hnd, hsub => by
    have ⟨hx_not_in_xs, hxs_nd⟩ := List.nodup_cons.mp hnd
    have hx_in_u : x ∈ u := hsub x (List.mem_cons_self ..)
    have hsub_erase : ∀ y ∈ xs, y ∈ u.erase x := by
      intro y hy
      have hy_ne : y ≠ x := fun heq => hx_not_in_xs (heq ▸ hy)
      have hy_u : y ∈ u := hsub y (List.mem_cons_of_mem x hy)
      exact (List.mem_erase_of_ne hy_ne).mpr hy_u
    have ih := nodup_length_le_of_subset hxs_nd hsub_erase
    have herase_len : (u.erase x).length + 1 = u.length := by
      rw [List.length_erase_of_mem hx_in_u]
      have hpos : 0 < u.length := List.length_pos_of_mem hx_in_u
      omega
    simp only [List.length_cons]
    omega

/-- Additive orthogonal load bound: for ANY batch of resolved targets (even all 16 valid targets),
    the orthogonal matrix loads at most `8` backend libraries and `4` OS libraries (`≤ 12` total),
    strictly fewer than the `16` monolithic `(ISA x OS)` libraries. -/
theorem orthogonal_closure_additive_bound (rps : List ResolvedPair) :
    (buildClosure rps).beLibs.length ≤ 8 ∧
    (buildClosure rps).osLibs.length ≤ 4 ∧
    (buildClosure rps).beLibs.length + (buildClosure rps).osLibs.length ≤ 12 := by
  have ⟨hbe_nd, hos_nd⟩ := buildClosure_nodup rps
  have hbe_le : (buildClosure rps).beLibs.length ≤ allIsas.length :=
    nodup_length_le_of_subset hbe_nd (fun x _ => allIsas_complete x)
  have hos_le : (buildClosure rps).osLibs.length ≤ allHostedOs.length :=
    nodup_length_le_of_subset hos_nd (fun x _ => allHostedOs_complete x)
  have h8 : allIsas.length = 8 := rfl
  have h4 : allHostedOs.length = 4 := rfl
  rw [h8] at hbe_le
  rw [h4] at hos_le
  exact ⟨hbe_le, hos_le, Nat.add_le_add hbe_le hos_le⟩

/-! ## Section 9: Canonical Target Triple Resolution & Negative-Control Counterexamples -/

/-- Parses canonical Zed target triples and shorthands into a `TargetSpec`. -/
def parseTargetTriple : String → Except MatrixErr TargetSpec
  | "x86_64-unknown-linux-gnu"   => .ok (targetSpecNew .x64 (some .linux))
  | "x86_64-unknown-linux-musl"  => .ok (targetSpecNew .x64 (some .linux))
  | "x86_64-linux"               => .ok (targetSpecNew .x64 (some .linux))
  | "x64-linux"                  => .ok (targetSpecNew .x64 (some .linux))
  | "x86_64-apple-darwin"        => .ok (targetSpecNew .x64 (some .macos))
  | "x86_64-macos"               => .ok (targetSpecNew .x64 (some .macos))
  | "x86_64-pc-windows-msvc"     => .ok (targetSpecNew .x64 (some .windows))
  | "x86_64-windows"             => .ok (targetSpecNew .x64 (some .windows))
  | "x64-none"                   => .ok (targetSpecNew .x64 none)
  | "aarch64-unknown-linux-gnu"  => .ok (targetSpecNew .arm64 (some .linux))
  | "aarch64-linux"              => .ok (targetSpecNew .arm64 (some .linux))
  | "aarch64-apple-darwin"       => .ok (targetSpecNew .arm64 (some .macos))
  | "aarch64-macos"              => .ok (targetSpecNew .arm64 (some .macos))
  | "aarch64-pc-windows-msvc"    => .ok (targetSpecNew .arm64 (some .windows))
  | "aarch64-windows"            => .ok (targetSpecNew .arm64 (some .windows))
  | "arm64-none"                 => .ok (targetSpecNew .arm64 none)
  | "riscv64-unknown-linux-gnu"  => .ok (targetSpecNew .riscv64 (some .linux))
  | "riscv64-linux"              => .ok (targetSpecNew .riscv64 (some .linux))
  | "riscv64-none"               => .ok (targetSpecNew .riscv64 none)
  | "wasm32-wasi"                => .ok (targetSpecNew .wasm (some .wasi))
  | "wasm32-wasip1"              => .ok (targetSpecNew .wasm (some .wasi))
  | "wasm32-unknown-unknown"     => .ok (targetSpecStandaloneWasm none)
  | "wasm-standalone"            => .ok (targetSpecStandaloneWasm none)
  | "wasm-none"                  => .ok (targetSpecStandaloneWasm none)
  | "kintex7-none"               => .ok (targetSpecNew .kintex7 none)
  | "fpga-kintex7"               => .ok (targetSpecNew .kintex7 none)
  | "ptx-none"                   => .ok (targetSpecNew .ptx none)
  | "nvptx64-none"               => .ok (targetSpecNew .ptx none)
  | "spirv-none"                 => .ok (targetSpecNew .spirv none)
  | "mcu-none"                   => .ok (targetSpecNew .mcu none)
  | "thumbv7em-none"             => .ok (targetSpecNew .mcu none)
  | _                            => .error .unknownTargetTriple

/-- End-to-end target triple resolver: parses `triple` and resolves its orthogonal `(be, os)` pair. -/
def resolveTargetTriple (triple : String) : Except MatrixErr ResolvedPair :=
  match parseTargetTriple triple with
  | .error e   => .error e
  | .ok spec   => resolveTarget spec

/-- Positive end-to-end witness: canonical hosted triples resolve to exact `(libzed_be_*, some libzed_os_*)`. -/
theorem witness_hosted_triples :
    (∃ rp, resolveTargetTriple "x86_64-linux" = .ok rp ∧
      rp.beStem = "libzed_be_x64" ∧ rp.osStem = some "libzed_os_linux") ∧
    (∃ rp, resolveTargetTriple "aarch64-macos" = .ok rp ∧
      rp.beStem = "libzed_be_arm64" ∧ rp.osStem = some "libzed_os_macos") ∧
    (∃ rp, resolveTargetTriple "x86_64-windows" = .ok rp ∧
      rp.beStem = "libzed_be_x64" ∧ rp.osStem = some "libzed_os_windows") ∧
    (∃ rp, resolveTargetTriple "riscv64-linux" = .ok rp ∧
      rp.beStem = "libzed_be_riscv64" ∧ rp.osStem = some "libzed_os_linux") ∧
    (∃ rp, resolveTargetTriple "wasm32-wasip1" = .ok rp ∧
      rp.beStem = "libzed_be_wasm" ∧ rp.osStem = some "libzed_os_wasi") := by
  exact ⟨⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩,
         ⟨_, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl⟩⟩

/-- Positive end-to-end witness: FPGA, GPU (PTX/SPIR-V), bare-metal MCU, and standalone-WASM triples
    all resolve strictly to `(libzed_be_*, none)`. -/
theorem witness_bare_fpga_gpu_standalone_triples :
    (∃ rp, resolveTargetTriple "fpga-kintex7" = .ok rp ∧
      rp.beStem = "libzed_be_kintex7" ∧ rp.osLib = none ∧ rp.osStem = none) ∧
    (∃ rp, resolveTargetTriple "ptx-none" = .ok rp ∧
      rp.beStem = "libzed_be_ptx" ∧ rp.osLib = none ∧ rp.osStem = none) ∧
    (∃ rp, resolveTargetTriple "spirv-none" = .ok rp ∧
      rp.beStem = "libzed_be_spirv" ∧ rp.osLib = none ∧ rp.osStem = none) ∧
    (∃ rp, resolveTargetTriple "mcu-none" = .ok rp ∧
      rp.beStem = "libzed_be_mcu" ∧ rp.osLib = none ∧ rp.osStem = none) ∧
    (∃ rp, resolveTargetTriple "wasm32-unknown-unknown" = .ok rp ∧
      rp.beStem = "libzed_be_wasm" ∧ rp.osLib = none ∧ rp.osStem = none) := by
  exact ⟨⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩,
         ⟨_, rfl, rfl, rfl, rfl⟩, ⟨_, rfl, rfl, rfl, rfl⟩⟩

/-- Negative-control counterexamples confirming every fail-closed matrix guard is non-vacuous. -/
theorem negative_control_guards :
    resolveIsaOs .kintex7 (some .linux) = .error .bareMetalRequiresOsNone ∧
    resolveIsaOs .ptx (some .windows) = .error .bareMetalRequiresOsNone ∧
    resolveIsaOs .spirv (some .macos) = .error .bareMetalRequiresOsNone ∧
    resolveIsaOs .mcu (some .wasi) = .error .bareMetalRequiresOsNone ∧
    resolveTarget (targetSpecStandaloneWasm (some .wasi)) = .error .standaloneWasmRequiresOsNone ∧
    resolveIsaOs .x64 (some .wasi) = .error .wasiRequiresWasmIsa ∧
    resolveIsaOs .wasm (some .linux) = .error .wasmIncompatibleOs ∧
    resolveIsaOs .riscv64 (some .macos) = .error .unsupportedIsaOsPair ∧
    parseBackendDylibStem "libzed_os_linux" = none ∧
    parseOsDylibStem "libzed_be_x64" = none ∧
    resolveTargetTriple "mips-unknown-freebsd" = .error .unknownTargetTriple := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.W105ZabiOrthogonalMatrixSound
