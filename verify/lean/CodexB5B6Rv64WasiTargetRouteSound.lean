/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Codex B5 & B6 RISC-V 64 Linux ELF64 vs MCU/RV32 Target Routing,
  `wasm32-wasi`/`wasm32-wasip1` Canonicalization, Multi-Function WASI Module
  Export Soundness (`_start`, `memory`), and Fail-Closed Unknown Op/Target Rejection
  (`zed/selfhost/stage1_driver/target_obj_router.zed`,
   `zed/selfhost/stage1_driver/riscv64_elf64_emit.zed`,
   `zed/selfhost/stage1_driver/riscv64_elf64_tables.zed`,
   `zed/selfhost/stage1_driver/wasm_wasi_emit.zed`,
   `zed/backend/wasm_full/wasip1.zed`,
   `zed/backend/mcu_rv32/elf_shdr.zed`,
   `zed/selfhost/cli/targets.zed`)
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/CodexB5B6Rv64WasiTargetRouteSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs establishing:

    1. **Target Triple Parsing, Canonicalization & Distinct Routing**:
       - Unified `TargetKind` separating desktop/server hosted targets (`x64LinuxElf`,
         `x64MacosMacho`, `x64WindowsCoff`, `arm64LinuxElf`, `arm64MacosMacho`,
         `arm64WindowsCoff`, `riscv64LinuxElf`), portable `wasm32Wasi`, and bare-metal
         embedded MCU targets (`mcuRv32Elf32`, `mcuArmCortexM`, `mcuAvr8`).
       - Exact right-inverse canonicalization (`parseTarget (canonicalTriple k) = .ok k`)
         and idempotence across all supported targets.
       - Full equivalence of `wasm32-wasi`, `wasm32-wasip1`, `wasm32-unknown-unknown`,
         `wasi`, and `wasm` under parsing, metadata, container selection, and compilation.
       - Strict separation between `riscv64-linux` ELF64 (`EM_RISCV = 243`, `EI_CLASS = 2`,
         `EF_RISCV_FLOAT_ABI_DOUBLE = 4`, `ehdrSize = 64`, `ET_REL = 1`, `ptrBits = 64`,
         `isMcu = false`) and MCU RV32 ELF32 (`EM_RISCV = 243`, `EI_CLASS = 1`,
         `eFlags = 0`, `ehdrSize = 52`, `ET_EXEC = 2`, `ptrBits = 32`, `isMcu = true`),
         verified at both abstract header-spec and concrete byte-array levels.
       - Complete fail-closed rejection of unknown target triples (`.unsupportedTarget`).

    2. **RV64 ELF64 Relocation & Object Validation Soundness vs MCU/RV32 Isolation**:
       - Formalization of `validateRv64Obj` (`riscv64_elf64_tables.zed`): 4-byte code and
         function alignment, bounds `off + len <= codeLen`, relocation kind whitelist
         (`R_RISCV_CALL_PLT = 19`, `R_RISCV_PCREL_HI20 = 23`, `R_RISCV_PCREL_LO12_I = 24`),
         strict prohibition of `R_RISCV_RELAX = 51`, symbol index bounds, and `±1 MiB`
         JAL displacement bounds `[-1048576, 1048574]`.
       - Separation of RV64 relocation kinds from MCU RV32 static linker relocations
         (`R_RISCV_JAL = 17`, `R_RISCV_HI20 = 26`, `R_RISCV_LO12_I = 27`).
       - Fail-closed rejection of non-x64 targets (`riscv64LinuxElf`, `mcuRv32Elf32`,
         `wasm32Wasi`) in the pre-compiled x64 `UnitImage` router.

    3. **Multi-Function WASI Preview 1 Module Export Soundness (`_start`, `memory`)**:
       - Exact formalization of `emitDefinedExports` and `finalizeWasiStart` from
         `wasm_wasi_emit.zed`, including BigInt helper import offset `biOff` and
         arbitrary multi-function lists `defs : List WasmFuncDef`.
       - Proved by structural induction for ALL multi-function modules:
         * `"memory"` (kind `.mem`, index `0`) is always exported.
         * Every named defined function at local index `d` is exported at Wasm function
           index `biOff + impCnt + d`, strictly in bounds `< biOff + impCnt + defs.length`.
         * Exported function indices are injective across distinct defined functions.
         * Distinct non-empty non-`"memory"` export names remain pairwise distinct (`Nodup`).
         * `finalizeWasiStart` exports both `"memory"` and `"_start"` (void `[] -> []`)
           while preserving every existing helper function's export name and exact index.
       - Canonical WASI Preview 1 import signature verification (`wasi_snapshot_preview1`)
         for all 6 imports (`fd_write`, `args_sizes_get`, `args_get`, `clock_time_get`,
         `random_get`, `proc_exit`) and fail-closed rejection of wrong module/signature.

    4. **Fail-Closed Unknown Op & Target Rejection and End-to-End Pipeline Soundness**:
       - Typed IR instruction set `IrOp` with cross-target ops (`rv64AtomicAmo`,
         `wasmMemoryGrow`, `mcuCsrRead`) and arbitrary unknown opcodes (`unknownOp tag`).
       - Recursive fail-closed lowering `lowerOpsList` proved by induction: any unknown
         or unsupported op anywhere in the instruction stream forces failure; success
         holds iff every op is supported for the target and preserves instruction count.
       - End-to-end `compilePipeline` soundness and negative-control impossibility theorems
         proving Codex B5 & B6 bug classes cannot occur under the verified rules.
-/

namespace ZedVerify.CodexB5B6Rv64WasiTargetRouteSound

-- ============================================================================
-- Section 1: Target Triple Parsing, Canonicalization & Distinct Routing
-- ============================================================================

/-- Unified target classification distinguishing hosted 64-bit native targets,
    portable `wasm32-wasi`/`wasm32-wasip1`, and bare-metal MCU targets. -/
inductive TargetKind where
  | x64LinuxElf
  | x64MacosMacho
  | x64WindowsCoff
  | arm64LinuxElf
  | arm64MacosMacho
  | arm64WindowsCoff
  | riscv64LinuxElf
  | wasm32Wasi
  | mcuRv32Elf32
  | mcuArmCortexM
  | mcuAvr8
  deriving DecidableEq, Repr

/-- Fail-closed result of parsing a CLI or object-router target triple string. -/
inductive TargetParseResult where
  | ok (kind : TargetKind)
  | unsupportedTarget
  deriving DecidableEq, Repr

/-- Binary container format emitted by each target backend. -/
inductive ContainerKind where
  | elf64
  | elf32
  | macho64
  | coff64
  | wasm32
  deriving DecidableEq, Repr

/-- Target metadata invariants (pointer width, hosted vs MCU, WASI, extension, RC mode). -/
structure TargetMetadata where
  ptrBits : Nat
  container : ContainerKind
  isHosted : Bool
  isMcu : Bool
  isWasi : Bool
  fileExt : String
  singleCoreNonAtomicRc : Bool
  deriving DecidableEq, Repr

/-- Canonical target triple parser mirroring `target_obj_router.zed` and `cli/targets.zed`,
    with explicit MCU RV32 separation and fail-closed `.unsupportedTarget` fallback. -/
def parseTarget (triple : String) : TargetParseResult :=
  match triple with
  | "x86_64-linux" | "x86_64-unknown-linux-gnu" | "x86_64-unknown-linux-musl"
  | "linux-x86_64" | "linux-x64" => .ok .x64LinuxElf
  | "x86_64-macos" | "x86_64-apple-darwin" | "macos-x86_64" | "macos-x64" => .ok .x64MacosMacho
  | "x86_64-windows" | "x86_64-pc-windows-msvc" | "x86_64-pc-windows-gnu"
  | "windows-x86_64" | "windows-x64" => .ok .x64WindowsCoff
  | "aarch64-linux" | "aarch64-unknown-linux-gnu" | "aarch64-unknown-linux-musl"
  | "linux-aarch64" | "arm64-linux" => .ok .arm64LinuxElf
  | "aarch64-macos" | "aarch64-apple-darwin" | "macos-aarch64" | "arm64-macos" => .ok .arm64MacosMacho
  | "aarch64-windows" | "aarch64-pc-windows-msvc" | "aarch64-pc-windows-gnu"
  | "windows-aarch64" | "arm64-windows" => .ok .arm64WindowsCoff
  | "riscv64-linux" | "riscv64-unknown-linux-gnu" | "riscv64-unknown-linux-musl"
  | "linux-riscv64" => .ok .riscv64LinuxElf
  | "wasm32-wasi" | "wasm32-wasip1" | "wasm32-unknown-unknown"
  | "wasi" | "wasm" => .ok .wasm32Wasi
  | "riscv32-none" | "riscv32-unknown-none-elf" | "rv32imac" | "mcu-rv32" => .ok .mcuRv32Elf32
  | "thumbv7em-none-eabihf" | "mcu-cortex-m" => .ok .mcuArmCortexM
  | "avr-unknown-unknown" | "mcu-avr8" => .ok .mcuAvr8
  | _ => .unsupportedTarget

/-- Canonical CLI triple string for each `TargetKind` (`wasm32-wasip1` for WASI). -/
def canonicalTriple (k : TargetKind) : String :=
  match k with
  | .x64LinuxElf     => "x86_64-unknown-linux-gnu"
  | .x64MacosMacho   => "x86_64-apple-darwin"
  | .x64WindowsCoff  => "x86_64-pc-windows-msvc"
  | .arm64LinuxElf   => "aarch64-unknown-linux-gnu"
  | .arm64MacosMacho => "aarch64-apple-darwin"
  | .arm64WindowsCoff => "aarch64-pc-windows-msvc"
  | .riscv64LinuxElf => "riscv64-unknown-linux-gnu"
  | .wasm32Wasi      => "wasm32-wasip1"
  | .mcuRv32Elf32    => "riscv32-unknown-none-elf"
  | .mcuArmCortexM   => "thumbv7em-none-eabihf"
  | .mcuAvr8         => "avr-unknown-unknown"

/-- Canonical object-router release slug (`wasm32-wasi` legacy slug for `target_obj_router.zed`). -/
def canonicalObjSlug (k : TargetKind) : String :=
  match k with
  | .wasm32Wasi => "wasm32-wasi"
  | other       => canonicalTriple other

/-- Target metadata table matching `cli/targets.zed`, `target_profile_spec.zed`, and `mcu_rv32`. -/
def targetMetadata (k : TargetKind) : TargetMetadata :=
  match k with
  | .x64LinuxElf     => ⟨64, .elf64,   true,  false, false, ".o",   false⟩
  | .x64MacosMacho   => ⟨64, .macho64, true,  false, false, ".o",   false⟩
  | .x64WindowsCoff  => ⟨64, .coff64,  true,  false, false, ".obj", false⟩
  | .arm64LinuxElf   => ⟨64, .elf64,   true,  false, false, ".o",   false⟩
  | .arm64MacosMacho => ⟨64, .macho64, true,  false, false, ".o",   false⟩
  | .arm64WindowsCoff => ⟨64, .coff64, true,  false, false, ".obj", false⟩
  | .riscv64LinuxElf => ⟨64, .elf64,   true,  false, false, ".o",   false⟩
  | .wasm32Wasi      => ⟨32, .wasm32,  false, false, true,  ".wasm", true⟩
  | .mcuRv32Elf32    => ⟨32, .elf32,   false, true,  false, ".elf", true⟩
  | .mcuArmCortexM   => ⟨32, .elf32,   false, true,  false, ".elf", true⟩
  | .mcuAvr8         => ⟨16, .elf32,   false, true,  false, ".elf", true⟩

/-- Exhaustive list of all supported target aliases accepted by `parseTarget`. -/
def supportedTargetAliases : List String :=
  [ "x86_64-linux", "x86_64-unknown-linux-gnu", "x86_64-unknown-linux-musl",
    "linux-x86_64", "linux-x64",
    "x86_64-macos", "x86_64-apple-darwin", "macos-x86_64", "macos-x64",
    "x86_64-windows", "x86_64-pc-windows-msvc", "x86_64-pc-windows-gnu",
    "windows-x86_64", "windows-x64",
    "aarch64-linux", "aarch64-unknown-linux-gnu", "aarch64-unknown-linux-musl",
    "linux-aarch64", "arm64-linux",
    "aarch64-macos", "aarch64-apple-darwin", "macos-aarch64", "arm64-macos",
    "aarch64-windows", "aarch64-pc-windows-msvc", "aarch64-pc-windows-gnu",
    "windows-aarch64", "arm64-windows",
    "riscv64-linux", "riscv64-unknown-linux-gnu", "riscv64-unknown-linux-musl",
    "linux-riscv64",
    "wasm32-wasi", "wasm32-wasip1", "wasm32-unknown-unknown", "wasi", "wasm",
    "riscv32-none", "riscv32-unknown-none-elf", "rv32imac", "mcu-rv32",
    "thumbv7em-none-eabihf", "mcu-cortex-m",
    "avr-unknown-unknown", "mcu-avr8" ]

/-- Architectural ELF header specification for RISC-V targets (`EM_RISCV = 243`). -/
structure ElfHeaderSpec where
  eiClass  : Nat   -- 1 = ELFCLASS32, 2 = ELFCLASS64
  eiData   : Nat   -- 1 = ELFDATA2LSB
  eType    : Nat   -- 1 = ET_REL, 2 = ET_EXEC
  eMachine : Nat   -- 243 = EM_RISCV
  eFlags   : Nat   -- 4 = EF_RISCV_FLOAT_ABI_DOUBLE (LP64D), 0 = soft-float RV32
  ehdrSize : Nat   -- 64 for ELF64, 52 for ELF32
  shdrSize : Nat   -- 64 for ELF64, 40 for ELF32
  deriving DecidableEq, Repr

/-- Standard ELF architectural constants matching `riscv64_elf64_tables.zed` and `mcu_rv32/elf_shdr.zed`. -/
def ELF_CLASS32 : Nat := 1
def ELF_CLASS64 : Nat := 2
def ELF_DATA2LSB : Nat := 1
def ET_REL : Nat := 1
def ET_EXEC : Nat := 2
def EM_RISCV : Nat := 243
def EF_RISCV_FLOAT_ABI_DOUBLE : Nat := 4

/-- Produces the architectural ELF header spec for RISC-V targets, returning `none` for non-RISC-V targets. -/
def emitRiscvElfHeader (k : TargetKind) : Option ElfHeaderSpec :=
  match k with
  | .riscv64LinuxElf =>
    some ⟨ELF_CLASS64, ELF_DATA2LSB, ET_REL, EM_RISCV, EF_RISCV_FLOAT_ABI_DOUBLE, 64, 64⟩
  | .mcuRv32Elf32 =>
    some ⟨ELF_CLASS32, ELF_DATA2LSB, ET_EXEC, EM_RISCV, 0, 52, 40⟩
  | _ => none

/-- Little-endian 16-bit byte encoding. -/
def pushU16LE (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256]

/-- Little-endian 32-bit byte encoding. -/
def pushU32LE (v : Nat) : List Nat :=
  [v % 256, (v / 256) % 256, (v / 65536) % 256, (v / 16777216) % 256]

/-- Little-endian 64-bit byte encoding. -/
def pushU64LE (v : Nat) : List Nat :=
  pushU32LE v ++ pushU32LE (v / 4294967296)

/-- Concrete 64-byte `Elf64_Ehdr` emitter mirroring `emit_rv_ehdr` in `riscv64_elf64_tables.zed`. -/
def emitRv64EhdrBytes (shdrOff : Nat) : List Nat :=
  [127, 69, 76, 70, ELF_CLASS64, ELF_DATA2LSB, 1] ++
  List.replicate 9 0 ++
  pushU16LE ET_REL ++
  pushU16LE EM_RISCV ++
  pushU32LE 1 ++
  pushU64LE 0 ++
  pushU64LE 0 ++
  pushU64LE shdrOff ++
  pushU32LE EF_RISCV_FLOAT_ABI_DOUBLE ++
  pushU16LE 64 ++
  pushU16LE 0 ++
  pushU16LE 0 ++
  pushU16LE 64 ++
  pushU16LE 8 ++
  pushU16LE 7

/-- Concrete 52-byte `Elf32_Ehdr` emitter mirroring `mcu_rv32/elf_shdr.zed`. -/
def emitRv32EhdrBytes (entryAddr phOff shdrOff : Nat) : List Nat :=
  [127, 69, 76, 70, ELF_CLASS32, ELF_DATA2LSB, 1] ++
  List.replicate 9 0 ++
  pushU16LE ET_EXEC ++
  pushU16LE EM_RISCV ++
  pushU32LE 1 ++
  pushU32LE entryAddr ++
  pushU32LE phOff ++
  pushU32LE shdrOff ++
  pushU32LE 0 ++
  pushU16LE 52 ++
  pushU16LE 32 ++
  pushU16LE 2 ++
  pushU16LE 40 ++
  pushU16LE 6 ++
  pushU16LE 5

/-- Theorem 1: Canonical triple round-trips cleanly to the exact `TargetKind`. -/
theorem parseTarget_canonical_roundtrip (k : TargetKind) :
    parseTarget (canonicalTriple k) = .ok k := by
  cases k <;> rfl

/-- Theorem 2: Canonical object-router slug also round-trips cleanly to `TargetKind`. -/
theorem parseTarget_objSlug_roundtrip (k : TargetKind) :
    parseTarget (canonicalObjSlug k) = .ok k := by
  cases k <;> rfl

/-- Theorem 3: Target canonicalization is idempotent for every accepted input string. -/
theorem parseTarget_canonical_idempotent (s : String) (k : TargetKind)
    (h : parseTarget s = .ok k) :
    parseTarget (canonicalTriple k) = .ok k := by
  have _ := h
  exact parseTarget_canonical_roundtrip k

/-- Theorem 4: `wasm32-wasi`, `wasm32-wasip1`, `wasm32-unknown-unknown`, `wasi`, and `wasm`
    all canonicalize to the single `.wasm32Wasi` target with identical CLI and slug canonical forms. -/
theorem wasm32_wasi_wasip1_canonical_equiv :
    parseTarget "wasm32-wasi" = .ok .wasm32Wasi ∧
    parseTarget "wasm32-wasip1" = .ok .wasm32Wasi ∧
    parseTarget "wasm32-unknown-unknown" = .ok .wasm32Wasi ∧
    parseTarget "wasi" = .ok .wasm32Wasi ∧
    parseTarget "wasm" = .ok .wasm32Wasi ∧
    canonicalTriple .wasm32Wasi = "wasm32-wasip1" ∧
    canonicalObjSlug .wasm32Wasi = "wasm32-wasi" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 5: All `riscv64-linux` aliases parse to `.riscv64LinuxElf` and canonicalize identically. -/
theorem rv64_linux_aliases_canonical :
    parseTarget "riscv64-linux" = .ok .riscv64LinuxElf ∧
    parseTarget "riscv64-unknown-linux-gnu" = .ok .riscv64LinuxElf ∧
    parseTarget "riscv64-unknown-linux-musl" = .ok .riscv64LinuxElf ∧
    parseTarget "linux-riscv64" = .ok .riscv64LinuxElf ∧
    canonicalTriple .riscv64LinuxElf = "riscv64-unknown-linux-gnu" := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 6: `riscv64-linux` ELF64 and MCU RV32 ELF32 are strictly distinct targets,
    containers, pointer widths, and ELF header classes despite sharing `EM_RISCV = 243`. -/
theorem rv64_linux_distinct_from_mcu_rv32 :
    parseTarget "riscv64-linux" ≠ parseTarget "riscv32-none" ∧
    (targetMetadata .riscv64LinuxElf).container = .elf64 ∧
    (targetMetadata .mcuRv32Elf32).container = .elf32 ∧
    (targetMetadata .riscv64LinuxElf).ptrBits = 64 ∧
    (targetMetadata .mcuRv32Elf32).ptrBits = 32 ∧
    (targetMetadata .riscv64LinuxElf).isMcu = false ∧
    (targetMetadata .mcuRv32Elf32).isMcu = true ∧
    emitRiscvElfHeader .riscv64LinuxElf ≠ emitRiscvElfHeader .mcuRv32Elf32 := by
  refine ⟨by decide, rfl, rfl, rfl, rfl, rfl, rfl, by decide⟩

/-- Theorem 7: Both RISC-V targets share `e_machine = 243` (`EM_RISCV`), while differing in
    `EI_CLASS` (2 vs 1), `e_type` (ET_REL=1 vs ET_EXEC=2), `e_flags` (LP64D=4 vs 0), and header size. -/
theorem rv64_vs_rv32_elf_header_spec :
    ∃ h64 h32,
      emitRiscvElfHeader .riscv64LinuxElf = some h64 ∧
      emitRiscvElfHeader .mcuRv32Elf32 = some h32 ∧
      h64.eMachine = 243 ∧ h32.eMachine = 243 ∧
      h64.eiClass = 2 ∧ h32.eiClass = 1 ∧
      h64.eFlags = 4 ∧ h32.eFlags = 0 ∧
      h64.ehdrSize = 64 ∧ h32.ehdrSize = 52 := by
  refine ⟨_, _, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 8: Concrete byte-level RV64 `Elf64_Ehdr` invariants (64 bytes, ELF magic,
    `EI_CLASS = 2` at byte 4, `ET_REL = 1` at bytes 16..17, `EM_RISCV = 243` at bytes 18..19). -/
theorem rv64_ehdr_bytes_sound (shdrOff : Nat) :
    let hdr := emitRv64EhdrBytes shdrOff
    hdr.length = 64 ∧
    hdr[0]? = some 127 ∧ hdr[1]? = some 69 ∧ hdr[2]? = some 76 ∧ hdr[3]? = some 70 ∧
    hdr[4]? = some 2 ∧
    hdr[16]? = some 1 ∧ hdr[17]? = some 0 ∧
    hdr[18]? = some 243 ∧ hdr[19]? = some 0 := by
  simp [emitRv64EhdrBytes, pushU16LE, pushU32LE, pushU64LE,
        ELF_CLASS64, ELF_DATA2LSB, ET_REL, EM_RISCV, EF_RISCV_FLOAT_ABI_DOUBLE]

/-- Theorem 9: Concrete byte-level MCU RV32 `Elf32_Ehdr` invariants (52 bytes, ELF magic,
    `EI_CLASS = 1` at byte 4, `ET_EXEC = 2` at bytes 16..17, `EM_RISCV = 243` at bytes 18..19). -/
theorem rv32_ehdr_bytes_sound (entryAddr phOff shdrOff : Nat) :
    let hdr := emitRv32EhdrBytes entryAddr phOff shdrOff
    hdr.length = 52 ∧
    hdr[0]? = some 127 ∧ hdr[1]? = some 69 ∧ hdr[2]? = some 76 ∧ hdr[3]? = some 70 ∧
    hdr[4]? = some 1 ∧
    hdr[16]? = some 2 ∧ hdr[17]? = some 0 ∧
    hdr[18]? = some 243 ∧ hdr[19]? = some 0 := by
  simp [emitRv32EhdrBytes, pushU16LE, pushU32LE,
        ELF_CLASS32, ELF_DATA2LSB, ET_EXEC, EM_RISCV]

/-- Theorem 10: Byte-level disjointness of RV64 Linux ELF64 headers and MCU RV32 ELF32 headers
    for ALL section/program offsets and entry addresses. -/
theorem rv64_rv32_header_bytes_disjoint (shdrOff64 entryAddr phOff shdrOff32 : Nat) :
    (emitRv64EhdrBytes shdrOff64).length ≠ (emitRv32EhdrBytes entryAddr phOff shdrOff32).length ∧
    (emitRv64EhdrBytes shdrOff64)[4]? ≠ (emitRv32EhdrBytes entryAddr phOff shdrOff32)[4]? := by
  have h64 := rv64_ehdr_bytes_sound shdrOff64
  have h32 := rv32_ehdr_bytes_sound entryAddr phOff shdrOff32
  constructor
  · rw [h64.1, h32.1]; decide
  · rw [h64.2.2.2.2.2.1, h32.2.2.2.2.2.1]; decide

/-- Theorem 11: Fail-closed target parsing — any string outside `supportedTargetAliases`
    is strictly rejected with `.unsupportedTarget`. -/
theorem parseTarget_fail_closed_of_not_mem (s : String)
    (h : s ∉ supportedTargetAliases) :
    parseTarget s = .unsupportedTarget := by
  simp only [supportedTargetAliases, List.mem_cons, List.not_mem_nil, or_false, not_or] at h
  rcases h with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10,
                 h11, h12, h13, h14, h15, h16, h17, h18, h19, h20,
                 h21, h22, h23, h24, h25, h26, h27, h28, h29, h30,
                 h31, h32, h33, h34, h35, h36, h37, h38, h39, h40,
                 h41, h42, h43, h44, h45⟩
  unfold parseTarget
  split <;> first | contradiction | rfl

/-- Theorem 12: Concrete negative controls for unsupported/typo target triples. -/
theorem unknown_target_examples_rejected :
    parseTarget "" = .unsupportedTarget ∧
    parseTarget "riscv64-unknown-none" = .unsupportedTarget ∧
    parseTarget "riscv128-linux" = .unsupportedTarget ∧
    parseTarget "wasm64-wasi" = .unsupportedTarget ∧
    parseTarget "sparc64-linux" = .unsupportedTarget ∧
    parseTarget "x86-linux" = .unsupportedTarget := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 2: RV64 ELF64 Relocation & Object Validation vs MCU/RV32 Isolation
-- ============================================================================

/-- Relocation entry in a relocatable ELF64 RISC-V object. -/
structure RvRelocEntry where
  offset : Nat
  kind   : Nat   -- 19 = R_RISCV_CALL_PLT, 23 = R_RISCV_PCREL_HI20, 24 = R_RISCV_PCREL_LO12_I, 51 = R_RISCV_RELAX
  symIdx : Nat
  deriving DecidableEq, Repr

/-- Function span `(offset, byteLength)` in `.text`. -/
structure FnSpan where
  offset : Nat
  len    : Nat
  deriving DecidableEq, Repr

/-- Validated input model for `rv64_elf64_emit_object` (`riscv64_elf64_tables.zed`). -/
structure Rv64ObjInput where
  codeLen   : Nat
  fnSpans   : List FnSpan
  extCount  : Nat
  relocs    : List RvRelocEntry
  deriving DecidableEq, Repr

def R_RISCV_JAL : Nat := 17
def R_RISCV_CALL_PLT : Nat := 19
def R_RISCV_PCREL_HI20 : Nat := 23
def R_RISCV_PCREL_LO12_I : Nat := 24
def R_RISCV_HI20 : Nat := 26
def R_RISCV_LO12_I : Nat := 27
def R_RISCV_RELAX : Nat := 51

/-- Allowed RV64 ELF64 `ET_REL` relocation kinds (strictly excluding `R_RISCV_RELAX = 51`
    and bare-metal MCU RV32 relocation kinds `17`, `26`, `27`). -/
def isAllowedRv64RelocKind (rk : Nat) : Bool :=
  rk == R_RISCV_CALL_PLT || rk == R_RISCV_PCREL_HI20 || rk == R_RISCV_PCREL_LO12_I

/-- Allowed MCU RV32 static linker relocation kinds (`mcu_rv32/elf_static_link.zed`). -/
def isAllowedMcuRv32RelocKind (rk : Nat) : Bool :=
  rk == R_RISCV_JAL || rk == R_RISCV_HI20 || rk == R_RISCV_LO12_I

/-- Validated function span predicate: 4-byte aligned offset & length, in bounds of `.text`. -/
def fnSpanValid (codeLen : Nat) (fs : FnSpan) : Bool :=
  fs.offset % 4 == 0 && fs.len % 4 == 0 && fs.offset + fs.len ≤ codeLen

/-- Validated RV64 relocation predicate: 4-byte aligned offset, in bounds, allowed kind, valid sym. -/
def rv64RelocValid (codeLen totalSyms : Nat) (r : RvRelocEntry) : Bool :=
  r.offset % 4 == 0 && r.offset + 4 ≤ codeLen &&
  isAllowedRv64RelocKind r.kind && r.symIdx < totalSyms

/-- Complete RV64 ELF64 object validator mirroring `validate_rv_elf_input`. -/
def validateRv64Obj (inp : Rv64ObjInput) : Bool :=
  let totalSyms := inp.fnSpans.length + inp.extCount
  inp.codeLen % 4 == 0 &&
  inp.fnSpans.all (fnSpanValid inp.codeLen) &&
  inp.relocs.all (rv64RelocValid inp.codeLen totalSyms)

/-- RV64 `jal` signed displacement range `[-1048576, 1048574]` (`±1 MiB`, 2-byte aligned). -/
def rv64JalDispValid (disp : Int) : Bool :=
  decide (-1048576 ≤ disp ∧ disp ≤ 1048574 ∧ disp % 2 = 0)

/-- Pre-compiled x64 `UnitImage` target guard mirroring `route_x64_units_to_obj`. -/
def canRouteX64Units (k : TargetKind) : Bool :=
  match k with
  | .x64LinuxElf | .x64MacosMacho | .x64WindowsCoff => true
  | _ => false

/-- Theorem 13: RV64 ELF64 relocation kinds and MCU RV32 relocation kinds are strictly disjoint,
    and neither permits `R_RISCV_RELAX = 51`. -/
theorem rv64_mcu_reloc_kinds_disjoint (rk : Nat) :
    ¬ (isAllowedRv64RelocKind rk = true ∧ isAllowedMcuRv32RelocKind rk = true) ∧
    isAllowedRv64RelocKind R_RISCV_RELAX = false ∧
    isAllowedMcuRv32RelocKind R_RISCV_RELAX = false := by
  refine ⟨?_, rfl, rfl⟩
  intro ⟨h64, h32⟩
  simp only [isAllowedRv64RelocKind, isAllowedMcuRv32RelocKind,
             R_RISCV_CALL_PLT, R_RISCV_PCREL_HI20, R_RISCV_PCREL_LO12_I,
             R_RISCV_JAL, R_RISCV_HI20, R_RISCV_LO12_I,
             Bool.or_eq_true, beq_iff_eq] at h64 h32
  omega

/-- Theorem 14: Any validated RV64 ELF64 object contains ZERO `R_RISCV_RELAX` relocations. -/
theorem validateRv64Obj_implies_no_relax (inp : Rv64ObjInput)
    (h : validateRv64Obj inp = true) :
    ∀ r ∈ inp.relocs, r.kind ≠ R_RISCV_RELAX := by
  simp only [validateRv64Obj, Bool.and_eq_true, List.all_eq_true] at h
  intro r hr hEq
  have hrv := h.2 r hr
  simp only [rv64RelocValid, Bool.and_eq_true] at hrv
  rw [hEq] at hrv
  have hFalse : isAllowedRv64RelocKind R_RISCV_RELAX = false := rfl
  rw [hFalse] at hrv
  exact Bool.false_ne_true hrv.1.2

/-- Theorem 15: Any validated RV64 ELF64 object has 4-byte aligned `.text` and every function
    span is 4-byte aligned and strictly within `[0, codeLen]`. -/
theorem validateRv64Obj_implies_fns_aligned_in_bounds (inp : Rv64ObjInput)
    (h : validateRv64Obj inp = true) :
    inp.codeLen % 4 = 0 ∧
    ∀ fs ∈ inp.fnSpans, fs.offset % 4 = 0 ∧ fs.len % 4 = 0 ∧ fs.offset + fs.len ≤ inp.codeLen := by
  simp only [validateRv64Obj, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  refine ⟨h.1.1, ?_⟩
  intro fs hfs
  have hv := h.1.2 fs hfs
  simp only [fnSpanValid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hv
  exact ⟨hv.1.1, hv.1.2, hv.2⟩

/-- Theorem 16: Negative control — unaligned `.text` length (`codeLen % 4 ≠ 0`) is always rejected. -/
theorem validateRv64Obj_rejects_unaligned_code (inp : Rv64ObjInput)
    (h : inp.codeLen % 4 ≠ 0) :
    validateRv64Obj inp = false := by
  unfold validateRv64Obj
  have hne : (inp.codeLen % 4 == 0) = false := beq_false_of_ne h
  simp [hne]

/-- Theorem 17: Negative control — injecting `R_RISCV_RELAX` into any RV64 object forces rejection. -/
theorem validateRv64Obj_rejects_relax_reloc (inp : Rv64ObjInput) (r : RvRelocEntry)
    (hMem : r ∈ inp.relocs) (hRelax : r.kind = R_RISCV_RELAX) :
    validateRv64Obj inp = false := by
  cases hv : validateRv64Obj inp with
  | false => rfl
  | true =>
    exfalso
    exact validateRv64Obj_implies_no_relax inp hv r hMem hRelax

/-- Theorem 18: Pre-compiled x64 `UnitImage` router rejects `riscv64LinuxElf`, `mcuRv32Elf32`,
    and `wasm32Wasi` (fail-closed cross-ISA isolation). -/
theorem route_x64_rejects_rv64_mcu_wasi :
    canRouteX64Units .riscv64LinuxElf = false ∧
    canRouteX64Units .mcuRv32Elf32 = false ∧
    canRouteX64Units .wasm32Wasi = false ∧
    canRouteX64Units .x64LinuxElf = true := by
  refine ⟨rfl, rfl, rfl, rfl⟩

-- ============================================================================
-- Section 3: Multi-Function WASI Preview 1 Module Export Soundness
-- ============================================================================

/-- Core WebAssembly value types. -/
inductive WasmValType where
  | i32 | i64 | f32 | f64 | v128
  deriving DecidableEq, Repr

/-- WebAssembly export descriptor kinds (`WASM_EXT`). -/
inductive WasmExportKind where
  | func | table | mem | glob
  deriving DecidableEq, Repr

/-- WebAssembly function type signature `params -> results`. -/
structure WasmFuncSig where
  params  : List WasmValType
  results : List WasmValType
  deriving DecidableEq, Repr

/-- WebAssembly export table entry. -/
structure WasmExportEntry where
  name  : String
  kind  : WasmExportKind
  index : Nat
  deriving DecidableEq, Repr

/-- WASI Preview 1 import entry (`module`, `field`, `sig`). -/
structure WasiImport where
  modName   : String
  fieldName : String
  sig       : WasmFuncSig
  deriving DecidableEq, Repr

/-- Canonical WASI Preview 1 import signature table (`zed/backend/wasm_full/wasip1.zed`). -/
def canonicalWasiImportSig (field : String) : Option WasmFuncSig :=
  match field with
  | "fd_write"       => some ⟨[.i32, .i32, .i32, .i32], [.i32]⟩
  | "args_sizes_get" => some ⟨[.i32, .i32], [.i32]⟩
  | "args_get"       => some ⟨[.i32, .i32], [.i32]⟩
  | "clock_time_get" => some ⟨[.i32, .i64, .i32], [.i32]⟩
  | "random_get"     => some ⟨[.i32, .i32], [.i32]⟩
  | "proc_exit"      => some ⟨[.i32], []⟩
  | _                => none

/-- Fail-closed WASI Preview 1 import verifier (`wasi_snapshot_preview1` + exact signature). -/
def verifyWasiImport (imp : WasiImport) : Bool :=
  imp.modName == "wasi_snapshot_preview1" &&
  canonicalWasiImportSig imp.fieldName == some imp.sig

/-- Defined function metadata in a bridged Wasm32/WASI module. -/
structure WasmFuncDef where
  exportName : String
  sig        : WasmFuncSig
  deriving DecidableEq, Repr

/-- Multi-function WASI module plan mirroring `WasmBridgePlan` in `wasm_wasi_emit.zed`. -/
structure WasmModulePlan where
  imports      : List WasiImport
  defined      : List WasmFuncDef
  biOff        : Nat    -- BigInt helper import function offset (`0` or `WASM_BI_CFG[#importFnCount]`)
  hasWasiStart : Bool
  memPages     : Nat
  deriving DecidableEq, Repr

/-- Canonical WASI `_start() -> ()` entry wrapper (`build_wasi_start_func`). -/
def wasiStartFuncDef : WasmFuncDef :=
  { exportName := "_start", sig := ⟨[], []⟩ }

/-- Finalizes defined functions by appending `_start() -> ()` when `hasWasiStart = true`. -/
def finalizeWasiFuncs (plan : WasmModulePlan) : List WasmFuncDef :=
  if plan.hasWasiStart then plan.defined ++ [wasiStartFuncDef] else plan.defined

/-- Recursive helper emitting function export entries starting at Wasm function index `baseIdx`. -/
def emitFuncExportsFrom (baseIdx : Nat) : List WasmFuncDef → List WasmExportEntry
  | [] => []
  | f :: rest =>
    let tail := emitFuncExportsFrom (baseIdx + 1) rest
    if f.exportName != "" then
      { name := f.exportName, kind := .func, index := baseIdx } :: tail
    else
      tail

/-- Full export section emitter mirroring `emit_defined_exports` in `wasm_wasi_emit.zed`:
    always exports `"memory"` (kind `.mem`, index `0`) followed by every named defined
    function at Wasm function index `biOff + impCnt + d`. -/
def emitDefinedExports (defs : List WasmFuncDef) (impCnt biOff : Nat) : List WasmExportEntry :=
  { name := "memory", kind := .mem, index := 0 } :: emitFuncExportsFrom (biOff + impCnt) defs

/-- WASI Preview 1 command-module export soundness predicate:
    1. `"memory"` is exported as `.mem` at index `0 < memCount`.
    2. `"_start"` is exported as `.func` at some valid index `< totalFuncs`.
    3. Every exported `.func` has `index < totalFuncs`, and every exported `.mem` has `index < memCount`.
    4. Export names are pairwise distinct (`List.Nodup`). -/
def validWasiCommandExports (exps : List WasmExportEntry) (totalFuncs memCount : Nat) : Prop :=
  ({ name := "memory", kind := .mem, index := 0 } ∈ exps) ∧
  (∃ startIdx, startIdx < totalFuncs ∧ { name := "_start", kind := .func, index := startIdx } ∈ exps) ∧
  (∀ e ∈ exps, match e.kind with
    | .func => e.index < totalFuncs
    | .mem  => e.index < memCount
    | _     => True) ∧
  (exps.map WasmExportEntry.name).Nodup

/-- Helper lemma: every entry emitted by `emitFuncExportsFrom` is a `.func` export
    with index in `[baseIdx, baseIdx + defs.length)`. -/
theorem emitFuncExportsFrom_bounds (baseIdx : Nat) (defs : List WasmFuncDef) :
    ∀ e ∈ emitFuncExportsFrom baseIdx defs,
      e.kind = .func ∧ baseIdx ≤ e.index ∧ e.index < baseIdx + defs.length := by
  induction defs generalizing baseIdx with
  | nil =>
    intro e he
    simp [emitFuncExportsFrom] at he
  | cons f rest ih =>
    intro e he
    simp only [emitFuncExportsFrom] at he
    by_cases hne : (f.exportName != "") = true
    · simp [hne] at he
      cases he with
      | inl hEq =>
        subst hEq
        refine ⟨rfl, Nat.le_refl _, ?_⟩
        simp [List.length]
      | inr hTail =>
        have hSub := ih (baseIdx + 1) e hTail
        refine ⟨hSub.1, Nat.le_trans (Nat.le_succ baseIdx) hSub.2.1, ?_⟩
        simp only [List.length]
        omega
    · simp [hne] at he
      have hSub := ih (baseIdx + 1) e he
      refine ⟨hSub.1, Nat.le_trans (Nat.le_succ baseIdx) hSub.2.1, ?_⟩
      simp only [List.length]
      omega

/-- Helper lemma: `emitFuncExportsFrom` distributes over list append, shifting the
    right-hand list's base index by `xs.length`. -/
theorem emitFuncExportsFrom_append (baseIdx : Nat) (xs ys : List WasmFuncDef) :
    emitFuncExportsFrom baseIdx (xs ++ ys) =
      emitFuncExportsFrom baseIdx xs ++ emitFuncExportsFrom (baseIdx + xs.length) ys := by
  induction xs generalizing baseIdx with
  | nil =>
    simp [emitFuncExportsFrom]
  | cons f rest ih =>
    simp only [List.cons_append, emitFuncExportsFrom, List.length_cons]
    have hShift : baseIdx + 1 + rest.length = baseIdx + (rest.length + 1) := by omega
    by_cases hne : (f.exportName != "") = true
    · simp [hne, ih (baseIdx + 1), hShift]
    · simp [hne, ih (baseIdx + 1), hShift]

/-- Helper lemma: every entry emitted by `emitFuncExportsFrom` has a name originating
    from some defined function in `defs`. -/
theorem emitFuncExportsFrom_name_mem (baseIdx : Nat) (defs : List WasmFuncDef)
    (e : WasmExportEntry) (h : e ∈ emitFuncExportsFrom baseIdx defs) :
    e.name ∈ defs.map WasmFuncDef.exportName := by
  induction defs generalizing baseIdx with
  | nil => simp [emitFuncExportsFrom] at h
  | cons f rest ih =>
    simp only [emitFuncExportsFrom] at h
    by_cases hne : (f.exportName != "") = true
    · simp [hne] at h
      cases h with
      | inl hEq => subst hEq; simp
      | inr hTail =>
        simp only [List.map_cons, List.mem_cons]
        exact Or.inr (ih (baseIdx + 1) hTail)
    · simp [hne] at h
      simp only [List.map_cons, List.mem_cons]
      exact Or.inr (ih (baseIdx + 1) h)

/-- Helper lemma: `emitFuncExportsFrom` preserves `Nodup` of export names whenever
    defined functions have pairwise distinct export names. -/
theorem emitFuncExportsFrom_names_nodup (baseIdx : Nat) (defs : List WasmFuncDef)
    (hNodup : (defs.map WasmFuncDef.exportName).Nodup) :
    ((emitFuncExportsFrom baseIdx defs).map WasmExportEntry.name).Nodup := by
  induction defs generalizing baseIdx with
  | nil => simp [emitFuncExportsFrom]
  | cons f rest ih =>
    simp only [List.map_cons, List.nodup_cons] at hNodup
    have hTailNodup := ih (baseIdx + 1) hNodup.2
    simp only [emitFuncExportsFrom]
    by_cases hne : (f.exportName != "") = true
    · simp [hne]
      refine ⟨?_, hTailNodup⟩
      intro e heMem heName
      have hOrig := emitFuncExportsFrom_name_mem (baseIdx + 1) rest e heMem
      rw [heName] at hOrig
      exact hNodup.1 hOrig
    · simp [hne]
      exact hTailNodup

/-- Helper lemma: function indices emitted by `emitFuncExportsFrom` are pairwise distinct (`Nodup`). -/
theorem emitFuncExportsFrom_indices_nodup (baseIdx : Nat) (defs : List WasmFuncDef) :
    ((emitFuncExportsFrom baseIdx defs).map WasmExportEntry.index).Nodup := by
  induction defs generalizing baseIdx with
  | nil => simp [emitFuncExportsFrom]
  | cons f rest ih =>
    simp only [emitFuncExportsFrom]
    by_cases hne : (f.exportName != "") = true
    · simp [hne]
      refine ⟨?_, ih (baseIdx + 1)⟩
      intro e heMem heIdx
      have hBnd := emitFuncExportsFrom_bounds (baseIdx + 1) rest e heMem
      omega
    · simp [hne]
      exact ih (baseIdx + 1)

/-- Theorem 19: `emitDefinedExports` ALWAYS exports `"memory"` as `.mem` at index `0`
    for every multi-function module and every `impCnt`, `biOff`. -/
theorem emitDefinedExports_always_exports_memory (defs : List WasmFuncDef) (impCnt biOff : Nat) :
    { name := "memory", kind := .mem, index := 0 } ∈ emitDefinedExports defs impCnt biOff := by
  simp [emitDefinedExports]

/-- Theorem 20: Every named defined function at index `d < defs.length` is exported at exact
    Wasm function index `biOff + impCnt + d`. -/
theorem emitDefinedExports_exports_every_named_def (defs : List WasmFuncDef) (impCnt biOff d : Nat)
    (hd : d < defs.length) (hNamed : defs[d].exportName ≠ "") :
    { name := defs[d].exportName, kind := .func, index := biOff + impCnt + d } ∈
      emitDefinedExports defs impCnt biOff := by
  suffices hAux : ∀ (baseIdx : Nat) (xs : List WasmFuncDef) (k : Nat)
      (hk : k < xs.length), xs[k].exportName ≠ "" →
      { name := xs[k].exportName, kind := .func, index := baseIdx + k } ∈
        emitFuncExportsFrom baseIdx xs by
    simp only [emitDefinedExports, List.mem_cons]
    exact Or.inr (hAux (biOff + impCnt) defs d hd hNamed)
  intro baseIdx xs
  induction xs generalizing baseIdx with
  | nil =>
    intro k hk _
    simp at hk
  | cons f rest ih =>
    intro k hk hne
    cases k with
    | zero =>
      simp only [List.getElem_cons_zero] at hne ⊢
      have hB : (f.exportName != "") = true := bne_iff_ne.mpr hne
      simp [emitFuncExportsFrom, hB]
    | succ k' =>
      simp only [List.getElem_cons_succ] at hne ⊢
      have hk' : k' < rest.length := Nat.lt_of_succ_lt_succ hk
      have hSub := ih (baseIdx + 1) k' hk' hne
      have hIdx : baseIdx + 1 + k' = baseIdx + (k' + 1) := by omega
      rw [hIdx] at hSub
      simp only [emitFuncExportsFrom]
      by_cases hf : (f.exportName != "") = true
      · simp [hf]; exact hSub
      · simp [hf]; exact hSub

/-- Theorem 21: Every `.func` export in `emitDefinedExports` has index in
    `[biOff + impCnt, biOff + impCnt + defs.length)`, and every `.mem` export has index `0`. -/
theorem emitDefinedExports_indices_in_bounds (defs : List WasmFuncDef) (impCnt biOff : Nat) :
    ∀ e ∈ emitDefinedExports defs impCnt biOff,
      match e.kind with
      | .func => biOff + impCnt ≤ e.index ∧ e.index < biOff + impCnt + defs.length
      | .mem  => e.index = 0 ∧ e.name = "memory"
      | _     => False := by
  intro e he
  simp only [emitDefinedExports, List.mem_cons] at he
  cases he with
  | inl hEq =>
    subst hEq
    exact ⟨rfl, rfl⟩
  | inr hTail =>
    have hb := emitFuncExportsFrom_bounds (biOff + impCnt) defs e hTail
    rw [hb.1]
    exact hb.2

/-- Theorem 22: Exported function indices are strictly pairwise distinct (`Nodup`),
    proving zero index collisions across multi-function WASI modules even under `biOff` shift. -/
theorem emitDefinedExports_func_indices_nodup (defs : List WasmFuncDef) (impCnt biOff : Nat) :
    ((emitFuncExportsFrom (biOff + impCnt) defs).map WasmExportEntry.index).Nodup :=
  emitFuncExportsFrom_indices_nodup (biOff + impCnt) defs

/-- Theorem 23: Multi-function WASI command-module export soundness — when `hasWasiStart = true`,
    `memPages ≥ 1`, and defined function names are pairwise distinct without colliding with
    `"memory"` or `"_start"`, `finalizeWasiFuncs` produces a fully valid WASI command export
    table containing BOTH `"memory"` (index `0`) and `"_start"` (index `biOff + impCnt + defined.length`). -/
theorem finalizeWasiStart_command_exports_sound (plan : WasmModulePlan)
    (hStart : plan.hasWasiStart = true)
    (hMem : plan.memPages ≥ 1)
    (hNodup : (plan.defined.map WasmFuncDef.exportName).Nodup)
    (hNoMem : "memory" ∉ plan.defined.map WasmFuncDef.exportName)
    (hNoStart : "_start" ∉ plan.defined.map WasmFuncDef.exportName) :
    let finalDefs := finalizeWasiFuncs plan
    let impCnt := plan.imports.length
    let totalFuncs := plan.biOff + impCnt + finalDefs.length
    let exps := emitDefinedExports finalDefs impCnt plan.biOff
    validWasiCommandExports exps totalFuncs plan.memPages ∧
    { name := "_start", kind := .func, index := plan.biOff + impCnt + plan.defined.length } ∈ exps := by
  have hFin : finalizeWasiFuncs plan = plan.defined ++ [wasiStartFuncDef] := by
    simp [finalizeWasiFuncs, hStart]
  have hLen : (finalizeWasiFuncs plan).length = plan.defined.length + 1 := by
    rw [hFin, List.length_append]; rfl
  have hStartMem :
      { name := "_start", kind := .func, index := plan.biOff + plan.imports.length + plan.defined.length } ∈
        emitDefinedExports (finalizeWasiFuncs plan) plan.imports.length plan.biOff := by
    rw [hFin]
    simp only [emitDefinedExports, List.mem_cons, emitFuncExportsFrom_append]
    right
    rw [List.mem_append]
    right
    simp [emitFuncExportsFrom, wasiStartFuncDef]
  have hFinNodup : ((finalizeWasiFuncs plan).map WasmFuncDef.exportName).Nodup := by
    rw [hFin, List.map_append]
    simp only [List.map_cons, List.map_nil, wasiStartFuncDef]
    rw [List.nodup_append]
    refine ⟨hNodup, (by simp), ?_⟩
    intro a ha b hb hEq
    simp only [List.mem_singleton] at hb
    rw [hb] at hEq
    rw [hEq] at ha
    exact hNoStart ha
  have hExpsNodup :
      ((emitDefinedExports (finalizeWasiFuncs plan) plan.imports.length plan.biOff).map
        WasmExportEntry.name).Nodup := by
    simp only [emitDefinedExports, List.map_cons, List.nodup_cons]
    refine ⟨?_, emitFuncExportsFrom_names_nodup (plan.biOff + plan.imports.length) _ hFinNodup⟩
    intro hIn
    rw [List.mem_map] at hIn
    rcases hIn with ⟨e, heMem, heName⟩
    have hOrig := emitFuncExportsFrom_name_mem (plan.biOff + plan.imports.length) _ e heMem
    rw [heName, hFin, List.map_append] at hOrig
    simp only [List.mem_append, List.map_cons, List.map_nil, List.mem_singleton, wasiStartFuncDef] at hOrig
    cases hOrig with
    | inl hInDef => exact hNoMem hInDef
    | inr hEq => exact (by decide : "memory" ≠ "_start") hEq
  refine ⟨⟨emitDefinedExports_always_exports_memory _ _ _, ?_, ?_, hExpsNodup⟩, hStartMem⟩
  · refine ⟨plan.biOff + plan.imports.length + plan.defined.length, ?_, hStartMem⟩
    rw [hLen]
    omega
  · intro e he
    have hb := emitDefinedExports_indices_in_bounds (finalizeWasiFuncs plan) plan.imports.length plan.biOff e he
    cases hk : e.kind with
    | func =>
      rw [hk] at hb
      exact hb.2
    | mem =>
      rw [hk] at hb
      rw [hb.1]
      omega
    | table => trivial
    | glob  => trivial

/-- Theorem 24: Appending WASI `_start` preserves EVERY existing named helper function's
    export name and exact Wasm function index `biOff + impCnt + d`. -/
theorem wasi_start_preserves_multi_fn_helper_exports (plan : WasmModulePlan)
    (hStart : plan.hasWasiStart = true)
    (d : Nat) (hd : d < plan.defined.length) (hNamed : plan.defined[d].exportName ≠ "") :
    { name := plan.defined[d].exportName, kind := .func,
      index := plan.biOff + plan.imports.length + d } ∈
      emitDefinedExports (finalizeWasiFuncs plan) plan.imports.length plan.biOff := by
  have hFin : finalizeWasiFuncs plan = plan.defined ++ [wasiStartFuncDef] := by
    simp [finalizeWasiFuncs, hStart]
  rw [hFin]
  simp only [emitDefinedExports, List.mem_cons, emitFuncExportsFrom_append]
  right
  rw [List.mem_append]
  left
  have hOrig := emitDefinedExports_exports_every_named_def plan.defined plan.imports.length plan.biOff d hd hNamed
  simp only [emitDefinedExports, List.mem_cons] at hOrig
  cases hOrig with
  | inl hEq => have hk := congrArg WasmExportEntry.kind hEq; cases hk
  | inr hIn => exact hIn

/-- Theorem 25: All 6 canonical WASI Preview 1 imports pass `verifyWasiImport`. -/
theorem wasip1_canonical_imports_verified :
    verifyWasiImport ⟨"wasi_snapshot_preview1", "fd_write", ⟨[.i32, .i32, .i32, .i32], [.i32]⟩⟩ = true ∧
    verifyWasiImport ⟨"wasi_snapshot_preview1", "args_sizes_get", ⟨[.i32, .i32], [.i32]⟩⟩ = true ∧
    verifyWasiImport ⟨"wasi_snapshot_preview1", "args_get", ⟨[.i32, .i32], [.i32]⟩⟩ = true ∧
    verifyWasiImport ⟨"wasi_snapshot_preview1", "clock_time_get", ⟨[.i32, .i64, .i32], [.i32]⟩⟩ = true ∧
    verifyWasiImport ⟨"wasi_snapshot_preview1", "random_get", ⟨[.i32, .i32], [.i32]⟩⟩ = true ∧
    verifyWasiImport ⟨"wasi_snapshot_preview1", "proc_exit", ⟨[.i32], []⟩⟩ = true := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 26: Negative control — wrong WASI import module or wrong signature is rejected fail-closed. -/
theorem wasip1_bad_imports_rejected :
    verifyWasiImport ⟨"env", "fd_write", ⟨[.i32, .i32, .i32, .i32], [.i32]⟩⟩ = false ∧
    verifyWasiImport ⟨"wasi_unstable", "random_get", ⟨[.i32, .i32], [.i32]⟩⟩ = false ∧
    verifyWasiImport ⟨"wasi_snapshot_preview1", "path_open", ⟨[.i32], [.i32]⟩⟩ = false ∧
    verifyWasiImport ⟨"wasi_snapshot_preview1", "proc_exit", ⟨[.i32], [.i32]⟩⟩ = false ∧
    verifyWasiImport ⟨"wasi_snapshot_preview1", "clock_time_get", ⟨[.i32, .i32, .i32], [.i32]⟩⟩ = false := by
  refine ⟨rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 27: Negative control — omitting `"memory"` or omitting `"_start"` violates
    `validWasiCommandExports`. -/
theorem neg_ctrl_missing_memory_or_start_invalid (totalFuncs memCount : Nat) :
    ¬ validWasiCommandExports [{ name := "_start", kind := .func, index := 0 }] totalFuncs memCount ∧
    ¬ validWasiCommandExports [{ name := "memory", kind := .mem, index := 0 }] totalFuncs memCount := by
  constructor
  · intro h
    have hMem := h.1
    simp at hMem
  · intro h
    rcases h.2.1 with ⟨idx, _, hStart⟩
    simp at hStart

-- ============================================================================
-- Section 4: Fail-Closed Unknown Op & Target Rejection and Pipeline Soundness
-- ============================================================================

/-- Low-ZIR / target-lowering IR instruction set with portable core ops,
    target-specific ops, and arbitrary unknown opcodes (`unknownOp tag`). -/
inductive IrOp where
  | i64Const (v : Int)
  | i64Add
  | i64Sub
  | i64Mul
  | call (callee : Nat)
  | ret
  | brIf (targetBlock : Nat)
  | jmp (targetBlock : Nat)
  | rv64AtomicAmo
  | wasmMemoryGrow
  | mcuCsrRead
  | unknownOp (tag : Nat)
  deriving DecidableEq, Repr

/-- Fail-closed lowering and compilation result type. -/
inductive LowerResult (α : Type) where
  | ok (val : α)
  | errUnsupportedTarget (triple : String)
  | errUnsupportedOp (target : TargetKind) (op : IrOp)
  | errInvalidWasiModule (reason : String)
  deriving DecidableEq, Repr

/-- Per-instruction target lowering returning an encoded instruction word/opcode on
    success or `.errUnsupportedOp` fail-closed on unsupported/unknown ops. -/
def lowerOpForTarget (k : TargetKind) (op : IrOp) : LowerResult Nat :=
  match op with
  | .i64Const _ => .ok 1
  | .i64Add     => .ok 2
  | .i64Sub     => .ok 3
  | .i64Mul     => .ok 4
  | .call _     => .ok 5
  | .ret        => .ok 6
  | .brIf _     => .ok 7
  | .jmp _      => .ok 8
  | .rv64AtomicAmo =>
    match k with
    | .riscv64LinuxElf => .ok 47
    | _ => .errUnsupportedOp k op
  | .wasmMemoryGrow =>
    match k with
    | .wasm32Wasi => .ok 64
    | _ => .errUnsupportedOp k op
  | .mcuCsrRead =>
    match k with
    | .mcuRv32Elf32 => .ok 115
    | _ => .errUnsupportedOp k op
  | .unknownOp _ => .errUnsupportedOp k op

/-- Fail-closed sequential instruction list lowering. -/
def lowerOpsList (k : TargetKind) : List IrOp → LowerResult (List Nat)
  | [] => .ok []
  | op :: rest =>
    match lowerOpForTarget k op with
    | .ok enc =>
      match lowerOpsList k rest with
      | .ok tail => .ok (enc :: tail)
      | .errUnsupportedTarget t => .errUnsupportedTarget t
      | .errUnsupportedOp tk bad => .errUnsupportedOp tk bad
      | .errInvalidWasiModule r => .errInvalidWasiModule r
    | .errUnsupportedTarget t => .errUnsupportedTarget t
    | .errUnsupportedOp tk bad => .errUnsupportedOp tk bad
    | .errInvalidWasiModule r => .errInvalidWasiModule r

/-- Emitted artifact produced by the unified target-routing pipeline. -/
inductive CompiledArtifact where
  | rv64Elf64 (hdr : ElfHeaderSpec) (encodedOps : List Nat)
  | mcuRv32Elf32 (hdr : ElfHeaderSpec) (encodedOps : List Nat)
  | wasiModule (exports : List WasmExportEntry) (totalFuncs memPages : Nat) (encodedOps : List Nat)
  | nativeOther (kind : TargetKind) (metaInfo : TargetMetadata) (encodedOps : List Nat)
  deriving DecidableEq, Repr

/-- Unified end-to-end target routing + op lowering + container emission pipeline. -/
def compilePipeline (triple : String) (ops : List IrOp) (plan : WasmModulePlan) :
    LowerResult CompiledArtifact :=
  match parseTarget triple with
  | .unsupportedTarget => .errUnsupportedTarget triple
  | .ok k =>
    match lowerOpsList k ops with
    | .errUnsupportedTarget t => .errUnsupportedTarget t
    | .errUnsupportedOp tk bad => .errUnsupportedOp tk bad
    | .errInvalidWasiModule r => .errInvalidWasiModule r
    | .ok encOps =>
      match k with
      | .riscv64LinuxElf =>
        match emitRiscvElfHeader .riscv64LinuxElf with
        | some hdr => .ok (.rv64Elf64 hdr encOps)
        | none => .errUnsupportedTarget triple
      | .mcuRv32Elf32 =>
        match emitRiscvElfHeader .mcuRv32Elf32 with
        | some hdr => .ok (.mcuRv32Elf32 hdr encOps)
        | none => .errUnsupportedTarget triple
      | .wasm32Wasi =>
        if !plan.imports.all verifyWasiImport then
          .errInvalidWasiModule "invalid WASI import signature"
        else if plan.memPages == 0 then
          .errInvalidWasiModule "WASI module requires at least 1 memory page"
        else
          let finalDefs := finalizeWasiFuncs plan
          let exps := emitDefinedExports finalDefs plan.imports.length plan.biOff
          let totalFuncs := plan.biOff + plan.imports.length + finalDefs.length
          .ok (.wasiModule exps totalFuncs plan.memPages encOps)
      | other =>
        .ok (.nativeOther other (targetMetadata other) encOps)

/-- Theorem 28: Unknown opcodes are ALWAYS rejected fail-closed on every target. -/
theorem lowerOpForTarget_unknown_always_fails (k : TargetKind) (tag : Nat) :
    lowerOpForTarget k (.unknownOp tag) = .errUnsupportedOp k (.unknownOp tag) := rfl

/-- Theorem 29: Cross-target op isolation — `mcuCsrRead` succeeds on `.mcuRv32Elf32` but
    fails on `.riscv64LinuxElf` and `.wasm32Wasi`; `rv64AtomicAmo` succeeds on `.riscv64LinuxElf`
    but fails on `.mcuRv32Elf32` and `.wasm32Wasi`; `wasmMemoryGrow` succeeds only on `.wasm32Wasi`. -/
theorem cross_target_op_isolation :
    lowerOpForTarget .mcuRv32Elf32 .mcuCsrRead = .ok 115 ∧
    lowerOpForTarget .riscv64LinuxElf .mcuCsrRead = .errUnsupportedOp .riscv64LinuxElf .mcuCsrRead ∧
    lowerOpForTarget .wasm32Wasi .mcuCsrRead = .errUnsupportedOp .wasm32Wasi .mcuCsrRead ∧
    lowerOpForTarget .riscv64LinuxElf .rv64AtomicAmo = .ok 47 ∧
    lowerOpForTarget .mcuRv32Elf32 .rv64AtomicAmo = .errUnsupportedOp .mcuRv32Elf32 .rv64AtomicAmo ∧
    lowerOpForTarget .wasm32Wasi .rv64AtomicAmo = .errUnsupportedOp .wasm32Wasi .rv64AtomicAmo ∧
    lowerOpForTarget .wasm32Wasi .wasmMemoryGrow = .ok 64 ∧
    lowerOpForTarget .riscv64LinuxElf .wasmMemoryGrow = .errUnsupportedOp .riscv64LinuxElf .wasmMemoryGrow := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Theorem 30: Fail-closed instruction-stream lowering — if ANY op in `ops` fails
    `lowerOpForTarget k`, then `lowerOpsList k ops` can NEVER return `.ok _`. -/
theorem lowerOpsList_fail_closed_of_bad_mem (k : TargetKind) (ops : List IrOp)
    (op : IrOp) (hMem : op ∈ ops) (hBad : ∀ w, lowerOpForTarget k op ≠ .ok w) :
    ∀ out, lowerOpsList k ops ≠ .ok out := by
  induction ops with
  | nil => simp at hMem
  | cons hd tl ih =>
    intro out hOk
    simp only [List.mem_cons] at hMem
    simp only [lowerOpsList] at hOk
    cases hHd : lowerOpForTarget k hd with
    | errUnsupportedTarget t => rw [hHd] at hOk; cases hOk
    | errUnsupportedOp tk b => rw [hHd] at hOk; cases hOk
    | errInvalidWasiModule r => rw [hHd] at hOk; cases hOk
    | ok w =>
      rw [hHd] at hOk
      cases hMem with
      | inl hEq =>
        subst hEq
        exact hBad w hHd
      | inr hInTl =>
        cases hTl : lowerOpsList k tl with
        | errUnsupportedTarget t => rw [hTl] at hOk; cases hOk
        | errUnsupportedOp tk b => rw [hTl] at hOk; cases hOk
        | errInvalidWasiModule r => rw [hTl] at hOk; cases hOk
        | ok tail => exact ih hInTl tail hTl

/-- Theorem 31: Exact soundness characterization of `lowerOpsList`:
    `lowerOpsList k ops = .ok out` implies every op in `ops` lowered successfully AND
    `out.length = ops.length`. -/
theorem lowerOpsList_ok_implies_all_supported (k : TargetKind) (ops : List IrOp) (out : List Nat)
    (h : lowerOpsList k ops = .ok out) :
    out.length = ops.length ∧ ∀ op ∈ ops, ∃ w, lowerOpForTarget k op = .ok w := by
  induction ops generalizing out with
  | nil =>
    simp [lowerOpsList] at h
    subst h
    exact ⟨rfl, fun _ hMem => by simp at hMem⟩
  | cons hd tl ih =>
    simp only [lowerOpsList] at h
    cases hHd : lowerOpForTarget k hd with
    | errUnsupportedTarget t => rw [hHd] at h; cases h
    | errUnsupportedOp tk b => rw [hHd] at h; cases h
    | errInvalidWasiModule r => rw [hHd] at h; cases h
    | ok w =>
      rw [hHd] at h
      cases hTl : lowerOpsList k tl with
      | errUnsupportedTarget t => rw [hTl] at h; cases h
      | errUnsupportedOp tk b => rw [hTl] at h; cases h
      | errInvalidWasiModule r => rw [hTl] at h; cases h
      | ok tail =>
        rw [hTl] at h
        injection h with hEq
        subst hEq
        have hSub := ih tail hTl
        refine ⟨by simp [hSub.1], ?_⟩
        intro op hMem
        simp only [List.mem_cons] at hMem
        cases hMem with
        | inl hOp => subst hOp; exact ⟨w, hHd⟩
        | inr hInTl => exact hSub.2 op hInTl

/-- Theorem 32: `compilePipeline` fails closed on every unsupported target triple. -/
theorem compilePipeline_unknown_triple_fails_closed (triple : String) (ops : List IrOp)
    (plan : WasmModulePlan) (h : parseTarget triple = .unsupportedTarget) :
    compilePipeline triple ops plan = .errUnsupportedTarget triple := by
  simp [compilePipeline, h]

/-- Theorem 33: `compilePipeline` fails closed whenever `.unknownOp tag` appears anywhere in `ops`. -/
theorem compilePipeline_unknown_op_fails_closed (triple : String) (ops : List IrOp)
    (plan : WasmModulePlan) (tag : Nat) (hMem : .unknownOp tag ∈ ops) :
    ∀ art, compilePipeline triple ops plan ≠ .ok art := by
  intro art hOk
  unfold compilePipeline at hOk
  cases hParse : parseTarget triple with
  | unsupportedTarget =>
    rw [hParse] at hOk
    cases hOk
  | ok k =>
    rw [hParse] at hOk
    dsimp only at hOk
    cases hLow : lowerOpsList k ops with
    | errUnsupportedTarget t => rw [hLow] at hOk; cases hOk
    | errUnsupportedOp tk b => rw [hLow] at hOk; cases hOk
    | errInvalidWasiModule r => rw [hLow] at hOk; cases hOk
    | ok enc =>
      exact lowerOpsList_fail_closed_of_bad_mem k ops (.unknownOp tag) hMem
        (fun w hEq => by cases hEq) enc hLow

/-- Theorem 34: `compilePipeline` on `"riscv64-linux"` emits ELF64 (`EM_RISCV = 243`,
    `EI_CLASS = 2`, `EF_RISCV_FLOAT_ABI_DOUBLE = 4`) and NEVER an MCU/ELF32 artifact. -/
theorem compilePipeline_rv64_emits_elf64_em243 (ops : List IrOp) (plan : WasmModulePlan)
    (enc : List Nat) (hLow : lowerOpsList .riscv64LinuxElf ops = .ok enc) :
    compilePipeline "riscv64-linux" ops plan =
      .ok (.rv64Elf64 ⟨ELF_CLASS64, ELF_DATA2LSB, ET_REL, EM_RISCV, EF_RISCV_FLOAT_ABI_DOUBLE, 64, 64⟩ enc) := by
  simp [compilePipeline, parseTarget, hLow, emitRiscvElfHeader]

/-- Theorem 35: `compilePipeline` on `"riscv32-none"` emits MCU ELF32 (`EM_RISCV = 243`,
    `EI_CLASS = 1`, `eFlags = 0`, `ehdrSize = 52`), strictly distinct from RV64 Linux. -/
theorem compilePipeline_mcu_rv32_emits_elf32_em243 (ops : List IrOp) (plan : WasmModulePlan)
    (enc : List Nat) (hLow : lowerOpsList .mcuRv32Elf32 ops = .ok enc) :
    compilePipeline "riscv32-none" ops plan =
      .ok (.mcuRv32Elf32 ⟨ELF_CLASS32, ELF_DATA2LSB, ET_EXEC, EM_RISCV, 0, 52, 40⟩ enc) := by
  simp [compilePipeline, parseTarget, hLow, emitRiscvElfHeader]

-- ============================================================================
-- Section 5: Negative-Control Bug-Class Impossibility & Master Theorem
-- ============================================================================

/-- Theorem 36 (B5 Negative Control — Impossibility): `"riscv64-linux"` can NEVER be
    misrouted to an MCU/RV32 ELF32 artifact under `compilePipeline`. -/
theorem bug_b5_rv64_misrouted_to_mcu_impossible (ops : List IrOp) (plan : WasmModulePlan)
    (hdr : ElfHeaderSpec) (enc : List Nat) :
    compilePipeline "riscv64-linux" ops plan ≠ .ok (.mcuRv32Elf32 hdr enc) := by
  intro h
  unfold compilePipeline at h
  simp only [parseTarget] at h
  cases hLow : lowerOpsList .riscv64LinuxElf ops with
  | errUnsupportedTarget t => rw [hLow] at h; cases h
  | errUnsupportedOp tk b => rw [hLow] at h; cases h
  | errInvalidWasiModule r => rw [hLow] at h; cases h
  | ok xs =>
    rw [hLow] at h
    simp [emitRiscvElfHeader] at h

/-- Theorem 37 (B5 Canonicalization — Zero Divergence): `"wasm32-wasi"` and `"wasm32-wasip1"`
    produce bit-for-bit identical `compilePipeline` results for EVERY instruction stream
    and EVERY multi-function module plan. -/
theorem bug_b5_wasi_alias_divergence_impossible (ops : List IrOp) (plan : WasmModulePlan) :
    compilePipeline "wasm32-wasi" ops plan = compilePipeline "wasm32-wasip1" ops plan := by
  simp [compilePipeline, parseTarget]

/-- Predicate capturing fail-closed unknown-opcode rejection for any lowering function. -/
def FailClosedUnknownOp (f : TargetKind → IrOp → LowerResult Nat) : Prop :=
  ∀ k tag w, f k (.unknownOp tag) ≠ .ok w

/-- Buggy lowering model that silently emits a NOP (`0`) on unknown opcodes (B6 bug class). -/
def buggySilentNopLower (k : TargetKind) (op : IrOp) : LowerResult Nat :=
  match op with
  | .unknownOp _ => .ok 0
  | other        => lowerOpForTarget k other

/-- Theorem 38 (B6 Negative Control — Impossibility): `lowerOpForTarget` satisfies
    `FailClosedUnknownOp`, whereas the buggy silent-NOP fallback provably violates it. -/
theorem bug_b6_silent_nop_fallback_violates_fail_closed :
    FailClosedUnknownOp lowerOpForTarget ∧ ¬ FailClosedUnknownOp buggySilentNopLower := by
  constructor
  · intro k tag w h
    cases h
  · intro hBug
    exact hBug .riscv64LinuxElf 999 0 rfl

/-- Theorem 39 (End-to-End WASI Pipeline Soundness): For any `"wasm32-wasi"` or `"wasm32-wasip1"`
    multi-function module with valid WASI imports, `hasWasiStart = true`, `memPages ≥ 1`,
    distinct non-`"memory"`/non-`"_start"` helper export names, and supported ops,
    `compilePipeline` emits a `.wasiModule` satisfying `validWasiCommandExports`. -/
theorem compilePipeline_wasi_emits_valid_command_exports (ops : List IrOp)
    (plan : WasmModulePlan) (enc : List Nat)
    (hLow : lowerOpsList .wasm32Wasi ops = .ok enc)
    (hImps : plan.imports.all verifyWasiImport = true)
    (hStart : plan.hasWasiStart = true)
    (hMem : plan.memPages ≥ 1)
    (hNodup : (plan.defined.map WasmFuncDef.exportName).Nodup)
    (hNoMem : "memory" ∉ plan.defined.map WasmFuncDef.exportName)
    (hNoStart : "_start" ∉ plan.defined.map WasmFuncDef.exportName) :
    ∃ exps totalFuncs,
      compilePipeline "wasm32-wasip1" ops plan = .ok (.wasiModule exps totalFuncs plan.memPages enc) ∧
      compilePipeline "wasm32-wasi" ops plan = .ok (.wasiModule exps totalFuncs plan.memPages enc) ∧
      validWasiCommandExports exps totalFuncs plan.memPages := by
  have hMemNe : (plan.memPages == 0) = false := beq_false_of_ne (by omega)
  refine ⟨emitDefinedExports (finalizeWasiFuncs plan) plan.imports.length plan.biOff,
          plan.biOff + plan.imports.length + (finalizeWasiFuncs plan).length, ?_, ?_, ?_⟩
  · simp [compilePipeline, parseTarget, hLow, hImps, hMemNe]
  · simp [compilePipeline, parseTarget, hLow, hImps, hMemNe]
  · exact (finalizeWasiStart_command_exports_sound plan hStart hMem hNodup hNoMem hNoStart).1

/-- Theorem 40 (Master End-to-End Soundness Theorem — Codex B5 & B6):
    Unites all four verified invariants:
      (1) Canonical target round-trip and strict RV64 Linux ELF64 (`EM_RISCV=243`, `EI_CLASS=2`)
          vs MCU RV32 ELF32 (`EM_RISCV=243`, `EI_CLASS=1`) separation,
      (2) Exact `wasm32-wasi`/`wasm32-wasip1` pipeline equivalence,
      (3) Multi-function WASI module export soundness (`_start` and `memory`, bounds, `Nodup`),
      (4) Fail-closed rejection of unknown target triples and unknown opcodes. -/
theorem codex_b5_b6_rv64_wasi_target_route_sound :
    (∀ k, parseTarget (canonicalTriple k) = .ok k) ∧
    (parseTarget "riscv64-linux" ≠ parseTarget "riscv32-none") ∧
    (∀ sh64 e ph sh32,
      (emitRv64EhdrBytes sh64)[4]? = some 2 ∧
      (emitRv32EhdrBytes e ph sh32)[4]? = some 1 ∧
      (emitRv64EhdrBytes sh64)[18]? = some 243 ∧
      (emitRv32EhdrBytes e ph sh32)[18]? = some 243) ∧
    (∀ ops plan, compilePipeline "wasm32-wasi" ops plan = compilePipeline "wasm32-wasip1" ops plan) ∧
    (∀ defs impCnt biOff,
      { name := "memory", kind := .mem, index := 0 } ∈ emitDefinedExports defs impCnt biOff) ∧
    (∀ triple ops plan, parseTarget triple = .unsupportedTarget →
      compilePipeline triple ops plan = .errUnsupportedTarget triple) ∧
    (∀ triple ops plan tag art, .unknownOp tag ∈ ops →
      compilePipeline triple ops plan ≠ .ok art) := by
  refine ⟨parseTarget_canonical_roundtrip,
          (rv64_linux_distinct_from_mcu_rv32).1,
          ?_,
          bug_b5_wasi_alias_divergence_impossible,
          emitDefinedExports_always_exports_memory,
          compilePipeline_unknown_triple_fails_closed,
          fun triple ops plan tag art hMem => compilePipeline_unknown_op_fails_closed triple ops plan tag hMem art⟩
  intro sh64 e ph sh32
  have h64 := rv64_ehdr_bytes_sound sh64
  have h32 := rv32_ehdr_bytes_sound e ph sh32
  exact ⟨h64.2.2.2.2.2.1, h32.2.2.2.2.2.1,
         h64.2.2.2.2.2.2.2.2.1, h32.2.2.2.2.2.2.2.2.1⟩

/-- Concrete executable witness for a 3-function WASI module (`helper_a`, `helper_b`, `zed_main`
    plus synthesized `_start`) with `biOff = 4` BigInt helper imports and `proc_exit` import. -/
def witnessMultiFnWasiPlan : WasmModulePlan :=
  { imports := [⟨"wasi_snapshot_preview1", "proc_exit", ⟨[.i32], []⟩⟩,
                ⟨"wasi_snapshot_preview1", "fd_write", ⟨[.i32, .i32, .i32, .i32], [.i32]⟩⟩]
    defined := [⟨"helper_a", ⟨[.i64], [.i64]⟩⟩,
                ⟨"helper_b", ⟨[.i64, .i64], [.i64]⟩⟩,
                ⟨"zed_main", ⟨[], [.i64]⟩⟩]
    biOff := 4
    hasWasiStart := true
    memPages := 2 }

/-- Theorem 41: Kernel-checked concrete witness confirming exact Wasm export table indices
    for a multi-function WASI module (`memory@0`, `helper_a@6`, `helper_b@7`, `zed_main@8`,
    `_start@9`). -/
theorem witness_multi_fn_wasi_exports_exact :
    emitDefinedExports (finalizeWasiFuncs witnessMultiFnWasiPlan)
      witnessMultiFnWasiPlan.imports.length witnessMultiFnWasiPlan.biOff =
    [ { name := "memory",   kind := .mem,  index := 0 },
      { name := "helper_a", kind := .func, index := 6 },
      { name := "helper_b", kind := .func, index := 7 },
      { name := "zed_main", kind := .func, index := 8 },
      { name := "_start",   kind := .func, index := 9 } ] := rfl

-- ============================================================================
-- Section 6: Kernel Trust Audit (#print axioms)
-- ============================================================================

#print axioms parseTarget_canonical_roundtrip
#print axioms parseTarget_objSlug_roundtrip
#print axioms parseTarget_canonical_idempotent
#print axioms wasm32_wasi_wasip1_canonical_equiv
#print axioms rv64_linux_aliases_canonical
#print axioms rv64_linux_distinct_from_mcu_rv32
#print axioms rv64_vs_rv32_elf_header_spec
#print axioms rv64_ehdr_bytes_sound
#print axioms rv32_ehdr_bytes_sound
#print axioms rv64_rv32_header_bytes_disjoint
#print axioms parseTarget_fail_closed_of_not_mem
#print axioms unknown_target_examples_rejected
#print axioms rv64_mcu_reloc_kinds_disjoint
#print axioms validateRv64Obj_implies_no_relax
#print axioms validateRv64Obj_implies_fns_aligned_in_bounds
#print axioms validateRv64Obj_rejects_unaligned_code
#print axioms validateRv64Obj_rejects_relax_reloc
#print axioms route_x64_rejects_rv64_mcu_wasi
#print axioms emitDefinedExports_always_exports_memory
#print axioms emitDefinedExports_exports_every_named_def
#print axioms emitDefinedExports_indices_in_bounds
#print axioms emitDefinedExports_func_indices_nodup
#print axioms finalizeWasiStart_command_exports_sound
#print axioms wasi_start_preserves_multi_fn_helper_exports
#print axioms wasip1_canonical_imports_verified
#print axioms wasip1_bad_imports_rejected
#print axioms neg_ctrl_missing_memory_or_start_invalid
#print axioms lowerOpForTarget_unknown_always_fails
#print axioms cross_target_op_isolation
#print axioms lowerOpsList_fail_closed_of_bad_mem
#print axioms lowerOpsList_ok_implies_all_supported
#print axioms compilePipeline_unknown_triple_fails_closed
#print axioms compilePipeline_unknown_op_fails_closed
#print axioms compilePipeline_rv64_emits_elf64_em243
#print axioms compilePipeline_mcu_rv32_emits_elf32_em243
#print axioms bug_b5_rv64_misrouted_to_mcu_impossible
#print axioms bug_b5_wasi_alias_divergence_impossible
#print axioms bug_b6_silent_nop_fallback_violates_fail_closed
#print axioms compilePipeline_wasi_emits_valid_command_exports
#print axioms codex_b5_b6_rv64_wasi_target_route_sound
#print axioms witness_multi_fn_wasi_exports_exact

end ZedVerify.CodexB5B6Rv64WasiTargetRouteSound
