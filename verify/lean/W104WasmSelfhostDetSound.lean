/-
  Zero-Trust Lean 4 Formal Verification (`w104_30_lean_wasm_selfhost_det`)
  Repository: ZedPL/zedc (`zedc.wasm` Deterministic LEB128 Section Encoding & Host-Only Gate)
  Module: verify/lean/W104WasmSelfhostDetSound.lean

  Formalizes and machine-checks that deterministic canonical LEB128 section encoding
  in `zedc.wasm` is injective and preserves host-only target rejection:
    1. Canonical unsigned LEB128 encoding (`encodeUleb128`) is total, non-empty,
       self-delimiting (prefix-free), and strictly injective via a streaming
       prefix decoder (`decodeUleb128Prefix`).
    2. Deterministic WebAssembly section framing (`id :: encodeUleb128 payload.length ++ payload`)
       and full module encoding (`\0asm` + version 1 + section stream) are prefix-free,
       round-trip exact, and strictly injective on both single sections and arbitrary
       section lists.
    3. The `zedc.wasm` host-only target gate (`zedcWasmHostGate`) accepts a target `t`
       iff `hostAllowsTarget .wasm32 t = true` (`wasm32Standalone` or `wasm32Wasi`),
       and fails closed with `eHostOnlyCompiler .wasm32 t` on all 15 foreign targets
       (hosted Linux/macOS/Windows, FPGA/HDL, GPU, and bare-metal MCU).
    4. End-to-end `zedc.wasm` compilation (`compileZedcWasm`) preserves host-only
       target rejection exactly, is byte-for-byte deterministic, recovers exact
       sections via `decodeWasmModule`, and is injective on `(FullTarget, ProgramIR)`
       under canonical `zabi.v1` target-tagged lowering.
    5. Negative-control theorems proving that non-canonical padded LEB128 breaks
       value-encoding injectivity, omitting LEB128 section lengths breaks section-stream
       injectivity, and bypassing the host gate breaks host-only confinement.

  Pure Lean 4 core + `Init` (zero imports, zero `sorry`, zero `admit`, zero `axiom`,
  zero `#eval`, zero `#exit`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/W104WasmSelfhostDetSound.lean
    bash scripts/check_lean_proofs.sh verify/lean/W104WasmSelfhostDetSound.lean
-/

namespace ZedVerify.W104WasmSelfhostDetSound

/-! ## Section 1: Canonical Unsigned LEB128 Encoding & Streaming Prefix Decoder -/

private theorem uint8_toNat_ofNat_lt {x : Nat} (hx : x < 256) :
    (UInt8.ofNat x).toNat = x := by
  have h : (UInt8.ofNat x).toNat = x % 256 := by
    simp [UInt8.toNat, UInt8.ofNat]
  rw [h, Nat.mod_eq_of_lt hx]

/-- Canonical minimal unsigned LEB128 encoding of a natural number `n`.
    Emits 7-bit chunks little-endian, setting bit 7 (`+ 128`) on every
    non-final continuation byte and clearing bit 7 on the terminal byte. -/
def encodeUleb128 (n : Nat) : List UInt8 :=
  if _h : n < 128 then
    [UInt8.ofNat n]
  else
    UInt8.ofNat ((n % 128) + 128) :: encodeUleb128 (n / 128)
termination_by n
decreasing_by omega

theorem encodeUleb128_lt {n : Nat} (h : n < 128) :
    encodeUleb128 n = [UInt8.ofNat n] := by
  rw [encodeUleb128]
  simp [h]

theorem encodeUleb128_ge {n : Nat} (h : ¬ n < 128) :
    encodeUleb128 n = UInt8.ofNat ((n % 128) + 128) :: encodeUleb128 (n / 128) := by
  rw [encodeUleb128]
  simp [h]

theorem encodeUleb128_nonempty (n : Nat) : encodeUleb128 n ≠ [] := by
  by_cases h : n < 128
  · rw [encodeUleb128_lt h]
    intro hnil
    cases hnil
  · rw [encodeUleb128_ge h]
    intro hnil
    cases hnil

/-- Streaming prefix decoder for unsigned LEB128.
    Consumes bytes until the first byte with MSB = 0 (`b.toNat < 128`),
    returning `(value, remainingBytes)` or `none` on truncated input. -/
def decodeUleb128Prefix : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then
      some (b.toNat, rest)
    else
      match decodeUleb128Prefix rest with
      | none => none
      | some (q, tail) => some ((b.toNat - 128) + 128 * q, tail)

/-- Exact streaming round-trip for canonical ULEB128 followed by an arbitrary suffix. -/
theorem decodeUleb128Prefix_encodeUleb128 (n : Nat) (rest : List UInt8) :
    decodeUleb128Prefix (encodeUleb128 n ++ rest) = some (n, rest) := by
  by_cases h : n < 128
  · rw [encodeUleb128_lt h]
    simp only [List.cons_append, List.nil_append, decodeUleb128Prefix]
    have hbyte : (UInt8.ofNat n).toNat = n := uint8_toNat_ofNat_lt (by omega)
    rw [hbyte]
    simp [h]
  · rw [encodeUleb128_ge h]
    simp only [List.cons_append, decodeUleb128Prefix]
    have hlt256 : (n % 128) + 128 < 256 := by omega
    have hbyte : (UInt8.ofNat ((n % 128) + 128)).toNat = (n % 128) + 128 :=
      uint8_toNat_ofNat_lt hlt256
    rw [hbyte]
    have hge : ¬ ((n % 128) + 128 < 128) := by omega
    simp only [hge, ↓reduceIte]
    have ih := decodeUleb128Prefix_encodeUleb128 (n / 128) rest
    rw [ih]
    dsimp only
    have harith : ((n % 128) + 128 - 128) + 128 * (n / 128) = n := by omega
    rw [harith]
termination_by n
decreasing_by omega

/-- Canonical ULEB128 is self-delimiting (prefix-free): equal concatenated
    streams imply equal encoded integers AND equal trailing suffixes. -/
theorem encodeUleb128_prefix_free {m n : Nat} {r1 r2 : List UInt8}
    (h : encodeUleb128 m ++ r1 = encodeUleb128 n ++ r2) :
    m = n ∧ r1 = r2 := by
  have hd := congrArg decodeUleb128Prefix h
  rw [decodeUleb128Prefix_encodeUleb128 m r1, decodeUleb128Prefix_encodeUleb128 n r2] at hd
  cases hd
  exact ⟨rfl, rfl⟩

/-- Strict injectivity of canonical unsigned LEB128 encoding. -/
theorem encodeUleb128_injective {m n : Nat}
    (h : encodeUleb128 m = encodeUleb128 n) : m = n := by
  have h' : encodeUleb128 m ++ [] = encodeUleb128 n ++ [] := by
    simp [h]
  exact (encodeUleb128_prefix_free h').1

/-- Determinism of canonical unsigned LEB128 encoding. -/
theorem encodeUleb128_deterministic {m n : Nat} (h : m = n) :
    encodeUleb128 m = encodeUleb128 n :=
  congrArg encodeUleb128 h

/-- Every non-terminal byte in `encodeUleb128 n` has continuation bit set (`≥ 128`),
    and the single terminal byte has continuation bit clear (`< 128`). -/
def isCanonicalUlebBytes : List UInt8 → Bool
  | [] => false
  | [b] => b.toNat < 128
  | b :: rest => (128 ≤ b.toNat) && isCanonicalUlebBytes rest

theorem encodeUleb128_isCanonical (n : Nat) :
    isCanonicalUlebBytes (encodeUleb128 n) = true := by
  by_cases h : n < 128
  · rw [encodeUleb128_lt h]
    simp only [isCanonicalUlebBytes]
    rw [uint8_toNat_ofNat_lt (by omega)]
    exact decide_eq_true h
  · rw [encodeUleb128_ge h]
    have hne := encodeUleb128_nonempty (n / 128)
    have ih := encodeUleb128_isCanonical (n / 128)
    cases hrest : encodeUleb128 (n / 128) with
    | nil => exact False.elim (hne hrest)
    | cons b2 bs =>
      rw [hrest] at ih
      simp only [isCanonicalUlebBytes, Bool.and_eq_true]
      refine ⟨?_, ih⟩
      rw [uint8_toNat_ofNat_lt (by omega)]
      exact decide_eq_true (by omega)
termination_by n
decreasing_by omega

/-! ## Section 2: Deterministic WASM Section & Module Encoding -/

/-- Standard WebAssembly binary header (`\0asm` magic + version 1 little-endian). -/
def wasmMagicVersion : List UInt8 :=
  [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

/-- WebAssembly binary format section identifiers (WASM Core Spec §5.5.2). -/
inductive WasmSectionId where
  | custom
  | typeSec
  | importSec
  | functionSec
  | tableSec
  | memorySec
  | globalSec
  | exportSec
  | startSec
  | elementSec
  | codeSec
  | dataSec
  | dataCountSec
  deriving DecidableEq, Repr

/-- Canonical single-byte wire identifier for each WebAssembly section. -/
def WasmSectionId.toByte : WasmSectionId → UInt8
  | .custom       => 0x00
  | .typeSec      => 0x01
  | .importSec    => 0x02
  | .functionSec  => 0x03
  | .tableSec     => 0x04
  | .memorySec    => 0x05
  | .globalSec    => 0x06
  | .exportSec    => 0x07
  | .startSec     => 0x08
  | .elementSec   => 0x09
  | .codeSec      => 0x0A
  | .dataSec      => 0x0B
  | .dataCountSec => 0x0C

/-- Inverse wire-byte decoder for WebAssembly section identifiers. -/
def WasmSectionId.ofByte? (b : UInt8) : Option WasmSectionId :=
  match b.toNat with
  | 0  => some .custom
  | 1  => some .typeSec
  | 2  => some .importSec
  | 3  => some .functionSec
  | 4  => some .tableSec
  | 5  => some .memorySec
  | 6  => some .globalSec
  | 7  => some .exportSec
  | 8  => some .startSec
  | 9  => some .elementSec
  | 10 => some .codeSec
  | 11 => some .dataSec
  | 12 => some .dataCountSec
  | _  => none

theorem WasmSectionId.ofByte?_toByte (s : WasmSectionId) :
    WasmSectionId.ofByte? s.toByte = some s := by
  cases s <;> rfl

theorem WasmSectionId.toByte_injective {s1 s2 : WasmSectionId}
    (h : s1.toByte = s2.toByte) : s1 = s2 := by
  have h' := congrArg WasmSectionId.ofByte? h
  rw [WasmSectionId.ofByte?_toByte, WasmSectionId.ofByte?_toByte] at h'
  cases h'
  rfl

/-- A structured WebAssembly binary section: section ID + payload bytes. -/
structure WasmSection where
  id : WasmSectionId
  payload : List UInt8
  deriving DecidableEq, Repr

/-- Deterministic LEB128 section framing:
    `section_id || encodeUleb128(payload.length) || payload`. -/
def encodeSection (sec : WasmSection) : List UInt8 :=
  sec.id.toByte :: (encodeUleb128 sec.payload.length ++ sec.payload)

/-- Exact-length byte splitter: returns `some (prefix, suffix)` iff `xs.length ≥ n`. -/
def splitExact : Nat → List UInt8 → Option (List UInt8 × List UInt8)
  | 0, xs => some ([], xs)
  | _ + 1, [] => none
  | n + 1, x :: xs =>
    match splitExact n xs with
    | none => none
    | some (pre, suf) => some (x :: pre, suf)

theorem splitExact_append (xs ys : List UInt8) :
    splitExact xs.length (xs ++ ys) = some (xs, ys) := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [List.length_cons, List.cons_append, splitExact, ih]

private theorem splitExact_length_le :
    ∀ (n : Nat) (xs pre suf : List UInt8),
      splitExact n xs = some (pre, suf) → suf.length ≤ xs.length
  | 0, xs, _, suf, h => by
    simp only [splitExact, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩
    exact Nat.le_refl _
  | _ + 1, [], _, _, h => by
    simp [splitExact] at h
  | n + 1, x :: xs, pre, suf, h => by
    simp only [splitExact] at h
    cases hs : splitExact n xs with
    | none => simp [hs] at h
    | some pair =>
      cases pair with
      | mk p s =>
        simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have ih := splitExact_length_le n xs p s hs
        simp only [List.length_cons]
        omega

private theorem decodeUleb128Prefix_length_le :
    ∀ (xs : List UInt8) (v : Nat) (tail : List UInt8),
      decodeUleb128Prefix xs = some (v, tail) → tail.length ≤ xs.length
  | [], _, _, h => by
    simp [decodeUleb128Prefix] at h
  | b :: bs, v, tail, h => by
    simp only [decodeUleb128Prefix] at h
    by_cases hb : b.toNat < 128
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      simp only [List.length_cons]
      omega
    · simp only [hb, ↓reduceIte] at h
      cases hd : decodeUleb128Prefix bs with
      | none => simp [hd] at h
      | some pair =>
        cases pair with
        | mk q t =>
          simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have ih := decodeUleb128Prefix_length_le bs q t hd
          simp only [List.length_cons]
          omega

/-- Streaming prefix decoder for a single LEB128-framed WASM section. -/
def decodeSectionPrefix : List UInt8 → Option (WasmSection × List UInt8)
  | [] => none
  | idByte :: rest =>
    match WasmSectionId.ofByte? idByte with
    | none => none
    | some secId =>
      match decodeUleb128Prefix rest with
      | none => none
      | some (len, afterLen) =>
        match splitExact len afterLen with
        | none => none
        | some (payload, tail) => some ({ id := secId, payload := payload }, tail)

/-- Exact streaming round-trip for a single LEB128-framed WASM section. -/
theorem decodeSectionPrefix_encodeSection (sec : WasmSection) (rest : List UInt8) :
    decodeSectionPrefix (encodeSection sec ++ rest) = some (sec, rest) := by
  cases sec with
  | mk secId payload =>
    simp only [encodeSection, List.cons_append, List.append_assoc, decodeSectionPrefix]
    rw [WasmSectionId.ofByte?_toByte]
    dsimp only
    rw [decodeUleb128Prefix_encodeUleb128 payload.length (payload ++ rest)]
    dsimp only
    rw [splitExact_append payload rest]

/-- Prefix-freeness of deterministic LEB128 section encoding. -/
theorem encodeSection_prefix_free {s1 s2 : WasmSection} {r1 r2 : List UInt8}
    (h : encodeSection s1 ++ r1 = encodeSection s2 ++ r2) :
    s1 = s2 ∧ r1 = r2 := by
  have hd := congrArg decodeSectionPrefix h
  rw [decodeSectionPrefix_encodeSection s1 r1, decodeSectionPrefix_encodeSection s2 r2] at hd
  cases hd
  exact ⟨rfl, rfl⟩

/-- Strict injectivity of single-section LEB128 encoding. -/
theorem encodeSection_injective {s1 s2 : WasmSection}
    (h : encodeSection s1 = encodeSection s2) : s1 = s2 := by
  have h' : encodeSection s1 ++ [] = encodeSection s2 ++ [] := by
    simp [h]
  exact (encodeSection_prefix_free h').1

/-- Concatenated deterministic LEB128 encoding of a section list. -/
def encodeSections : List WasmSection → List UInt8
  | [] => []
  | sec :: secs => encodeSection sec ++ encodeSections secs

/-- Full deterministic `zedc.wasm` binary module encoding:
    `\0asm` + version 1 + LEB128-framed section stream. -/
def encodeWasmModule (sections : List WasmSection) : List UInt8 :=
  wasmMagicVersion ++ encodeSections sections

private theorem decodeSectionPrefix_length_lt {bytes : List UInt8}
    {sec : WasmSection} {tail : List UInt8}
    (h : decodeSectionPrefix bytes = some (sec, tail)) :
    tail.length < bytes.length := by
  cases bytes with
  | nil => simp [decodeSectionPrefix] at h
  | cons idByte rest =>
    simp only [decodeSectionPrefix] at h
    cases hid : WasmSectionId.ofByte? idByte with
    | none => simp [hid] at h
    | some secId =>
      simp only [hid] at h
      cases hleb : decodeUleb128Prefix rest with
      | none => simp [hleb] at h
      | some p =>
        cases p with
        | mk len afterLen =>
          simp only [hleb] at h
          cases hsp : splitExact len afterLen with
          | none => simp [hsp] at h
          | some q =>
            cases q with
            | mk payload tl =>
              simp only [hsp, Option.some.injEq, Prod.mk.injEq] at h
              rcases h with ⟨_, rfl⟩
              have hle1 := splitExact_length_le len afterLen payload tl hsp
              have hle2 := decodeUleb128Prefix_length_le rest len afterLen hleb
              simp only [List.length_cons]
              omega

/-- Total terminating decoder for a stream of LEB128-framed WASM sections. -/
def decodeSections (bytes : List UInt8) : Option (List WasmSection) :=
  match bytes with
  | [] => some []
  | b :: bs =>
    match h : decodeSectionPrefix (b :: bs) with
    | none => none
    | some (sec, tail) =>
      have _hlt : tail.length < (b :: bs).length := decodeSectionPrefix_length_lt h
      match decodeSections tail with
      | none => none
      | some secs => some (sec :: secs)
termination_by bytes.length

theorem decodeSections_encodeSections (secs : List WasmSection) :
    decodeSections (encodeSections secs) = some secs := by
  induction secs with
  | nil =>
    rw [encodeSections, decodeSections]
  | cons sec rest ih =>
    simp only [encodeSections]
    have hpre := decodeSectionPrefix_encodeSection sec (encodeSections rest)
    cases hcons : encodeSection sec ++ encodeSections rest with
    | nil =>
      simp only [encodeSection, List.cons_append] at hcons
      cases hcons
    | cons b bs =>
      rw [hcons] at hpre
      rw [decodeSections]
      dsimp only
      split
      · rename_i hnone
        rw [hpre] at hnone
        cases hnone
      · rename_i sec' tail' hsome
        rw [hpre] at hsome
        cases hsome
        rw [ih]

/-- Strict injectivity of multi-section LEB128 stream encoding. -/
theorem encodeSections_injective {xs ys : List WasmSection}
    (h : encodeSections xs = encodeSections ys) : xs = ys := by
  have hd := congrArg decodeSections h
  rw [decodeSections_encodeSections xs, decodeSections_encodeSections ys] at hd
  cases hd
  rfl

/-- Strip an exact byte prefix if present. -/
def stripPrefixBytes : List UInt8 → List UInt8 → Option (List UInt8)
  | [], ys => some ys
  | _ :: _, [] => none
  | x :: xs, y :: ys =>
    if x == y then stripPrefixBytes xs ys else none

theorem stripPrefixBytes_append (pre rest : List UInt8) :
    stripPrefixBytes pre (pre ++ rest) = some rest := by
  induction pre with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append, stripPrefixBytes, beq_self_eq_true, ↓reduceIte, ih]

/-- Full WebAssembly binary module decoder checking `\0asm` + version 1
    and decoding every LEB128-framed section through EOF. -/
def decodeWasmModule (bytes : List UInt8) : Option (List WasmSection) :=
  match stripPrefixBytes wasmMagicVersion bytes with
  | none => none
  | some body => decodeSections body

/-- Exact round-trip recovery of a full `zedc.wasm` encoded module. -/
theorem decodeWasmModule_encodeWasmModule (secs : List WasmSection) :
    decodeWasmModule (encodeWasmModule secs) = some secs := by
  simp only [decodeWasmModule, encodeWasmModule]
  rw [stripPrefixBytes_append wasmMagicVersion (encodeSections secs)]
  exact decodeSections_encodeSections secs

/-- Strict injectivity of deterministic full-module LEB128 encoding. -/
theorem encodeWasmModule_injective {xs ys : List WasmSection}
    (h : encodeWasmModule xs = encodeWasmModule ys) : xs = ys := by
  have hd := congrArg decodeWasmModule h
  rw [decodeWasmModule_encodeWasmModule xs, decodeWasmModule_encodeWasmModule ys] at hd
  cases hd
  rfl

/-! ## Section 3: `zedc.wasm` Host-Only Target Gate -/

/-- Static host compiler profile baked into a `zedc` binary or `zedc.wasm` module
    (`zed/selfhost/zedc_full/host_only_dispatch.zed`). -/
inductive HostProfile where
  | x86_64Linux
  | aarch64Linux
  | aarch64Macos
  | x86_64Macos
  | x86_64Windows
  | aarch64Windows
  | wasm32
  deriving DecidableEq, Repr

/-- Complete compilation target matrix (`zed/selfhost/zedc_full/target_types.zed`). -/
inductive FullTarget where
  | x64LinuxElf
  | arm64LinuxElf
  | riscv64LinuxElf
  | x64MacosMacho
  | arm64MacosMacho
  | x64WindowsPe
  | arm64WindowsPe
  | wasm32Wasi
  | wasm32Standalone
  | fpgaKintex7
  | hdlSystemVerilog
  | hdlFirrtl
  | gpuCuda
  | gpuSpirv
  | mcuCortexM0
  | mcuCortexM4NoFpu
  | mcuRv32imac
  deriving DecidableEq, Repr

/-- Emission mode accepted by `zedc.wasm` (`zed/lib/dynlib_v2/wasm_selfhost_compiler_abi.zed`). -/
inductive WasmEmitMode where
  | standalone
  | wasiP1
  deriving DecidableEq, Repr

/-- Fail-closed host-only confinement error (`E_HOST_ONLY_COMPILER`). -/
inductive HostGateErr where
  | eHostOnlyCompiler (host : HostProfile) (requested : FullTarget)
  deriving DecidableEq, Repr

/-- Predicate characterizing `wasm32` compilation targets. -/
def isWasm32Target : FullTarget → Bool
  | .wasm32Wasi | .wasm32Standalone => true
  | _ => false

/-- Maps each hosted target to its unique `HostProfile`; cross-only targets map to `none`. -/
def targetHostProfile? : FullTarget → Option HostProfile
  | .x64LinuxElf      => some .x86_64Linux
  | .arm64LinuxElf    => some .aarch64Linux
  | .x64MacosMacho    => some .x86_64Macos
  | .arm64MacosMacho  => some .aarch64Macos
  | .x64WindowsPe     => some .x86_64Windows
  | .arm64WindowsPe   => some .aarch64Windows
  | .wasm32Wasi       => some .wasm32
  | .wasm32Standalone => some .wasm32
  | .riscv64LinuxElf  => none
  | .fpgaKintex7      => none
  | .hdlSystemVerilog => none
  | .hdlFirrtl        => none
  | .gpuCuda          => none
  | .gpuSpirv         => none
  | .mcuCortexM0      => none
  | .mcuCortexM4NoFpu => none
  | .mcuRv32imac      => none

/-- Host-only acceptance predicate for any `zedc` build with baked profile `h`. -/
def hostAllowsTarget (h : HostProfile) (t : FullTarget) : Bool :=
  targetHostProfile? t == some h

/-- Static host-only target gate executed by `zedc.wasm` before WASM emission. -/
def zedcWasmHostGate (t : FullTarget) : Except HostGateErr WasmEmitMode :=
  match t with
  | .wasm32Standalone => .ok .standalone
  | .wasm32Wasi       => .ok .wasiP1
  | other             => .error (.eHostOnlyCompiler .wasm32 other)

theorem hostAllowsTarget_wasm32_eq_isWasm32 (t : FullTarget) :
    hostAllowsTarget .wasm32 t = isWasm32Target t := by
  cases t <;> rfl

theorem zedcWasmHostGate_ok_iff (t : FullTarget) :
    (∃ m, zedcWasmHostGate t = .ok m) ↔ hostAllowsTarget .wasm32 t = true := by
  cases t <;> simp [zedcWasmHostGate, hostAllowsTarget, targetHostProfile?]

theorem zedcWasmHostGate_err_iff (t : FullTarget) :
    zedcWasmHostGate t = .error (.eHostOnlyCompiler .wasm32 t) ↔
      hostAllowsTarget .wasm32 t = false := by
  cases t <;> simp [zedcWasmHostGate, hostAllowsTarget, targetHostProfile?]

theorem zedcWasmHostGate_injective_on_ok {t1 t2 : FullTarget} {m : WasmEmitMode}
    (h1 : zedcWasmHostGate t1 = .ok m)
    (h2 : zedcWasmHostGate t2 = .ok m) : t1 = t2 := by
  cases t1 <;> cases t2 <;> simp [zedcWasmHostGate] at h1 h2
  · rfl
  · rw [← h1] at h2
    cases h2
  · rw [← h1] at h2
    cases h2
  · rfl

/-! ## Section 4: End-to-End `zedc.wasm` Compilation Soundness & Target-Rejection Preservation -/

/-- Minimal deterministic IR payload lowered by `zedc.wasm` into WASM sections. -/
structure ProgramIR where
  exportNameBytes : List UInt8
  codeBodyBytes : List UInt8
  deriving DecidableEq, Repr

/-- Canonical `zabi.v1` target-mode tag byte distinguishing `standalone` vs `wasiP1`. -/
def WasmEmitMode.tagByte : WasmEmitMode → UInt8
  | .standalone => 0x01
  | .wasiP1     => 0x02

theorem WasmEmitMode.tagByte_injective {m1 m2 : WasmEmitMode}
    (h : m1.tagByte = m2.tagByte) : m1 = m2 := by
  cases m1 <;> cases m2 <;> simp [WasmEmitMode.tagByte] at h ⊢

/-- Canonical `zabi.v1` custom section name bytes (`"zabi.v1"`). -/
def zabiV1TagPrefix : List UInt8 :=
  [0x7A, 0x61, 0x62, 0x69, 0x2E, 0x76, 0x31]

/-- Canonical deterministic lowering from `(WasmEmitMode, ProgramIR)` to a
    3-section WASM module:
      1. `.exportSec` carrying `exportNameBytes`
      2. `.codeSec` carrying `codeBodyBytes`
      3. `.custom` carrying `"zabi.v1"` + `mode.tagByte` -/
def canonicalLower (mode : WasmEmitMode) (prog : ProgramIR) : List WasmSection :=
  [ { id := .exportSec, payload := prog.exportNameBytes }
  , { id := .codeSec,   payload := prog.codeBodyBytes }
  , { id := .custom,    payload := zabiV1TagPrefix ++ [mode.tagByte] }
  ]

theorem canonicalLower_injective {m1 m2 : WasmEmitMode} {p1 p2 : ProgramIR}
    (h : canonicalLower m1 p1 = canonicalLower m2 p2) :
    m1 = m2 ∧ p1 = p2 := by
  cases p1 with
  | mk e1 c1 =>
    cases p2 with
    | mk e2 c2 =>
      simp only [canonicalLower, List.cons.injEq, WasmSection.mk.injEq, true_and, and_true] at h
      rcases h with ⟨he, hc, htag⟩
      have htag' : [m1.tagByte] = [m2.tagByte] := List.append_cancel_left htag
      simp only [List.cons.injEq, and_true] at htag'
      exact ⟨WasmEmitMode.tagByte_injective htag', by rw [he, hc]⟩

/-- Full `zedc.wasm` compilation pipeline:
    1. Enforce static host-only target gate (`zedcWasmHostGate`).
    2. Lower IR to deterministic section list (`lower mode prog`).
    3. Encode sections with deterministic canonical LEB128 (`encodeWasmModule`). -/
def compileZedcWasm (lower : WasmEmitMode → ProgramIR → List WasmSection)
    (t : FullTarget) (prog : ProgramIR) : Except HostGateErr (List UInt8) :=
  match zedcWasmHostGate t with
  | .error e => .error e
  | .ok mode => .ok (encodeWasmModule (lower mode prog))

/-- **Main Theorem 1 (Preservation of Host-Only Target Rejection)**:
    For ANY section lowering `lower` and ANY program `prog`, `compileZedcWasm`
    fails closed with `eHostOnlyCompiler .wasm32 t` if and only if
    `hostAllowsTarget .wasm32 t = false`. Deterministic LEB128 section encoding
    never bypasses, weakens, or alters host-only target rejection. -/
theorem compileZedcWasm_preserves_host_only_rejection
    (lower : WasmEmitMode → ProgramIR → List WasmSection)
    (t : FullTarget) (prog : ProgramIR) :
    compileZedcWasm lower t prog = .error (.eHostOnlyCompiler .wasm32 t) ↔
      hostAllowsTarget .wasm32 t = false := by
  unfold compileZedcWasm
  cases hgate : zedcWasmHostGate t with
  | error e =>
    have herr : hostAllowsTarget .wasm32 t = false := by
      cases t <;> simp [zedcWasmHostGate, hostAllowsTarget, targetHostProfile?] at hgate ⊢
    have heq : e = .eHostOnlyCompiler .wasm32 t := by
      cases t <;> simp [zedcWasmHostGate] at hgate <;> exact hgate.symm
    subst heq
    simp [herr]
  | ok mode =>
    have hallow : hostAllowsTarget .wasm32 t = true :=
      (zedcWasmHostGate_ok_iff t).mp ⟨mode, hgate⟩
    simp [hallow]

/-- **Main Theorem 2 (Exact Acceptance Characterization)**:
    `compileZedcWasm` produces a `.wasm` byte stream iff `t` is a `wasm32` target
    (`wasm32Standalone` or `wasm32Wasi`). -/
theorem compileZedcWasm_ok_iff
    (lower : WasmEmitMode → ProgramIR → List WasmSection)
    (t : FullTarget) (prog : ProgramIR) :
    (∃ bytes, compileZedcWasm lower t prog = .ok bytes) ↔
      isWasm32Target t = true := by
  rw [← hostAllowsTarget_wasm32_eq_isWasm32]
  unfold compileZedcWasm
  cases hgate : zedcWasmHostGate t with
  | error e =>
    have hfalse : hostAllowsTarget .wasm32 t = false := by
      cases t <;> simp [zedcWasmHostGate, hostAllowsTarget, targetHostProfile?] at hgate ⊢
    simp [hfalse]
  | ok mode =>
    have htrue : hostAllowsTarget .wasm32 t = true :=
      (zedcWasmHostGate_ok_iff t).mp ⟨mode, hgate⟩
    simp [htrue]

/-- **Main Theorem 3 (Section-Level Injectivity Through `compileZedcWasm`)**:
    Whenever two accepted `zedc.wasm` compilations emit identical `.wasm` bytes,
    both targets are `wasm32` targets and their lowered section lists are identical. -/
theorem compileZedcWasm_section_injective
    (lower : WasmEmitMode → ProgramIR → List WasmSection)
    {t1 t2 : FullTarget} {p1 p2 : ProgramIR} {m1 m2 : WasmEmitMode} {bytes : List UInt8}
    (hg1 : zedcWasmHostGate t1 = .ok m1)
    (hg2 : zedcWasmHostGate t2 = .ok m2)
    (hc1 : compileZedcWasm lower t1 p1 = .ok bytes)
    (hc2 : compileZedcWasm lower t2 p2 = .ok bytes) :
    isWasm32Target t1 = true ∧ isWasm32Target t2 = true ∧
      lower m1 p1 = lower m2 p2 := by
  have ht1 : isWasm32Target t1 = true := by
    rw [← hostAllowsTarget_wasm32_eq_isWasm32]
    exact (zedcWasmHostGate_ok_iff t1).mp ⟨m1, hg1⟩
  have ht2 : isWasm32Target t2 = true := by
    rw [← hostAllowsTarget_wasm32_eq_isWasm32]
    exact (zedcWasmHostGate_ok_iff t2).mp ⟨m2, hg2⟩
  simp only [compileZedcWasm, hg1, Except.ok.injEq] at hc1
  simp only [compileZedcWasm, hg2, Except.ok.injEq] at hc2
  have heq : encodeWasmModule (lower m1 p1) = encodeWasmModule (lower m2 p2) :=
    hc1.trans hc2.symm
  exact ⟨ht1, ht2, encodeWasmModule_injective heq⟩

/-- **Main Theorem 4 (End-to-End Injectivity for Canonical `zedc.wasm` Compilation)**:
    Under `canonicalLower`, equal successful `.wasm` outputs uniquely determine
    BOTH the compilation target `t` (`wasm32Standalone` vs `wasm32Wasi`) AND the
    input `ProgramIR`. -/
theorem compileZedcWasm_canonical_injective
    {t1 t2 : FullTarget} {p1 p2 : ProgramIR} {bytes : List UInt8}
    (hc1 : compileZedcWasm canonicalLower t1 p1 = .ok bytes)
    (hc2 : compileZedcWasm canonicalLower t2 p2 = .ok bytes) :
    t1 = t2 ∧ p1 = p2 := by
  unfold compileZedcWasm at hc1 hc2
  cases hg1 : zedcWasmHostGate t1 with
  | error e => simp [hg1] at hc1
  | ok m1 =>
    cases hg2 : zedcWasmHostGate t2 with
    | error e => simp [hg2] at hc2
    | ok m2 =>
      simp only [hg1, Except.ok.injEq] at hc1
      simp only [hg2, Except.ok.injEq] at hc2
      have hsecs : canonicalLower m1 p1 = canonicalLower m2 p2 :=
        encodeWasmModule_injective (hc1.trans hc2.symm)
      have ⟨hm, hp⟩ := canonicalLower_injective hsecs
      subst hm
      exact ⟨zedcWasmHostGate_injective_on_ok hg1 hg2, hp⟩

/-- **Main Theorem 5 (Deterministic Reproducibility & Exact Decode Round-Trip)**:
    Any successful `zedc.wasm` compilation is deterministic and its encoded bytes
    decode back to the exact lowered section list. -/
theorem compileZedcWasm_roundtrip
    (lower : WasmEmitMode → ProgramIR → List WasmSection)
    {t : FullTarget} {m : WasmEmitMode} {prog : ProgramIR} {bytes : List UInt8}
    (hg : zedcWasmHostGate t = .ok m)
    (hc : compileZedcWasm lower t prog = .ok bytes) :
    decodeWasmModule bytes = some (lower m prog) := by
  simp only [compileZedcWasm, hg, Except.ok.injEq] at hc
  rw [← hc]
  exact decodeWasmModule_encodeWasmModule (lower m prog)

/-- Exhaustive foreign-target rejection witness across all 15 non-WASM targets. -/
theorem compileZedcWasm_rejects_all_15_foreign_targets
    (lower : WasmEmitMode → ProgramIR → List WasmSection) (prog : ProgramIR) :
    compileZedcWasm lower .x64LinuxElf prog = .error (.eHostOnlyCompiler .wasm32 .x64LinuxElf) ∧
    compileZedcWasm lower .arm64LinuxElf prog = .error (.eHostOnlyCompiler .wasm32 .arm64LinuxElf) ∧
    compileZedcWasm lower .riscv64LinuxElf prog = .error (.eHostOnlyCompiler .wasm32 .riscv64LinuxElf) ∧
    compileZedcWasm lower .x64MacosMacho prog = .error (.eHostOnlyCompiler .wasm32 .x64MacosMacho) ∧
    compileZedcWasm lower .arm64MacosMacho prog = .error (.eHostOnlyCompiler .wasm32 .arm64MacosMacho) ∧
    compileZedcWasm lower .x64WindowsPe prog = .error (.eHostOnlyCompiler .wasm32 .x64WindowsPe) ∧
    compileZedcWasm lower .arm64WindowsPe prog = .error (.eHostOnlyCompiler .wasm32 .arm64WindowsPe) ∧
    compileZedcWasm lower .fpgaKintex7 prog = .error (.eHostOnlyCompiler .wasm32 .fpgaKintex7) ∧
    compileZedcWasm lower .hdlSystemVerilog prog = .error (.eHostOnlyCompiler .wasm32 .hdlSystemVerilog) ∧
    compileZedcWasm lower .hdlFirrtl prog = .error (.eHostOnlyCompiler .wasm32 .hdlFirrtl) ∧
    compileZedcWasm lower .gpuCuda prog = .error (.eHostOnlyCompiler .wasm32 .gpuCuda) ∧
    compileZedcWasm lower .gpuSpirv prog = .error (.eHostOnlyCompiler .wasm32 .gpuSpirv) ∧
    compileZedcWasm lower .mcuCortexM0 prog = .error (.eHostOnlyCompiler .wasm32 .mcuCortexM0) ∧
    compileZedcWasm lower .mcuCortexM4NoFpu prog = .error (.eHostOnlyCompiler .wasm32 .mcuCortexM4NoFpu) ∧
    compileZedcWasm lower .mcuRv32imac prog = .error (.eHostOnlyCompiler .wasm32 .mcuRv32imac) := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## Section 5: Negative Controls (Necessity of Canonical LEB128, Framing, and Host Gate) -/

/-- Negative control 1: Non-canonical (overlong zero-padded) LEB128 breaks uniqueness
    of representation (`[0x00]` and `[0x80, 0x00]` are distinct byte sequences that
    both decode to `0`, whereas `encodeUleb128 0 = [0x00]` is unique). -/
theorem negative_control_noncanonical_leb128_collides :
    ([0x00] : List UInt8) ≠ [0x80, 0x00] ∧
    decodeUleb128Prefix [0x00] = some (0, []) ∧
    decodeUleb128Prefix [0x80, 0x00] = some (0, []) ∧
    encodeUleb128 0 = [0x00] := by
  refine ⟨?_, rfl, rfl, encodeUleb128_lt (by omega)⟩
  intro h
  cases h

/-- Negative control 2: Omitting LEB128 section length framing breaks injectivity
    of section lists (two distinct section lists serialize to identical bytes). -/
def encodeSectionsUnframed : List WasmSection → List UInt8
  | [] => []
  | sec :: secs => sec.id.toByte :: (sec.payload ++ encodeSectionsUnframed secs)

theorem negative_control_unframed_sections_not_injective :
    let s1 : List WasmSection := [ { id := .custom, payload := [0x01] } ]
    let s2 : List WasmSection :=
      [ { id := .custom, payload := [] }, { id := .typeSec, payload := [] } ]
    s1 ≠ s2 ∧ encodeSectionsUnframed s1 = encodeSectionsUnframed s2 := by
  refine ⟨?_, rfl⟩
  intro h
  cases h

/-- Negative control 3: Bypassing the host-only target gate breaks confinement by
    emitting `.ok` WASM bytes for a foreign `.x64LinuxElf` target. -/
def compileZedcWasmUngated (lower : WasmEmitMode → ProgramIR → List WasmSection)
    (_t : FullTarget) (prog : ProgramIR) : Except HostGateErr (List UInt8) :=
  .ok (encodeWasmModule (lower .standalone prog))

theorem negative_control_ungated_compiler_violates_host_confinement
    (prog : ProgramIR) :
    hostAllowsTarget .wasm32 .x64LinuxElf = false ∧
    ∃ bytes, compileZedcWasmUngated canonicalLower .x64LinuxElf prog = .ok bytes := by
  exact ⟨rfl, ⟨encodeWasmModule (canonicalLower .standalone prog), rfl⟩⟩

end ZedVerify.W104WasmSelfhostDetSound
