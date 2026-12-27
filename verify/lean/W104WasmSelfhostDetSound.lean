/-!
# `zedc.wasm` Deterministic LEB128 Section Encoding, ABI & `#wasm32` CLI Soundness
Standalone zero-trust Lean 4 formalization (`w104_30_lean_wasm_selfhost_det`):
1. Canonical unsigned LEB128 encoding (`encodeUleb128`), streaming prefix decoder,
   prefix-freeness, and injectivity (`encodeUleb128_injective`).
2. Deterministic WebAssembly section framing and full `\0asm` v1 module encoding:
   exact round-trip (`decodeWasmModule_encodeWasmModule`) and injectivity
   (`encodeWasmModule_injective`).
3. Separation of responsibilities in `ZedPL/zedc`:
   - Linear-memory WASM32 ABI (`docs/site/wasm/zedc_wasm_host.zed`, `zedc_compile`):
     parameterized solely by `wasi : Bool` (zero CLI parsing, zero target-slug dispatch).
   - Host-only `#wasm32` CLI option rules (`zed/selfhost/zedc_full/host_only_dispatch.zed`):
     accepts `--standalone`, `--wasi`, `--emit-wat`, `--version`, `--help`, `--json`,
     `--dot-assign`; rejects conflicting `--standalone` + `--wasi` with exit code `2`;
     rejects cross-only flags `--target`, `--backend-dir`, `--list-backends`, `--part`,
     `--emit` with exit code `2`.
4. End-to-end `compileZedcWasm` round-trip, determinism, canonical injectivity, and
   standalone-vs-WASI separation.
-/

namespace ZedVerify.W104WasmSelfhostDetSound

/-! ## Section 1: Canonical Unsigned LEB128 Encoding & Streaming Prefix Decoder -/

private theorem uint8_toNat_ofNat_lt {x : Nat} (hx : x < 256) :
    (UInt8.ofNat x).toNat = x := by
  have h : (UInt8.ofNat x).toNat = x % 256 := by simp [UInt8.toNat, UInt8.ofNat]
  rw [h, Nat.mod_eq_of_lt hx]

def encodeUleb128 (n : Nat) : List UInt8 :=
  if _h : n < 128 then [UInt8.ofNat n]
  else UInt8.ofNat ((n % 128) + 128) :: encodeUleb128 (n / 128)
termination_by n
decreasing_by omega

theorem encodeUleb128_lt {n : Nat} (h : n < 128) : encodeUleb128 n = [UInt8.ofNat n] := by
  rw [encodeUleb128]; simp [h]

theorem encodeUleb128_ge {n : Nat} (h : ¬ n < 128) :
    encodeUleb128 n = UInt8.ofNat ((n % 128) + 128) :: encodeUleb128 (n / 128) := by
  rw [encodeUleb128]; simp [h]

def decodeUleb128Prefix : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: rest =>
    if b.toNat < 128 then some (b.toNat, rest)
    else match decodeUleb128Prefix rest with
      | none => none
      | some (q, tail) => some ((b.toNat - 128) + 128 * q, tail)

theorem decodeUleb128Prefix_encodeUleb128 (n : Nat) (rest : List UInt8) :
    decodeUleb128Prefix (encodeUleb128 n ++ rest) = some (n, rest) := by
  by_cases h : n < 128
  · rw [encodeUleb128_lt h]; simp only [List.cons_append, List.nil_append, decodeUleb128Prefix]
    rw [uint8_toNat_ofNat_lt (by omega)]; simp [h]
  · rw [encodeUleb128_ge h]; simp only [List.cons_append, decodeUleb128Prefix]
    rw [uint8_toNat_ofNat_lt (by omega)]
    have hge : ¬ ((n % 128) + 128 < 128) := by omega
    simp only [hge, ↓reduceIte, decodeUleb128Prefix_encodeUleb128 (n / 128) rest]
    have harith : ((n % 128) + 128 - 128) + 128 * (n / 128) = n := by omega
    rw [harith]
termination_by n
decreasing_by omega

theorem encodeUleb128_prefix_free {m n : Nat} {r1 r2 : List UInt8}
    (h : encodeUleb128 m ++ r1 = encodeUleb128 n ++ r2) : m = n ∧ r1 = r2 := by
  have hd := congrArg decodeUleb128Prefix h
  rw [decodeUleb128Prefix_encodeUleb128 m r1, decodeUleb128Prefix_encodeUleb128 n r2] at hd
  cases hd; exact ⟨rfl, rfl⟩

theorem encodeUleb128_injective {m n : Nat} (h : encodeUleb128 m = encodeUleb128 n) : m = n := by
  have h' : encodeUleb128 m ++ [] = encodeUleb128 n ++ [] := by simp [h]
  exact (encodeUleb128_prefix_free h').1

/-! ## Section 2: Deterministic WASM Section & Full Module Encoding -/

def wasmMagicVersion : List UInt8 := [0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00]

inductive WasmSectionId where
  | custom | typeSec | importSec | functionSec | tableSec | memorySec
  | globalSec | exportSec | startSec | elementSec | codeSec | dataSec | dataCountSec
  deriving DecidableEq, Repr

def WasmSectionId.toByte : WasmSectionId → UInt8
  | .custom => 0x00 | .typeSec => 0x01 | .importSec => 0x02 | .functionSec => 0x03
  | .tableSec => 0x04 | .memorySec => 0x05 | .globalSec => 0x06 | .exportSec => 0x07
  | .startSec => 0x08 | .elementSec => 0x09 | .codeSec => 0x0A | .dataSec => 0x0B
  | .dataCountSec => 0x0C

def WasmSectionId.ofByte? (b : UInt8) : Option WasmSectionId :=
  match b.toNat with
  | 0 => some .custom | 1 => some .typeSec | 2 => some .importSec | 3 => some .functionSec
  | 4 => some .tableSec | 5 => some .memorySec | 6 => some .globalSec | 7 => some .exportSec
  | 8 => some .startSec | 9 => some .elementSec | 10 => some .codeSec | 11 => some .dataSec
  | 12 => some .dataCountSec | _ => none

theorem WasmSectionId.ofByte?_toByte (s : WasmSectionId) :
    WasmSectionId.ofByte? s.toByte = some s := by cases s <;> rfl

structure WasmSection where
  id : WasmSectionId
  payload : List UInt8
  deriving DecidableEq, Repr

def encodeSection (sec : WasmSection) : List UInt8 :=
  sec.id.toByte :: (encodeUleb128 sec.payload.length ++ sec.payload)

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
  | cons x rest ih => simp only [List.length_cons, List.cons_append, splitExact, ih]

private theorem splitExact_length_le :
    ∀ (n : Nat) (xs pre suf : List UInt8),
      splitExact n xs = some (pre, suf) → suf.length ≤ xs.length
  | 0, xs, _, suf, h => by
    simp only [splitExact, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨_, rfl⟩; exact Nat.le_refl _
  | _ + 1, [], _, _, h => by simp [splitExact] at h
  | n + 1, x :: xs, pre, suf, h => by
    simp only [splitExact] at h
    cases hs : splitExact n xs with
    | none => simp [hs] at h
    | some pair =>
      rcases pair with ⟨p, s⟩
      simp only [hs, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩
      have ih := splitExact_length_le n xs p s hs
      simp only [List.length_cons]; omega

private theorem decodeUleb128Prefix_length_le :
    ∀ (xs : List UInt8) (v : Nat) (tail : List UInt8),
      decodeUleb128Prefix xs = some (v, tail) → tail.length ≤ xs.length
  | [], _, _, h => by simp [decodeUleb128Prefix] at h
  | b :: bs, v, tail, h => by
    simp only [decodeUleb128Prefix] at h
    by_cases hb : b.toNat < 128
    · simp only [hb, ↓reduceIte, Option.some.injEq, Prod.mk.injEq] at h
      rcases h with ⟨_, rfl⟩; simp only [List.length_cons]; omega
    · simp only [hb, ↓reduceIte] at h
      cases hd : decodeUleb128Prefix bs with
      | none => simp [hd] at h
      | some pair =>
        rcases pair with ⟨q, t⟩
        simp only [hd, Option.some.injEq, Prod.mk.injEq] at h
        rcases h with ⟨_, rfl⟩
        have ih := decodeUleb128Prefix_length_le bs q t hd
        simp only [List.length_cons]; omega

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

theorem decodeSectionPrefix_encodeSection (sec : WasmSection) (rest : List UInt8) :
    decodeSectionPrefix (encodeSection sec ++ rest) = some (sec, rest) := by
  rcases sec with ⟨secId, payload⟩
  simp only [encodeSection, List.cons_append, List.append_assoc, decodeSectionPrefix]
  rw [WasmSectionId.ofByte?_toByte]; dsimp only
  rw [decodeUleb128Prefix_encodeUleb128 payload.length (payload ++ rest)]; dsimp only
  rw [splitExact_append payload rest]

def encodeSections : List WasmSection → List UInt8
  | [] => []
  | sec :: secs => encodeSection sec ++ encodeSections secs

def encodeWasmModule (sections : List WasmSection) : List UInt8 :=
  wasmMagicVersion ++ encodeSections sections

private theorem decodeSectionPrefix_length_lt {bytes : List UInt8}
    {sec : WasmSection} {tail : List UInt8}
    (h : decodeSectionPrefix bytes = some (sec, tail)) : tail.length < bytes.length := by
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
        rcases p with ⟨len, afterLen⟩; simp only [hleb] at h
        cases hsp : splitExact len afterLen with
        | none => simp [hsp] at h
        | some q =>
          rcases q with ⟨payload, tl⟩
          simp only [hsp, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨_, rfl⟩
          have hle1 := splitExact_length_le len afterLen payload tl hsp
          have hle2 := decodeUleb128Prefix_length_le rest len afterLen hleb
          simp only [List.length_cons]; omega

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
  | nil => rw [encodeSections, decodeSections]
  | cons sec rest ih =>
    simp only [encodeSections]
    have hpre := decodeSectionPrefix_encodeSection sec (encodeSections rest)
    cases hcons : encodeSection sec ++ encodeSections rest with
    | nil => simp only [encodeSection, List.cons_append] at hcons; cases hcons
    | cons b bs =>
      rw [hcons] at hpre; rw [decodeSections]; dsimp only
      split
      · rename_i hnone; rw [hpre] at hnone; cases hnone
      · rename_i sec' tail' hsome; rw [hpre] at hsome; cases hsome; rw [ih]

def stripPrefixBytes : List UInt8 → List UInt8 → Option (List UInt8)
  | [], ys => some ys
  | _ :: _, [] => none
  | x :: xs, y :: ys => if x == y then stripPrefixBytes xs ys else none

theorem stripPrefixBytes_append (pre rest : List UInt8) :
    stripPrefixBytes pre (pre ++ rest) = some rest := by
  induction pre with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, stripPrefixBytes, beq_self_eq_true, ↓reduceIte, ih]

def decodeWasmModule (bytes : List UInt8) : Option (List WasmSection) :=
  match stripPrefixBytes wasmMagicVersion bytes with
  | none => none
  | some body => decodeSections body

theorem decodeWasmModule_encodeWasmModule (secs : List WasmSection) :
    decodeWasmModule (encodeWasmModule secs) = some secs := by
  simp only [decodeWasmModule, encodeWasmModule]
  rw [stripPrefixBytes_append wasmMagicVersion (encodeSections secs)]
  exact decodeSections_encodeSections secs

theorem encodeWasmModule_injective {xs ys : List WasmSection}
    (h : encodeWasmModule xs = encodeWasmModule ys) : xs = ys := by
  have hd := congrArg decodeWasmModule h
  rw [decodeWasmModule_encodeWasmModule xs, decodeWasmModule_encodeWasmModule ys] at hd
  cases hd; rfl

/-! ## Section 3: Linear-Memory ABI (`zedc_wasm_host.zed`) vs `#wasm32` CLI (`host_only_dispatch.zed`) -/

inductive WasmEmitMode where
  | standalone | wasiP1
  deriving DecidableEq, Repr

/-- Maps the linear-memory `wasi_mode != 0` flag in `docs/site/wasm/zedc_wasm_host.zed`. -/
def wasmModeOfBool (wasi : Bool) : WasmEmitMode := if wasi then .wasiP1 else .standalone

inductive BackendUnit where
  | beX64 | beArm64 | beRiscv64 | beWasm
  | beKintex7 | bePtx | beSpirv | beMcu
  | dynlibLoader | zediRepl | zedshShell
  deriving DecidableEq, Repr

def zedcWasmLinkedUnits : List BackendUnit := [.beWasm]

theorem zedcWasm_links_only_wasm_backend (u : BackendUnit) :
    u ∈ zedcWasmLinkedUnits ↔ u = .beWasm := by simp [zedcWasmLinkedUnits]

/-- `#wasm32` host CLI option universe modeled from `zed/selfhost/zedc_full/host_only_dispatch.zed`
    (lines 322–341, 376–381, 429–435). Note: `docs/site/wasm/zedc_wasm_host.zed` has no CLI parser. -/
inductive WasmHostCliOption where
  | optStandalone | optWasi | optEmitWat | optVersion | optHelp | optJson | optDotAssign
  | optTarget | optBackendDir | optListBackends | optPart | optEmit
  deriving DecidableEq, Repr

inductive WasmHostCliParse where
  | accepted (opts : List WasmHostCliOption)
  | unrecognized (exitCode : Nat) (opt : WasmHostCliOption)
  | conflictingMode (exitCode : Nat)
  deriving DecidableEq, Repr

def isWasmHostAcceptedOpt : WasmHostCliOption → Bool
  | .optStandalone | .optWasi | .optEmitWat
  | .optVersion | .optHelp | .optJson | .optDotAssign => true
  | _ => false

/-- Models `route_host_compile_cmd` / `route_host_cli` for `host = #wasm32` in
    `zed/selfhost/zedc_full/host_only_dispatch.zed`: accepts `--standalone`, `--wasi`,
    `--emit-wat`, `--version`, `--help`, `--json`, `--dot-assign`, rejects cross-only flags
    with exit code `2`, and rejects simultaneous `--standalone` + `--wasi` with exit code `2`. -/
def parseWasmHostCli (opts : List WasmHostCliOption) : WasmHostCliParse :=
  match opts.find? (fun o => !isWasmHostAcceptedOpt o) with
  | some bad => .unrecognized 2 bad
  | none =>
    if opts.contains .optStandalone && opts.contains .optWasi then .conflictingMode 2
    else .accepted opts

/-- `host_only_dispatch.zed` (`#wasm32`) accepts `--standalone`, `--wasi`, `--emit-wat`,
    `--version`, `--help`, `--json`, and `--dot-assign`. -/
theorem wasmHostCli_accepts_wasm_flags :
    parseWasmHostCli [.optStandalone] = .accepted [.optStandalone] ∧
    parseWasmHostCli [.optWasi] = .accepted [.optWasi] ∧
    parseWasmHostCli [.optEmitWat] = .accepted [.optEmitWat] ∧
    parseWasmHostCli [.optStandalone, .optEmitWat] = .accepted [.optStandalone, .optEmitWat] ∧
    parseWasmHostCli [.optVersion] = .accepted [.optVersion] ∧
    parseWasmHostCli [.optHelp] = .accepted [.optHelp] := by decide

/-- `host_only_dispatch.zed:429-430` rejects `--standalone` + `--wasi` together with exit code `2`. -/
theorem wasmHostCli_rejects_standalone_wasi_conflict :
    parseWasmHostCli [.optStandalone, .optWasi] = .conflictingMode 2 := by decide

/-- `host_only_dispatch.zed:376-381` rejects cross-only flags with exit code `2`. -/
theorem zedcWasm_cli_rejects_cross_flags_exit2 :
    parseWasmHostCli [.optTarget] = .unrecognized 2 .optTarget ∧
    parseWasmHostCli [.optBackendDir] = .unrecognized 2 .optBackendDir ∧
    parseWasmHostCli [.optListBackends] = .unrecognized 2 .optListBackends ∧
    parseWasmHostCli [.optPart] = .unrecognized 2 .optPart ∧
    parseWasmHostCli [.optEmit] = .unrecognized 2 .optEmit := by decide

/-! ## Section 4: End-to-End `compileZedcWasm` Round-Trip & Canonical Injectivity -/

structure ProgramIR where
  exportNameBytes : List UInt8
  codeBodyBytes : List UInt8
  deriving DecidableEq, Repr

def WasmEmitMode.tagByte : WasmEmitMode → UInt8
  | .standalone => 0x01
  | .wasiP1     => 0x02

theorem WasmEmitMode.tagByte_injective {m1 m2 : WasmEmitMode} (h : m1.tagByte = m2.tagByte) :
    m1 = m2 := by cases m1 <;> cases m2 <;> simp [WasmEmitMode.tagByte] at h ⊢

def zabiV1TagPrefix : List UInt8 := [0x7A, 0x61, 0x62, 0x69, 0x2E, 0x76, 0x31]

def canonicalLower (mode : WasmEmitMode) (prog : ProgramIR) : List WasmSection :=
  [ { id := .exportSec, payload := prog.exportNameBytes }
  , { id := .codeSec,   payload := prog.codeBodyBytes }
  , { id := .custom,    payload := zabiV1TagPrefix ++ [mode.tagByte] } ]

theorem canonicalLower_injective {m1 m2 : WasmEmitMode} {p1 p2 : ProgramIR}
    (h : canonicalLower m1 p1 = canonicalLower m2 p2) : m1 = m2 ∧ p1 = p2 := by
  rcases p1 with ⟨e1, c1⟩; rcases p2 with ⟨e2, c2⟩
  simp only [canonicalLower, List.cons.injEq, WasmSection.mk.injEq, true_and, and_true] at h
  rcases h with ⟨he, hc, htag⟩
  have htag' : [m1.tagByte] = [m2.tagByte] := List.append_cancel_left htag
  simp only [List.cons.injEq, and_true] at htag'
  exact ⟨WasmEmitMode.tagByte_injective htag', by rw [he, hc]⟩

def compileZedcWasm (lower : WasmEmitMode → ProgramIR → List WasmSection)
    (wasi : Bool) (prog : ProgramIR) : List UInt8 :=
  encodeWasmModule (lower (wasmModeOfBool wasi) prog)

theorem compileZedcWasm_roundtrip (lower : WasmEmitMode → ProgramIR → List WasmSection)
    (wasi : Bool) (prog : ProgramIR) :
    decodeWasmModule (compileZedcWasm lower wasi prog) = some (lower (wasmModeOfBool wasi) prog) :=
  decodeWasmModule_encodeWasmModule _

theorem compileZedcWasm_canonical_injective {w1 w2 : Bool} {p1 p2 : ProgramIR}
    (h : compileZedcWasm canonicalLower w1 p1 = compileZedcWasm canonicalLower w2 p2) :
    w1 = w2 ∧ p1 = p2 := by
  rcases canonicalLower_injective (encodeWasmModule_injective h) with ⟨hm, hp⟩
  cases w1 <;> cases w2 <;> simp [wasmModeOfBool] at hm ⊢ <;> exact hp

theorem compileZedcWasm_standalone_ne_wasi (prog : ProgramIR) :
    compileZedcWasm canonicalLower false prog ≠ compileZedcWasm canonicalLower true prog := by
  intro h; have hbw := (compileZedcWasm_canonical_injective h).1; cases hbw

/-- info: 'ZedVerify.W104WasmSelfhostDetSound.encodeWasmModule_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms encodeWasmModule_injective
/-- info: 'ZedVerify.W104WasmSelfhostDetSound.compileZedcWasm_canonical_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms compileZedcWasm_canonical_injective
/-- info: 'ZedVerify.W104WasmSelfhostDetSound.zedcWasm_cli_rejects_cross_flags_exit2' depends on axioms: [propext] -/
#guard_msgs in #print axioms zedcWasm_cli_rejects_cross_flags_exit2

end ZedVerify.W104WasmSelfhostDetSound
