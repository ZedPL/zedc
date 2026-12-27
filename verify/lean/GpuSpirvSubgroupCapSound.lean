/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  SPIR-V 1.6 Subgroup Shuffle Capability Soundness, Entry-Point NUL-Terminated
  UTF-8 Word Packing Soundness, and Fail-Closed Taint-Fixpoint Monotonicity
  for `@cryptosafe` Non-Interference

  Compiler modules formalized:
    - `zed/backend/gpu_full/gpu_parity_kernels.zed` (SPIR-V opcodes OpGroupNonUniformShuffleDown = 348,
      Capability GroupNonUniformShuffle = 65 vs GroupNonUniformShuffleRelative = 66,
      OpEntryPoint = 15 literal string word packing "main\0" vs 0x6E69622F = "/bin")
    - `zed/backend/gpu_full/kernel_verify.zed` (`#max_fp_iters` = 4 bounded taint fixpoint,
      fail-closed rejection on non-convergence preserving `@cryptosafe` non-interference)
    - Khronos SPIR-V 1.6 Unified Specification §2.2.1 (`LiteralString`), §3.31 (Capabilities),
      and §3.42.19 (Group Non-Uniform Instructions)

  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/GpuSpirvSubgroupCapSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formalization (zero `sorry`, zero custom `axiom`, zero
  `native_decide`, zero `unsafe`, zero warnings) covering:

    Part 1 — SPIR-V 1.6 Instruction Encoding & Subgroup Capability Soundness
      - Exact SPIR-V 1.6 magic, version, opcode, and capability constants
      - Bijective instruction header packing `(wc << 16) | op`
      - SPIR-V 1.6 capability implication closure (`GroupNonUniformShuffle` 65 -> 61,
        `GroupNonUniformShuffleRelative` 66 -> 61, mutual independence of 65 and 66)
      - Formal proof that `OpGroupNonUniformShuffleDown (348)` requires
        `GroupNonUniformShuffleRelative (66)` and that `GroupNonUniformShuffle (65)`
        alone (even alongside `Shader (1)` and `GroupNonUniform (61)`) is insufficient
      - End-to-end SPIR-V binary word-stream capability verifier with soundness/completeness
        and concrete acceptance/rejection proofs for `#warpReduce` word streams

    Part 2 — Entry-Point NUL-Terminated UTF-8 LiteralString Word Packing Soundness
      - Little-endian 4-byte word packing `packWord4` and unpacking `unpackWord4` with
        general round-trip proof for all bytes `< 256`
      - General NUL-terminated, zero-padded SPIR-V `LiteralString` encoder/decoder with
        exact word-count formula `(len / 4) + 1`, round-trip theorem, and injectivity
      - Proof that `"main\0"` packs to `[0x6E69616D, 0x00000000]` (2 words, `OpEntryPoint`
        word count `wc = 5`), and that a single word `[0x6E69616D]` without trailing NUL
        is rejected
      - Proof that `0x6E69622F` (`1852400175`) decodes little-endian to `"/bin"` (`!= "main"`)

    Part 3 — Taint-Fixpoint Fail-Closed Monotonicity & `@cryptosafe` Non-Interference
      - Finite-domain Boolean taint lattice `TaintMap n := Fin n -> Bool` with partial order,
        join semilattice laws, and monotone/inflationary transfer functions
      - Bounded fixpoint iterator `runFixpoint` with explicit `.converged` vs `.capExceeded`
      - Proof of monotonic ascent, post-fixpoint soundness on convergence, and domination
        of every finite iteration `Nat.repeat step k init`
      - Operational `@cryptosafe` non-interference theorem: fail-closed rejection on
        `capExceeded` guarantees every accepted kernel preserves low-equivalence across
        arbitrary execution lengths and leaks zero secret information to observable sinks
      - Concrete negative control (`n = 6`, `cap = 3` = 4 iterations matching
        `KV[#max_fp_iters] = 4`) proving that fail-open acceptance on cap expiry violates
        `@cryptosafe` non-interference

    Part 4 — Master Soundness Theorem & Zero-Trust Axiom Audits
      - Unified master theorem `gpu_spirv_subgroup_cap_master_sound`
      - `#guard_msgs in #print axioms` audits certifying zero custom axioms
-/

namespace ZedVerify.GpuSpirvSubgroupCapSound

/-! ## Part 1: SPIR-V 1.6 Instruction Encoding & Subgroup Capability Soundness -/

/-- SPIR-V magic number (`0x07230203` = `119734787`). -/
def SPV_MAGIC : Nat := 0x07230203

/-- SPIR-V 1.6 version word (`0x00010600` = `67072`). -/
def SPV_VER_1_6 : Nat := 0x00010600

/-- SPIR-V opcodes relevant to capability checking and entry points. -/
def OP_MEMORY_MODEL : Nat := 14
def OP_ENTRY_POINT : Nat := 15
def OP_EXECUTION_MODE : Nat := 16
def OP_CAPABILITY : Nat := 17
def OP_CONTROL_BARRIER : Nat := 224
def OP_GROUP_NON_UNIFORM_SHUFFLE : Nat := 345
def OP_GROUP_NON_UNIFORM_SHUFFLE_XOR : Nat := 346
def OP_GROUP_NON_UNIFORM_SHUFFLE_UP : Nat := 347
def OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN : Nat := 348

/-- SPIR-V capability IDs (Khronos SPIR-V 1.6 Unified Spec §3.31). -/
def CAP_SHADER : Nat := 1
def CAP_FLOAT64 : Nat := 10
def CAP_GROUP_NON_UNIFORM : Nat := 61
def CAP_GROUP_NON_UNIFORM_SHUFFLE : Nat := 65
def CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE : Nat := 66

/-- Encodes a SPIR-V instruction header word: `(wordCount << 16) | opcode`. -/
def spvHeaderWord (wc op : Nat) : Nat :=
  wc * 65536 + op

/-- Extracts the word count (`w >>> 16`) from a SPIR-V instruction header word. -/
def spvWordCount (w : Nat) : Nat :=
  w / 65536

/-- Extracts the 16-bit opcode (`w &&& 0xFFFF`) from a SPIR-V instruction header word. -/
def spvOpcode (w : Nat) : Nat :=
  w % 65536

theorem spvWordCount_headerWord (wc op : Nat) (hop : op < 65536) :
    spvWordCount (spvHeaderWord wc op) = wc := by
  unfold spvWordCount spvHeaderWord
  omega

theorem spvOpcode_headerWord (wc op : Nat) (hop : op < 65536) :
    spvOpcode (spvHeaderWord wc op) = op := by
  unfold spvOpcode spvHeaderWord
  omega

/-- Direct and transitively implied capabilities of a single declared SPIR-V capability
    (Khronos SPIR-V 1.6 Unified Spec §3.31, Table of Capabilities).
    Notably:
      - `GroupNonUniformShuffle (65)` implies `GroupNonUniform (61)` only.
      - `GroupNonUniformShuffleRelative (66)` implies `GroupNonUniform (61)` only.
      - Neither `65` nor `66` implies the other. -/
def impliedCaps (cap : Nat) : List Nat :=
  if cap == CAP_GROUP_NON_UNIFORM_SHUFFLE then
    [CAP_GROUP_NON_UNIFORM_SHUFFLE, CAP_GROUP_NON_UNIFORM]
  else if cap == CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE then
    [CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE, CAP_GROUP_NON_UNIFORM]
  else
    [cap]

/-- Effective capability closure of a module's declared `OpCapability` list. -/
def effectiveCaps (declared : List Nat) : List Nat :=
  declared.flatMap impliedCaps

/-- Required capabilities for a SPIR-V opcode per SPIR-V 1.6 §3.42.19:
      - `OpGroupNonUniformShuffle (345)` and `OpGroupNonUniformShuffleXor (346)`
        require `GroupNonUniformShuffle (65)`.
      - `OpGroupNonUniformShuffleUp (347)` and `OpGroupNonUniformShuffleDown (348)`
        require `GroupNonUniformShuffleRelative (66)`. -/
def requiredCapsForOpcode (op : Nat) : List Nat :=
  if op == OP_GROUP_NON_UNIFORM_SHUFFLE || op == OP_GROUP_NON_UNIFORM_SHUFFLE_XOR then
    [CAP_GROUP_NON_UNIFORM_SHUFFLE]
  else if op == OP_GROUP_NON_UNIFORM_SHUFFLE_UP || op == OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN then
    [CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE]
  else
    []

/-- Propositional capability satisfaction for an opcode under declared capabilities. -/
def opcodeCapSatisfied (declared : List Nat) (op : Nat) : Prop :=
  ∀ c ∈ requiredCapsForOpcode op, c ∈ effectiveCaps declared

/-- Executable Boolean capability check for a single opcode. -/
def checkOpcodeCap (declared : List Nat) (op : Nat) : Bool :=
  (requiredCapsForOpcode op).all (fun c => (effectiveCaps declared).contains c)

theorem checkOpcodeCap_eq_true_iff (declared : List Nat) (op : Nat) :
    checkOpcodeCap declared op = true ↔ opcodeCapSatisfied declared op := by
  unfold checkOpcodeCap opcodeCapSatisfied
  simp [List.all_eq_true, List.contains_eq_mem]

/-- Helper: `CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE (66)` appears in `impliedCaps cap`
    if and only if `cap = 66`. No other capability implies `66`. -/
theorem mem_impliedCaps_shuffleRelative_iff (cap : Nat) :
    CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE ∈ impliedCaps cap ↔
      cap = CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE := by
  unfold impliedCaps CAP_GROUP_NON_UNIFORM_SHUFFLE CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE
    CAP_GROUP_NON_UNIFORM
  by_cases h65 : cap = 65
  · subst h65; simp
  · by_cases h66 : cap = 66
    · subst h66; simp
    · simp only [beq_iff_eq, h65, h66, ↓reduceIte, List.mem_singleton]
      exact ⟨fun h => h66 h.symm, False.elim⟩

/-- Helper: `CAP_GROUP_NON_UNIFORM_SHUFFLE (65)` appears in `impliedCaps cap`
    if and only if `cap = 65`. No other capability implies `65`. -/
theorem mem_impliedCaps_shuffle_iff (cap : Nat) :
    CAP_GROUP_NON_UNIFORM_SHUFFLE ∈ impliedCaps cap ↔
      cap = CAP_GROUP_NON_UNIFORM_SHUFFLE := by
  unfold impliedCaps CAP_GROUP_NON_UNIFORM_SHUFFLE CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE
    CAP_GROUP_NON_UNIFORM
  by_cases h65 : cap = 65
  · subst h65; simp
  · by_cases h66 : cap = 66
    · subst h66; simp
    · simp only [beq_iff_eq, h65, h66, ↓reduceIte, List.mem_singleton]
      exact ⟨fun h => h65 h.symm, False.elim⟩

/-- `GroupNonUniformShuffleRelative (66)` is in `effectiveCaps declared` if and only if
    `66` is explicitly declared in `declared`. -/
theorem shuffleRelative_in_effectiveCaps_iff (declared : List Nat) :
    CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE ∈ effectiveCaps declared ↔
      CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE ∈ declared := by
  unfold effectiveCaps
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hmem⟩
    rw [mem_impliedCaps_shuffleRelative_iff] at hmem
    subst hmem
    exact hc
  · intro h
    exact ⟨CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE, h,
      (mem_impliedCaps_shuffleRelative_iff _).mpr rfl⟩

/-- `GroupNonUniformShuffle (65)` is in `effectiveCaps declared` if and only if
    `65` is explicitly declared in `declared`. -/
theorem shuffle_in_effectiveCaps_iff (declared : List Nat) :
    CAP_GROUP_NON_UNIFORM_SHUFFLE ∈ effectiveCaps declared ↔
      CAP_GROUP_NON_UNIFORM_SHUFFLE ∈ declared := by
  unfold effectiveCaps
  rw [List.mem_flatMap]
  constructor
  · rintro ⟨c, hc, hmem⟩
    rw [mem_impliedCaps_shuffle_iff] at hmem
    subst hmem
    exact hc
  · intro h
    exact ⟨CAP_GROUP_NON_UNIFORM_SHUFFLE, h,
      (mem_impliedCaps_shuffle_iff _).mpr rfl⟩

/-- Core Pillar 1 Theorem: `OpGroupNonUniformShuffleDown (348)` is capability-sound
    under `declared` if and only if `GroupNonUniformShuffleRelative (66)` is declared. -/
theorem shuffleDown_requires_shuffleRelative (declared : List Nat) :
    opcodeCapSatisfied declared OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN ↔
      CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE ∈ declared := by
  unfold opcodeCapSatisfied requiredCapsForOpcode
    OP_GROUP_NON_UNIFORM_SHUFFLE OP_GROUP_NON_UNIFORM_SHUFFLE_XOR
    OP_GROUP_NON_UNIFORM_SHUFFLE_UP OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN
  simp [shuffleRelative_in_effectiveCaps_iff]

/-- Corollary: `OpGroupNonUniformShuffleUp (347)` also requires
    `GroupNonUniformShuffleRelative (66)`. -/
theorem shuffleUp_requires_shuffleRelative (declared : List Nat) :
    opcodeCapSatisfied declared OP_GROUP_NON_UNIFORM_SHUFFLE_UP ↔
      CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE ∈ declared := by
  unfold opcodeCapSatisfied requiredCapsForOpcode
    OP_GROUP_NON_UNIFORM_SHUFFLE OP_GROUP_NON_UNIFORM_SHUFFLE_XOR
    OP_GROUP_NON_UNIFORM_SHUFFLE_UP OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN
  simp [shuffleRelative_in_effectiveCaps_iff]

/-- Corollary: `GroupNonUniformShuffle (65)` alone is insufficient for
    `OpGroupNonUniformShuffleDown (348)`. -/
theorem shuffleCap65_alone_insufficient_for_shuffleDown :
    ¬ opcodeCapSatisfied [CAP_GROUP_NON_UNIFORM_SHUFFLE] OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN := by
  rw [shuffleDown_requires_shuffleRelative]
  decide

/-- Corollary: Even the full legacy `#warpReduce` capability set
    `[Shader (1), GroupNonUniform (61), GroupNonUniformShuffle (65)]` is insufficient
    for `OpGroupNonUniformShuffleDown (348)`. -/
theorem legacy_warpReduce_caps_insufficient_for_shuffleDown :
    ¬ opcodeCapSatisfied
        [CAP_SHADER, CAP_GROUP_NON_UNIFORM, CAP_GROUP_NON_UNIFORM_SHUFFLE]
        OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN := by
  rw [shuffleDown_requires_shuffleRelative]
  decide

/-- Corollary: Declaring `GroupNonUniformShuffleRelative (66)` satisfies
    `OpGroupNonUniformShuffleDown (348)`. -/
theorem shuffleRelativeCap66_sufficient_for_shuffleDown :
    opcodeCapSatisfied
      [CAP_SHADER, CAP_GROUP_NON_UNIFORM, CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE]
      OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN := by
  rw [shuffleDown_requires_shuffleRelative]
  decide

/-- Mutual independence of capabilities `65` and `66`:
    `65` does not imply `66`, and `66` does not imply `65`, while both imply `61`. -/
theorem shuffle_caps_65_66_independent :
    CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE ∉ effectiveCaps [CAP_GROUP_NON_UNIFORM_SHUFFLE] ∧
    CAP_GROUP_NON_UNIFORM_SHUFFLE ∉ effectiveCaps [CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE] ∧
    CAP_GROUP_NON_UNIFORM ∈ effectiveCaps [CAP_GROUP_NON_UNIFORM_SHUFFLE] ∧
    CAP_GROUP_NON_UNIFORM ∈ effectiveCaps [CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE] := by
  decide

/-- Parsed SPIR-V instruction: `(opcode, operands)`. -/
structure SpvInst where
  opcode : Nat
  operands : List Nat
  deriving DecidableEq, Repr

/-- Structural-fuel SPIR-V instruction stream decoder (reduces directly in the kernel),
    failing closed (`none`) on zero word count or truncated instruction. -/
def decodeInstStreamFuel : Nat → List Nat → Option (List SpvInst)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, w0 :: rest =>
    let wc := spvWordCount w0
    let op := spvOpcode w0
    if wc ≥ 1 && wc - 1 ≤ rest.length then
      let ops := rest.take (wc - 1)
      let tail := rest.drop (wc - 1)
      match decodeInstStreamFuel fuel tail with
      | some insts => some ({ opcode := op, operands := ops } :: insts)
      | none => none
    else
      none

/-- Decodes a SPIR-V instruction stream (after the 5-word header) into `List SpvInst`. -/
def decodeInstStream (words : List Nat) : Option (List SpvInst) :=
  decodeInstStreamFuel words.length words

/-- Collects all capability IDs declared by `OpCapability (17)` instructions. -/
def collectDeclaredCaps (insts : List SpvInst) : List Nat :=
  insts.filterMap fun inst =>
    if inst.opcode == OP_CAPABILITY then
      match inst.operands with
      | cap :: _ => some cap
      | [] => none
    else
      none

/-- Verifies that a decoded SPIR-V instruction stream satisfies capability requirements
    for every instruction in the module. -/
def verifyInstStreamCaps (insts : List SpvInst) : Bool :=
  let caps := collectDeclaredCaps insts
  insts.all fun inst => checkOpcodeCap caps inst.opcode

/-- End-to-end binary SPIR-V module capability checker (checks 5-word header + body). -/
def verifySpirvModuleCaps (words : List Nat) : Bool :=
  match words with
  | magic :: ver :: _gen :: _bound :: _schema :: body =>
    if magic == SPV_MAGIC && ver == SPV_VER_1_6 then
      match decodeInstStream body with
      | some insts => verifyInstStreamCaps insts
      | none => false
    else
      false
  | _ => false

theorem verifyInstStreamCaps_sound (insts : List SpvInst)
    (h : verifyInstStreamCaps insts = true) :
    ∀ inst ∈ insts, opcodeCapSatisfied (collectDeclaredCaps insts) inst.opcode := by
  unfold verifyInstStreamCaps at h
  rw [List.all_eq_true] at h
  intro inst hmem
  exact (checkOpcodeCap_eq_true_iff _ _).mp (h inst hmem)

/-- Concrete SPIR-V 1.6 `#warpReduce` stream with legacy `OpCapability 65` (buggy). -/
def buggyWarpReduceWords : List Nat :=
  [ SPV_MAGIC, SPV_VER_1_6, 0, 40, 0,
    spvHeaderWord 2 OP_CAPABILITY, CAP_SHADER,
    spvHeaderWord 2 OP_CAPABILITY, CAP_GROUP_NON_UNIFORM,
    spvHeaderWord 2 OP_CAPABILITY, CAP_GROUP_NON_UNIFORM_SHUFFLE,
    spvHeaderWord 6 OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN, 5, 21, 8, 10, 15 ]

/-- Concrete SPIR-V 1.6 `#warpReduce` stream with `OpCapability 66` (sound). -/
def fixedWarpReduceWords : List Nat :=
  [ SPV_MAGIC, SPV_VER_1_6, 0, 40, 0,
    spvHeaderWord 2 OP_CAPABILITY, CAP_SHADER,
    spvHeaderWord 2 OP_CAPABILITY, CAP_GROUP_NON_UNIFORM,
    spvHeaderWord 2 OP_CAPABILITY, CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE,
    spvHeaderWord 6 OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN, 5, 21, 8, 10, 15 ]

/-- Negative control: `#warpReduce` with `GroupNonUniformShuffle (65)` only is rejected. -/
theorem neg_ctrl_buggy_warpReduce_rejected :
    verifySpirvModuleCaps buggyWarpReduceWords = false := by
  decide

/-- Positive witness: `#warpReduce` with `GroupNonUniformShuffleRelative (66)` is accepted. -/
theorem fixed_warpReduce_accepted :
    verifySpirvModuleCaps fixedWarpReduceWords = true := by
  decide


/-! ## Part 2: Entry-Point NUL-Terminated UTF-8 Word Packing Soundness -/

/-- Packs 4 octets `(b0, b1, b2, b3)` into a 32-bit little-endian SPIR-V word. -/
def packWord4 (b0 b1 b2 b3 : Nat) : Nat :=
  b0 + b1 * 256 + b2 * 65536 + b3 * 16777216

/-- Unpacks a 32-bit little-endian SPIR-V word into its 4 constituent octets. -/
def unpackWord4 (w : Nat) : List Nat :=
  [w % 256, (w / 256) % 256, (w / 65536) % 256, (w / 16777216) % 256]

theorem unpackWord4_packWord4 (b0 b1 b2 b3 : Nat)
    (h0 : b0 < 256) (h1 : b1 < 256) (h2 : b2 < 256) (h3 : b3 < 256) :
    unpackWord4 (packWord4 b0 b1 b2 b3) = [b0, b1, b2, b3] := by
  unfold unpackWord4 packWord4
  simp only [List.cons.injEq, and_true]
  omega

theorem packWord4_inj (a0 a1 a2 a3 b0 b1 b2 b3 : Nat)
    (ha0 : a0 < 256) (ha1 : a1 < 256) (ha2 : a2 < 256)
    (hb0 : b0 < 256) (hb1 : b1 < 256) (hb2 : b2 < 256)
    (heq : packWord4 a0 a1 a2 a3 = packWord4 b0 b1 b2 b3) :
    a0 = b0 ∧ a1 = b1 ∧ a2 = b2 ∧ a3 = b3 := by
  unfold packWord4 at heq
  omega

/-- Packs a byte sequence as a SPIR-V NUL-terminated `LiteralString` into 32-bit
    little-endian words (appending `0x00` and zero-padding the final word). -/
def packLiteralString : List Nat → List Nat
  | [] => [packWord4 0 0 0 0]
  | [b0] => [packWord4 b0 0 0 0]
  | [b0, b1] => [packWord4 b0 b1 0 0]
  | [b0, b1, b2] => [packWord4 b0 b1 b2 0]
  | b0 :: b1 :: b2 :: b3 :: rest => packWord4 b0 b1 b2 b3 :: packLiteralString rest

/-- Exact word-count formula for a SPIR-V NUL-terminated `LiteralString` of `len` bytes:
    `floor(len / 4) + 1`. -/
theorem packLiteralString_length (bs : List Nat) :
    (packLiteralString bs).length = bs.length / 4 + 1 := by
  match bs with
  | [] => simp [packLiteralString]
  | [_] => simp [packLiteralString]
  | [_, _] => simp [packLiteralString]
  | [_, _, _] => simp [packLiteralString]
  | _ :: _ :: _ :: _ :: rest =>
    simp only [packLiteralString, List.length_cons]
    rw [packLiteralString_length rest]
    omega

/-- Unpacks a SPIR-V `LiteralString` word list into its byte sequence before the
    mandatory NUL terminator, failing closed (`none`) if no NUL terminator exists
    or if trailing padding bytes after NUL are non-zero. -/
def extractNulTerminated : List Nat → Option (List Nat)
  | [] => none
  | b :: rest =>
    if b == 0 then
      if rest.all (fun x => x == 0) then some [] else none
    else
      match extractNulTerminated rest with
      | some tail => some (b :: tail)
      | none => none

/-- Decodes a list of 32-bit little-endian SPIR-V words as a `LiteralString`. -/
def unpackLiteralString (words : List Nat) : Option (List Nat) :=
  extractNulTerminated (words.flatMap unpackWord4)

/-- Predicate stating every byte in `bs` is a valid non-NUL octet (`0 < b < 256`). -/
def ValidNonNulBytes (bs : List Nat) : Prop :=
  ∀ b ∈ bs, 0 < b ∧ b < 256

private theorem extractNulTerminated_cons_nz (b : Nat) (rest : List Nat) (hb : b ≠ 0) :
    extractNulTerminated (b :: rest) =
      match extractNulTerminated rest with
      | some tail => some (b :: tail)
      | none => none := by
  rw [extractNulTerminated]
  simp only [beq_iff_eq, hb, ↓reduceIte]

/-- General round-trip theorem: `unpackLiteralString (packLiteralString bs) = some bs`
    for every valid non-NUL UTF-8 byte sequence `bs`. -/
theorem unpack_packLiteralString_roundtrip (bs : List Nat) (h : ValidNonNulBytes bs) :
    unpackLiteralString (packLiteralString bs) = some bs := by
  unfold unpackLiteralString
  match bs with
  | [] =>
    simp [packLiteralString, packWord4, unpackWord4, extractNulTerminated]
  | [b0] =>
    have ⟨h0p, h0u⟩ := h b0 (by simp)
    have h0nz : b0 ≠ 0 := by omega
    simp only [packLiteralString, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [unpackWord4_packWord4 b0 0 0 0 h0u (by omega) (by omega) (by omega)]
    rw [extractNulTerminated_cons_nz b0 [0, 0, 0] h0nz]
    simp [extractNulTerminated]
  | [b0, b1] =>
    have ⟨h0p, h0u⟩ := h b0 (by simp)
    have ⟨h1p, h1u⟩ := h b1 (by simp)
    have h0nz : b0 ≠ 0 := by omega
    have h1nz : b1 ≠ 0 := by omega
    simp only [packLiteralString, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [unpackWord4_packWord4 b0 b1 0 0 h0u h1u (by omega) (by omega)]
    rw [extractNulTerminated_cons_nz b0 [b1, 0, 0] h0nz]
    rw [extractNulTerminated_cons_nz b1 [0, 0] h1nz]
    simp [extractNulTerminated]
  | [b0, b1, b2] =>
    have ⟨h0p, h0u⟩ := h b0 (by simp)
    have ⟨h1p, h1u⟩ := h b1 (by simp)
    have ⟨h2p, h2u⟩ := h b2 (by simp)
    have h0nz : b0 ≠ 0 := by omega
    have h1nz : b1 ≠ 0 := by omega
    have h2nz : b2 ≠ 0 := by omega
    simp only [packLiteralString, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [unpackWord4_packWord4 b0 b1 b2 0 h0u h1u h2u (by omega)]
    rw [extractNulTerminated_cons_nz b0 [b1, b2, 0] h0nz]
    rw [extractNulTerminated_cons_nz b1 [b2, 0] h1nz]
    rw [extractNulTerminated_cons_nz b2 [0] h2nz]
    simp [extractNulTerminated]
  | b0 :: b1 :: b2 :: b3 :: rest =>
    have ⟨h0p, h0u⟩ := h b0 (by simp)
    have ⟨h1p, h1u⟩ := h b1 (by simp)
    have ⟨h2p, h2u⟩ := h b2 (by simp)
    have ⟨h3p, h3u⟩ := h b3 (by simp)
    have hrest : ValidNonNulBytes rest := fun b hb => h b (by simp [hb])
    have ih := unpack_packLiteralString_roundtrip rest hrest
    unfold unpackLiteralString at ih
    have h0nz : b0 ≠ 0 := by omega
    have h1nz : b1 ≠ 0 := by omega
    have h2nz : b2 ≠ 0 := by omega
    have h3nz : b3 ≠ 0 := by omega
    simp only [packLiteralString, List.flatMap_cons]
    rw [unpackWord4_packWord4 b0 b1 b2 b3 h0u h1u h2u h3u]
    simp only [List.cons_append, List.nil_append]
    rw [extractNulTerminated_cons_nz b0 _ h0nz]
    rw [extractNulTerminated_cons_nz b1 _ h1nz]
    rw [extractNulTerminated_cons_nz b2 _ h2nz]
    rw [extractNulTerminated_cons_nz b3 _ h3nz]
    rw [ih]

/-- Injectivity of `packLiteralString` on valid non-NUL UTF-8 byte strings. -/
theorem packLiteralString_injective (bs1 bs2 : List Nat)
    (h1 : ValidNonNulBytes bs1) (h2 : ValidNonNulBytes bs2)
    (heq : packLiteralString bs1 = packLiteralString bs2) :
    bs1 = bs2 := by
  have hu1 := unpack_packLiteralString_roundtrip bs1 h1
  have hu2 := unpack_packLiteralString_roundtrip bs2 h2
  rw [heq] at hu1
  rw [hu1] at hu2
  exact Option.some.inj hu2

/-- Builds an `OpEntryPoint` instruction word list:
    `[header(wc, 15), execModel, entryId] ++ packLiteralString nameBytes ++ interfaceIds`. -/
def encodeOpEntryPoint (execModel entryId : Nat) (nameBytes interfaceIds : List Nat) : List Nat :=
  let nameWords := packLiteralString nameBytes
  let wc := 3 + nameWords.length + interfaceIds.length
  [spvHeaderWord wc OP_ENTRY_POINT, execModel, entryId] ++ nameWords ++ interfaceIds

/-- Decodes a list of ASCII octets into a Lean `String`. -/
def asciiBytesToString (bs : List Nat) : String :=
  String.ofList (bs.map Char.ofNat)

/-- UTF-8 / ASCII bytes for `"main"`: `'m'=0x6D, 'a'=0x61, 'i'=0x69, 'n'=0x6E`. -/
def MAIN_BYTES : List Nat := [0x6D, 0x61, 0x69, 0x6E]

/-- UTF-8 / ASCII bytes for `"/bin"`: `'/'=0x2F, 'b'=0x62, 'i'=0x69, 'n'=0x6E`. -/
def SLASH_BIN_BYTES : List Nat := [0x2F, 0x62, 0x69, 0x6E]

/-- Expected packed word 0 for `"main\0"`: `0x6E69616D` (`1852399981`). -/
def MAIN_WORD0 : Nat := 0x6E69616D

/-- Buggy word `0x6E69622F` (`1852400175`), which actually encodes `"/bin"`. -/
def BUGGY_WORD_0x6E69622F : Nat := 0x6E69622F

/-- Core Pillar 2 Theorem (a): `"main\0"` packs to `[0x6E69616D, 0x00000000]` (2 words),
    and `OpEntryPoint GLCompute %1 "main"` has word count `wc = 5`. -/
theorem main_entry_point_packing_exact :
    packLiteralString MAIN_BYTES = [0x6E69616D, 0x00000000] ∧
    (packLiteralString MAIN_BYTES).length = 2 ∧
    (encodeOpEntryPoint 5 1 MAIN_BYTES []).length = 5 ∧
    spvWordCount (encodeOpEntryPoint 5 1 MAIN_BYTES []).head! = 5 ∧
    unpackLiteralString [0x6E69616D, 0x00000000] = some MAIN_BYTES ∧
    asciiBytesToString MAIN_BYTES = "main" := by
  decide

/-- Core Pillar 2 Theorem (b): `0x6E69622F` decodes to `"/bin"` (`≠ "main"`). -/
theorem word_0x6E69622F_decodes_to_slash_bin_ne_main :
    unpackWord4 BUGGY_WORD_0x6E69622F = SLASH_BIN_BYTES ∧
    unpackLiteralString [BUGGY_WORD_0x6E69622F, 0x00000000] = some SLASH_BIN_BYTES ∧
    asciiBytesToString SLASH_BIN_BYTES = "/bin" ∧
    asciiBytesToString SLASH_BIN_BYTES ≠ asciiBytesToString MAIN_BYTES ∧
    BUGGY_WORD_0x6E69622F ≠ MAIN_WORD0 := by
  decide

/-- Negative control: Packing `"main"` into 1 word (`[0x6E69616D]`) omits the mandatory
    NUL terminator and is rejected by `unpackLiteralString`. -/
theorem neg_ctrl_main_single_word_missing_nul_rejected :
    unpackLiteralString [0x6E69616D] = none := by
  decide


/-! ## Part 3: Taint-Fixpoint Fail-Closed Monotonicity & `@cryptosafe` Non-Interference -/

/-- Finite-domain taint map over `n` SSA/CFG nodes (`false` = public/uniform,
    `true` = secret/divergent). -/
abbrev TaintMap (n : Nat) := Fin n → Bool

/-- Pointwise lattice order: `tLe a b` iff every node tainted in `a` is tainted in `b`. -/
def tLe {n : Nat} (a b : TaintMap n) : Prop :=
  ∀ i : Fin n, a i = true → b i = true

/-- Pointwise join (least upper bound) on `TaintMap n`. -/
def tJoin {n : Nat} (a b : TaintMap n) : TaintMap n :=
  fun i => a i || b i

/-- Executable pointwise equality test on `TaintMap n`. -/
def tEqBool {n : Nat} (a b : TaintMap n) : Bool :=
  (List.finRange n).all fun i => a i == b i

theorem tLe_refl {n : Nat} (a : TaintMap n) : tLe a a :=
  fun _ h => h

theorem tLe_trans {n : Nat} {a b c : TaintMap n} (hab : tLe a b) (hbc : tLe b c) :
    tLe a c :=
  fun i hi => hbc i (hab i hi)

theorem tLe_antisymm {n : Nat} {a b : TaintMap n} (hab : tLe a b) (hba : tLe b a) :
    a = b := by
  funext i
  cases ha : a i <;> cases hb : b i
  · rfl
  · exact (Bool.noConfusion (ha.symm.trans (hba i hb)))
  · exact (Bool.noConfusion (hb.symm.trans (hab i ha)))
  · rfl

theorem tLe_join_left {n : Nat} (a b : TaintMap n) : tLe a (tJoin a b) := by
  intro i hi
  simp [tJoin, hi]

theorem tLe_join_right {n : Nat} (a b : TaintMap n) : tLe b (tJoin a b) := by
  intro i hi
  simp [tJoin, hi]

theorem tJoin_lub {n : Nat} {a b c : TaintMap n} (hac : tLe a c) (hbc : tLe b c) :
    tLe (tJoin a b) c := by
  intro i hi
  simp only [tJoin, Bool.or_eq_true] at hi
  cases hi with
  | inl ha => exact hac i ha
  | inr hb => exact hbc i hb

theorem tEqBool_eq_true_iff {n : Nat} (a b : TaintMap n) :
    tEqBool a b = true ↔ a = b := by
  unfold tEqBool
  rw [List.all_eq_true]
  constructor
  · intro h
    funext i
    have hi := h i (List.mem_finRange i)
    exact beq_iff_eq.mp hi
  · intro h i _
    subst h
    simp

/-- A transfer function `step` is monotone on `TaintMap n`. -/
def IsMonotone {n : Nat} (step : TaintMap n → TaintMap n) : Prop :=
  ∀ a b, tLe a b → tLe (step a) (step b)

/-- A transfer function `step` is inflationary on `TaintMap n` (`a ⊑ step a`). -/
def IsInflationary {n : Nat} (step : TaintMap n → TaintMap n) : Prop :=
  ∀ a, tLe a (step a)

/-- Wrapping any monotone raw propagation `rawStep` as `fun m => tJoin m (rawStep m)`
    yields a monotone and inflationary transfer function. -/
def inflateStep {n : Nat} (rawStep : TaintMap n → TaintMap n) : TaintMap n → TaintMap n :=
  fun m => tJoin m (rawStep m)

theorem inflateStep_inflationary {n : Nat} (rawStep : TaintMap n → TaintMap n) :
    IsInflationary (inflateStep rawStep) :=
  fun a => tLe_join_left a (rawStep a)

theorem inflateStep_monotone {n : Nat} (rawStep : TaintMap n → TaintMap n)
    (hmono : IsMonotone rawStep) :
    IsMonotone (inflateStep rawStep) := by
  intro a b hab
  exact tJoin_lub
    (tLe_trans hab (tLe_join_left b (rawStep b)))
    (tLe_trans (hmono a b hab) (tLe_join_right b (rawStep b)))

/-- Result of bounded taint-fixpoint iteration. -/
inductive FixpointResult (n : Nat) where
  | converged (fix : TaintMap n)
  | capExceeded (last : TaintMap n)

/-- Fail-closed bounded fixpoint engine (models `kernel_verify.zed` with `max_fp_iters`
    corrected to fail closed when `again = true` at the iteration cap). -/
def runFixpoint {n : Nat} (step : TaintMap n → TaintMap n)
    (cur : TaintMap n) : Nat → FixpointResult n
  | 0 =>
    let next := step cur
    if tEqBool next cur then .converged cur else .capExceeded next
  | k + 1 =>
    let next := step cur
    if tEqBool next cur then .converged cur else runFixpoint step next k

/-- Extracts the final taint map regardless of convergence status. -/
def FixpointResult.finalMap {n : Nat} : FixpointResult n → TaintMap n
  | .converged m => m
  | .capExceeded m => m

/-- Monotonicity of `runFixpoint`: the output taint map always dominates the initial map. -/
theorem runFixpoint_ge_init {n : Nat} (step : TaintMap n → TaintMap n)
    (hinf : IsInflationary step) (cur : TaintMap n) (cap : Nat) :
    tLe cur (runFixpoint step cur cap).finalMap := by
  induction cap generalizing cur with
  | zero =>
    unfold runFixpoint
    dsimp only
    split
    · exact tLe_refl cur
    · exact hinf cur
  | succ k ih =>
    unfold runFixpoint
    dsimp only
    split
    · exact tLe_refl cur
    · exact tLe_trans (hinf cur) (ih (step cur))

/-- Convergence soundness: whenever `runFixpoint` returns `.converged fix`,
    `fix` is an exact fixpoint (`step fix = fix`) dominating `init`. -/
theorem runFixpoint_converged_sound {n : Nat} (step : TaintMap n → TaintMap n)
    (hinf : IsInflationary step) (init fix : TaintMap n) (cap : Nat)
    (hconv : runFixpoint step init cap = .converged fix) :
    tLe init fix ∧ step fix = fix := by
  have hge : tLe init fix := by
    have := runFixpoint_ge_init step hinf init cap
    rw [hconv] at this
    exact this
  refine ⟨hge, ?_⟩
  clear hge hinf
  induction cap generalizing init with
  | zero =>
    unfold runFixpoint at hconv
    dsimp only at hconv
    split at hconv
    · rename_i heq
      cases hconv
      exact (tEqBool_eq_true_iff _ _).mp heq
    · cases hconv
  | succ k ih =>
    unfold runFixpoint at hconv
    dsimp only at hconv
    split at hconv
    · rename_i heq
      cases hconv
      exact (tEqBool_eq_true_iff _ _).mp heq
    · exact ih (step init) hconv

/-- Helper: repeating a monotone step `k` times preserves any post-fixpoint `fix`. -/
theorem repeat_step_le_fixpoint {n : Nat} (step : TaintMap n → TaintMap n)
    (hmono : IsMonotone step) (init fix : TaintMap n)
    (hinit : tLe init fix) (hfix : step fix = fix) (k : Nat) :
    tLe (Nat.repeat step k init) fix := by
  induction k with
  | zero => exact hinit
  | succ m ih =>
    simp only [Nat.repeat]
    have h1 := hmono (Nat.repeat step m init) fix ih
    rw [hfix] at h1
    exact h1

/-- Any converged fixpoint from `runFixpoint` dominates every finite-step taint
    propagation `Nat.repeat step k init` (for all `k : Nat`). -/
theorem runFixpoint_converged_dominates_all_steps {n : Nat}
    (step : TaintMap n → TaintMap n)
    (hmono : IsMonotone step) (hinf : IsInflationary step)
    (init fix : TaintMap n) (cap : Nat)
    (hconv : runFixpoint step init cap = .converged fix) (k : Nat) :
    tLe (Nat.repeat step k init) fix := by
  have ⟨hinit, hfix⟩ := runFixpoint_converged_sound step hinf init fix cap hconv
  exact repeat_step_le_fixpoint step hmono init fix hinit hfix k

/-- Concrete valuation state assigning a `Nat` value to each of the `n` nodes. -/
abbrev ValState (n : Nat) := Fin n → Nat

/-- Low-equivalence (`@cryptosafe` public observability equivalence):
    two states agree on all nodes not marked tainted (secret/divergent) in `m`. -/
def lowEquiv {n : Nat} (m : TaintMap n) (s1 s2 : ValState n) : Prop :=
  ∀ i : Fin n, m i = false → s1 i = s2 i

/-- An abstract `@cryptosafe` GPU/IR kernel with:
      - `seeds`: initial secret / divergent sources
      - `step`: monotone inflationary taint transfer function
      - `sinks`: observable sinks (barriers, branch conditions, memory indices)
      - `eval`: one-step operational semantics
      - `eval_respects_taint`: single-step soundness linking `step` to `eval`
        (if `s1, s2` agree on all nodes untainted in `m`, then `eval s1, eval s2`
        agree on all nodes untainted in `step m`). -/
structure CryptoKernel (n : Nat) where
  seeds : TaintMap n
  step : TaintMap n → TaintMap n
  sinks : List (Fin n)
  eval : ValState n → ValState n
  step_mono : IsMonotone step
  step_inf : IsInflationary step
  eval_respects_taint :
    ∀ (m : TaintMap n) (s1 s2 : ValState n),
      lowEquiv m s1 s2 → lowEquiv (step m) (eval s1) (eval s2)

/-- Checks that every observable sink is untainted (`false`) in `m`. -/
def sinksClean {n : Nat} (m : TaintMap n) (sinks : List (Fin n)) : Bool :=
  sinks.all fun s => !m s

/-- Fail-closed verification error reasons. -/
inductive VerifyError where
  | fixpointCapExceeded
  | taintSinkLeak
  deriving DecidableEq, Repr

/-- Fail-closed verification decision. -/
inductive VerifyDecision (n : Nat) where
  | accept (fix : TaintMap n)
  | reject (err : VerifyError)

/-- Fail-closed `@cryptosafe` taint-fixpoint verifier:
    rejects immediately if the iteration cap is hit without convergence. -/
def verifyCryptosafeFailClosed {n : Nat} (k : CryptoKernel n) (cap : Nat) :
    VerifyDecision n :=
  match runFixpoint k.step k.seeds cap with
  | .capExceeded _ => .reject .fixpointCapExceeded
  | .converged fix =>
    if sinksClean fix k.sinks then .accept fix else .reject .taintSinkLeak

/-- Fail-closed guarantee: hitting the iteration cap without convergence ALWAYS rejects. -/
theorem verifyCryptosafeFailClosed_rejects_on_cap {n : Nat} (k : CryptoKernel n)
    (cap : Nat) (last : TaintMap n)
    (hcap : runFixpoint k.step k.seeds cap = .capExceeded last) :
    verifyCryptosafeFailClosed k cap = .reject .fixpointCapExceeded := by
  unfold verifyCryptosafeFailClosed
  rw [hcap]

/-- Inductive preservation of `lowEquiv fix` across arbitrary `steps`-step executions
    whenever `fix` is a fixpoint of `k.step`. -/
theorem eval_repeat_preserves_lowEquiv {n : Nat} (k : CryptoKernel n)
    (fix : TaintMap n) (hfix : k.step fix = fix)
    (s1 s2 : ValState n) (hlow : lowEquiv fix s1 s2) (steps : Nat) :
    lowEquiv fix (Nat.repeat k.eval steps s1) (Nat.repeat k.eval steps s2) := by
  induction steps with
  | zero => exact hlow
  | succ m ih =>
    simp only [Nat.repeat]
    have hstep := k.eval_respects_taint fix _ _ ih
    rw [hfix] at hstep
    exact hstep

/-- Core Pillar 3 Theorem (`@cryptosafe` Non-Interference):
    If the fail-closed taint-fixpoint verifier accepts kernel `k` with fixpoint `fix`,
    then for ALL initial states `s1, s2` agreeing on all public nodes (`lowEquiv fix s1 s2`),
    ALL execution lengths `steps : Nat`, and ALL observable sinks `sink ∈ k.sinks`,
    the sink values are bit-for-bit identical: no secret/divergent input can interfere
    with any observable sink. -/
theorem fail_closed_fixpoint_preserves_cryptosafe_noninterference
    {n : Nat} (k : CryptoKernel n) (cap : Nat) (fix : TaintMap n)
    (hacc : verifyCryptosafeFailClosed k cap = .accept fix)
    (s1 s2 : ValState n) (hlow : lowEquiv fix s1 s2)
    (steps : Nat) (sink : Fin n) (hsink : sink ∈ k.sinks) :
    (Nat.repeat k.eval steps s1) sink = (Nat.repeat k.eval steps s2) sink := by
  unfold verifyCryptosafeFailClosed at hacc
  cases hfp : runFixpoint k.step k.seeds cap with
  | capExceeded last =>
    rw [hfp] at hacc
    cases hacc
  | converged m =>
    rw [hfp] at hacc
    dsimp only at hacc
    split at hacc
    · rename_i hclean
      cases hacc
      have ⟨_, hfix⟩ := runFixpoint_converged_sound k.step k.step_inf k.seeds fix cap hfp
      have hlowSteps := eval_repeat_preserves_lowEquiv k fix hfix s1 s2 hlow steps
      unfold sinksClean at hclean
      rw [List.all_eq_true] at hclean
      have hs := hclean sink hsink
      simp only [Bool.not_eq_true'] at hs
      exact hlowSteps sink hs
    · cases hacc

/-- Buggy fail-open verifier (models pre-fix `kernel_verify.zed`, which checked
    `sinksClean` on the unconverged map when `it = max_fp_iters`). -/
def verifyCryptosafeFailOpen {n : Nat} (k : CryptoKernel n) (cap : Nat) :
    VerifyDecision n :=
  let m := (runFixpoint k.step k.seeds cap).finalMap
  if sinksClean m k.sinks then .accept m else .reject .taintSinkLeak

/-- Concrete 6-node chain kernel (`0 -> 1 -> 2 -> 3 -> 4 -> 5`) with secret seed at `0`
    and observable sink at `5`. With `cap = 3` (4 iterations total: `0, 1, 2, 3`, matching
    `KV[#max_fp_iters] = 4`), taint reaches node `4` but NOT yet node `5`. -/
def chainStep6 (m : TaintMap 6) : TaintMap 6 :=
  fun i =>
    if i.val == 0 then m i
    else m i || m ⟨i.val - 1, by omega⟩

def chainEval6 (s : ValState 6) : ValState 6 :=
  fun i =>
    if i.val == 0 then s i
    else s ⟨i.val - 1, by omega⟩

def chainSeeds6 : TaintMap 6 :=
  fun i => i.val == 0

def chainKernel6 : CryptoKernel 6 where
  seeds := chainSeeds6
  step := chainStep6
  sinks := [⟨5, by omega⟩]
  eval := chainEval6
  step_mono := by
    intro a b hab i hi
    unfold chainStep6 at hi ⊢
    by_cases h0 : i.val = 0
    · simp [h0] at hi ⊢
      exact hab i hi
    · simp only [beq_iff_eq, h0, ↓reduceIte, Bool.or_eq_true] at hi ⊢
      cases hi with
      | inl h1 => exact Or.inl (hab i h1)
      | inr h2 => exact Or.inr (hab ⟨i.val - 1, by omega⟩ h2)
  step_inf := by
    intro a i hi
    unfold chainStep6
    by_cases h0 : i.val = 0
    · simp [h0, hi]
    · simp [h0, hi]
  eval_respects_taint := by
    intro m s1 s2 hlow i hi
    unfold chainStep6 at hi
    unfold chainEval6
    by_cases h0 : i.val = 0
    · simp only [beq_iff_eq, h0, ↓reduceIte] at hi ⊢
      exact hlow i hi
    · simp only [beq_iff_eq, h0, ↓reduceIte, Bool.or_eq_false_iff] at hi ⊢
      exact hlow ⟨i.val - 1, by omega⟩ hi.2

/-- Two initial states differing ONLY at secret seed node `0` (`0` vs `42`). -/
def secretStateA : ValState 6 := fun _ => 0
def secretStateB : ValState 6 := fun i => if i.val == 0 then 42 else 0

/-- Negative control: With `cap = 3` (4 iterations = `KV[#max_fp_iters]`),
    the fail-open verifier WRONGLY ACCEPTS `chainKernel6` even though secret `0`
    leaks to observable sink `5` in 5 steps (`0 ≠ 42`), whereas the fail-closed
    verifier REJECTS it with `.fixpointCapExceeded`. -/
theorem neg_ctrl_fail_open_leaks_and_fail_closed_rejects :
    verifyCryptosafeFailClosed chainKernel6 3 = .reject .fixpointCapExceeded ∧
    (∃ m, verifyCryptosafeFailOpen chainKernel6 3 = .accept m) ∧
    (∀ i : Fin 6, chainSeeds6 i = false → secretStateA i = secretStateB i) ∧
    (Nat.repeat chainKernel6.eval 5 secretStateA) ⟨5, by omega⟩ ≠
      (Nat.repeat chainKernel6.eval 5 secretStateB) ⟨5, by omega⟩ := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rfl
  · exact ⟨(runFixpoint chainKernel6.step chainKernel6.seeds 3).finalMap, rfl⟩
  · intro i hi
    unfold chainSeeds6 at hi
    unfold secretStateA secretStateB
    simp [hi]
  · decide

/-- With a sufficient cap (`cap = 5`), `runFixpoint` converges to all-tainted and
    `verifyCryptosafeFailClosed` rejects with `.taintSinkLeak`. -/
theorem chainKernel6_converged_rejects_sink_leak :
    verifyCryptosafeFailClosed chainKernel6 5 = .reject .taintSinkLeak := by
  rfl


/-! ## Part 4: Master Soundness Theorem & Zero-Trust Axiom Audits -/

/-- Master Soundness Theorem unifying all three pillars:
      1. `OpGroupNonUniformShuffleDown (348)` requires `GroupNonUniformShuffleRelative (66)`,
         and `GroupNonUniformShuffle (65)` alone is insufficient.
      2. `"main\0"` packs to `[0x6E69616D, 0x00000000]` (2 words, `OpEntryPoint` `wc = 5`),
         whereas `0x6E69622F` decodes to `"/bin"` (`≠ "main"`).
      3. Fail-closed taint-fixpoint rejection on iteration-cap expiry preserves `@cryptosafe`
         non-interference for all kernels and execution lengths. -/
theorem gpu_spirv_subgroup_cap_master_sound :
    (∀ declared,
      opcodeCapSatisfied declared OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN ↔
        CAP_GROUP_NON_UNIFORM_SHUFFLE_RELATIVE ∈ declared) ∧
    (¬ opcodeCapSatisfied [CAP_GROUP_NON_UNIFORM_SHUFFLE] OP_GROUP_NON_UNIFORM_SHUFFLE_DOWN) ∧
    (packLiteralString MAIN_BYTES = [0x6E69616D, 0x00000000] ∧
      (packLiteralString MAIN_BYTES).length = 2 ∧
      (encodeOpEntryPoint 5 1 MAIN_BYTES []).length = 5 ∧
      unpackWord4 BUGGY_WORD_0x6E69622F = SLASH_BIN_BYTES ∧
      asciiBytesToString SLASH_BIN_BYTES = "/bin" ∧
      asciiBytesToString SLASH_BIN_BYTES ≠ asciiBytesToString MAIN_BYTES) ∧
    (∀ (n : Nat) (k : CryptoKernel n) (cap : Nat) (fix : TaintMap n),
      verifyCryptosafeFailClosed k cap = .accept fix →
      ∀ (s1 s2 : ValState n), lowEquiv fix s1 s2 →
      ∀ (steps : Nat) (sink : Fin n), sink ∈ k.sinks →
        (Nat.repeat k.eval steps s1) sink = (Nat.repeat k.eval steps s2) sink) := by
  refine ⟨shuffleDown_requires_shuffleRelative,
          shuffleCap65_alone_insufficient_for_shuffleDown,
          ?_,
          fun _ k cap fix hacc s1 s2 hlow steps sink hsink =>
            fail_closed_fixpoint_preserves_cryptosafe_noninterference
              k cap fix hacc s1 s2 hlow steps sink hsink⟩
  have ⟨h1, h2, h3, _, _, _⟩ := main_entry_point_packing_exact
  have ⟨h4, _, h5, h6, _⟩ := word_0x6E69622F_decodes_to_slash_bin_ne_main
  exact ⟨h1, h2, h3, h4, h5, h6⟩

/-! ### Zero-Trust Kernel Axiom Audits -/

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.shuffleDown_requires_shuffleRelative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.shuffleDown_requires_shuffleRelative

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.shuffleCap65_alone_insufficient_for_shuffleDown' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.shuffleCap65_alone_insufficient_for_shuffleDown

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.neg_ctrl_buggy_warpReduce_rejected' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.neg_ctrl_buggy_warpReduce_rejected

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.fixed_warpReduce_accepted' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.fixed_warpReduce_accepted

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.unpack_packLiteralString_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.unpack_packLiteralString_roundtrip

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.main_entry_point_packing_exact' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.main_entry_point_packing_exact

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.word_0x6E69622F_decodes_to_slash_bin_ne_main' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.word_0x6E69622F_decodes_to_slash_bin_ne_main

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.fail_closed_fixpoint_preserves_cryptosafe_noninterference' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.fail_closed_fixpoint_preserves_cryptosafe_noninterference

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.neg_ctrl_fail_open_leaks_and_fail_closed_rejects' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.neg_ctrl_fail_open_leaks_and_fail_closed_rejects

/-- info: 'ZedVerify.GpuSpirvSubgroupCapSound.gpu_spirv_subgroup_cap_master_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.GpuSpirvSubgroupCapSound.gpu_spirv_subgroup_cap_master_sound

end ZedVerify.GpuSpirvSubgroupCapSound
