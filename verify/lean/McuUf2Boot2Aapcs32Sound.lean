/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs (Audit #20 P0-1 / P0-2 / P0-4):
  MCU Cortex-M / RP2040 UF2 Block Framing (`magicEnd = 0x0AB16F30`),
  RP2040 `boot2` Handoff (`VTOR = 0x10000100`, `MSP`, `PC = Reset_Handler`, Progress),
  and AAPCS32 8-Byte Stack Alignment + Callee-Saved `r4..r7` Preservation
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/McuUf2Boot2Aapcs32Sound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `extern`,
  zero `partial`, zero `Lean.ofReduceBool`) proving three MCU backend pillars
  plus explicit fail-closed negative-control counterexamples:

    Part 1 — Microsoft UF2 512-Byte Block Framing & Round-Trip Validation (Audit #20 P0-1)
      - Spec constants matching `zed/backend/mcu_cortex_m/hex_uf2.zed` with corrected
        `magicEnd = 0x0AB16F30` (proved distinct from buggy `0x0AB15F30`, diff `0x1000`)
      - Little-endian 32-bit word encode/decode exact round-trip (`decodeU32Le (encodeU32Le w) = w`)
      - 512-byte UF2 block serialization and deserialization exact round-trip (`parseBlock ∘ serializeBlock`)
      - Single-block and multi-block UF2 emit-then-verify soundness: validates `.ok` and
        reconstructs the exact original ROM payload bytes
      - Fail-closed rejection: ANY corrupted `magicEnd ≠ 0x0AB16F30` (including the buggy
        `0x0AB15F30` or any single-byte corruption at offsets `508..511`) fails with `.badMagicEnd`

    Part 2 — RP2040 `boot2` Handoff & Progress Semantics (Audit #20 P0-2)
      - Operational Thumb-1 / ARMv6-M machine model with `regs`, `msp`, `vtor` (MMIO `0xE000ED08`),
        and 32-bit word memory
      - Proves `VTOR = 0x10000100` satisfies ARMv6-M 128-byte and 256-byte `VTOR.TBLOFF` alignment
      - Proves `rp2040Boot2HandoffProg` sets `VTOR = 0x10000100`, loads `MSP` from `[0x10000100]`,
        and branches `PC` to `Reset_Handler` from `[0x10000104]` in 6 steps
      - Proves progress (`PC` exits the 256-byte `boot2` region `[0x10000000, 0x10000100)` and
        reaches `Reset_Handler` with Thumb bit set — never stuck in `B .`)
      - Proves 8-byte alignment of `MSP` / `SP` upon entry to `Reset_Handler`
      - Negative control: proves the buggy `MOVS r0, #0; NOP; B .` stub stalls forever at `B .`
        for all `k ≥ 2` steps without ever writing `VTOR`, `MSP`, or reaching `Reset_Handler`

    Part 3 — AAPCS32 8-Byte Stack Alignment & Callee-Saved `r4..r7` Preservation (Audit #20 P0-4)
      - Concrete full-descending ARM Thumb-1 stack/register semantics (`PUSH`, `POP`, `SUB/ADD sp`)
      - Frame planner computing 4-byte alignment padding so `totalFrameBytes % 8 = 0` for any
        subset of `{r4, r5, r6, r7}` + `lr` and any 4-byte-aligned local spill size
      - Proves 8-byte `SP` alignment holds inside the function body (at every nested call site)
        whenever entry `SP % 8 = 0`
      - Proves prologue + arbitrary non-corrupting body + epilogue restores exact `SP`,
        all saved callee-saved registers `r4..r7`, and `PC = caller LR`
      - Negative controls: unpadded odd-register `PUSH` (e.g., `{r4, r5, lr}` or `{r4..r7, lr}`)
        breaks `SP % 8 = 0` (`SP % 8 = 4`); omitting `r4` from `PUSH`/`POP` leaks clobbered `r4`

    Part 4 — Explicit Fail-Closed Negative Controls & `#guard_msgs in #print axioms` Verification

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/McuUf2Boot2Aapcs32Sound.lean
-/

namespace ZedVerify.McuUf2Boot2Aapcs32Sound

/-! ============================================================================
    Part 1: Microsoft UF2 512-Byte Block Framing & Round-Trip Validation
    ============================================================================ -/

/-- Microsoft UF2 first magic word (`"UF2\n"` = `0x0A324655`). -/
def uf2MagicStart0 : Nat := 0x0A324655

/-- Microsoft UF2 second magic word (`0x9E5D5157`). -/
def uf2MagicStart1 : Nat := 0x9E5D5157

/-- Microsoft UF2 specification final magic word (`0x0AB16F30` = `179400496`). -/
def uf2MagicEndSpec : Nat := 0x0AB16F30

/-- Buggy final magic word caught by Audit #20 P0-1 (`0x0AB15F30` = `179396400`). -/
def uf2MagicEndBuggy : Nat := 0x0AB15F30

/-- UF2 flag indicating `familyID` is present (`0x00002000`). -/
def uf2FlagFamilyPresent : Nat := 0x00002000

/-- Fixed UF2 block size in bytes (`512`). -/
def uf2BlockSize : Nat := 512

/-- Maximum ROM payload bytes per UF2 block (`256`). -/
def uf2PayloadMax : Nat := 256

/-- Fixed UF2 data field size in bytes (`476`, bytes `32..507`). -/
def uf2DataFieldLen : Nat := 476

/-- Byte offset of `magicEnd` inside a 512-byte UF2 block (`508`). -/
def uf2OffMagicEnd : Nat := 508

/-- Official Microsoft UF2 family ID for Raspberry Pi RP2040 (`0xE48BFF56`). -/
def uf2FamilyRp2040 : Nat := 0xE48BFF56

/-- Audit #20 P0-1: the spec `magicEnd` (`0x0AB16F30`) is strictly distinct from the buggy
    `0x0AB15F30` (differing by `0x1000`, bit 12). -/
theorem uf2MagicEndSpec_ne_buggy : uf2MagicEndSpec ≠ uf2MagicEndBuggy := by
  decide

theorem uf2MagicEnd_diff_exact : uf2MagicEndSpec - uf2MagicEndBuggy = 0x1000 := by
  decide

/-- Encode a 32-bit unsigned integer into 4 little-endian bytes. -/
def encodeU32Le (w : Nat) : List Nat :=
  [w % 256, (w / 256) % 256, (w / 65536) % 256, (w / 16777216) % 256]

/-- Decode 4 little-endian bytes into a 32-bit unsigned integer. -/
def decodeU32Le : List Nat → Nat
  | [b0, b1, b2, b3] => b0 + b1 * 256 + b2 * 65536 + b3 * 16777216
  | _ => 0

theorem encodeU32Le_length (w : Nat) : (encodeU32Le w).length = 4 := rfl

theorem decodeU32Le_encodeU32Le (w : Nat) (hw : w < 2 ^ 32) :
    decodeU32Le (encodeU32Le w) = w := by
  simp only [encodeU32Le, decodeU32Le]
  omega

/-- Every byte emitted by `encodeU32Le` is a valid byte (`< 256`). -/
theorem encodeU32Le_bytes_lt_256 (w : Nat) :
    ∀ b ∈ encodeU32Le w, b < 256 := by
  intro b hb
  simp only [encodeU32Le, List.mem_cons, List.not_mem_nil, or_false] at hb
  rcases hb with rfl | rfl | rfl | rfl <;> omega

/-- List slicing helper: `(xs ++ ys).take xs.length = xs`. -/
theorem list_take_append_exact {α : Type} (xs ys : List α) :
    (xs ++ ys).take xs.length = xs := by
  induction xs with
  | nil => simp
  | cons x rest ih => simp [ih]

/-- Exact byte slice `[off, off + len)` helper. -/
def sliceBytes (bs : List Nat) (off len : Nat) : List Nat :=
  (bs.drop off).take len

/-- Fail-closed UF2 verification error codes matching `UF2_ERR` in `hex_uf2.zed`. -/
inductive Uf2Err where
  | ok
  | badSize
  | badMagic0
  | badMagic1
  | badMagicEnd
  | badFlags
  | badBlockSeq
  | badPayloadLen
  | badFamily
  | emptyImage
  deriving DecidableEq, Repr

/-- Structured representation of a 512-byte Microsoft UF2 block. -/
structure Uf2Block where
  magic0      : Nat
  magic1      : Nat
  flags       : Nat
  targetAddr  : Nat
  payloadSize : Nat
  blockNo     : Nat
  numBlocks   : Nat
  familyId    : Nat
  data        : List Nat
  magicEnd    : Nat
  deriving DecidableEq, Repr

/-- Header-field 32-bit bounds and exact 476-byte data field length. -/
def Uf2Block.wfWire (b : Uf2Block) : Prop :=
  b.magic0 < 2 ^ 32 ∧
  b.magic1 < 2 ^ 32 ∧
  b.flags < 2 ^ 32 ∧
  b.targetAddr < 2 ^ 32 ∧
  b.payloadSize < 2 ^ 32 ∧
  b.blockNo < 2 ^ 32 ∧
  b.numBlocks < 2 ^ 32 ∧
  b.familyId < 2 ^ 32 ∧
  b.magicEnd < 2 ^ 32 ∧
  b.data.length = uf2DataFieldLen

/-- Serialize a `Uf2Block` into its 512-byte wire encoding. -/
def serializeBlock (b : Uf2Block) : List Nat :=
  encodeU32Le b.magic0 ++
  encodeU32Le b.magic1 ++
  encodeU32Le b.flags ++
  encodeU32Le b.targetAddr ++
  encodeU32Le b.payloadSize ++
  encodeU32Le b.blockNo ++
  encodeU32Le b.numBlocks ++
  encodeU32Le b.familyId ++
  b.data ++
  encodeU32Le b.magicEnd

theorem serializeBlock_length (b : Uf2Block) (hd : b.data.length = uf2DataFieldLen) :
    (serializeBlock b).length = uf2BlockSize := by
  simp only [serializeBlock, List.length_append, encodeU32Le_length, hd, uf2DataFieldLen,
    uf2BlockSize]

/-- Parse a 512-byte wire buffer into a `Uf2Block`. Returns `none` if length ≠ 512. -/
def parseBlock (bs : List Nat) : Option Uf2Block :=
  if bs.length != uf2BlockSize then
    none
  else
    some {
      magic0      := decodeU32Le (sliceBytes bs 0 4)
      magic1      := decodeU32Le (sliceBytes bs 4 4)
      flags       := decodeU32Le (sliceBytes bs 8 4)
      targetAddr  := decodeU32Le (sliceBytes bs 12 4)
      payloadSize := decodeU32Le (sliceBytes bs 16 4)
      blockNo     := decodeU32Le (sliceBytes bs 20 4)
      numBlocks   := decodeU32Le (sliceBytes bs 24 4)
      familyId    := decodeU32Le (sliceBytes bs 28 4)
      data        := sliceBytes bs 32 uf2DataFieldLen
      magicEnd    := decodeU32Le (sliceBytes bs uf2OffMagicEnd 4)
    }

private theorem slice_append_right (xs ys : List Nat) (off len : Nat)
    (h : xs.length ≤ off) :
    sliceBytes (xs ++ ys) off len = sliceBytes ys (off - xs.length) len := by
  simp only [sliceBytes, List.drop_append]
  have h1 : xs.drop off = [] := List.drop_eq_nil_of_le h
  simp [h1]

private theorem slice_exact_prefix_len (xs ys : List Nat) (n : Nat) (h : xs.length = n) :
    sliceBytes (xs ++ ys) 0 n = xs := by
  subst h
  simp [sliceBytes]

private theorem slice_mid (pre mid suf : List Nat) (off len : Nat)
    (hPre : pre.length = off) (hMid : mid.length = len) :
    sliceBytes (pre ++ mid ++ suf) off len = mid := by
  rw [List.append_assoc, slice_append_right pre (mid ++ suf) off len (by omega), hPre, Nat.sub_self]
  exact slice_exact_prefix_len mid suf len hMid

/-- Exact byte-level round-trip for every well-formed 512-byte UF2 block. -/
theorem parseBlock_serializeBlock (b : Uf2Block) (hwf : b.wfWire) :
    parseBlock (serializeBlock b) = some b := by
  rcases hwf with ⟨hm0, hm1, hfl, hta, hps, hbn, hnb, hfa, hme, hdl⟩
  have hlen : (serializeBlock b).length = uf2BlockSize := serializeBlock_length b hdl
  have hs0 : sliceBytes (serializeBlock b) 0 4 = encodeU32Le b.magic0 := by
    have heq : serializeBlock b =
        [] ++ encodeU32Le b.magic0 ++
        (encodeU32Le b.magic1 ++ encodeU32Le b.flags ++ encodeU32Le b.targetAddr ++
         encodeU32Le b.payloadSize ++ encodeU32Le b.blockNo ++ encodeU32Le b.numBlocks ++
         encodeU32Le b.familyId ++ b.data ++ encodeU32Le b.magicEnd) := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]; exact slice_mid _ _ _ 0 4 rfl (encodeU32Le_length _)
  have hs4 : sliceBytes (serializeBlock b) 4 4 = encodeU32Le b.magic1 := by
    have heq : serializeBlock b =
        encodeU32Le b.magic0 ++ encodeU32Le b.magic1 ++
        (encodeU32Le b.flags ++ encodeU32Le b.targetAddr ++ encodeU32Le b.payloadSize ++
         encodeU32Le b.blockNo ++ encodeU32Le b.numBlocks ++ encodeU32Le b.familyId ++
         b.data ++ encodeU32Le b.magicEnd) := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]; exact slice_mid _ _ _ 4 4 (by simp [encodeU32Le_length]) (encodeU32Le_length _)
  have hs8 : sliceBytes (serializeBlock b) 8 4 = encodeU32Le b.flags := by
    have heq : serializeBlock b =
        (encodeU32Le b.magic0 ++ encodeU32Le b.magic1) ++ encodeU32Le b.flags ++
        (encodeU32Le b.targetAddr ++ encodeU32Le b.payloadSize ++ encodeU32Le b.blockNo ++
         encodeU32Le b.numBlocks ++ encodeU32Le b.familyId ++ b.data ++ encodeU32Le b.magicEnd) := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]; exact slice_mid _ _ _ 8 4 (by simp [encodeU32Le_length]) (encodeU32Le_length _)
  have hs12 : sliceBytes (serializeBlock b) 12 4 = encodeU32Le b.targetAddr := by
    have heq : serializeBlock b =
        (encodeU32Le b.magic0 ++ encodeU32Le b.magic1 ++ encodeU32Le b.flags) ++
        encodeU32Le b.targetAddr ++
        (encodeU32Le b.payloadSize ++ encodeU32Le b.blockNo ++ encodeU32Le b.numBlocks ++
         encodeU32Le b.familyId ++ b.data ++ encodeU32Le b.magicEnd) := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]; exact slice_mid _ _ _ 12 4 (by simp [encodeU32Le_length]) (encodeU32Le_length _)
  have hs16 : sliceBytes (serializeBlock b) 16 4 = encodeU32Le b.payloadSize := by
    have heq : serializeBlock b =
        (encodeU32Le b.magic0 ++ encodeU32Le b.magic1 ++ encodeU32Le b.flags ++
         encodeU32Le b.targetAddr) ++
        encodeU32Le b.payloadSize ++
        (encodeU32Le b.blockNo ++ encodeU32Le b.numBlocks ++ encodeU32Le b.familyId ++
         b.data ++ encodeU32Le b.magicEnd) := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]; exact slice_mid _ _ _ 16 4 (by simp [encodeU32Le_length]) (encodeU32Le_length _)
  have hs20 : sliceBytes (serializeBlock b) 20 4 = encodeU32Le b.blockNo := by
    have heq : serializeBlock b =
        (encodeU32Le b.magic0 ++ encodeU32Le b.magic1 ++ encodeU32Le b.flags ++
         encodeU32Le b.targetAddr ++ encodeU32Le b.payloadSize) ++
        encodeU32Le b.blockNo ++
        (encodeU32Le b.numBlocks ++ encodeU32Le b.familyId ++ b.data ++ encodeU32Le b.magicEnd) := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]; exact slice_mid _ _ _ 20 4 (by simp [encodeU32Le_length]) (encodeU32Le_length _)
  have hs24 : sliceBytes (serializeBlock b) 24 4 = encodeU32Le b.numBlocks := by
    have heq : serializeBlock b =
        (encodeU32Le b.magic0 ++ encodeU32Le b.magic1 ++ encodeU32Le b.flags ++
         encodeU32Le b.targetAddr ++ encodeU32Le b.payloadSize ++ encodeU32Le b.blockNo) ++
        encodeU32Le b.numBlocks ++
        (encodeU32Le b.familyId ++ b.data ++ encodeU32Le b.magicEnd) := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]; exact slice_mid _ _ _ 24 4 (by simp [encodeU32Le_length]) (encodeU32Le_length _)
  have hs28 : sliceBytes (serializeBlock b) 28 4 = encodeU32Le b.familyId := by
    have heq : serializeBlock b =
        (encodeU32Le b.magic0 ++ encodeU32Le b.magic1 ++ encodeU32Le b.flags ++
         encodeU32Le b.targetAddr ++ encodeU32Le b.payloadSize ++ encodeU32Le b.blockNo ++
         encodeU32Le b.numBlocks) ++
        encodeU32Le b.familyId ++
        (b.data ++ encodeU32Le b.magicEnd) := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]; exact slice_mid _ _ _ 28 4 (by simp [encodeU32Le_length]) (encodeU32Le_length _)
  have hs32 : sliceBytes (serializeBlock b) 32 uf2DataFieldLen = b.data := by
    have heq : serializeBlock b =
        (encodeU32Le b.magic0 ++ encodeU32Le b.magic1 ++ encodeU32Le b.flags ++
         encodeU32Le b.targetAddr ++ encodeU32Le b.payloadSize ++ encodeU32Le b.blockNo ++
         encodeU32Le b.numBlocks ++ encodeU32Le b.familyId) ++
        b.data ++ encodeU32Le b.magicEnd := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]; exact slice_mid _ _ _ 32 uf2DataFieldLen (by simp [encodeU32Le_length]) hdl
  have hs508 : sliceBytes (serializeBlock b) uf2OffMagicEnd 4 = encodeU32Le b.magicEnd := by
    have heq : serializeBlock b =
        (encodeU32Le b.magic0 ++ encodeU32Le b.magic1 ++ encodeU32Le b.flags ++
         encodeU32Le b.targetAddr ++ encodeU32Le b.payloadSize ++ encodeU32Le b.blockNo ++
         encodeU32Le b.numBlocks ++ encodeU32Le b.familyId ++ b.data) ++
        encodeU32Le b.magicEnd ++ [] := by
      simp [serializeBlock, List.append_assoc]
    rw [heq]
    exact slice_mid _ _ _ uf2OffMagicEnd 4
      (by simp [encodeU32Le_length, hdl, uf2DataFieldLen, uf2OffMagicEnd])
      (encodeU32Le_length _)
  simp only [parseBlock, hlen, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
    hs0, hs4, hs8, hs12, hs16, hs20, hs24, hs28, hs32, hs508,
    decodeU32Le_encodeU32Le b.magic0 hm0,
    decodeU32Le_encodeU32Le b.magic1 hm1,
    decodeU32Le_encodeU32Le b.flags hfl,
    decodeU32Le_encodeU32Le b.targetAddr hta,
    decodeU32Le_encodeU32Le b.payloadSize hps,
    decodeU32Le_encodeU32Le b.blockNo hbn,
    decodeU32Le_encodeU32Le b.numBlocks hnb,
    decodeU32Le_encodeU32Le b.familyId hfa,
    decodeU32Le_encodeU32Le b.magicEnd hme]

/-- Construct a specification-compliant UF2 block (`magicEnd = 0x0AB16F30`). -/
def mkSpecBlock (baseAddr familyId blockNo numBlocks : Nat) (payload : List Nat) : Uf2Block :=
  {
    magic0      := uf2MagicStart0
    magic1      := uf2MagicStart1
    flags       := uf2FlagFamilyPresent
    targetAddr  := baseAddr + blockNo * uf2PayloadMax
    payloadSize := payload.length
    blockNo     := blockNo
    numBlocks   := numBlocks
    familyId    := familyId
    data        := payload ++ List.replicate (uf2DataFieldLen - payload.length) 0
    magicEnd    := uf2MagicEndSpec
  }

/-- Fail-closed UF2 block validator matching `verify_uf2` in `hex_uf2.zed` with spec `magicEnd`. -/
def validateBlock (expectedSeq expectedTotal expectedFamily : Nat) (b : Uf2Block) : Uf2Err :=
  if b.magic0 != uf2MagicStart0 then
    .badMagic0
  else if b.magic1 != uf2MagicStart1 then
    .badMagic1
  else if b.magicEnd != uf2MagicEndSpec then
    .badMagicEnd
  else if b.flags != uf2FlagFamilyPresent then
    .badFlags
  else if b.blockNo != expectedSeq || b.numBlocks != expectedTotal then
    .badBlockSeq
  else if b.payloadSize == 0 || b.payloadSize > uf2PayloadMax || b.data.length != uf2DataFieldLen then
    .badPayloadLen
  else if b.familyId != expectedFamily then
    .badFamily
  else
    .ok

/-- Verify a serialized 512-byte UF2 block and extract its ROM payload bytes. -/
def verifyBlockBytes (expectedSeq expectedTotal expectedFamily : Nat)
    (bs : List Nat) : Uf2Err × List Nat :=
  match parseBlock bs with
  | none => (.badSize, [])
  | some b =>
    match validateBlock expectedSeq expectedTotal expectedFamily b with
    | .ok => (.ok, b.data.take b.payloadSize)
    | err => (err, [])

/-- Main Theorem 1A (Audit #20 P0-1): Any spec-constructed UF2 block (`magicEnd = 0x0AB16F30`)
    round-trips through 512-byte wire serialization/deserialization, validates `.ok`, and
    reconstructs the exact payload bytes. -/
theorem uf2_block_roundtrip_valid
    (baseAddr familyId blockNo numBlocks : Nat) (payload : List Nat)
    (hpayLo : 0 < payload.length) (hpayHi : payload.length ≤ uf2PayloadMax)
    (hAddr : baseAddr + blockNo * uf2PayloadMax < 2 ^ 32)
    (hBn : blockNo < 2 ^ 32) (hNb : numBlocks < 2 ^ 32) (hFam : familyId < 2 ^ 32) :
    verifyBlockBytes blockNo numBlocks familyId
      (serializeBlock (mkSpecBlock baseAddr familyId blockNo numBlocks payload)) =
      (.ok, payload) := by
  let b := mkSpecBlock baseAddr familyId blockNo numBlocks payload
  have hdl : b.data.length = uf2DataFieldLen := by
    simp only [b, mkSpecBlock, List.length_append, List.length_replicate, uf2DataFieldLen,
      uf2PayloadMax] at *
    omega
  have hwf : b.wfWire := by
    refine ⟨?_, ?_, ?_, hAddr, ?_, hBn, hNb, hFam, ?_, hdl⟩
    · simp only [b, mkSpecBlock]; decide
    · simp only [b, mkSpecBlock]; decide
    · simp only [b, mkSpecBlock]; decide
    · simp only [b, mkSpecBlock, uf2PayloadMax] at *; omega
    · simp only [b, mkSpecBlock]; decide
  have hparse : parseBlock (serializeBlock b) = some b := parseBlock_serializeBlock b hwf
  have hval : validateBlock blockNo numBlocks familyId b = .ok := by
    have h1 : (payload.length == 0) = false := by
      cases h : payload.length with
      | zero => omega
      | succ n => rfl
    have h2 : decide (payload.length > 256) = false := by
      simp only [decide_eq_false_iff_not, uf2PayloadMax] at hpayHi ⊢; omega
    have h3 : (b.data.length != uf2DataFieldLen) = false := by
      simp [hdl]
    simp only [validateBlock, b, mkSpecBlock, bne_self_eq_false, Bool.false_eq_true, ↓reduceIte,
      Bool.false_or, uf2PayloadMax, h1, h2]
    have hdl' : (payload ++ List.replicate (uf2DataFieldLen - payload.length) 0).length =
        uf2DataFieldLen := hdl
    simp [hdl']
  have htake : b.data.take b.payloadSize = payload := by
    simp only [b, mkSpecBlock]
    exact list_take_append_exact payload (List.replicate (uf2DataFieldLen - payload.length) 0)
  change verifyBlockBytes blockNo numBlocks familyId (serializeBlock b) = (.ok, payload)
  simp only [verifyBlockBytes, hparse, hval, htake]

/-- Main Theorem 1B (Audit #20 P0-1): Corrupting `magicEnd` to ANY value `m ≠ 0x0AB16F30`
    (including the buggy `0x0AB15F30`) is rejected fail-closed with `.badMagicEnd`! -/
theorem uf2_rejects_corrupted_magicEnd
    (baseAddr familyId blockNo numBlocks badMagicEnd : Nat) (payload : List Nat)
    (hBad : badMagicEnd ≠ uf2MagicEndSpec) (hBad32 : badMagicEnd < 2 ^ 32)
    (hpayHi : payload.length ≤ uf2PayloadMax)
    (hAddr : baseAddr + blockNo * uf2PayloadMax < 2 ^ 32)
    (hBn : blockNo < 2 ^ 32) (hNb : numBlocks < 2 ^ 32) (hFam : familyId < 2 ^ 32) :
    verifyBlockBytes blockNo numBlocks familyId
      (serializeBlock { mkSpecBlock baseAddr familyId blockNo numBlocks payload with
                        magicEnd := badMagicEnd }) =
      (.badMagicEnd, []) := by
  let b := { mkSpecBlock baseAddr familyId blockNo numBlocks payload with magicEnd := badMagicEnd }
  have hdl : b.data.length = uf2DataFieldLen := by
    simp only [b, mkSpecBlock, List.length_append, List.length_replicate, uf2DataFieldLen,
      uf2PayloadMax] at *
    omega
  have hwf : b.wfWire := by
    refine ⟨?_, ?_, ?_, hAddr, ?_, hBn, hNb, hFam, hBad32, hdl⟩
    · simp only [b, mkSpecBlock]; decide
    · simp only [b, mkSpecBlock]; decide
    · simp only [b, mkSpecBlock]; decide
    · simp only [b, mkSpecBlock, uf2PayloadMax] at *; omega
  have hparse : parseBlock (serializeBlock b) = some b := parseBlock_serializeBlock b hwf
  have hne : (badMagicEnd != uf2MagicEndSpec) = true := by
    simp [bne_iff_ne, hBad]
  have hval : validateBlock blockNo numBlocks familyId b = .badMagicEnd := by
    simp [validateBlock, b, mkSpecBlock, hne]
  change verifyBlockBytes blockNo numBlocks familyId (serializeBlock b) = (.badMagicEnd, [])
  simp only [verifyBlockBytes, hparse, hval]

/-- Multi-block UF2 image emission from a list of payload chunks. -/
def emitUf2ImageAux (baseAddr familyId seq total : Nat) : List (List Nat) → List (List Nat)
  | [] => []
  | chunk :: rest =>
    serializeBlock (mkSpecBlock baseAddr familyId seq total chunk) ::
      emitUf2ImageAux baseAddr familyId (seq + 1) total rest

/-- Multi-block UF2 image verification reconstructing concatenated ROM bytes. -/
def verifyUf2ImageAux (seq total familyId : Nat) : List (List Nat) → Uf2Err × List Nat
  | [] => (.ok, [])
  | blk :: rest =>
    match verifyBlockBytes seq total familyId blk with
    | (.ok, payload) =>
      match verifyUf2ImageAux (seq + 1) total familyId rest with
      | (.ok, more) => (.ok, payload ++ more)
      | (err, _) => (err, [])
    | (err, _) => (err, [])

/-- Main Theorem 1C: Multi-block UF2 image emission and verification round-trips across any
    number of blocks, reconstructing the exact concatenated ROM byte stream `chunks.flatten`. -/
theorem uf2_multi_block_roundtrip
    (baseAddr familyId seq total : Nat) (chunks : List (List Nat))
    (hChunks : ∀ c ∈ chunks, 0 < c.length ∧ c.length ≤ uf2PayloadMax)
    (hAddr : baseAddr + (seq + chunks.length) * uf2PayloadMax < 2 ^ 32)
    (hSeq : seq + chunks.length < 2 ^ 32)
    (hTot : total < 2 ^ 32) (hFam : familyId < 2 ^ 32) :
    verifyUf2ImageAux seq total familyId (emitUf2ImageAux baseAddr familyId seq total chunks) =
      (.ok, chunks.flatten) := by
  induction chunks generalizing seq with
  | nil => simp [emitUf2ImageAux, verifyUf2ImageAux]
  | cons c rest ih =>
    have hc := hChunks c (by simp)
    have hrest : ∀ c' ∈ rest, 0 < c'.length ∧ c'.length ≤ uf2PayloadMax := fun c' hc' =>
      hChunks c' (by simp [hc'])
    have hAddrCur : baseAddr + seq * uf2PayloadMax < 2 ^ 32 := by
      simp only [List.length_cons] at hAddr
      have hmul : seq * uf2PayloadMax ≤ (seq + (rest.length + 1)) * uf2PayloadMax :=
        Nat.mul_le_mul_right uf2PayloadMax (Nat.le_add_right seq (rest.length + 1))
      exact Nat.lt_of_le_of_lt (Nat.add_le_add_left hmul baseAddr) hAddr
    have hSeqCur : seq < 2 ^ 32 := by
      simp only [List.length_cons] at hSeq; omega
    have hblk := uf2_block_roundtrip_valid baseAddr familyId seq total c hc.1 hc.2
      hAddrCur hSeqCur hTot hFam
    have hAddrNext : baseAddr + (seq + 1 + rest.length) * uf2PayloadMax < 2 ^ 32 := by
      simp only [List.length_cons] at hAddr
      have : seq + 1 + rest.length = seq + (rest.length + 1) := by omega
      rw [this]; exact hAddr
    have hSeqNext : seq + 1 + rest.length < 2 ^ 32 := by
      simp only [List.length_cons] at hSeq; omega
    have hrec := ih (seq + 1) hrest hAddrNext hSeqNext
    simp only [emitUf2ImageAux, verifyUf2ImageAux, hblk, hrec, List.flatten_cons]


/-! ============================================================================
    Part 2: RP2040 `boot2` Handoff (`VTOR = 0x10000100`, `MSP`, `PC`, Progress)
    ============================================================================ -/

/-- RP2040 XIP flash base address (`0x10000000`). -/
def rp2040XipBase : Nat := 0x10000000

/-- RP2040 mandatory stage-2 bootloader length in bytes (`256 = 0x100`). -/
def rp2040Boot2Len : Nat := 0x100

/-- RP2040 application vector table base address (`0x10000100`). -/
def rp2040VectorTableAddr : Nat := rp2040XipBase + rp2040Boot2Len

/-- ARMv6-M / Cortex-M0+ PPB `VTOR` MMIO register address (`0xE000ED08`). -/
def ppbVtorAddr : Nat := 0xE000ED08

/-- Thumb-1 `B .` (infinite self-branch) 16-bit opcode (`0xE7FE`). -/
def thumbSelfBranchOpcode : Nat := 0xE7FE

theorem rp2040VectorTableAddr_eq : rp2040VectorTableAddr = 0x10000100 := rfl

/-- `VTOR = 0x10000100` satisfies both the ARMv6-M 128-byte minimum alignment and the RP2040
    256-byte `VTOR.TBLOFF` alignment (`32` external IRQs + `16` system exceptions = `192` bytes,
    next power of two = `256` bytes). -/
theorem rp2040_vtor_aligned_256 :
    rp2040VectorTableAddr % 256 = 0 ∧ rp2040VectorTableAddr % 128 = 0 := by
  decide

/-- Register indices on Cortex-M0+ / ARMv6-M. -/
def regR0 : Fin 16 := ⟨0, by decide⟩
def regR1 : Fin 16 := ⟨1, by decide⟩
def regR4 : Fin 16 := ⟨4, by decide⟩
def regR5 : Fin 16 := ⟨5, by decide⟩
def regR6 : Fin 16 := ⟨6, by decide⟩
def regR7 : Fin 16 := ⟨7, by decide⟩
def regSP : Fin 16 := ⟨13, by decide⟩
def regLR : Fin 16 := ⟨14, by decide⟩
def regPC : Fin 16 := ⟨15, by decide⟩

/-- Total register file update helper. -/
def setReg (regs : Fin 16 → Nat) (r : Fin 16) (v : Nat) : Fin 16 → Nat :=
  fun i => if i = r then v else regs i

/-- Total memory update helper. -/
def setMem (mem : Nat → Nat) (addr v : Nat) : Nat → Nat :=
  fun a => if a = addr then v else mem a

/-- Minimal Cortex-M0+ / ARMv6-M architectural state for `boot2` handoff verification. -/
structure CortexMState where
  regs : Fin 16 → Nat
  msp  : Nat
  vtor : Nat
  mem  : Nat → Nat
  idx  : Nat

/-- Thumb-1 instruction subset sufficient for RP2040 `boot2` handoff and the buggy `B .` stub. -/
inductive Boot2Instr where
  | ldrLit (rd : Fin 16) (imm32 : Nat)
  | strWord (rt rn : Fin 16)
  | ldmia2 (rn ra rb : Fin 16)
  | msrMsp (rn : Fin 16)
  | bxReg (rm : Fin 16)
  | movsImm (rd : Fin 16) (imm8 : Nat)
  | nop
  | branchSelf
  deriving DecidableEq, Repr

/-- Single-instruction operational semantics of a `Boot2Instr`. -/
def stepBoot2Instr (s : CortexMState) : Boot2Instr → CortexMState
  | .ldrLit rd imm32 =>
    { s with regs := setReg s.regs rd imm32, idx := s.idx + 1 }
  | .strWord rt rn =>
    let addr := s.regs rn
    let v := s.regs rt
    if addr == ppbVtorAddr then
      { s with vtor := v, idx := s.idx + 1 }
    else
      { s with mem := setMem s.mem addr v, idx := s.idx + 1 }
  | .ldmia2 rn ra rb =>
    let base := s.regs rn
    let w0 := s.mem base
    let w1 := s.mem (base + 4)
    let r1 := setReg s.regs rn (base + 8)
    let r2 := setReg r1 ra w0
    let r3 := setReg r2 rb w1
    { s with regs := r3, idx := s.idx + 1 }
  | .msrMsp rn =>
    let spVal := s.regs rn
    { s with msp := spVal, regs := setReg s.regs regSP spVal, idx := s.idx + 1 }
  | .bxReg rm =>
    let target := s.regs rm
    { s with regs := setReg s.regs regPC target, idx := s.idx + 1 }
  | .movsImm rd imm8 =>
    { s with regs := setReg s.regs rd imm8, idx := s.idx + 1 }
  | .nop =>
    { s with idx := s.idx + 1 }
  | .branchSelf =>
    -- `B .` (`0xE7FE`) jumps to its own instruction index (infinite stall).
    s

/-- Fetch and execute one step of a `boot2` program (halts cleanly once `idx ≥ prog.length`). -/
def stepBoot2Prog (prog : List Boot2Instr) (s : CortexMState) : CortexMState :=
  match prog[s.idx]? with
  | none => s
  | some ins => stepBoot2Instr s ins

/-- Execute `n` steps of a `boot2` program. -/
def runBoot2Prog (prog : List Boot2Instr) : Nat → CortexMState → CortexMState
  | 0, s => s
  | n + 1, s => runBoot2Prog prog n (stepBoot2Prog prog s)

/-- Specification RP2040 `boot2` vector-table handoff sequence (Audit #20 P0-2 fix):
    ```asm
      ldr   r0, =0x10000100   ; application vector table base (XIP_BASE + 0x100)
      ldr   r1, =0xE000ED08   ; PPB->VTOR
      str   r0, [r1]          ; VTOR = 0x10000100
      ldmia r0!, {r0, r1}     ; r0 = initial MSP, r1 = Reset_Handler (Thumb bit 0 = 1)
      msr   msp, r0           ; MSP = initial MSP
      bx    r1                ; PC  = Reset_Handler
    ``` -/
def rp2040Boot2HandoffProg : List Boot2Instr :=
  [
    .ldrLit regR0 rp2040VectorTableAddr,
    .ldrLit regR1 ppbVtorAddr,
    .strWord regR0 regR1,
    .ldmia2 regR0 regR0 regR1,
    .msrMsp regR0,
    .bxReg regR1
  ]

/-- Buggy RP2040 `boot2` stub before Audit #20 P0-2 (`MOVS r0, #0; NOP; B .`). -/
def rp2040Boot2BuggyStub : List Boot2Instr :=
  [
    .movsImm regR0 0,
    .nop,
    .branchSelf
  ]

/-- Main Theorem 2A (Audit #20 P0-2): Executing `rp2040Boot2HandoffProg` from entry (`idx = 0`)
    with valid vector table entries `[0x10000100] = initMsp` and `[0x10000104] = resetHandler`
    sets `VTOR = 0x10000100`, loads `MSP = SP = initMsp`, and sets `PC = resetHandler` in 6 steps. -/
theorem rp2040_boot2_handoff_sound (s0 : CortexMState) (initMsp resetHandler : Nat)
    (hIdx : s0.idx = 0)
    (hVecMsp : s0.mem rp2040VectorTableAddr = initMsp)
    (hVecReset : s0.mem (rp2040VectorTableAddr + 4) = resetHandler) :
    let sf := runBoot2Prog rp2040Boot2HandoffProg 6 s0
    sf.vtor = 0x10000100 ∧
    sf.msp = initMsp ∧
    sf.regs regSP = initMsp ∧
    sf.regs regPC = resetHandler ∧
    sf.idx = 6 := by
  simp only [runBoot2Prog, stepBoot2Prog, rp2040Boot2HandoffProg, hIdx,
    List.getElem?_cons_zero, List.getElem?_cons_succ, stepBoot2Instr, setReg,
    regR0, regR1, regSP, regPC, Fin.mk.injEq, ppbVtorAddr, beq_self_eq_true, ↓reduceIte]
  simp only [show (0 : Nat) ≠ 1 by decide, show (1 : Nat) ≠ 13 by decide,
    show (13 : Nat) ≠ 15 by decide, ↓reduceIte,
    rp2040VectorTableAddr, rp2040XipBase, rp2040Boot2Len]
  exact ⟨trivial, hVecMsp, hVecMsp, hVecReset, trivial⟩

/-- Main Theorem 2B (Progress — never stuck in `B .`): When `resetHandler` lies in application
    flash (`≥ 0x10000100`) with the Cortex-M Thumb LSB set (`resetHandler % 2 = 1`) and
    `initMsp` is 8-byte aligned (`initMsp % 8 = 0`), `rp2040Boot2HandoffProg` exits the 256-byte
    `boot2` region (`PC ≥ 0x10000100`, `PC ≠ 0x10000000`), preserves Thumb mode (`PC % 2 = 1`),
    and enters `Reset_Handler` with an 8-byte aligned `MSP` and `SP`. -/
theorem rp2040_boot2_handoff_progress (s0 : CortexMState) (initMsp resetHandler : Nat)
    (hIdx : s0.idx = 0)
    (hVecMsp : s0.mem rp2040VectorTableAddr = initMsp)
    (hVecReset : s0.mem (rp2040VectorTableAddr + 4) = resetHandler)
    (hMspAlign : initMsp % 8 = 0)
    (hThumb : resetHandler % 2 = 1)
    (hInFlash : rp2040VectorTableAddr ≤ resetHandler) :
    let sf := runBoot2Prog rp2040Boot2HandoffProg 6 s0
    sf.vtor = 0x10000100 ∧
    sf.msp % 8 = 0 ∧
    sf.regs regSP % 8 = 0 ∧
    sf.regs regPC = resetHandler ∧
    sf.regs regPC % 2 = 1 ∧
    rp2040VectorTableAddr ≤ sf.regs regPC ∧
    sf.regs regPC ≠ rp2040XipBase := by
  have h := rp2040_boot2_handoff_sound s0 initMsp resetHandler hIdx hVecMsp hVecReset
  rcases h with ⟨hv, hm, hsp, hpc, _⟩
  refine ⟨hv, ?_, ?_, hpc, ?_, ?_, ?_⟩
  · rw [hm]; exact hMspAlign
  · rw [hsp]; exact hMspAlign
  · rw [hpc]; exact hThumb
  · rw [hpc]; exact hInFlash
  · rw [hpc]
    simp only [rp2040VectorTableAddr, rp2040XipBase, rp2040Boot2Len] at hInFlash ⊢
    omega


/-! ============================================================================
    Part 3: AAPCS32 8-Byte Stack Alignment & Callee-Saved `r4..r7` Preservation
    ============================================================================ -/

/-- AAPCS32 execution state: 16 ARM registers (`r0..r15`, with `r13 = SP`, `r14 = LR`, `r15 = PC`)
    and a 32-bit word memory addressed by 4-byte-aligned byte addresses. -/
structure AapcsState where
  regs : Fin 16 → Nat
  mem  : Nat → Nat

/-- Convenience accessor for `SP` (`r13`). -/
def AapcsState.sp (s : AapcsState) : Nat := s.regs regSP

/-- Write a list of 32-bit words consecutively starting at `base` (`base + 4*i`). -/
def writeWords (mem : Nat → Nat) (base : Nat) : List Nat → Nat → Nat
  | [], a => mem a
  | w :: ws, a => writeWords (setMem mem base w) (base + 4) ws a

/-- Read `n` consecutive 32-bit words starting at `base` (`base + 4*i`). -/
def readWords (mem : Nat → Nat) (base : Nat) : Nat → List Nat
  | 0 => []
  | n + 1 => mem base :: readWords mem (base + 4) n

/-- Reading outside `[base, base + 4*ws.length)` sees the original memory unchanged. -/
theorem writeWords_unchanged_below (mem : Nat → Nat) (base : Nat) (ws : List Nat) (a : Nat)
    (h : a < base) :
    writeWords mem base ws a = mem a := by
  induction ws generalizing mem base with
  | nil => rfl
  | cons w rest ih =>
    simp only [writeWords]
    rw [ih (setMem mem base w) (base + 4) (by omega)]
    simp only [setMem]
    have hne : a ≠ base := by omega
    simp [hne]

/-- Exact read-after-write round-trip for `readWords` after `writeWords`. -/
theorem readWords_writeWords (mem : Nat → Nat) (base : Nat) (ws : List Nat) :
    readWords (writeWords mem base ws) base ws.length = ws := by
  induction ws generalizing mem base with
  | nil => rfl
  | cons w rest ih =>
    simp only [List.length_cons, readWords, writeWords]
    have hhead : writeWords (setMem mem base w) (base + 4) rest base = w := by
      rw [writeWords_unchanged_below (setMem mem base w) (base + 4) rest base (by omega)]
      simp [setMem]
    rw [hhead, ih (setMem mem base w) (base + 4)]

/-- Reading a memory range depends only on addresses in `[base, base + 4*n)`. -/
theorem readWords_congr (m1 m2 : Nat → Nat) (base n : Nat)
    (h : ∀ a, base ≤ a → a < base + 4 * n → m1 a = m2 a) :
    readWords m1 base n = readWords m2 base n := by
  induction n generalizing base with
  | zero => rfl
  | succ k ih =>
    simp only [readWords]
    have h0 : m1 base = m2 base := h base (by omega) (by omega)
    have hrest : readWords m1 (base + 4) k = readWords m2 (base + 4) k :=
      ih (base + 4) (fun a hlo hhi => h a (by omega) (by omega))
    rw [h0, hrest]

/-- ARM Thumb-1 `PUSH {rs}` (full-descending): decrements `SP` by `4 * rs.length` and writes
    `regs r_0, ..., regs r_{k-1}` at `SP' + 0, ..., SP' + 4*(k-1)`. -/
def execPush (rs : List (Fin 16)) (s : AapcsState) : AapcsState :=
  let sp' := s.sp - 4 * rs.length
  let vals := rs.map s.regs
  { regs := setReg s.regs regSP sp', mem := writeWords s.mem sp' vals }

/-- Restore a list of registers from a parallel list of words (`POP` writeback).
    When `r = regLR` and `popLrToPc = true`, restores into `regPC` (Thumb-1 `POP {..., pc}`). -/
def restoreRegs (popLrToPc : Bool) (regs : Fin 16 → Nat) :
    List (Fin 16) → List Nat → Fin 16 → Nat
  | [], _ => regs
  | _, [] => regs
  | r :: rs, v :: vs =>
    let dst := if popLrToPc && r == regLR then regPC else r
    restoreRegs popLrToPc (setReg regs dst v) rs vs

/-- ARM Thumb-1 `POP {rs}` (full-descending): reads `rs.length` words at `SP`, restores them
    into `rs` (mapping `LR -> PC` when `popLrToPc = true`), and increments `SP` by `4 * rs.length`. -/
def execPop (rs : List (Fin 16)) (popLrToPc : Bool) (s : AapcsState) : AapcsState :=
  let vals := readWords s.mem s.sp rs.length
  let sp' := s.sp + 4 * rs.length
  let regs1 := restoreRegs popLrToPc s.regs rs vals
  { regs := setReg regs1 regSP sp', mem := s.mem }

/-- `SUB sp, #bytes` (allocate local stack frame). -/
def execSubSp (bytes : Nat) (s : AapcsState) : AapcsState :=
  { s with regs := setReg s.regs regSP (s.sp - bytes) }

/-- `ADD sp, #bytes` (deallocate local stack frame). -/
def execAddSp (bytes : Nat) (s : AapcsState) : AapcsState :=
  { s with regs := setReg s.regs regSP (s.sp + bytes) }

/-- AAPCS32 Thumb-1 frame plan for callee-saved `r4..r7`, optional `lr`, and local spill bytes. -/
structure AapcsFramePlan where
  saveR4        : Bool
  saveR5        : Bool
  saveR6        : Bool
  saveR7        : Bool
  saveLr        : Bool
  rawLocalBytes : Nat
  deriving DecidableEq, Repr

/-- Ordered register list pushed/popped by the AAPCS32 prologue/epilogue (`r4..r7`, then `lr`). -/
def AapcsFramePlan.savedRegs (p : AapcsFramePlan) : List (Fin 16) :=
  (if p.saveR4 then [regR4] else []) ++
  (if p.saveR5 then [regR5] else []) ++
  (if p.saveR6 then [regR6] else []) ++
  (if p.saveR7 then [regR7] else []) ++
  (if p.saveLr then [regLR] else [])

/-- Bytes occupied by the pushed register save area (`4 * savedRegs.length`). -/
def AapcsFramePlan.pushBytes (p : AapcsFramePlan) : Nat :=
  4 * p.savedRegs.length

/-- Mandatory 4-byte AAPCS32 alignment padding when `pushBytes + rawLocalBytes` is `4 mod 8`. -/
def AapcsFramePlan.padBytes (p : AapcsFramePlan) : Nat :=
  if (p.pushBytes + p.rawLocalBytes) % 8 == 0 then 0 else 4

/-- Local stack allocation including AAPCS32 alignment padding. -/
def AapcsFramePlan.localAllocBytes (p : AapcsFramePlan) : Nat :=
  p.rawLocalBytes + p.padBytes

/-- Total stack frame size (`pushBytes + localAllocBytes`). -/
def AapcsFramePlan.totalFrameBytes (p : AapcsFramePlan) : Nat :=
  p.pushBytes + p.localAllocBytes

/-- AAPCS32 prologue: `PUSH {savedRegs}` followed by `SUB sp, #localAllocBytes`. -/
def execAapcsPrologue (p : AapcsFramePlan) (s : AapcsState) : AapcsState :=
  execSubSp p.localAllocBytes (execPush p.savedRegs s)

/-- AAPCS32 epilogue: `ADD sp, #localAllocBytes` followed by `POP {savedRegs}` (`LR -> PC`). -/
def execAapcsEpilogue (p : AapcsFramePlan) (s : AapcsState) : AapcsState :=
  execPop p.savedRegs p.saveLr (execAddSp p.localAllocBytes s)

/-- Main Theorem 3A (Audit #20 P0-4): For ANY `AapcsFramePlan` with 4-byte-aligned
    `rawLocalBytes`, `totalFrameBytes` is ALWAYS 8-byte aligned (`% 8 = 0`). -/
theorem aapcs32_totalFrameBytes_aligned8 (p : AapcsFramePlan)
    (hLocal4 : p.rawLocalBytes % 4 = 0) :
    p.totalFrameBytes % 8 = 0 := by
  simp only [AapcsFramePlan.totalFrameBytes, AapcsFramePlan.localAllocBytes,
    AapcsFramePlan.padBytes]
  cases h : ((p.pushBytes + p.rawLocalBytes) % 8 == 0) with
  | true =>
    simp only [↓reduceIte, AapcsFramePlan.pushBytes] at h ⊢
    have h0 : (4 * p.savedRegs.length + p.rawLocalBytes) % 8 = 0 := by simpa using h
    omega
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte, AapcsFramePlan.pushBytes] at h ⊢
    have hne : (4 * p.savedRegs.length + p.rawLocalBytes) % 8 ≠ 0 := by simpa using h
    omega

/-- Main Theorem 3B (Audit #20 P0-4): Starting from an 8-byte-aligned `SP` with sufficient
    stack headroom, executing `execAapcsPrologue` produces an 8-byte-aligned body `SP`
    (guaranteeing AAPCS32 8-byte alignment at every nested `BL` call site). -/
theorem aapcs32_prologue_sp_aligned8 (p : AapcsFramePlan) (s0 : AapcsState)
    (hSp8 : s0.sp % 8 = 0)
    (hLocal4 : p.rawLocalBytes % 4 = 0)
    (hHeadroom : p.totalFrameBytes ≤ s0.sp) :
    let sBody := execAapcsPrologue p s0
    sBody.sp = s0.sp - p.totalFrameBytes ∧ sBody.sp % 8 = 0 := by
  have hFrame8 : p.totalFrameBytes % 8 = 0 := aapcs32_totalFrameBytes_aligned8 p hLocal4
  have hsp : (execAapcsPrologue p s0).sp = s0.sp - p.totalFrameBytes := by
    simp only [execAapcsPrologue, execSubSp, execPush, AapcsState.sp, setReg,
      AapcsFramePlan.totalFrameBytes, AapcsFramePlan.pushBytes, ↓reduceIte]
    omega
  refine ⟨hsp, ?_⟩
  rw [hsp]
  omega

/-- Helper: `restoreRegs` restores any register `r` appearing in `rs` without later overwrite. -/
private theorem restoreRegs_spec (popLrToPc : Bool) (regs : Fin 16 → Nat)
    (rs : List (Fin 16)) (vs : List Nat) (hLen : rs.length = vs.length)
    (hNodup : rs.Nodup) (r : Fin 16) (v : Nat)
    (hMem : (r, v) ∈ rs.zip vs)
    (hNoAlias : ∀ r' ∈ rs, r' ≠ r → (if popLrToPc && r' == regLR then regPC else r') ≠
      (if popLrToPc && r == regLR then regPC else r)) :
    restoreRegs popLrToPc regs rs vs (if popLrToPc && r == regLR then regPC else r) = v := by
  induction rs generalizing regs vs with
  | nil => simp at hMem
  | cons hd tl ih =>
    cases vs with
    | nil => simp at hLen
    | cons vhd vtl =>
      simp only [List.length_cons, Nat.succ.injEq] at hLen
      simp only [List.nodup_cons] at hNodup
      simp only [List.zip_cons_cons, List.mem_cons, Prod.mk.injEq] at hMem
      simp only [restoreRegs]
      rcases hMem with ⟨rfl, rfl⟩ | hTail
      · clear ih
        have hNoOverwrite : ∀ (regs' : Fin 16 → Nat) (xs : List (Fin 16)) (ys : List Nat),
            (∀ x ∈ xs, (if popLrToPc && x == regLR then regPC else x) ≠
              (if popLrToPc && r == regLR then regPC else r)) →
            restoreRegs popLrToPc regs' xs ys (if popLrToPc && r == regLR then regPC else r) =
              regs' (if popLrToPc && r == regLR then regPC else r) := by
          intro regs' xs ys hDisj
          induction xs generalizing regs' ys with
          | nil => rfl
          | cons x xs' ih2 =>
            cases ys with
            | nil => rfl
            | cons y ys' =>
              simp only [restoreRegs]
              rw [ih2 _ ys' (fun z hz => hDisj z (by simp [hz]))]
              simp only [setReg]
              have hne : (if popLrToPc && r == regLR then regPC else r) ≠
                  (if popLrToPc && x == regLR then regPC else x) :=
                Ne.symm (hDisj x (by simp))
              simp only [ite_eq_right_iff]; intro hEq; exact absurd hEq hne
        rw [hNoOverwrite]
        · simp [setReg]
        · intro x hx
          have hne : x ≠ r := fun hEq => hNodup.1 (hEq ▸ hx)
          exact hNoAlias x (by simp [hx]) hne
      · exact ih (setReg regs (if popLrToPc && hd == regLR then regPC else hd) vhd)
          vtl hLen hNodup.2 hTail (fun r' hr' hne => hNoAlias r' (by simp [hr']) hne)

/-- The saved register list `p.savedRegs` is always duplicate-free and contains only
    `{r4, r5, r6, r7, lr}` (never `SP` or `PC`). -/
theorem savedRegs_nodup_and_subset (p : AapcsFramePlan) :
    p.savedRegs.Nodup ∧
    (∀ r ∈ p.savedRegs, r = regR4 ∨ r = regR5 ∨ r = regR6 ∨ r = regR7 ∨ r = regLR) := by
  cases p with
  | mk b4 b5 b6 b7 blr loc =>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases blr <;>
      simp [AapcsFramePlan.savedRegs, regR4, regR5, regR6, regR7, regLR]

/-- Membership characterization for `p.savedRegs`. -/
theorem mem_savedRegs_r4 (p : AapcsFramePlan) : regR4 ∈ p.savedRegs ↔ p.saveR4 = true := by
  cases p with | mk b4 b5 b6 b7 blr loc =>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases blr <;>
      simp [AapcsFramePlan.savedRegs, regR4, regR5, regR6, regR7, regLR]

theorem mem_savedRegs_r5 (p : AapcsFramePlan) : regR5 ∈ p.savedRegs ↔ p.saveR5 = true := by
  cases p with | mk b4 b5 b6 b7 blr loc =>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases blr <;>
      simp [AapcsFramePlan.savedRegs, regR4, regR5, regR6, regR7, regLR]

theorem mem_savedRegs_r6 (p : AapcsFramePlan) : regR6 ∈ p.savedRegs ↔ p.saveR6 = true := by
  cases p with | mk b4 b5 b6 b7 blr loc =>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases blr <;>
      simp [AapcsFramePlan.savedRegs, regR4, regR5, regR6, regR7, regLR]

theorem mem_savedRegs_r7 (p : AapcsFramePlan) : regR7 ∈ p.savedRegs ↔ p.saveR7 = true := by
  cases p with | mk b4 b5 b6 b7 blr loc =>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases blr <;>
      simp [AapcsFramePlan.savedRegs, regR4, regR5, regR6, regR7, regLR]

theorem mem_savedRegs_lr (p : AapcsFramePlan) : regLR ∈ p.savedRegs ↔ p.saveLr = true := by
  cases p with | mk b4 b5 b6 b7 blr loc =>
    cases b4 <;> cases b5 <;> cases b6 <;> cases b7 <;> cases blr <;>
      simp [AapcsFramePlan.savedRegs, regR4, regR5, regR6, regR7, regLR]

/-- Helper: `(r, f r) ∈ rs.zip (rs.map f)` whenever `r ∈ rs`. -/
private theorem mem_zip_map {α β : Type} (f : α → β) (rs : List α) (r : α) (h : r ∈ rs) :
    (r, f r) ∈ rs.zip (rs.map f) := by
  induction rs with
  | nil => simp at h
  | cons hd tl ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.mem_cons, Prod.mk.injEq]
    rcases List.mem_cons.mp h with rfl | htl
    · left; exact ⟨rfl, rfl⟩
    · right; exact ih htl

/-- Main Theorem 3C (Audit #20 P0-4): Across ANY function body `body` that preserves `SP` and
    does not overwrite the prologue's register save area `[s0.sp - p.pushBytes, s0.sp)`,
    executing `execAapcsEpilogue p (body (execAapcsPrologue p s0))`:
    1. Restores exact `SP` (`sFinal.sp = s0.sp`, hence still 8-byte aligned),
    2. Restores EVERY saved callee-saved register `r ∈ {r4, r5, r6, r7}` to `s0.regs r`,
    3. When `p.saveLr = true`, restores `PC = s0.regs regLR` (exact return to caller). -/
theorem aapcs32_prologue_epilogue_preserves_sp_and_callee_saved
    (p : AapcsFramePlan) (s0 : AapcsState) (body : AapcsState → AapcsState)
    (hSp8 : s0.sp % 8 = 0)
    (hLocal4 : p.rawLocalBytes % 4 = 0)
    (hHeadroom : p.totalFrameBytes ≤ s0.sp)
    (hBodySp : (body (execAapcsPrologue p s0)).sp = (execAapcsPrologue p s0).sp)
    (hBodySaveArea : ∀ a,
      s0.sp - p.pushBytes ≤ a → a < s0.sp →
      (body (execAapcsPrologue p s0)).mem a = (execAapcsPrologue p s0).mem a) :
    let sBody := execAapcsPrologue p s0
    let sFinal := execAapcsEpilogue p (body sBody)
    sBody.sp % 8 = 0 ∧
    sFinal.sp = s0.sp ∧
    sFinal.sp % 8 = 0 ∧
    (∀ r ∈ p.savedRegs, r ≠ regLR → sFinal.regs r = s0.regs r) ∧
    (p.saveLr = true → sFinal.regs regPC = s0.regs regLR) := by
  have hProSp := aapcs32_prologue_sp_aligned8 p s0 hSp8 hLocal4 hHeadroom
  let sBody := execAapcsPrologue p s0
  let sAfterBody := body sBody
  let sPrePop := execAddSp p.localAllocBytes sAfterBody
  let sFinal := execPop p.savedRegs p.saveLr sPrePop
  have hPrePopSp : sPrePop.sp = s0.sp - p.pushBytes := by
    simp only [sPrePop, sAfterBody, sBody, execAddSp, AapcsState.sp, setReg, ↓reduceIte]
    have hbSp : (body (execAapcsPrologue p s0)).regs regSP =
        (execAapcsPrologue p s0).regs regSP := hBodySp
    rw [hbSp]
    have hpSp : (execAapcsPrologue p s0).regs regSP = s0.sp - p.totalFrameBytes := hProSp.1
    rw [hpSp]
    simp only [AapcsFramePlan.totalFrameBytes, AapcsState.sp] at hHeadroom ⊢
    omega
  have hFinalSp : sFinal.sp = s0.sp := by
    simp only [sFinal, execPop, AapcsState.sp, setReg, ↓reduceIte]
    have hpp : sPrePop.regs regSP = s0.sp - p.pushBytes := hPrePopSp
    rw [hpp]
    simp only [AapcsFramePlan.pushBytes, AapcsFramePlan.totalFrameBytes, AapcsState.sp] at hHeadroom ⊢
    omega
  have hReadMatch : readWords sPrePop.mem sPrePop.sp p.savedRegs.length =
      p.savedRegs.map s0.regs := by
    rw [hPrePopSp]
    have hEqMem : readWords sPrePop.mem (s0.sp - p.pushBytes) p.savedRegs.length =
        readWords sBody.mem (s0.sp - p.pushBytes) p.savedRegs.length := by
      apply readWords_congr
      intro a hlo hhi
      simp only [sPrePop, sAfterBody, sBody, execAddSp]
      apply hBodySaveArea a hlo
      simp only [AapcsFramePlan.pushBytes, AapcsFramePlan.totalFrameBytes] at hHeadroom hhi ⊢
      omega
    rw [hEqMem]
    simp only [sBody, execAapcsPrologue, execSubSp, execPush, AapcsFramePlan.pushBytes]
    have hrw := readWords_writeWords s0.mem (s0.sp - 4 * p.savedRegs.length) (p.savedRegs.map s0.regs)
    simpa [List.length_map] using hrw
  have hSub := savedRegs_nodup_and_subset p
  have hNoAlias : ∀ r ∈ p.savedRegs, ∀ r' ∈ p.savedRegs, r' ≠ r →
      (if p.saveLr && r' == regLR then regPC else r') ≠
        (if p.saveLr && r == regLR then regPC else r) := by
    intro r hr r' hr' hne
    rcases hSub.2 r hr with rfl | rfl | rfl | rfl | rfl <;>
      rcases hSub.2 r' hr' with rfl | rfl | rfl | rfl | rfl <;>
      cases hbl : p.saveLr <;>
      first | exact absurd rfl hne | decide
  change sBody.sp % 8 = 0 ∧
    sFinal.sp = s0.sp ∧
    sFinal.sp % 8 = 0 ∧
    (∀ r ∈ p.savedRegs, r ≠ regLR → sFinal.regs r = s0.regs r) ∧
    (p.saveLr = true → sFinal.regs regPC = s0.regs regLR)
  refine ⟨hProSp.2, hFinalSp, ?_, ?_, ?_⟩
  · rw [hFinalSp]; exact hSp8
  · intro r hr hNeLr
    have hNeSp : r ≠ regSP := by
      rcases hSub.2 r hr with rfl | rfl | rfl | rfl | rfl <;> decide
    have hDst : (if p.saveLr && r == regLR then regPC else r) = r := by
      have : (r == regLR) = false := by simp [beq_eq_false_iff_ne, hNeLr]
      simp [this]
    simp only [sFinal, execPop, setReg, hNeSp, ↓reduceIte, hReadMatch]
    have hRes := restoreRegs_spec p.saveLr sPrePop.regs p.savedRegs (p.savedRegs.map s0.regs)
      (by simp) hSub.1 r (s0.regs r) (mem_zip_map s0.regs p.savedRegs r hr) (hNoAlias r hr)
    rwa [hDst] at hRes
  · intro hLr
    have hr : regLR ∈ p.savedRegs := (mem_savedRegs_lr p).mpr hLr
    have hPcNeSp : regPC ≠ regSP := by decide
    have hDst : (if p.saveLr && regLR == regLR then regPC else regLR) = regPC := by
      simp [hLr]
    simp only [sFinal, execPop, setReg, hPcNeSp, ↓reduceIte, hReadMatch]
    have hRes := restoreRegs_spec p.saveLr sPrePop.regs p.savedRegs (p.savedRegs.map s0.regs)
      (by simp) hSub.1 regLR (s0.regs regLR) (mem_zip_map s0.regs p.savedRegs regLR hr)
      (hNoAlias regLR hr)
    rwa [hDst] at hRes

/-- Full callee-save AAPCS32 frame plan saving all of `{r4, r5, r6, r7, lr}` (5 regs = 20 bytes,
    requiring 4 bytes of alignment padding when `rawLocalBytes = 0` -> total 24 bytes). -/
def fullCalleeSavePlan (rawLocalBytes : Nat) : AapcsFramePlan :=
  { saveR4 := true, saveR5 := true, saveR6 := true, saveR7 := true, saveLr := true,
    rawLocalBytes := rawLocalBytes }

/-- Corollary 3D: Full `{r4, r5, r6, r7, lr}` AAPCS32 prologue/epilogue preserves 8-byte aligned
    `SP`, ALL FOUR callee-saved registers `r4, r5, r6, r7`, and `PC = LR` across any arbitrary
    clobbering body. -/
theorem aapcs32_full_r4_r7_preserved
    (rawLocalBytes : Nat) (s0 : AapcsState) (body : AapcsState → AapcsState)
    (hSp8 : s0.sp % 8 = 0)
    (hLocal4 : rawLocalBytes % 4 = 0)
    (hHeadroom : (fullCalleeSavePlan rawLocalBytes).totalFrameBytes ≤ s0.sp)
    (hBodySp : (body (execAapcsPrologue (fullCalleeSavePlan rawLocalBytes) s0)).sp =
               (execAapcsPrologue (fullCalleeSavePlan rawLocalBytes) s0).sp)
    (hBodySaveArea : ∀ a,
      s0.sp - (fullCalleeSavePlan rawLocalBytes).pushBytes ≤ a → a < s0.sp →
      (body (execAapcsPrologue (fullCalleeSavePlan rawLocalBytes) s0)).mem a =
      (execAapcsPrologue (fullCalleeSavePlan rawLocalBytes) s0).mem a) :
    let p := fullCalleeSavePlan rawLocalBytes
    let sBody := execAapcsPrologue p s0
    let sFinal := execAapcsEpilogue p (body sBody)
    sBody.sp % 8 = 0 ∧
    sFinal.sp = s0.sp ∧
    sFinal.sp % 8 = 0 ∧
    sFinal.regs regR4 = s0.regs regR4 ∧
    sFinal.regs regR5 = s0.regs regR5 ∧
    sFinal.regs regR6 = s0.regs regR6 ∧
    sFinal.regs regR7 = s0.regs regR7 ∧
    sFinal.regs regPC = s0.regs regLR := by
  have h := aapcs32_prologue_epilogue_preserves_sp_and_callee_saved
    (fullCalleeSavePlan rawLocalBytes) s0 body hSp8 hLocal4 hHeadroom hBodySp hBodySaveArea
  rcases h with ⟨hB8, hFsp, hF8, hRegs, hPc⟩
  refine ⟨hB8, hFsp, hF8, ?_, ?_, ?_, ?_, hPc rfl⟩
  · exact hRegs regR4 ((mem_savedRegs_r4 _).mpr rfl) (by decide)
  · exact hRegs regR5 ((mem_savedRegs_r5 _).mpr rfl) (by decide)
  · exact hRegs regR6 ((mem_savedRegs_r6 _).mpr rfl) (by decide)
  · exact hRegs regR7 ((mem_savedRegs_r7 _).mpr rfl) (by decide)


/-! ============================================================================
    Part 4: Explicit Fail-Closed Negative Controls & Zero-Trust Axiom Guards
    ============================================================================ -/

/-- Negative Control 1 (Audit #20 P0-1): The buggy `magicEnd = 0x0AB15F30` is rejected
    fail-closed with `.badMagicEnd` by the spec UF2 validator. -/
theorem neg_buggy_uf2_magicEnd_rejected :
    verifyBlockBytes 0 1 uf2FamilyRp2040
      (serializeBlock { mkSpecBlock rp2040XipBase uf2FamilyRp2040 0 1 [0x01, 0x02, 0x03, 0x04] with
                        magicEnd := uf2MagicEndBuggy }) =
      (.badMagicEnd, []) := by
  apply uf2_rejects_corrupted_magicEnd rp2040XipBase uf2FamilyRp2040 0 1 uf2MagicEndBuggy
    [0x01, 0x02, 0x03, 0x04]
  · exact Ne.symm uf2MagicEndSpec_ne_buggy
  · decide
  · decide
  · decide
  · decide
  · decide
  · decide

/-- Negative Control 2 (Audit #20 P0-2): The buggy `boot2` stub (`MOVS r0, #0; NOP; B .`)
    stalls permanently at `idx = 2` (`B .`) for ALL `k ≥ 2` steps, never writing `VTOR`
    or `MSP`, and never reaching `Reset_Handler`. -/
theorem neg_buggy_boot2_stuck_in_b_dot (s0 : CortexMState) (k : Nat)
    (hIdx : s0.idx = 0) (hk : 2 ≤ k)
    (hVtorInit : s0.vtor = 0) (hPcInit : s0.regs regPC = rp2040XipBase) :
    let sf := runBoot2Prog rp2040Boot2BuggyStub k s0
    sf.idx = 2 ∧
    sf.vtor ≠ rp2040VectorTableAddr ∧
    sf.regs regPC ≠ rp2040VectorTableAddr + 1 := by
  have hStep2 : runBoot2Prog rp2040Boot2BuggyStub 2 s0 =
      { s0 with regs := setReg s0.regs regR0 0, idx := 2 } := by
    simp [runBoot2Prog, stepBoot2Prog, rp2040Boot2BuggyStub, hIdx, stepBoot2Instr]
  have hFixed : ∀ m (s : CortexMState), s.idx = 2 →
      runBoot2Prog rp2040Boot2BuggyStub m s = s := by
    intro m
    induction m with
    | zero => intro s _; rfl
    | succ n ih =>
      intro s hs
      have h1 : stepBoot2Prog rp2040Boot2BuggyStub s = s := by
        simp [stepBoot2Prog, rp2040Boot2BuggyStub, hs, stepBoot2Instr]
      simp only [runBoot2Prog, h1]
      exact ih s hs
  have hSplit : ∀ a b (s : CortexMState),
      runBoot2Prog rp2040Boot2BuggyStub (a + b) s =
        runBoot2Prog rp2040Boot2BuggyStub b (runBoot2Prog rp2040Boot2BuggyStub a s) := by
    intro a
    induction a with
    | zero => intro b s; simp [runBoot2Prog]
    | succ n ih =>
      intro b s
      have hEq : n + 1 + b = (n + b) + 1 := by omega
      rw [hEq]
      simp only [runBoot2Prog]
      exact ih b (stepBoot2Prog rp2040Boot2BuggyStub s)
  obtain ⟨m, rfl⟩ : ∃ m, k = 2 + m := ⟨k - 2, by omega⟩
  rw [hSplit 2 m s0, hStep2, hFixed m _ rfl]
  refine ⟨rfl, ?_, ?_⟩
  · rw [hVtorInit]; decide
  · simp only [setReg, show regPC ≠ regR0 by decide, ↓reduceIte, hPcInit]
    decide

/-- Negative Control 3 (Audit #20 P0-4): Pushing an odd number of registers (`{r4, r5, r6, r7, lr}`
    = 5 words = 20 bytes) WITHOUT the 4-byte AAPCS32 alignment pad breaks 8-byte `SP` alignment
    (`spBody % 8 = 4 ≠ 0`)! -/
theorem neg_unpadded_odd_push_breaks_sp_align8 (s0 : AapcsState)
    (hSp8 : s0.sp % 8 = 0) (hHeadroom : 20 ≤ s0.sp) :
    let sBad := execPush [regR4, regR5, regR6, regR7, regLR] s0
    sBad.sp % 8 = 4 ∧ sBad.sp % 8 ≠ 0 := by
  dsimp only
  have hsp : (execPush [regR4, regR5, regR6, regR7, regLR] s0).sp = s0.sp - 20 := by
    simp [execPush, AapcsState.sp, setReg]
  rw [hsp]
  omega

/-- Negative Control 4 (Audit #20 P0-4): Omitting `r4` from the callee-save register list when
    the body modifies `r4` fails to preserve `r4` across the epilogue. -/
theorem neg_unsaved_r4_clobber_leaks :
    let p : AapcsFramePlan :=
      { saveR4 := false, saveR5 := false, saveR6 := false, saveR7 := false, saveLr := true,
        rawLocalBytes := 0 }
    let s0 : AapcsState :=
      { regs := fun r => if r = regSP then 0x20042000 else if r = regR4 then 42 else 0,
        mem := fun _ => 0 }
    let clobberR4 : AapcsState → AapcsState :=
      fun s => { s with regs := setReg s.regs regR4 999 }
    let sFinal := execAapcsEpilogue p (clobberR4 (execAapcsPrologue p s0))
    sFinal.regs regR4 ≠ s0.regs regR4 := by
  decide

end ZedVerify.McuUf2Boot2Aapcs32Sound

/-! ============================================================================
    Zero-Trust Axiom Verification (`#guard_msgs in #print axioms`)
    ============================================================================ -/

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.uf2MagicEndSpec_ne_buggy' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.uf2MagicEndSpec_ne_buggy

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.uf2_block_roundtrip_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.uf2_block_roundtrip_valid

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.uf2_rejects_corrupted_magicEnd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.uf2_rejects_corrupted_magicEnd

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.uf2_multi_block_roundtrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.uf2_multi_block_roundtrip

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.rp2040_vtor_aligned_256' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.rp2040_vtor_aligned_256

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.rp2040_boot2_handoff_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.rp2040_boot2_handoff_sound

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.rp2040_boot2_handoff_progress' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.rp2040_boot2_handoff_progress

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.aapcs32_totalFrameBytes_aligned8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.aapcs32_totalFrameBytes_aligned8

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.aapcs32_prologue_sp_aligned8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.aapcs32_prologue_sp_aligned8

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.aapcs32_prologue_epilogue_preserves_sp_and_callee_saved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.aapcs32_prologue_epilogue_preserves_sp_and_callee_saved

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.aapcs32_full_r4_r7_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.aapcs32_full_r4_r7_preserved

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.neg_buggy_uf2_magicEnd_rejected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.neg_buggy_uf2_magicEnd_rejected

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.neg_buggy_boot2_stuck_in_b_dot' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.neg_buggy_boot2_stuck_in_b_dot

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.neg_unpadded_odd_push_breaks_sp_align8' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.neg_unpadded_odd_push_breaks_sp_align8

/-- info: 'ZedVerify.McuUf2Boot2Aapcs32Sound.neg_unsaved_r4_clobber_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.McuUf2Boot2Aapcs32Sound.neg_unsaved_r4_clobber_leaks
