/-
  Wave 86 — DWARF5 `.debug_line` State-Machine Encoding Monotonicity &
  Exact PC-to-Source-Line Recovery Soundness
  (`verify/lean/Dwarf5LineNumberProgramSound.lean`).

  Standalone Zero-Trust Lean 4.36.0 Formal Proof (pure Lean 4 core `Init` only;
  ZERO Mathlib, ZERO external imports, ZERO `sorry`, ZERO `admit`, ZERO `axiom`,
  ZERO `unsafe`, ZERO `implemented_by`, ZERO `extern`, ZERO `partial`, ZERO
  `native_decide`, ZERO `Lean.ofReduceBool`).

  Scope of Mechanized Formalization (DWARF Version 5 Standard, Section 6.2 & §7.6):
    1. DWARF5 Line Number Program Header (`Dwarf5LineHeader`), well-formedness
       constraints (`HeaderValid`: `minInstLen > 0`, `maxOpsPerInst = 1`,
       `lineRange > 0`, `13 ≤ opcodeBase ≤ 255`), and canonical x86-64 / ARM64
       header configurations.
    2. Full DWARF5 Line Number State Machine (`LineState`, `LineRow`, `LineOp`,
       `stepOp`, `execOps`, `execProgram`) covering all standard opcodes
       (`DW_LNS_copy` through `DW_LNS_set_isa`), extended opcodes
       (`DW_LNE_end_sequence`, `DW_LNE_set_address`, `DW_LNE_set_discriminator`),
       and special opcodes (`opcode ≥ opcodeBase`), including exact post-row
       ephemeral flag clearing (`basicBlock`, `prologueEnd`, `epilogueBegin`,
       `discriminator`) and full register reset on `DW_LNE_end_sequence`.
    3. Special Opcode Arithmetic Exactness (`tryEncodeSpecial`,
       `specialAddrAdvance`, `specialLineDelta`): exact byte-range safety
       (`opcodeBase ≤ op ≤ 255`) and round-trip decoding of `(addrDelta, lineDelta)`.
    4. Variable-Length LEB128 Byte Codec (`encodeULEB128`/`decodeULEB128` and
       `encodeSLEB128`/`decodeSLEB128`): exact byte-width bounds (`< 256`),
       fail-closed truncation rejection, and unconditional round-trip soundness
       for all `n : Nat` and `z : Int`.
    5. State-Machine PC Monotonicity & Inter-Sequence Isolation:
       - Every in-sequence opcode preserves `st.address ≤ st'.address`.
       - Emitted matrix rows within any in-sequence block are monotonically
         non-decreasing in `address`.
       - `DW_LNE_end_sequence` emits an `endSequence = true` sentinel row and
         resets every register to `LineState.init hdr`, preventing cross-sequence
         state leakage.
    6. DWARF5 Line Program Compiler/Encoder (`encodeSequence`,
       `encodeMultiSequence`) & Exact Matrix Recovery Soundness:
       Executing `execProgram` on `encodeSequence hdr entries endPc` recovers the
       exact source-line matrix `entries.map entryToRow ++ [endRow]` for any
       aligned, monotonically non-decreasing entry table and `endPc ≥ last.address`,
       and generalizes to arbitrary multi-sequence compilation units.
    7. Exact PC-to-Source-Line Recovery & O(log n) Binary Search Equivalence:
       - DWARF5 §6.2.5 half-open address interval lookup `lookupPcSeq`:
         exact `(file, line, column)` recovery for every PC in
         `[entries[i].address, nextAddr(i))` on monotonic tables, and
         fail-closed `none` for `pc < startPc` or `pc ≥ endPc`.
       - Structurally-recursive binary search `lookupPcBinary` proven
         unconditionally equivalent to linear scan `lookupPcSeq` for all
         `pc : Nat` on any monotonic sequence.
    8. Six Constructive Negative-Control Counterexample / Refutation Theorems
       (NC1–NC6) demonstrating that each invariant is load-bearing.
    9. Master Soundness Theorem (`dwarf5_line_number_program_master_sound`) and
       `#print axioms` zero-trust verification.
-/

namespace ZedVerify.Dwarf5LineNumberProgramSound

-- ============================================================================
-- Section 1: DWARF5 Line Number Program Header & Parameters (§6.2.4)
-- ============================================================================

/-- DWARF5 `.debug_line` program header parameters governing opcode decoding. -/
structure Dwarf5LineHeader where
  minInstLen    : Nat
  maxOpsPerInst : Nat
  defaultIsStmt : Bool
  lineBase      : Int
  lineRange     : Nat
  opcodeBase    : Nat
  deriving Repr, DecidableEq

/-- Well-formedness predicate for a standard single-op-per-instruction DWARF5 header. -/
structure HeaderValid (hdr : Dwarf5LineHeader) : Prop where
  minInstLen_pos : 0 < hdr.minInstLen
  maxOps_one     : hdr.maxOpsPerInst = 1
  lineRange_pos  : 0 < hdr.lineRange
  opcodeBase_lo  : 13 ≤ hdr.opcodeBase
  opcodeBase_hi  : hdr.opcodeBase ≤ 255

/-- Standard DWARF5 header for x86-64 (`minInstLen = 1`, `lineBase = -5`, `lineRange = 14`, `opcodeBase = 13`). -/
def x64DefaultHeader : Dwarf5LineHeader :=
  { minInstLen    := 1
    maxOpsPerInst := 1
    defaultIsStmt := true
    lineBase      := -5
    lineRange     := 14
    opcodeBase    := 13 }

/-- Standard DWARF5 header for ARM64 (`minInstLen = 4`, `lineBase = -5`, `lineRange = 14`, `opcodeBase = 13`). -/
def arm64DefaultHeader : Dwarf5LineHeader :=
  { minInstLen    := 4
    maxOpsPerInst := 1
    defaultIsStmt := true
    lineBase      := -5
    lineRange     := 14
    opcodeBase    := 13 }

theorem x64DefaultHeader_valid : HeaderValid x64DefaultHeader :=
  ⟨by decide, rfl, by decide, by decide, by decide⟩

theorem arm64DefaultHeader_valid : HeaderValid arm64DefaultHeader :=
  ⟨by decide, rfl, by decide, by decide, by decide⟩

-- ============================================================================
-- Section 2: DWARF5 State Machine Registers, Source Locations & Matrix Rows
-- ============================================================================

/-- Source location recovered by PC-to-line lookup. -/
structure SourceLoc where
  file   : Nat
  line   : Int
  column : Nat
  deriving Repr, DecidableEq

/-- Input source-line mapping entry emitted by a compiler backend. -/
structure SourceEntry where
  address       : Nat
  file          : Nat
  line          : Int
  column        : Nat
  isStmt        : Bool
  discriminator : Nat
  deriving Repr, DecidableEq

def SourceEntry.loc (e : SourceEntry) : SourceLoc :=
  { file := e.file, line := e.line, column := e.column }

/-- Last entry of a non-empty list `(e0 :: rest)`. -/
def lastEntry (e0 : SourceEntry) : List SourceEntry → SourceEntry
  | [] => e0
  | e1 :: tl => lastEntry e1 tl

/-- A single row emitted into the DWARF5 line number matrix (§6.2.2). -/
structure LineRow where
  address       : Nat
  opIndex       : Nat
  file          : Nat
  line          : Int
  column        : Nat
  isStmt        : Bool
  basicBlock    : Bool
  endSequence   : Bool
  prologueEnd   : Bool
  epilogueBegin : Bool
  isa           : Nat
  discriminator : Nat
  deriving Repr, DecidableEq

def LineRow.loc (r : LineRow) : SourceLoc :=
  { file := r.file, line := r.line, column := r.column }

/-- Canonical matrix row corresponding to a `SourceEntry`. -/
def entryToRow (e : SourceEntry) : LineRow :=
  { address       := e.address
    opIndex       := 0
    file          := e.file
    line          := e.line
    column        := e.column
    isStmt        := e.isStmt
    basicBlock    := false
    endSequence   := false
    prologueEnd   := false
    epilogueBegin := false
    isa           := 0
    discriminator := e.discriminator }

/-- Registers of the DWARF5 line number state machine (§6.2.2). -/
structure LineState where
  address       : Nat
  opIndex       : Nat
  file          : Nat
  line          : Int
  column        : Nat
  isStmt        : Bool
  basicBlock    : Bool
  endSequence   : Bool
  prologueEnd   : Bool
  epilogueBegin : Bool
  isa           : Nat
  discriminator : Nat
  deriving Repr, DecidableEq

/-- Initial register state per DWARF5 §6.2.2 (also used on `DW_LNE_end_sequence` reset). -/
def LineState.init (hdr : Dwarf5LineHeader) : LineState :=
  { address       := 0
    opIndex       := 0
    file          := 1
    line          := 1
    column        := 0
    isStmt        := hdr.defaultIsStmt
    basicBlock    := false
    endSequence   := false
    prologueEnd   := false
    epilogueBegin := false
    isa           := 0
    discriminator := 0 }

/-- Snapshot the current registers as a matrix row. -/
def LineState.toRow (st : LineState) : LineRow :=
  { address       := st.address
    opIndex       := st.opIndex
    file          := st.file
    line          := st.line
    column        := st.column
    isStmt        := st.isStmt
    basicBlock    := st.basicBlock
    endSequence   := st.endSequence
    prologueEnd   := st.prologueEnd
    epilogueBegin := st.epilogueBegin
    isa           := st.isa
    discriminator := st.discriminator }

/-- Clear ephemeral per-row flags after emitting a row (DWARF5 §6.2.5.1 / §6.2.5.2). -/
def LineState.clearRowFlags (st : LineState) : LineState :=
  { st with
    basicBlock    := false
    prologueEnd   := false
    epilogueBegin := false
    discriminator := 0 }

/-- Advance `(address, opIndex)` by `opAdvance` operations (DWARF5 §6.2.5.1). -/
def LineState.advanceOp (hdr : Dwarf5LineHeader) (st : LineState) (opAdvance : Nat) : LineState :=
  let total := st.opIndex + opAdvance
  { st with
    address := st.address + hdr.minInstLen * (total / hdr.maxOpsPerInst)
    opIndex := total % hdr.maxOpsPerInst }

theorem advanceOp_maxOps_one (hdr : Dwarf5LineHeader) (st : LineState) (opAdvance : Nat)
    (hOne : hdr.maxOpsPerInst = 1) (hOpIdx : st.opIndex = 0) :
    st.advanceOp hdr opAdvance =
      { st with address := st.address + hdr.minInstLen * opAdvance, opIndex := 0 } := by
  simp [LineState.advanceOp, hOne, hOpIdx, Nat.mod_one]

-- ============================================================================
-- Section 3: DWARF5 Line Number Program Opcodes & Execution Semantics (§6.2.5)
-- ============================================================================

/-- Structured representation of DWARF5 line number program instructions. -/
inductive LineOp where
  -- Standard opcodes (DWARF5 §6.2.5.2)
  | copy                                 -- DW_LNS_copy (1)
  | advancePc (opAdvance : Nat)          -- DW_LNS_advance_pc (2, ULEB128)
  | advanceLine (lineDelta : Int)        -- DW_LNS_advance_line (3, SLEB128)
  | setFile (fileIdx : Nat)              -- DW_LNS_set_file (4, ULEB128)
  | setColumn (col : Nat)                -- DW_LNS_set_column (5, ULEB128)
  | negateStmt                           -- DW_LNS_negate_stmt (6)
  | setBasicBlock                        -- DW_LNS_set_basic_block (7)
  | constAddPc                           -- DW_LNS_const_add_pc (8)
  | fixedAdvancePc (byteDelta : Nat)     -- DW_LNS_fixed_advance_pc (9, u16)
  | setPrologueEnd                       -- DW_LNS_set_prologue_end (10)
  | setEpilogueBegin                     -- DW_LNS_set_epilogue_begin (11)
  | setIsa (isaVal : Nat)                -- DW_LNS_set_isa (12, ULEB128)
  -- Extended opcodes (DWARF5 §6.2.5.3)
  | endSequence                          -- DW_LNE_end_sequence (1)
  | setAddress (addr : Nat)              -- DW_LNE_set_address (2)
  | setDiscriminator (disc : Nat)        -- DW_LNE_set_discriminator (4, ULEB128)
  -- Special opcodes (DWARF5 §6.2.5.1, opcode ≥ opcodeBase)
  | special (opcode : Nat)
  deriving Repr, DecidableEq

/-- Operation advance decoded from a special opcode (§6.2.5.1). -/
def specialOpAdvance (hdr : Dwarf5LineHeader) (opcode : Nat) : Nat :=
  (opcode - hdr.opcodeBase) / hdr.lineRange

/-- Byte-address advance decoded from a special opcode when `maxOpsPerInst = 1`. -/
def specialAddrAdvance (hdr : Dwarf5LineHeader) (opcode : Nat) : Nat :=
  hdr.minInstLen * specialOpAdvance hdr opcode

/-- Signed line increment decoded from a special opcode (§6.2.5.1). -/
def specialLineDelta (hdr : Dwarf5LineHeader) (opcode : Nat) : Int :=
  hdr.lineBase + Int.ofNat ((opcode - hdr.opcodeBase) % hdr.lineRange)

/-- Single-step semantics of the DWARF5 line number state machine. -/
def stepOp (hdr : Dwarf5LineHeader) (st : LineState) (op : LineOp) :
    LineState × Option LineRow :=
  match op with
  | .copy =>
      (st.clearRowFlags, some st.toRow)
  | .advancePc opAdv =>
      (st.advanceOp hdr opAdv, none)
  | .advanceLine dLine =>
      ({ st with line := st.line + dLine }, none)
  | .setFile f =>
      ({ st with file := f }, none)
  | .setColumn c =>
      ({ st with column := c }, none)
  | .negateStmt =>
      ({ st with isStmt := !st.isStmt }, none)
  | .setBasicBlock =>
      ({ st with basicBlock := true }, none)
  | .constAddPc =>
      let opAdv := (255 - hdr.opcodeBase) / hdr.lineRange
      (st.advanceOp hdr opAdv, none)
  | .fixedAdvancePc byteDelta =>
      ({ st with address := st.address + byteDelta, opIndex := 0 }, none)
  | .setPrologueEnd =>
      ({ st with prologueEnd := true }, none)
  | .setEpilogueBegin =>
      ({ st with epilogueBegin := true }, none)
  | .setIsa v =>
      ({ st with isa := v }, none)
  | .endSequence =>
      let stEnd := { st with endSequence := true }
      (LineState.init hdr, some stEnd.toRow)
  | .setAddress a =>
      ({ st with address := a, opIndex := 0 }, none)
  | .setDiscriminator d =>
      ({ st with discriminator := d }, none)
  | .special opcode =>
      let opAdv := specialOpAdvance hdr opcode
      let dLine := specialLineDelta hdr opcode
      let st1 := st.advanceOp hdr opAdv
      let st2 := { st1 with line := st1.line + dLine }
      (st2.clearRowFlags, some st2.toRow)

/-- Execute a list of DWARF5 line ops from state `st`, returning final state and emitted rows. -/
def execOps (hdr : Dwarf5LineHeader) (st : LineState) :
    List LineOp → LineState × List LineRow
  | [] => (st, [])
  | op :: rest =>
      let (st1, mRow) := stepOp hdr st op
      let (st2, rows) := execOps hdr st1 rest
      match mRow with
      | none   => (st2, rows)
      | some r => (st2, r :: rows)

/-- Execute a full DWARF5 line number program from initial registers. -/
def execProgram (hdr : Dwarf5LineHeader) (ops : List LineOp) : List LineRow :=
  (execOps hdr (LineState.init hdr) ops).2

theorem execOps_nil (hdr : Dwarf5LineHeader) (st : LineState) :
    execOps hdr st [] = (st, []) := rfl

theorem execOps_append (hdr : Dwarf5LineHeader) (st : LineState)
    (ops1 ops2 : List LineOp) :
    execOps hdr st (ops1 ++ ops2) =
      let (st1, rows1) := execOps hdr st ops1
      let (st2, rows2) := execOps hdr st1 ops2
      (st2, rows1 ++ rows2) := by
  induction ops1 generalizing st with
  | nil => simp [execOps]
  | cons op rest ih =>
      simp only [List.cons_append, execOps]
      cases hStep : stepOp hdr st op with
      | mk st1 mRow =>
          rw [ih st1]
          cases mRow <;> simp

-- ============================================================================
-- Section 4: Special Opcode Arithmetic Exactness (§6.2.5.1)
-- ============================================================================

/-- Attempt to encode `(addrDelta, lineDelta)` as a single DWARF5 special opcode byte. -/
def tryEncodeSpecial (hdr : Dwarf5LineHeader) (addrDelta : Nat) (lineDelta : Int) :
    Option Nat :=
  if hdr.minInstLen = 0 ∨ hdr.lineRange = 0 then
    none
  else if addrDelta % hdr.minInstLen ≠ 0 then
    none
  else if lineDelta < hdr.lineBase ∨ lineDelta ≥ hdr.lineBase + Int.ofNat hdr.lineRange then
    none
  else
    let opAdv := addrDelta / hdr.minInstLen
    let lineOff := (lineDelta - hdr.lineBase).toNat
    let opcode := hdr.opcodeBase + lineOff + hdr.lineRange * opAdv
    if opcode ≤ 255 then some opcode else none

/-- Soundness of `tryEncodeSpecial`: every emitted special opcode lies in
    `[opcodeBase, 255]` and decodes back to the exact `(addrDelta, lineDelta)`. -/
theorem tryEncodeSpecial_sound (hdr : Dwarf5LineHeader) (hVal : HeaderValid hdr)
    (addrDelta : Nat) (lineDelta : Int) (op : Nat)
    (hEnc : tryEncodeSpecial hdr addrDelta lineDelta = some op) :
    hdr.opcodeBase ≤ op ∧
    op ≤ 255 ∧
    specialOpAdvance hdr op = addrDelta / hdr.minInstLen ∧
    specialAddrAdvance hdr op = addrDelta ∧
    specialLineDelta hdr op = lineDelta := by
  unfold tryEncodeSpecial at hEnc
  have hMinNe : hdr.minInstLen ≠ 0 := Nat.ne_of_gt hVal.minInstLen_pos
  have hRngNe : hdr.lineRange ≠ 0 := Nat.ne_of_gt hVal.lineRange_pos
  have hNotZero : ¬ (hdr.minInstLen = 0 ∨ hdr.lineRange = 0) := by
    intro h; cases h with
    | inl h1 => exact hMinNe h1
    | inr h2 => exact hRngNe h2
  simp only [hNotZero, ↓reduceIte] at hEnc
  split at hEnc
  · cases hEnc
  · rename_i hMod
    have hModZero : addrDelta % hdr.minInstLen = 0 := by omega
    split at hEnc
    · cases hEnc
    · rename_i hLineIn
      have hLineGe : hdr.lineBase ≤ lineDelta := by omega
      have hLineLt : lineDelta < hdr.lineBase + Int.ofNat hdr.lineRange := by omega
      split at hEnc
      · rename_i hLe255
        injection hEnc with hOpEq
        subst hOpEq
        let opAdv := addrDelta / hdr.minInstLen
        let lineOff := (lineDelta - hdr.lineBase).toNat
        have hLineOffInt : Int.ofNat lineOff = lineDelta - hdr.lineBase :=
          Int.toNat_of_nonneg (by omega)
        have hLineOffLt : lineOff < hdr.lineRange := by
          have hIntLt : Int.ofNat lineOff < Int.ofNat hdr.lineRange := by
            rw [hLineOffInt]; omega
          exact Int.ofNat_lt.mp hIntLt
        have hSub : hdr.opcodeBase + lineOff + hdr.lineRange * opAdv - hdr.opcodeBase =
            lineOff + hdr.lineRange * opAdv := by omega
        have hDiv : (lineOff + hdr.lineRange * opAdv) / hdr.lineRange = opAdv := by
          rw [Nat.add_mul_div_left _ _ hVal.lineRange_pos, Nat.div_eq_of_lt hLineOffLt, Nat.zero_add]
        have hModRng : (lineOff + hdr.lineRange * opAdv) % hdr.lineRange = lineOff := by
          rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hLineOffLt]
        have hAddrExact : hdr.minInstLen * opAdv = addrDelta := by
          dsimp only [opAdv]
          have := Nat.div_add_mod addrDelta hdr.minInstLen
          omega
        refine ⟨by omega, hLe255, ?_, ?_, ?_⟩
        · change (hdr.opcodeBase + lineOff + hdr.lineRange * opAdv - hdr.opcodeBase) / hdr.lineRange = opAdv
          rw [hSub, hDiv]
        · change hdr.minInstLen * ((hdr.opcodeBase + lineOff + hdr.lineRange * opAdv - hdr.opcodeBase) / hdr.lineRange) = addrDelta
          rw [hSub, hDiv, hAddrExact]
        · change hdr.lineBase + Int.ofNat ((hdr.opcodeBase + lineOff + hdr.lineRange * opAdv - hdr.opcodeBase) % hdr.lineRange) = lineDelta
          rw [hSub, hModRng, hLineOffInt]
          omega
      · cases hEnc

-- ============================================================================
-- Section 5: Variable-Length ULEB128 & SLEB128 Byte Codec Soundness (§7.6)
-- ============================================================================

/-- Encode an unsigned integer `n : Nat` into DWARF5 ULEB128 bytes. -/
def encodeULEB128 (n : Nat) : List Nat :=
  let low := n % 128
  let rem := n / 128
  if h : rem = 0 then
    [low]
  else
    (low + 128) :: encodeULEB128 rem
termination_by n
decreasing_by
  have : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
  exact this

/-- Decode a DWARF5 ULEB128 value from a byte stream (fail-closed on truncation). -/
def decodeULEB128Aux (shift : Nat) : List Nat → Option (Nat × List Nat)
  | [] => none
  | b :: rest =>
      if b < 128 then
        some (b * (2 ^ shift), rest)
      else if b < 256 then
        match decodeULEB128Aux (shift + 7) rest with
        | none => none
        | some (hi, tail) => some ((b - 128) * (2 ^ shift) + hi, tail)
      else
        none

/-- Top-level ULEB128 decoder starting at bit shift 0. -/
def decodeULEB128 (bs : List Nat) : Option (Nat × List Nat) :=
  decodeULEB128Aux 0 bs

/-- Every byte produced by `encodeULEB128` is a valid octet (`< 256`). -/
theorem encodeULEB128_bytes_lt_256 (n : Nat) :
    ∀ b ∈ encodeULEB128 n, b < 256 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      unfold encodeULEB128
      dsimp only
      split
      · intro b hb
        simp only [List.mem_singleton] at hb
        subst hb
        omega
      · rename_i hNe
        intro b hb
        simp only [List.mem_cons] at hb
        cases hb with
        | inl hEq =>
            subst hEq
            omega
        | inr hMem =>
            have hLt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
            exact ih (n / 128) hLt b hMem

/-- Exact ULEB128 round-trip at arbitrary bit shift `shift`. -/
theorem decodeULEB128Aux_encodeULEB128 (n shift : Nat) (rest : List Nat) :
    decodeULEB128Aux shift (encodeULEB128 n ++ rest) = some (n * (2 ^ shift), rest) := by
  induction n using Nat.strongRecOn generalizing shift with
  | ind n ih =>
      unfold encodeULEB128
      dsimp only
      split
      · rename_i hRem0
        have hLt128 : n < 128 := by omega
        have hModEq : n % 128 = n := Nat.mod_eq_of_lt hLt128
        simp [decodeULEB128Aux, hModEq, hLt128]
      · rename_i hRemNe
        have hLt : n / 128 < n := Nat.div_lt_self (by omega) (by decide)
        have hNotLt128 : ¬ (n % 128 + 128 < 128) := by omega
        have hLt256 : n % 128 + 128 < 256 := by omega
        simp only [List.cons_append, decodeULEB128Aux, hNotLt128, ↓reduceIte, hLt256]
        rw [ih (n / 128) hLt (shift + 7)]
        simp only [Nat.add_sub_cancel]
        congr 1
        apply Prod.ext
        · have hPow : 2 ^ (shift + 7) = 128 * 2 ^ shift := by
            rw [Nat.pow_add, Nat.mul_comm]
          rw [hPow]
          have hDivMod : n % 128 + (n / 128) * 128 = n := by omega
          calc (n % 128) * 2 ^ shift + (n / 128) * (128 * 2 ^ shift)
              = (n % 128) * 2 ^ shift + ((n / 128) * 128) * 2 ^ shift := by
                  rw [Nat.mul_assoc]
            _ = (n % 128 + (n / 128) * 128) * 2 ^ shift := by
                  rw [Nat.add_mul]
            _ = n * 2 ^ shift := by rw [hDivMod]
        · rfl

/-- Exact ULEB128 round-trip for all `n : Nat` and arbitrary trailing bytes `rest`. -/
theorem decodeULEB128_encodeULEB128 (n : Nat) (rest : List Nat) :
    decodeULEB128 (encodeULEB128 n ++ rest) = some (n, rest) := by
  unfold decodeULEB128
  rw [decodeULEB128Aux_encodeULEB128]
  simp

/-- Encode a signed integer `z : Int` into DWARF5 SLEB128 bytes (§7.6).
    Uses Euclidean division `z / 128` and modulo `z % 128`, which coincide with
    floor division/modulo for positive divisor `128`. -/
def encodeSLEB128 (z : Int) : List Nat :=
  let low : Nat := (z % 128).toNat
  if h : -64 ≤ z ∧ z < 64 then
    [low]
  else
    (low + 128) :: encodeSLEB128 (z / 128)
termination_by z.natAbs
decreasing_by
  omega

/-- Decode a DWARF5 SLEB128 value from a byte stream (fail-closed on truncation). -/
def decodeSLEB128Aux (shift : Nat) : List Nat → Option (Int × List Nat)
  | [] => none
  | b :: rest =>
      if b < 128 then
        let signedByte : Int := if b < 64 then Int.ofNat b else Int.ofNat b - 128
        some (signedByte * Int.ofNat (2 ^ shift), rest)
      else if b < 256 then
        match decodeSLEB128Aux (shift + 7) rest with
        | none => none
        | some (hi, tail) =>
            some (Int.ofNat (b - 128) * Int.ofNat (2 ^ shift) + hi, tail)
      else
        none

/-- Top-level SLEB128 decoder starting at bit shift 0. -/
def decodeSLEB128 (bs : List Nat) : Option (Int × List Nat) :=
  decodeSLEB128Aux 0 bs

/-- Exact SLEB128 round-trip at arbitrary bit shift `shift`. -/
theorem decodeSLEB128Aux_encodeSLEB128 (z : Int) (shift : Nat) (rest : List Nat) :
    decodeSLEB128Aux shift (encodeSLEB128 z ++ rest) =
      some (z * Int.ofNat (2 ^ shift), rest) := by
  induction hN : z.natAbs using Nat.strongRecOn generalizing z shift with
  | ind k ih =>
      subst hN
      unfold encodeSLEB128
      dsimp only
      split
      · rename_i hIn
        have hLowLt : (z % 128).toNat < 128 := by omega
        simp only [List.singleton_append, decodeSLEB128Aux, hLowLt, ↓reduceIte]
        congr 1
        apply Prod.ext
        · have hLowInt : Int.ofNat (z % 128).toNat = z % 128 :=
            Int.toNat_of_nonneg (by omega)
          have hSigned :
              (if (z % 128).toNat < 64 then Int.ofNat (z % 128).toNat
               else Int.ofNat (z % 128).toNat - 128) = z := by
            rw [hLowInt]
            split <;> omega
          rw [hSigned]
        · rfl
      · rename_i hOut
        have hNotLt128 : ¬ ((z % 128).toNat + 128 < 128) := by omega
        have hLt256 : (z % 128).toNat + 128 < 256 := by omega
        have hDec : (z / 128).natAbs < z.natAbs := by omega
        simp only [List.cons_append, decodeSLEB128Aux, hNotLt128, ↓reduceIte, hLt256]
        rw [ih (z / 128).natAbs hDec (z / 128) (shift + 7) rfl]
        simp only [Nat.add_sub_cancel]
        congr 1
        apply Prod.ext
        · have hPowNat : 2 ^ (shift + 7) = 128 * 2 ^ shift := by
            rw [Nat.pow_add, Nat.mul_comm]
          have hPow : Int.ofNat (2 ^ (shift + 7)) = 128 * Int.ofNat (2 ^ shift) := by
            rw [hPowNat]
            exact Int.natCast_mul 128 (2 ^ shift)
          rw [hPow]
          have hLowInt : Int.ofNat (z % 128).toNat = z % 128 :=
            Int.toNat_of_nonneg (by omega)
          rw [hLowInt]
          have hDivMod : z % 128 + (z / 128) * 128 = z := by omega
          calc (z % 128) * Int.ofNat (2 ^ shift) + (z / 128) * (128 * Int.ofNat (2 ^ shift))
              = (z % 128) * Int.ofNat (2 ^ shift) + ((z / 128) * 128) * Int.ofNat (2 ^ shift) := by
                  rw [Int.mul_assoc]
            _ = (z % 128 + (z / 128) * 128) * Int.ofNat (2 ^ shift) := by
                  rw [Int.add_mul]
            _ = z * Int.ofNat (2 ^ shift) := by rw [hDivMod]
        · rfl

/-- Exact SLEB128 round-trip for all `z : Int` and arbitrary trailing bytes `rest`. -/
theorem decodeSLEB128_encodeSLEB128 (z : Int) (rest : List Nat) :
    decodeSLEB128 (encodeSLEB128 z ++ rest) = some (z, rest) := by
  unfold decodeSLEB128
  rw [decodeSLEB128Aux_encodeSLEB128]
  simp

-- ============================================================================
-- Section 6: State-Machine PC Monotonicity & Inter-Sequence Isolation
-- ============================================================================

/-- Predicate identifying opcodes permitted within a single monotonic sequence
    (excludes `DW_LNE_set_address` and `DW_LNE_end_sequence`). -/
def InSequenceOp : LineOp → Prop
  | .setAddress _ => False
  | .endSequence  => False
  | _             => True

/-- Adjacent-pair monotonicity predicate on a list of emitted rows. -/
def RowsMonotonic : List LineRow → Prop
  | [] => True
  | [_] => True
  | r1 :: r2 :: rest => r1.address ≤ r2.address ∧ RowsMonotonic (r2 :: rest)

/-- All rows in `rows` have `address ≥ lo`. -/
def AllRowsGe (lo : Nat) : List LineRow → Prop
  | [] => True
  | r :: rest => lo ≤ r.address ∧ AllRowsGe lo rest

theorem rowsMonotonic_cons_of_allGe (r : LineRow) (rest : List LineRow)
    (hGe : AllRowsGe r.address rest) (hMono : RowsMonotonic rest) :
    RowsMonotonic (r :: rest) := by
  cases rest with
  | nil => trivial
  | cons r2 tl =>
      exact ⟨hGe.1, hMono⟩

theorem allRowsGe_mono (lo1 lo2 : Nat) (rows : List LineRow)
    (hLe : lo1 ≤ lo2) (hGe : AllRowsGe lo2 rows) :
    AllRowsGe lo1 rows := by
  induction rows with
  | nil => trivial
  | cons r tl ih =>
      exact ⟨Nat.le_trans hLe hGe.1, ih hGe.2⟩

/-- Every single in-sequence opcode preserves `st.address ≤ st'.address`, and any
    row emitted by that step has `r.address = st'.address`. -/
theorem stepOp_inSequence_mono (hdr : Dwarf5LineHeader) (st : LineState) (op : LineOp)
    (hInSeq : InSequenceOp op) :
    let (st', mRow) := stepOp hdr st op
    st.address ≤ st'.address ∧
    (∀ r, mRow = some r → r.address = st'.address) := by
  cases op with
  | setAddress _ => exact False.elim hInSeq
  | endSequence  => exact False.elim hInSeq
  | copy =>
      simp [stepOp, LineState.clearRowFlags, LineState.toRow]
  | advancePc opAdv =>
      simp [stepOp, LineState.advanceOp]
  | advanceLine dLine =>
      simp [stepOp]
  | setFile f =>
      simp [stepOp]
  | setColumn c =>
      simp [stepOp]
  | negateStmt =>
      simp [stepOp]
  | setBasicBlock =>
      simp [stepOp]
  | constAddPc =>
      simp [stepOp, LineState.advanceOp]
  | fixedAdvancePc d =>
      simp [stepOp]
  | setPrologueEnd =>
      simp [stepOp]
  | setEpilogueBegin =>
      simp [stepOp]
  | setIsa v =>
      simp [stepOp]
  | setDiscriminator d =>
      simp [stepOp]
  | special opcode =>
      simp [stepOp, LineState.advanceOp, LineState.clearRowFlags, LineState.toRow]

/-- Executing any sequence of in-sequence opcodes produces a monotonically
    non-decreasing row list whose addresses are bounded below by `st.address`
    and bounded above by the final state's `address`. -/
theorem execOps_inSequence_monotonic (hdr : Dwarf5LineHeader) (st : LineState)
    (ops : List LineOp) (hAll : ∀ op ∈ ops, InSequenceOp op) :
    let (stEnd, rows) := execOps hdr st ops
    st.address ≤ stEnd.address ∧
    AllRowsGe st.address rows ∧
    RowsMonotonic rows ∧
    (∀ r ∈ rows, r.address ≤ stEnd.address) := by
  induction ops generalizing st with
  | nil =>
      simp [execOps, AllRowsGe, RowsMonotonic]
  | cons op rest ih =>
      have hOp : InSequenceOp op := hAll op (List.mem_cons_self ..)
      have hRest : ∀ o ∈ rest, InSequenceOp o :=
        fun o ho => hAll o (List.mem_cons_of_mem op ho)
      have hStep := stepOp_inSequence_mono hdr st op hOp
      simp only [execOps]
      cases hS : stepOp hdr st op with
      | mk st1 mRow =>
          rw [hS] at hStep
          dsimp only at hStep
          rcases hStep with ⟨hAddrLe, hRowEq⟩
          have hIH := ih st1 hRest
          cases hE : execOps hdr st1 rest with
          | mk st2 rows =>
              rw [hE] at hIH
              dsimp only at hIH
              rcases hIH with ⟨hAddrLe2, hGe2, hMono2, hUpper2⟩
              cases mRow with
              | none =>
                  dsimp only
                  refine ⟨Nat.le_trans hAddrLe hAddrLe2,
                    allRowsGe_mono _ _ rows hAddrLe hGe2, hMono2, hUpper2⟩
              | some r =>
                  dsimp only
                  have hr : r.address = st1.address := hRowEq r rfl
                  refine ⟨Nat.le_trans hAddrLe hAddrLe2, ?_, ?_, ?_⟩
                  · exact ⟨by omega, allRowsGe_mono _ _ rows hAddrLe hGe2⟩
                  · exact rowsMonotonic_cons_of_allGe r rows (hr ▸ hGe2) hMono2
                  · intro r' hr'
                    simp only [List.mem_cons] at hr'
                    cases hr' with
                    | inl hEq => subst hEq; omega
                    | inr hMem => exact hUpper2 r' hMem

/-- `DW_LNE_end_sequence` emits a row with `endSequence = true` and resets the
    entire register file identically to `LineState.init hdr`. -/
theorem endSequence_resets_state (hdr : Dwarf5LineHeader) (st : LineState) :
    stepOp hdr st .endSequence =
      (LineState.init hdr, some ({ st with endSequence := true }).toRow) := rfl

-- ============================================================================
-- Section 7: DWARF5 Line Program Compiler & Exact Matrix Recovery Soundness
-- ============================================================================

/-- Clean ephemeral flags invariant maintained between encoded rows. -/
structure CleanState (st : LineState) : Prop where
  opIndex_zero        : st.opIndex = 0
  basicBlock_false    : st.basicBlock = false
  endSequence_false   : st.endSequence = false
  prologueEnd_false   : st.prologueEnd = false
  epilogueBegin_false : st.epilogueBegin = false
  isa_zero            : st.isa = 0
  discriminator_zero  : st.discriminator = 0

theorem init_cleanState (hdr : Dwarf5LineHeader) : CleanState (LineState.init hdr) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Emit minimal register-update opcodes to transition `file`, `column`, `isStmt`,
    and `discriminator` from `st` to `e`. -/
def encodeAttrUpdates (st : LineState) (e : SourceEntry) : List LineOp :=
  (if st.file = e.file then [] else [.setFile e.file]) ++
  (if st.column = e.column then [] else [.setColumn e.column]) ++
  (if st.isStmt = e.isStmt then [] else [.negateStmt]) ++
  (if e.discriminator = 0 then [] else [.setDiscriminator e.discriminator])

/-- Emit DWARF5 ops for a single `SourceEntry` starting from state `st` (assuming
    `st.address ≤ e.address`), preferring a 1-byte special opcode whenever possible. -/
def encodeEntryDelta (hdr : Dwarf5LineHeader) (st : LineState) (e : SourceEntry) : List LineOp :=
  let attrs := encodeAttrUpdates st e
  let addrDelta := e.address - st.address
  let lineDelta := e.line - st.line
  match tryEncodeSpecial hdr addrDelta lineDelta with
  | some op => attrs ++ [.special op]
  | none =>
      let pcOps := if addrDelta = 0 then [] else [.advancePc (addrDelta / hdr.minInstLen)]
      let lineOps := if lineDelta = 0 then [] else [.advanceLine lineDelta]
      attrs ++ pcOps ++ lineOps ++ [.copy]

/-- Exact execution lemma for `encodeAttrUpdates`. -/
theorem execOps_encodeAttrUpdates (hdr : Dwarf5LineHeader) (st : LineState)
    (e : SourceEntry) (hClean : CleanState st) :
    execOps hdr st (encodeAttrUpdates st e) =
      ({ st with
          file          := e.file
          column        := e.column
          isStmt        := e.isStmt
          discriminator := e.discriminator }, []) := by
  unfold encodeAttrUpdates
  repeat rw [execOps_append]
  have hDisc0 : st.discriminator = 0 := hClean.discriminator_zero
  have h1 : execOps hdr st (if st.file = e.file then [] else [.setFile e.file]) =
      ({ st with file := e.file }, []) := by
    split
    · rename_i hEq; cases st; simp_all [execOps]
    · simp [execOps, stepOp]
  rw [h1]; dsimp only
  have h2 : execOps hdr { st with file := e.file }
      (if st.column = e.column then [] else [.setColumn e.column]) =
      ({ st with file := e.file, column := e.column }, []) := by
    split
    · rename_i hEq; cases st; simp_all [execOps]
    · simp [execOps, stepOp]
  rw [h2]; dsimp only
  have h3 : execOps hdr { st with file := e.file, column := e.column }
      (if st.isStmt = e.isStmt then [] else [.negateStmt]) =
      ({ st with file := e.file, column := e.column, isStmt := e.isStmt }, []) := by
    split
    · rename_i hEq; cases st; simp_all [execOps]
    · rename_i hNe
      cases hA : st.isStmt <;> cases hB : e.isStmt <;> simp_all [execOps, stepOp]
  rw [h3]; dsimp only
  have h4 : execOps hdr { st with file := e.file, column := e.column, isStmt := e.isStmt }
      (if e.discriminator = 0 then [] else [.setDiscriminator e.discriminator]) =
      ({ st with file := e.file, column := e.column, isStmt := e.isStmt,
                 discriminator := e.discriminator }, []) := by
    split
    · rename_i hEq; cases st; simp_all [execOps]
    · simp [execOps, stepOp]
  rw [h4]
  simp

/-- Canonical post-entry clean state after emitting `e`. -/
def stateAfterEntry (e : SourceEntry) : LineState :=
  { address       := e.address
    opIndex       := 0
    file          := e.file
    line          := e.line
    column        := e.column
    isStmt        := e.isStmt
    basicBlock    := false
    endSequence   := false
    prologueEnd   := false
    epilogueBegin := false
    isa           := 0
    discriminator := 0 }

theorem stateAfterEntry_clean (e : SourceEntry) : CleanState (stateAfterEntry e) :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- Exact execution lemma for `encodeEntryDelta`: emits `[entryToRow e]` and leaves
    the clean state `stateAfterEntry e`. -/
theorem execOps_encodeEntryDelta (hdr : Dwarf5LineHeader) (hVal : HeaderValid hdr)
    (st : LineState) (e : SourceEntry)
    (hClean : CleanState st)
    (hAddrLe : st.address ≤ e.address)
    (hAligned : (e.address - st.address) % hdr.minInstLen = 0) :
    execOps hdr st (encodeEntryDelta hdr st e) = (stateAfterEntry e, [entryToRow e]) := by
  unfold encodeEntryDelta stateAfterEntry
  dsimp only
  cases hSpec : tryEncodeSpecial hdr (e.address - st.address) (e.line - st.line) with
  | some op =>
      have hSpecSound := tryEncodeSpecial_sound hdr hVal (e.address - st.address) (e.line - st.line) op hSpec
      rcases hSpecSound with ⟨_, _, _, hAddrAdv, hLineD⟩
      rw [execOps_append, execOps_encodeAttrUpdates hdr st e hClean]
      dsimp only
      simp only [execOps, stepOp, LineState.advanceOp, LineState.clearRowFlags, LineState.toRow,
                 entryToRow, hVal.maxOps_one, hClean.opIndex_zero, hClean.basicBlock_false,
                 hClean.endSequence_false, hClean.prologueEnd_false, hClean.epilogueBegin_false,
                 hClean.isa_zero, Nat.zero_add, Nat.div_one, Nat.mod_one, List.nil_append]
      have hAddrEq : st.address + hdr.minInstLen * specialOpAdvance hdr op = e.address := by
        have h1 : hdr.minInstLen * specialOpAdvance hdr op = e.address - st.address := hAddrAdv
        omega
      have hLineEq : st.line + specialLineDelta hdr op = e.line := by
        rw [hLineD]; omega
      simp [hAddrEq, hLineEq]
  | none =>
      repeat rw [execOps_append]
      rw [execOps_encodeAttrUpdates hdr st e hClean]
      dsimp only
      let st1 : LineState :=
        { st with
          file          := e.file
          column        := e.column
          isStmt        := e.isStmt
          discriminator := e.discriminator }
      have hPcStep :
          execOps hdr st1
            (if e.address - st.address = 0 then []
             else [.advancePc ((e.address - st.address) / hdr.minInstLen)]) =
          ({ st1 with address := e.address, opIndex := 0 }, []) := by
        split
        · rename_i hZero
          have hEq : st.address = e.address := by omega
          simp [st1, execOps, hEq, hClean.opIndex_zero]
        · simp only [execOps, stepOp, LineState.advanceOp, hVal.maxOps_one,
                     Nat.div_one, Nat.mod_one, st1, hClean.opIndex_zero, Nat.zero_add]
          have hMul : hdr.minInstLen * ((e.address - st.address) / hdr.minInstLen) =
              e.address - st.address := by
            have := Nat.div_add_mod (e.address - st.address) hdr.minInstLen
            omega
          have hAdd : st.address + hdr.minInstLen * ((e.address - st.address) / hdr.minInstLen) =
              e.address := by omega
          simp [hAdd]
      change ((execOps hdr
          (execOps hdr
            (execOps hdr st1
              (if e.address - st.address = 0 then []
               else [.advancePc ((e.address - st.address) / hdr.minInstLen)])).fst
            (if e.line - st.line = 0 then [] else [.advanceLine (e.line - st.line)])).fst
          [.copy]).fst,
        [] ++
          (execOps hdr st1
            (if e.address - st.address = 0 then []
             else [.advancePc ((e.address - st.address) / hdr.minInstLen)])).snd ++
          (execOps hdr
            (execOps hdr st1
              (if e.address - st.address = 0 then []
               else [.advancePc ((e.address - st.address) / hdr.minInstLen)])).fst
            (if e.line - st.line = 0 then [] else [.advanceLine (e.line - st.line)])).snd ++
          (execOps hdr
            (execOps hdr
              (execOps hdr st1
                (if e.address - st.address = 0 then []
                 else [.advancePc ((e.address - st.address) / hdr.minInstLen)])).fst
              (if e.line - st.line = 0 then [] else [.advanceLine (e.line - st.line)])).fst
            [.copy]).snd) = _
      rw [hPcStep]; dsimp only
      let st2 : LineState := { st1 with address := e.address, opIndex := 0 }
      have hLineStep :
          execOps hdr st2
            (if e.line - st.line = 0 then [] else [.advanceLine (e.line - st.line)]) =
          ({ st2 with line := e.line }, []) := by
        split
        · rename_i hZero
          have hEq : st.line = e.line := by omega
          simp [st2, st1, execOps, hEq]
        · simp only [execOps, stepOp]
          have hAdd : st2.line + (e.line - st.line) = e.line := by
            simp [st2, st1]; omega
          simp [hAdd]
      change ((execOps hdr
          (execOps hdr st2 (if e.line - st.line = 0 then [] else [.advanceLine (e.line - st.line)])).fst
          [.copy]).fst,
        [] ++ [] ++
          (execOps hdr st2 (if e.line - st.line = 0 then [] else [.advanceLine (e.line - st.line)])).snd ++
          (execOps hdr
            (execOps hdr st2 (if e.line - st.line = 0 then [] else [.advanceLine (e.line - st.line)])).fst
            [.copy]).snd) = _
      rw [hLineStep]; dsimp only
      simp [st2, st1, execOps, stepOp, LineState.clearRowFlags, LineState.toRow, entryToRow,
            hClean.basicBlock_false, hClean.endSequence_false, hClean.prologueEnd_false,
            hClean.epilogueBegin_false, hClean.isa_zero]

/-- Encode the remaining entries of a sequence starting from state `st`. -/
def encodeEntriesFrom (hdr : Dwarf5LineHeader) (st : LineState) :
    List SourceEntry → List LineOp
  | [] => []
  | e :: rest =>
      encodeEntryDelta hdr st e ++ encodeEntriesFrom hdr (stateAfterEntry e) rest

/-- Encode a complete DWARF5 line-number sequence for `entries` terminated by
    `DW_LNE_end_sequence` at `endPc`. -/
def encodeSequence (hdr : Dwarf5LineHeader) (entries : List SourceEntry) (endPc : Nat) :
    List LineOp :=
  match entries with
  | [] => []
  | e0 :: rest =>
      let st0 : LineState := { LineState.init hdr with address := e0.address, opIndex := 0 }
      let last := lastEntry e0 rest
      let endDelta := endPc - last.address
      let endAdvOps := if endDelta = 0 then [] else [.advancePc (endDelta / hdr.minInstLen)]
      [.setAddress e0.address] ++
        encodeEntriesFrom hdr st0 (e0 :: rest) ++
        endAdvOps ++
        [.endSequence]

/-- Monotonicity and alignment precondition for encoding a list of `SourceEntry` from `prevAddr`. -/
def EntriesValidFrom (minInstLen prevAddr : Nat) : List SourceEntry → Prop
  | [] => True
  | e :: rest =>
      prevAddr ≤ e.address ∧
      (e.address - prevAddr) % minInstLen = 0 ∧
      EntriesValidFrom minInstLen e.address rest

/-- Helper: `encodeEntriesFrom` recovers `entries.map entryToRow` exactly and
    leaves the final state at `stateAfterEntry (lastEntry e0 rest)`. -/
theorem execOps_encodeEntriesFrom_nonempty (hdr : Dwarf5LineHeader) (hVal : HeaderValid hdr)
    (st : LineState) (e0 : SourceEntry) (rest : List SourceEntry)
    (hClean : CleanState st)
    (hLe0 : st.address ≤ e0.address)
    (hAl0 : (e0.address - st.address) % hdr.minInstLen = 0)
    (hRest : EntriesValidFrom hdr.minInstLen e0.address rest) :
    execOps hdr st (encodeEntriesFrom hdr st (e0 :: rest)) =
      (stateAfterEntry (lastEntry e0 rest), (e0 :: rest).map entryToRow) := by
  induction rest generalizing st e0 with
  | nil =>
      simp only [encodeEntriesFrom, lastEntry, List.map_cons, List.map_nil, List.append_nil]
      exact execOps_encodeEntryDelta hdr hVal st e0 hClean hLe0 hAl0
  | cons e1 tl ih =>
      rcases hRest with ⟨hLe1, hAl1, hTl⟩
      unfold encodeEntriesFrom
      rw [execOps_append]
      rw [execOps_encodeEntryDelta hdr hVal st e0 hClean hLe0 hAl0]
      dsimp only
      have hIH := ih (stateAfterEntry e0) e1 (stateAfterEntry_clean e0) hLe1 hAl1 hTl
      rw [hIH]
      simp [lastEntry]

/-- Master sequence-encoding theorem: executing `encodeSequence hdr entries endPc`
    from `LineState.init hdr` recovers the exact matrix `entries.map entryToRow ++ [endRow]`
    where `endRow.address = endPc`, `endRow.endSequence = true`, and resets the final
    state back to `LineState.init hdr`! -/
theorem execOps_encodeSequence_exact (hdr : Dwarf5LineHeader) (hVal : HeaderValid hdr)
    (e0 : SourceEntry) (rest : List SourceEntry) (endPc : Nat)
    (hValid : EntriesValidFrom hdr.minInstLen e0.address rest)
    (hEndGe : (lastEntry e0 rest).address ≤ endPc)
    (hEndAligned : (endPc - (lastEntry e0 rest).address) % hdr.minInstLen = 0) :
    ∃ endRow : LineRow,
      endRow.address = endPc ∧
      endRow.endSequence = true ∧
      execOps hdr (LineState.init hdr) (encodeSequence hdr (e0 :: rest) endPc) =
        (LineState.init hdr, (e0 :: rest).map entryToRow ++ [endRow]) := by
  unfold encodeSequence
  dsimp only
  repeat rw [execOps_append]
  simp only [execOps, stepOp, List.nil_append]
  let st0 : LineState := { LineState.init hdr with address := e0.address, opIndex := 0 }
  have hClean0 : CleanState st0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hMain := execOps_encodeEntriesFrom_nonempty hdr hVal st0 e0 rest hClean0
    (Nat.le_refl _) (by simp [st0]) hValid
  let last := lastEntry e0 rest
  let stEnd := stateAfterEntry last
  have hEndStep :
      execOps hdr stEnd
        (if endPc - last.address = 0 then []
         else [.advancePc ((endPc - last.address) / hdr.minInstLen)]) =
      ({ stEnd with address := endPc, opIndex := 0 }, []) := by
    split
    · rename_i hZ
      have hEq : (lastEntry e0 rest).address = endPc := by dsimp only [last] at hZ; omega
      simp [stEnd, stateAfterEntry, execOps, last, hEq]
    · simp only [execOps, stepOp, LineState.advanceOp, hVal.maxOps_one,
                 Nat.div_one, Nat.mod_one, stEnd, stateAfterEntry, Nat.zero_add, last]
      have hMul : hdr.minInstLen * ((endPc - (lastEntry e0 rest).address) / hdr.minInstLen) =
          endPc - (lastEntry e0 rest).address := by
        have := Nat.div_add_mod (endPc - (lastEntry e0 rest).address) hdr.minInstLen
        omega
      have hAddrFinal : (lastEntry e0 rest).address +
          hdr.minInstLen * ((endPc - (lastEntry e0 rest).address) / hdr.minInstLen) = endPc := by
        rw [hMul]; omega
      simp [hAddrFinal]
  refine ⟨({ stEnd with address := endPc, opIndex := 0, endSequence := true }).toRow,
          rfl, rfl, ?_⟩
  change (LineState.init hdr,
      (execOps hdr st0 (encodeEntriesFrom hdr st0 (e0 :: rest))).snd ++
        (execOps hdr (execOps hdr st0 (encodeEntriesFrom hdr st0 (e0 :: rest))).fst
          (if endPc - last.address = 0 then []
           else [.advancePc ((endPc - last.address) / hdr.minInstLen)])).snd ++
        [({ (execOps hdr (execOps hdr st0 (encodeEntriesFrom hdr st0 (e0 :: rest))).fst
              (if endPc - last.address = 0 then []
               else [.advancePc ((endPc - last.address) / hdr.minInstLen)])).fst
            with endSequence := true }).toRow]) = _
  rw [hMain]
  dsimp only
  change (LineState.init hdr,
      (e0 :: rest).map entryToRow ++
        (execOps hdr stEnd
          (if endPc - last.address = 0 then []
           else [.advancePc ((endPc - last.address) / hdr.minInstLen)])).snd ++
        [({ (execOps hdr stEnd
              (if endPc - last.address = 0 then []
               else [.advancePc ((endPc - last.address) / hdr.minInstLen)])).fst
            with endSequence := true }).toRow]) = _
  rw [hEndStep]
  simp

/-- Multi-sequence compilation unit encoder: concatenates independent sequences. -/
def encodeMultiSequence (hdr : Dwarf5LineHeader)
    (seqs : List (List SourceEntry × Nat)) : List LineOp :=
  seqs.foldr (fun (es, endPc) acc => encodeSequence hdr es endPc ++ acc) []

/-- Inter-sequence isolation theorem: executing two concatenated sequences `ops1 ++ ops2`
    where `ops1` resets the state to `LineState.init hdr` produces the exact concatenation
    of their independently executed matrices. -/
theorem execProgram_two_sequences_isolated (hdr : Dwarf5LineHeader)
    (ops1 ops2 : List LineOp) (rows1 : List LineRow)
    (hSeq1 : execOps hdr (LineState.init hdr) ops1 = (LineState.init hdr, rows1)) :
    execProgram hdr (ops1 ++ ops2) = rows1 ++ execProgram hdr ops2 := by
  unfold execProgram
  rw [execOps_append, hSeq1]

-- ============================================================================
-- Section 8: Exact PC-to-Source-Line Recovery & Binary Search Equivalence
-- ============================================================================

/-- DWARF5 §6.2.5 linear PC-to-source-line lookup over a single sequence's rows.
    A non-`endSequence` row `r1` covers the half-open interval `[r1.address, r2.address)`
    where `r2` is the immediately following row in the sequence. When multiple rows
    share the same address (`r1.address = r2.address`), the interval `[a, a)` is empty
    and lookup advances to the later row, matching DWARF5's last-row-wins rule. -/
def lookupPcSeq : List LineRow → Nat → Option SourceLoc
  | [], _ => none
  | [_], _ => none
  | r1 :: r2 :: rest, pc =>
      if r1.endSequence then
        lookupPcSeq (r2 :: rest) pc
      else if r1.address ≤ pc ∧ pc < r2.address then
        some r1.loc
      else
        lookupPcSeq (r2 :: rest) pc

/-- Fail-closed lower bound: if all rows in `rows` have `address > pc`,
    `lookupPcSeq rows pc = none`. -/
theorem lookupPcSeq_below_all_none (rows : List LineRow) (pc : Nat)
    (hAll : ∀ r ∈ rows, pc < r.address) :
    lookupPcSeq rows pc = none := by
  induction rows with
  | nil => rfl
  | cons r1 tl ih =>
      cases tl with
      | nil => rfl
      | cons r2 rest =>
          unfold lookupPcSeq
          have h1 : pc < r1.address := hAll r1 (List.mem_cons_self ..)
          have hTl : ∀ r ∈ (r2 :: rest), pc < r.address :=
            fun r hr => hAll r (List.mem_cons_of_mem r1 hr)
          split
          · exact ih hTl
          · split
            · rename_i hIn; omega
            · exact ih hTl

/-- Fail-closed upper bound: if all rows in `rows` have `address ≤ pc`,
    `lookupPcSeq rows pc = none` (never misattributes an out-of-range PC ≥ endPc). -/
theorem lookupPcSeq_above_all_none (rows : List LineRow) (pc : Nat)
    (hAll : ∀ r ∈ rows, r.address ≤ pc) :
    lookupPcSeq rows pc = none := by
  induction rows with
  | nil => rfl
  | cons r1 tl ih =>
      cases tl with
      | nil => rfl
      | cons r2 rest =>
          unfold lookupPcSeq
          have h2 : r2.address ≤ pc := hAll r2 (List.mem_cons_of_mem r1 (List.mem_cons_self ..))
          have hTl : ∀ r ∈ (r2 :: rest), r.address ≤ pc :=
            fun r hr => hAll r (List.mem_cons_of_mem r1 hr)
          split
          · exact ih hTl
          · split
            · rename_i hIn; omega
            · exact ih hTl

/-- Helper: monotonic rows imply all elements are `≥` the head's address. -/
theorem rowsMonotonic_head_le_all (r : LineRow) (rest : List LineRow)
    (hMono : RowsMonotonic (r :: rest)) :
    ∀ x ∈ (r :: rest), r.address ≤ x.address := by
  induction rest generalizing r with
  | nil =>
      intro x hx
      simp only [List.mem_singleton] at hx
      subst hx
      exact Nat.le_refl _
  | cons r2 tl ih =>
      rcases hMono with ⟨hLe, hMono2⟩
      intro x hx
      cases List.mem_cons.mp hx with
      | inl hEq => subst hEq; exact Nat.le_refl _
      | inr hMem =>
          exact Nat.le_trans hLe (ih r2 hMono2 x hMem)

/-- Helper: monotonic rows imply all elements are `≤` the last element's address. -/
theorem rowsMonotonic_all_le_last (rows : List LineRow) (last : LineRow)
    (hMono : RowsMonotonic (rows ++ [last])) :
    ∀ x ∈ (rows ++ [last]), x.address ≤ last.address := by
  induction rows with
  | nil =>
      intro x hx
      simp only [List.nil_append, List.mem_singleton] at hx
      subst hx
      exact Nat.le_refl _
  | cons r tl ih =>
      cases tl with
      | nil =>
          rcases hMono with ⟨hLe, _⟩
          intro x hx
          simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hx
          cases hx with
          | inl hEq => subst hEq; exact hLe
          | inr hEq => subst hEq; exact Nat.le_refl _
      | cons r2 rest =>
          rcases hMono with ⟨hLe, hMono2⟩
          have hIH := ih hMono2
          intro x hx
          cases List.mem_cons.mp hx with
          | inl hEq =>
              subst hEq
              exact Nat.le_trans hLe (hIH r2 (List.mem_cons_self ..))
          | inr hMem =>
              exact hIH x hMem

/-- Helper: monotonic non-empty list has every element `≤` its last element (indexed form). -/
theorem rowsMonotonic_all_le_getLast_idx (rows : List LineRow)
    (hMono : RowsMonotonic rows) (hPos : 0 < rows.length) :
    ∀ r ∈ rows, r.address ≤ (rows[rows.length - 1]'(by omega)).address := by
  induction rows with
  | nil => simp at hPos
  | cons r0 tl ih =>
      cases tl with
      | nil =>
          intro r hr
          simp only [List.mem_singleton] at hr
          subst hr
          exact Nat.le_refl _
      | cons r1 rest =>
          rcases hMono with ⟨hLe, hMono2⟩
          have hIH := ih hMono2 (by simp)
          intro r hr
          cases List.mem_cons.mp hr with
          | inl hEq =>
              subst hEq
              have h1 := hIH r1 (List.mem_cons_self ..)
              exact Nat.le_trans hLe h1
          | inr hMem =>
              exact hIH r hMem

/-- Exact interval recovery on any monotonic non-`endSequence` row list terminated
    by an `endSequence` sentinel row: if `rows[i]` has `rows[i].address ≤ pc < rows[i+1].address`,
    then `lookupPcSeq rows pc = some rows[i].loc`. -/
theorem lookupPcSeq_exact_at_index (rows : List LineRow) (pc : Nat)
    (hMono : RowsMonotonic rows)
    (hNoEarlyEnd : ∀ i (hi : i + 1 < rows.length), (rows[i]).endSequence = false)
    (i : Nat) (hi : i + 1 < rows.length)
    (hLo : (rows[i]).address ≤ pc)
    (hHi : pc < (rows[i + 1]).address) :
    lookupPcSeq rows pc = some (rows[i]).loc := by
  induction rows generalizing i with
  | nil =>
      simp at hi
  | cons r1 tl ih =>
      cases tl with
      | nil =>
          simp at hi
      | cons r2 rest =>
          rcases hMono with ⟨hLe12, hMono2⟩
          cases i with
          | zero =>
              have hEnd1 : r1.endSequence = false := hNoEarlyEnd 0 hi
              simp only [lookupPcSeq, hEnd1, Bool.false_eq_true, ↓reduceIte]
              simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hLo hHi ⊢
              simp [hLo, hHi]
          | succ j =>
              have hEnd1 : r1.endSequence = false := hNoEarlyEnd 0 (by simp)
              have hAllGe2 := rowsMonotonic_head_le_all r2 rest hMono2
              have hjLt : j + 1 < (r2 :: rest).length := by simp at hi ⊢; omega
              have hMemJ : (r2 :: rest)[j] ∈ (r2 :: rest) := List.getElem_mem (by omega)
              have hR2LeJ : r2.address ≤ ((r2 :: rest)[j]).address := hAllGe2 _ hMemJ
              simp only [List.getElem_cons_succ] at hLo hHi ⊢
              have hNotLtR2 : ¬ (r1.address ≤ pc ∧ pc < r2.address) := by omega
              simp only [lookupPcSeq, hEnd1, Bool.false_eq_true, ↓reduceIte, hNotLtR2]
              exact ih hMono2 (fun k hk => hNoEarlyEnd (k + 1) (by simp at hk ⊢; omega))
                j hjLt hLo hHi

/-- Helper: `EntriesValidFrom` implies `RowsMonotonic` on the encoded matrix with `endRow`. -/
theorem entriesValidFrom_implies_rowsMonotonic (minInstLen : Nat)
    (e0 : SourceEntry) (rest : List SourceEntry) (endRow : LineRow)
    (hValid : EntriesValidFrom minInstLen e0.address rest)
    (hEndGe : (lastEntry e0 rest).address ≤ endRow.address) :
    RowsMonotonic ((e0 :: rest).map entryToRow ++ [endRow]) := by
  induction rest generalizing e0 with
  | nil =>
      simp only [List.map_cons, List.map_nil, List.cons_append, List.nil_append,
                 RowsMonotonic, entryToRow, lastEntry] at hEndGe ⊢
      exact ⟨hEndGe, trivial⟩
  | cons e1 tl ih =>
      rcases hValid with ⟨hLe, _, hValidTl⟩
      simp only [lastEntry] at hEndGe
      have hIH := ih e1 hValidTl hEndGe
      simp only [List.map_cons, List.cons_append, RowsMonotonic, entryToRow] at hIH ⊢
      exact ⟨hLe, hIH⟩

/-- End-to-End Encode-Execute-Lookup Soundness Theorem:
    For any valid DWARF5 header, aligned monotonic entry table `e0 :: rest`, and
    aligned `endPc ≥ (lastEntry e0 rest).address`:
    1. Every `pc` in `[entries[i].address, nextAddr(i))` recovers the EXACT
       `(file, line, column)` of `entries[i]`.
    2. Every `pc < e0.address` returns `none` (fail-closed).
    3. Every `pc ≥ endPc` returns `none` (fail-closed). -/
theorem encode_exec_lookup_exact (hdr : Dwarf5LineHeader) (hVal : HeaderValid hdr)
    (e0 : SourceEntry) (rest : List SourceEntry) (endPc : Nat)
    (hValid : EntriesValidFrom hdr.minInstLen e0.address rest)
    (hEndGe : (lastEntry e0 rest).address ≤ endPc)
    (hEndAligned : (endPc - (lastEntry e0 rest).address) % hdr.minInstLen = 0) :
    let rows := execProgram hdr (encodeSequence hdr (e0 :: rest) endPc)
    (∀ i (hi : i < (e0 :: rest).length) (pc : Nat),
      ((e0 :: rest)[i]).address ≤ pc →
      pc < (if hNext : i + 1 < (e0 :: rest).length then ((e0 :: rest)[i + 1]).address else endPc) →
      lookupPcSeq rows pc = some ((e0 :: rest)[i]).loc) ∧
    (∀ pc, pc < e0.address → lookupPcSeq rows pc = none) ∧
    (∀ pc, endPc ≤ pc → lookupPcSeq rows pc = none) := by
  obtain ⟨endRow, hEndAddr, _, hExec⟩ :=
    execOps_encodeSequence_exact hdr hVal e0 rest endPc hValid hEndGe hEndAligned
  have hProg : execProgram hdr (encodeSequence hdr (e0 :: rest) endPc) =
      (e0 :: rest).map entryToRow ++ [endRow] := by
    unfold execProgram
    rw [hExec]
  dsimp only
  rw [hProg]
  have hMono : RowsMonotonic ((e0 :: rest).map entryToRow ++ [endRow]) :=
    entriesValidFrom_implies_rowsMonotonic hdr.minInstLen e0 rest endRow hValid (hEndAddr ▸ hEndGe)
  refine ⟨?_, ?_, ?_⟩
  · intro i hi pc hLo hHi
    have hMapLen : ((e0 :: rest).map entryToRow).length = (e0 :: rest).length := by simp
    have hLen : ((e0 :: rest).map entryToRow ++ [endRow]).length = (e0 :: rest).length + 1 := by
      simp
    have hi' : i + 1 < ((e0 :: rest).map entryToRow ++ [endRow]).length := by omega
    have hNoEarly : ∀ k (hk : k + 1 < ((e0 :: rest).map entryToRow ++ [endRow]).length),
        (((e0 :: rest).map entryToRow ++ [endRow])[k]).endSequence = false := by
      intro k hk
      have hkLt : k < ((e0 :: rest).map entryToRow).length := by omega
      rw [List.getElem_append_left hkLt, List.getElem_map]
      rfl
    have hGetI : ((e0 :: rest).map entryToRow ++ [endRow])[i] = entryToRow ((e0 :: rest)[i]) := by
      have hiLt : i < ((e0 :: rest).map entryToRow).length := by omega
      rw [List.getElem_append_left hiLt, List.getElem_map]
    have hGetNext : (((e0 :: rest).map entryToRow ++ [endRow])[i + 1]).address =
        (if hNext : i + 1 < (e0 :: rest).length then ((e0 :: rest)[i + 1]).address else endPc) := by
      split
      · rename_i hNext
        have hNextLt : i + 1 < ((e0 :: rest).map entryToRow).length := by omega
        rw [List.getElem_append_left hNextLt, List.getElem_map]
        rfl
      · rename_i hNotNext
        have hEqLen : i + 1 = ((e0 :: rest).map entryToRow).length := by omega
        have hGeMap : ((e0 :: rest).map entryToRow).length ≤ i + 1 := by omega
        rw [List.getElem_append_right hGeMap]
        simp [hEqLen, hEndAddr]
    have hRes := lookupPcSeq_exact_at_index ((e0 :: rest).map entryToRow ++ [endRow]) pc
      hMono hNoEarly i hi' (by rw [hGetI]; exact hLo) (by rw [hGetNext]; exact hHi)
    rw [hRes, hGetI]
    rfl
  · intro pc hLt
    apply lookupPcSeq_below_all_none
    have hAllGe := rowsMonotonic_head_le_all (entryToRow e0)
      (rest.map entryToRow ++ [endRow]) (by simpa using hMono)
    intro r hr
    have h1 := hAllGe r (by simpa using hr)
    simp only [entryToRow] at h1
    omega
  · intro pc hGe
    apply lookupPcSeq_above_all_none
    have hAllLe := rowsMonotonic_all_le_last ((e0 :: rest).map entryToRow) endRow hMono
    intro r hr
    have h1 := hAllLe r hr
    omega

-- ============================================================================
-- Section 8B: O(log n) Binary Search & Exact Equivalence with Linear Scan
-- ============================================================================

/-- Structurally-recursive binary search finding the unique index `k ∈ [lo, hi)`
    with `arr[k].address ≤ pc < arr[k+1].address`. Reduces directly in kernel
    without well-founded recursion wrappers. -/
def binarySearchFuel (fuel : Nat) (arr : Array LineRow) (pc lo hi : Nat) : Nat :=
  match fuel with
  | 0 => lo
  | fuel' + 1 =>
      if lo + 1 ≥ hi then
        lo
      else
        let mid := (lo + hi) / 2
        if hMid : mid < arr.size then
          if pc < (arr[mid]'hMid).address then
            binarySearchFuel fuel' arr pc lo mid
          else
            binarySearchFuel fuel' arr pc mid hi
        else
          lo

/-- O(log n) binary-search PC lookup on a single monotonic DWARF5 sequence array. -/
def lookupPcBinary (arr : Array LineRow) (pc : Nat) : Option SourceLoc :=
  if hSize : 2 ≤ arr.size then
    if pc < (arr[0]'(by omega)).address then
      none
    else if (arr[arr.size - 1]'(by omega)).address ≤ pc then
      none
    else
      let idx := binarySearchFuel arr.size arr pc 0 (arr.size - 1)
      if hIdx : idx < arr.size then
        let r := arr[idx]'hIdx
        if r.endSequence then none else some r.loc
      else
        none
  else
    none

/-- Correctness of `binarySearchFuel`: whenever `hi - lo ≤ fuel`, `lo < hi < arr.size`,
    and `arr[lo].address ≤ pc < arr[hi].address`, the returned index `k` satisfies
    `lo ≤ k < hi` and `arr[k].address ≤ pc < arr[k + 1].address`. -/
theorem binarySearchFuel_spec (fuel : Nat) (arr : Array LineRow) (pc lo hi : Nat)
    (hFuel : hi - lo ≤ fuel)
    (hLoLtHi : lo < hi)
    (hHiLt : hi < arr.size)
    (hLoLe : (arr[lo]'(by omega)).address ≤ pc)
    (hPcLtHi : pc < (arr[hi]'hHiLt).address) :
    ∃ (hk : binarySearchFuel fuel arr pc lo hi < arr.size)
      (hk1 : binarySearchFuel fuel arr pc lo hi + 1 < arr.size),
      lo ≤ binarySearchFuel fuel arr pc lo hi ∧
      binarySearchFuel fuel arr pc lo hi < hi ∧
      (arr[binarySearchFuel fuel arr pc lo hi]'hk).address ≤ pc ∧
      pc < (arr[binarySearchFuel fuel arr pc lo hi + 1]'hk1).address := by
  induction fuel generalizing lo hi with
  | zero => omega
  | succ fuel' ih =>
      unfold binarySearchFuel
      split
      · rename_i hDiff
        have hEq : lo + 1 = hi := by omega
        refine ⟨by omega, by omega, Nat.le_refl _, hLoLtHi, hLoLe, ?_⟩
        simpa [hEq] using hPcLtHi
      · rename_i hNotDiff
        dsimp only
        have hMidLt : (lo + hi) / 2 < arr.size := by omega
        simp only [hMidLt, ↓reduceDIte]
        split
        · rename_i hPcLtMid
          obtain ⟨hk, hk1, h1, h2, h3, h4⟩ :=
            ih lo ((lo + hi) / 2) (by omega) (by omega) hMidLt hLoLe hPcLtMid
          exact ⟨hk, hk1, h1, by omega, h3, h4⟩
        · rename_i hMidLePc
          have hMidLe : (arr[(lo + hi) / 2]'hMidLt).address ≤ pc := by omega
          obtain ⟨hk, hk1, h1, h2, h3, h4⟩ :=
            ih ((lo + hi) / 2) hi (by omega) (by omega) hHiLt hMidLe hPcLtHi
          exact ⟨hk, hk1, by omega, h2, h3, h4⟩

/-- Exact equivalence of O(log n) `lookupPcBinary` and O(n) `lookupPcSeq` for ALL
    `pc : Nat` on any monotonic DWARF5 sequence with no early `endSequence` rows. -/
theorem lookupPcBinary_eq_lookupPcSeq (rows : List LineRow) (pc : Nat)
    (hMono : RowsMonotonic rows)
    (hNoEarlyEnd : ∀ i (hi : i + 1 < rows.length), (rows[i]).endSequence = false) :
    lookupPcBinary rows.toArray pc = lookupPcSeq rows pc := by
  unfold lookupPcBinary
  split
  · rename_i hSize
    have hLenGe2 : 2 ≤ rows.length := by simpa using hSize
    cases rows with
    | nil => simp at hLenGe2
    | cons r0 tl =>
        cases tl with
        | nil => simp at hLenGe2
        | cons r1 rest =>
            have hArr0 : ((r0 :: r1 :: rest).toArray[0]'(by omega)) = r0 := rfl
            split
            · rename_i hLt0
              rw [hArr0] at hLt0
              symm
              apply lookupPcSeq_below_all_none
              have hAllGe := rowsMonotonic_head_le_all r0 (r1 :: rest) hMono
              intro r hr
              have := hAllGe r hr
              omega
            · rename_i hGe0
              rw [hArr0] at hGe0
              split
              · rename_i hGeLast
                symm
                apply lookupPcSeq_above_all_none
                have hAllLe := rowsMonotonic_all_le_getLast_idx (r0 :: r1 :: rest) hMono (by simp)
                have hLastEq :
                    ((r0 :: r1 :: rest).toArray[(r0 :: r1 :: rest).toArray.size - 1]'(by omega)) =
                    (r0 :: r1 :: rest)[(r0 :: r1 :: rest).length - 1]'(by simp) := by
                  simp [List.getElem_toArray]
                rw [hLastEq] at hGeLast
                intro r hr
                exact Nat.le_trans (hAllLe r hr) hGeLast
              · rename_i hLtLast
                have hLoLe : ((r0 :: r1 :: rest).toArray[0]'(by omega)).address ≤ pc := by
                  rw [hArr0]; omega
                have hPcLtHi : pc < ((r0 :: r1 :: rest).toArray[(r0 :: r1 :: rest).toArray.size - 1]'(by omega)).address := by
                  omega
                obtain ⟨hk, hk1, _, hkLtHi, hkLo, hkHi⟩ :=
                  binarySearchFuel_spec (r0 :: r1 :: rest).toArray.size (r0 :: r1 :: rest).toArray
                    pc 0 ((r0 :: r1 :: rest).toArray.size - 1)
                    (by omega) (by omega) (by omega) hLoLe hPcLtHi
                dsimp only
                simp only [hk, ↓reduceDIte]
                have hkPlus1 : binarySearchFuel (r0 :: r1 :: rest).toArray.size (r0 :: r1 :: rest).toArray
                    pc 0 ((r0 :: r1 :: rest).toArray.size - 1) + 1 < (r0 :: r1 :: rest).length := by
                  simp only [List.size_toArray] at hkLtHi; omega
                have hGetK :
                    (r0 :: r1 :: rest).toArray[binarySearchFuel (r0 :: r1 :: rest).toArray.size
                      (r0 :: r1 :: rest).toArray pc 0 ((r0 :: r1 :: rest).toArray.size - 1)]'hk =
                    (r0 :: r1 :: rest)[binarySearchFuel (r0 :: r1 :: rest).toArray.size
                      (r0 :: r1 :: rest).toArray pc 0 ((r0 :: r1 :: rest).toArray.size - 1)]'(by omega) := by
                  rw [List.getElem_toArray]
                have hGetK1 :
                    (r0 :: r1 :: rest).toArray[binarySearchFuel (r0 :: r1 :: rest).toArray.size
                      (r0 :: r1 :: rest).toArray pc 0 ((r0 :: r1 :: rest).toArray.size - 1) + 1]'hk1 =
                    (r0 :: r1 :: rest)[binarySearchFuel (r0 :: r1 :: rest).toArray.size
                      (r0 :: r1 :: rest).toArray pc 0 ((r0 :: r1 :: rest).toArray.size - 1) + 1]'hkPlus1 := by
                  rw [List.getElem_toArray]
                have hEndFalse :
                    ((r0 :: r1 :: rest)[binarySearchFuel (r0 :: r1 :: rest).toArray.size
                      (r0 :: r1 :: rest).toArray pc 0 ((r0 :: r1 :: rest).toArray.size - 1)]'(by omega)).endSequence =
                    false :=
                  hNoEarlyEnd _ hkPlus1
                rw [hGetK] at hkLo ⊢
                rw [hGetK1] at hkHi
                simp only [hEndFalse, Bool.false_eq_true, ↓reduceIte]
                symm
                exact lookupPcSeq_exact_at_index (r0 :: r1 :: rest) pc hMono hNoEarlyEnd
                  _ hkPlus1 hkLo hkHi
  · rename_i hSmall
    have hLenLt2 : rows.length < 2 := by simp at hSmall; omega
    cases rows with
    | nil => rfl
    | cons r0 tl =>
        cases tl with
        | nil => rfl
        | cons r1 rest => simp at hLenLt2; omega

-- ============================================================================
-- Section 9: Constructive Negative-Control Counterexample Suite (NC1–NC6)
-- ============================================================================

/-- Sample row helper for counterexamples. -/
def mkRow (addr : Nat) (line : Int) (endSeq : Bool := false) : LineRow :=
  { address := addr, opIndex := 0, file := 1, line := line, column := 0,
    isStmt := true, basicBlock := false, endSequence := endSeq,
    prologueEnd := false, epilogueBegin := false, isa := 0, discriminator := 0 }

/-- NC1 (Unsorted PCs Break Binary Search):
    When a line table violates PC monotonicity (`[0x300, 0x100, 0x200, 0x400]`),
    linear scan finds `pc = 0x250` at line 30 (`[0x200, 0x400)`), whereas binary
    search returns `none` because `pc < arr[0] = 0x300`! -/
theorem neg_ctrl_1_unsorted_pc_breaks_binary_lookup :
    let swappedHead : List LineRow :=
      [mkRow 0x300 20, mkRow 0x100 10, mkRow 0x200 30, mkRow 0x400 40 true]
    ¬ RowsMonotonic swappedHead ∧
    lookupPcSeq swappedHead 0x250 = some { file := 1, line := 30, column := 0 } ∧
    lookupPcBinary swappedHead.toArray 0x250 = none := by
  refine ⟨?_, by decide, by decide⟩
  intro h
  simp [RowsMonotonic, mkRow] at h

/-- NC2 (Unchecked Special Opcode Overflow Wraps Byte):
    Under `x64DefaultHeader` (`opcodeBase = 13`, `lineRange = 14`, `lineBase = -5`),
    encoding `(addrDelta = 20, lineDelta = 0)` yields raw opcode `13 + 5 + 14*20 = 298 > 255`.
    `tryEncodeSpecial` fail-closed rejects it (`none`), whereas an unchecked byte wrap
    `298 % 256 = 42` silently decodes to `(addrDelta = 2, lineDelta = -4)`! -/
theorem neg_ctrl_2_special_opcode_overflow_wraps_byte :
    tryEncodeSpecial x64DefaultHeader 20 0 = none ∧
    let wrappedByte := (x64DefaultHeader.opcodeBase + 5 + x64DefaultHeader.lineRange * 20) % 256
    wrappedByte = 42 ∧
    specialAddrAdvance x64DefaultHeader wrappedByte = 2 ∧
    specialLineDelta x64DefaultHeader wrappedByte = -4 ∧
    specialAddrAdvance x64DefaultHeader wrappedByte ≠ 20 := by
  decide

/-- NC3 (Missing `DW_LNE_end_sequence` Leaks Stale State & Misattributes Out-of-Range PC):
    Without `DW_LNE_end_sequence` between Sequence 1 (file 7, line 42, col 9, `0x100..0x110`)
    and Sequence 2 (starting at `0x200` with a bare `.copy`), Sequence 2 inherits stale
    `(file = 7, line = 42, col = 9)` instead of DWARF5 defaults `(file = 1, line = 1, col = 0)`,
    AND an unmapped PC `0x150` between functions is falsely attributed to line 42 instead of `none`. -/
theorem neg_ctrl_3_missing_end_sequence_leaks_stale_line_and_out_of_range_pc :
    let progMissingEnd : List LineOp :=
      [.setAddress 0x100, .setFile 7, .advanceLine 41, .setColumn 9, .copy,
       .setAddress 0x200, .copy, .advancePc 16, .endSequence]
    let progWithEnd : List LineOp :=
      [.setAddress 0x100, .setFile 7, .advanceLine 41, .setColumn 9, .copy,
       .advancePc 16, .endSequence,
       .setAddress 0x200, .copy, .advancePc 16, .endSequence]
    let rowsBad  := execProgram x64DefaultHeader progMissingEnd
    let rowsGood := execProgram x64DefaultHeader progWithEnd
    lookupPcSeq rowsBad  0x150 = some { file := 7, line := 42, column := 9 } ∧
    lookupPcSeq rowsGood 0x150 = none ∧
    lookupPcSeq rowsBad  0x200 = some { file := 7, line := 42, column := 9 } ∧
    lookupPcSeq rowsGood 0x200 = some { file := 1, line := 1, column := 0 } := by
  decide

/-- NC4 (Unaligned PC Delta on ARM64 Truncates Address):
    Under `arm64DefaultHeader` (`minInstLen = 4`), `tryEncodeSpecial` rejects an unaligned
    `addrDelta = 6` (`none`), whereas naively emitting `.advancePc (6 / 4)` advances PC
    by only `4` bytes instead of `6`, corrupting PC-to-line recovery. -/
theorem neg_ctrl_4_unaligned_pc_delta_truncates_address :
    tryEncodeSpecial arm64DefaultHeader 6 1 = none ∧
    let naiveOps : List LineOp := [.setAddress 0x1000, .advancePc (6 / 4), .copy]
    let rows := execProgram arm64DefaultHeader naiveOps
    (rows.head?.map LineRow.address) = some 0x1004 ∧
    (rows.head?.map LineRow.address) ≠ some 0x1006 := by
  decide

/-- NC5 (`lineDelta` Outside `[lineBase, lineBase + lineRange)` Rejected & Misdecoded if Forced):
    Under `x64DefaultHeader` (`lineBase = -5`, `lineRange = 14`, valid `lineDelta ∈ [-5, 8]`),
    `lineDelta = 10` is rejected by `tryEncodeSpecial`, whereas forcing the formula
    `13 + (10 - (-5)) + 14 * 0 = 28` decodes to `(addrDelta = 1, lineDelta = -4)` instead of
    `(addrDelta = 0, lineDelta = 10)`! -/
theorem neg_ctrl_5_line_delta_out_of_range_misdecodes :
    tryEncodeSpecial x64DefaultHeader 0 10 = none ∧
    let forcedOp := 13 + 15
    specialAddrAdvance x64DefaultHeader forcedOp = 1 ∧
    specialLineDelta x64DefaultHeader forcedOp = -4 := by
  decide

/-- NC6 (Truncated ULEB128 & SLEB128 Streams Rejected Fail-Closed):
    A byte stream whose final byte has continuation bit `0x80` set (e.g. `[0x85]` or
    `[0x80, 0x80]`) is fail-closed rejected (`none`) by both `decodeULEB128` and
    `decodeSLEB128`, never silently returning a partial value. -/
theorem neg_ctrl_6_truncated_leb128_rejected :
    decodeULEB128 [] = none ∧
    decodeULEB128 [0x85] = none ∧
    decodeULEB128 [0x80, 0x80] = none ∧
    decodeSLEB128 [] = none ∧
    decodeSLEB128 [0x85] = none ∧
    decodeSLEB128 [0xFF, 0x80] = none := by
  decide

-- ============================================================================
-- Section 10: Master Soundness Theorem & Zero-Trust Axiom Audit
-- ============================================================================

/-- Master Soundness Theorem for DWARF5 `.debug_line` State-Machine Encoding
    Monotonicity, LEB128 Codec Round-Trip, Exact PC-to-Source-Line Recovery,
    Binary Search Equivalence, and Negative-Control Refutations. -/
theorem dwarf5_line_number_program_master_sound :
    -- (1) Special opcode arithmetic exactness & byte-range safety
    (∀ hdr, HeaderValid hdr → ∀ addrDelta lineDelta op,
      tryEncodeSpecial hdr addrDelta lineDelta = some op →
      hdr.opcodeBase ≤ op ∧ op ≤ 255 ∧
      specialAddrAdvance hdr op = addrDelta ∧
      specialLineDelta hdr op = lineDelta) ∧
    -- (2) ULEB128 & SLEB128 unconditional round-trip soundness
    (∀ n rest, decodeULEB128 (encodeULEB128 n ++ rest) = some (n, rest)) ∧
    (∀ z rest, decodeSLEB128 (encodeSLEB128 z ++ rest) = some (z, rest)) ∧
    -- (3) In-sequence DWARF5 state-machine PC monotonicity
    (∀ hdr st ops, (∀ op ∈ ops, InSequenceOp op) →
      let (stEnd, rows) := execOps hdr st ops
      st.address ≤ stEnd.address ∧ RowsMonotonic rows) ∧
    -- (4) End-to-end encode-execute-lookup exact PC-to-source-line recovery & fail-closed bounds
    (∀ hdr, HeaderValid hdr →
      ∀ e0 rest endPc,
      EntriesValidFrom hdr.minInstLen e0.address rest →
      (lastEntry e0 rest).address ≤ endPc →
      (endPc - (lastEntry e0 rest).address) % hdr.minInstLen = 0 →
      let rows := execProgram hdr (encodeSequence hdr (e0 :: rest) endPc)
      (∀ i (hi : i < (e0 :: rest).length) (pc : Nat),
        ((e0 :: rest)[i]).address ≤ pc →
        pc < (if hNext : i + 1 < (e0 :: rest).length then ((e0 :: rest)[i + 1]).address else endPc) →
        lookupPcSeq rows pc = some ((e0 :: rest)[i]).loc) ∧
      (∀ pc, pc < e0.address → lookupPcSeq rows pc = none) ∧
      (∀ pc, endPc ≤ pc → lookupPcSeq rows pc = none)) ∧
    -- (5) O(log n) binary search exact equivalence with O(n) linear scan
    (∀ rows pc, RowsMonotonic rows →
      (∀ i (hi : i + 1 < rows.length), (rows[i]).endSequence = false) →
      lookupPcBinary rows.toArray pc = lookupPcSeq rows pc) ∧
    -- (6) Inter-sequence state-reset isolation
    (∀ hdr ops1 ops2 rows1,
      execOps hdr (LineState.init hdr) ops1 = (LineState.init hdr, rows1) →
      execProgram hdr (ops1 ++ ops2) = rows1 ++ execProgram hdr ops2) ∧
    -- (7) Six constructive negative-control refutations (NC1–NC6)
    (lookupPcSeq [mkRow 0x300 20, mkRow 0x100 10, mkRow 0x200 30, mkRow 0x400 40 true] 0x250 =
       some { file := 1, line := 30, column := 0 } ∧
     lookupPcBinary #[mkRow 0x300 20, mkRow 0x100 10, mkRow 0x200 30, mkRow 0x400 40 true] 0x250 = none ∧
     tryEncodeSpecial x64DefaultHeader 20 0 = none ∧
     tryEncodeSpecial arm64DefaultHeader 6 1 = none ∧
     tryEncodeSpecial x64DefaultHeader 0 10 = none ∧
     decodeULEB128 [0x85] = none ∧
     decodeSLEB128 [0x85] = none) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro hdr hVal addrDelta lineDelta op hEnc
    rcases tryEncodeSpecial_sound hdr hVal addrDelta lineDelta op hEnc with ⟨h1, h2, _, h4, h5⟩
    exact ⟨h1, h2, h4, h5⟩
  · exact decodeULEB128_encodeULEB128
  · exact decodeSLEB128_encodeSLEB128
  · intro hdr st ops hAll
    have h := execOps_inSequence_monotonic hdr st ops hAll
    cases hE : execOps hdr st ops with
    | mk stEnd rows =>
        rw [hE] at h
        exact ⟨h.1, h.2.2.1⟩
  · exact encode_exec_lookup_exact
  · exact lookupPcBinary_eq_lookupPcSeq
  · exact execProgram_two_sequences_isolated
  · exact ⟨neg_ctrl_1_unsorted_pc_breaks_binary_lookup.2.1,
           neg_ctrl_1_unsorted_pc_breaks_binary_lookup.2.2,
           neg_ctrl_2_special_opcode_overflow_wraps_byte.1,
           neg_ctrl_4_unaligned_pc_delta_truncates_address.1,
           neg_ctrl_5_line_delta_out_of_range_misdecodes.1,
           neg_ctrl_6_truncated_leb128_rejected.2.1,
           neg_ctrl_6_truncated_leb128_rejected.2.2.2.2.1⟩

end ZedVerify.Dwarf5LineNumberProgramSound

#print axioms ZedVerify.Dwarf5LineNumberProgramSound.dwarf5_line_number_program_master_sound
#print axioms ZedVerify.Dwarf5LineNumberProgramSound.neg_ctrl_1_unsorted_pc_breaks_binary_lookup
#print axioms ZedVerify.Dwarf5LineNumberProgramSound.neg_ctrl_2_special_opcode_overflow_wraps_byte
#print axioms ZedVerify.Dwarf5LineNumberProgramSound.neg_ctrl_3_missing_end_sequence_leaks_stale_line_and_out_of_range_pc
#print axioms ZedVerify.Dwarf5LineNumberProgramSound.neg_ctrl_4_unaligned_pc_delta_truncates_address
#print axioms ZedVerify.Dwarf5LineNumberProgramSound.neg_ctrl_5_line_delta_out_of_range_misdecodes
#print axioms ZedVerify.Dwarf5LineNumberProgramSound.neg_ctrl_6_truncated_leb128_rejected
