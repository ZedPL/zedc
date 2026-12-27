/-
  Wave 85 — Formal Zero-Trust Lean 4.36 Soundness Proof (`w85_lean_13_cu_utf8_stream`)
  Repository: ZedPL/zedc
  Module: verify/lean/PureZedCoreutilsUtf8StreamingSound.lean

  Streaming Chunk-Boundary UTF-8 Invariance for Pure-Zed Coreutils (`wc`, `rev`, `grep`, `tr`):
  Formalizes and machine-proves that the pure-Zed (`PortCaps = []`) streaming UTF-8
  coreutils engines (`wc_counts.zed`, `split_tac_rev.zed`, `grep_bmh.zed`, `tr_translate.zed`)
  satisfy exact chunk-boundary invariance across arbitrary buffer splits and fixed buffer
  sizes, alongside strict RFC 3629 UTF-8 decoding and per-utility semantic invariants:

    1. Byte streams, arbitrary chunk partitions (`flattenChunks`), fixed-size buffer splits
       (`chunkBy`), and generic byte-step streaming state machines (`StreamMachine`) with
       universal chunk-boundary invariance (`runChunked_eq_runContiguous`,
       `runChunked_invariant_across_splits`, `runChunked_chunkBy_invariant`).
    2. Strict RFC 3629 incremental UTF-8 decoder (`Utf8DecoderState`, `utf8Step`, `utf8Finish`)
       matching `wc_utf8_cont_bounds` in `zed/lib/coreutils/wc_counts_helpers.zed`:
         - rejects overlong 2-, 3-, and 4-byte encodings, UTF-16 surrogates (`U+D800..U+DFFF`),
           codepoints `> U+10FFFF`, stray continuations, and truncated sequences;
         - machine-proved state well-formedness (`utf8Step_preserves_wf`),
         - machine-proved exact byte losslessness (`utf8Decode_byte_lossless`),
         - machine-proved scalar validity for every emitted codepoint (`utf8Decode_all_scalars_valid`),
         - machine-proved round-trip stability on valid UTF-8 token streams (`utf8Decode_flatten_valid`),
         - machine-proved chunk-boundary invariance (`utf8DecodeChunked_eq_contiguous`).
    3. Pure-Zed `wc` streaming accumulator (`WcStreamState`, `wcMachine`) modeling
       `zed/lib/coreutils/wc_counts.zed` (lines, words, bytes, UTF-8 chars, max line width
       with tab-stop expansion, Unicode whitespace option, invalid UTF-8 byte count):
         - exact chunk-boundary invariance and buffer-size invariance,
         - exact byte-count conservation (`wc_bytes_eq_length`),
         - exact equivalence to two-stage UTF-8 decode + token fold.
    4. Pure-Zed `rev` UTF-8-safe per-line streaming reverser (`RevStreamState`, `revMachine`)
       modeling `zed/lib/coreutils/split_tac_rev.zed`:
         - exact chunk-boundary invariance across arbitrary multi-byte and line splits,
         - valid-UTF-8 preservation (`revRun_preserves_validUtf8`),
         - exact involutivity on valid UTF-8 streams (`revRun_involutive_on_validUtf8`).
    5. Pure-Zed `grep` fixed-string line-buffered streaming matcher (`GrepStreamState`,
       `grepMachine`) modeling `zed/lib/coreutils/grep_bmh.zed` (ignoreCase, invertMatch,
       wholeLine options):
         - exact chunk-boundary invariance even when multi-byte UTF-8 patterns span chunks,
         - exact complement conservation (`grep_invert_partition_conservation`).
    6. Pure-Zed `tr` UTF-8-aware streaming translator/deleter/squeezer (`TrStreamState`,
       `trMachine`) modeling `zed/lib/coreutils/tr_translate.zed` with cross-chunk
       `lastEmitted` squeeze carry state:
         - exact chunk-boundary invariance,
         - squeeze-only idempotence (`trRun_squeeze_idempotent`),
         - delete-only length monotonicity (`trRun_delete_length_le`).
    7. Multi-stage re-chunked pipeline invariance (`tr → grep → rev → wc`) and fail-closed
       configuration validator (`verifyUtf8StreamSuiteConfig`).
    8. Executable positive witnesses (`decide`) + 5 concrete negative-control refutation
       theorems demonstrating failure of boundary-blind or non-RFC-3629 implementations.
    9. Master soundness theorem + zero-trust `#print axioms` audit.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/PureZedCoreutilsUtf8StreamingSound.lean
-/

namespace ZedVerify.PureZedCoreutilsUtf8StreamingSound

/-! ## Section 1: Byte Streams, Chunk Partitions & Generic Streaming Machines -/

/-- Raw 8-bit byte in a streaming POSIX/UTF-8 byte stream. -/
abbrev Byte := UInt8

/-- Contiguous byte stream. -/
abbrev ByteStream := List Byte

/-- Arbitrary sequence of buffer chunks partitioning a byte stream. -/
abbrev ChunkedStream := List ByteStream

/-- Flatten a chunked stream back into its canonical contiguous byte stream. -/
def flattenChunks : ChunkedStream → ByteStream
  | [] => []
  | c :: cs => c ++ flattenChunks cs

@[simp] theorem flattenChunks_nil : flattenChunks [] = [] := rfl

@[simp] theorem flattenChunks_cons (c : ByteStream) (cs : ChunkedStream) :
    flattenChunks (c :: cs) = c ++ flattenChunks cs := rfl

theorem flattenChunks_append (cs₁ cs₂ : ChunkedStream) :
    flattenChunks (cs₁ ++ cs₂) = flattenChunks cs₁ ++ flattenChunks cs₂ := by
  induction cs₁ with
  | nil => rfl
  | cons c cs ih =>
    simp [flattenChunks, ih, List.append_assoc]

/-- Fuel-bounded fixed-size chunker splitting a byte stream into chunks of at most `k` bytes. -/
def chunkByFuel (k : Nat) : Nat → ByteStream → ChunkedStream
  | 0, [] => []
  | 0, bs => [bs]
  | _ + 1, [] => []
  | fuel + 1, bs => bs.take k :: chunkByFuel k fuel (bs.drop k)

/-- Split a contiguous byte stream into fixed-size buffer chunks of size `k`. -/
def chunkBy (k : Nat) (bs : ByteStream) : ChunkedStream :=
  if k = 0 then (if bs.isEmpty then [] else [bs])
  else chunkByFuel k bs.length bs

theorem flattenChunks_chunkByFuel (k fuel : Nat) (bs : ByteStream) :
    flattenChunks (chunkByFuel k fuel bs) = bs := by
  induction fuel generalizing bs with
  | zero =>
    cases bs with
    | nil => rfl
    | cons b rest => simp [chunkByFuel, flattenChunks]
  | succ fuel ih =>
    cases bs with
    | nil => rfl
    | cons b rest =>
      simp [chunkByFuel, ih, List.take_append_drop]

theorem flattenChunks_chunkBy (k : Nat) (bs : ByteStream) :
    flattenChunks (chunkBy k bs) = bs := by
  unfold chunkBy
  split
  · cases bs with
    | nil => rfl
    | cons b rest => simp [flattenChunks]
  · exact flattenChunks_chunkByFuel k bs.length bs

/-- Generic deterministic byte-step streaming state machine. -/
structure StreamMachine (State Out : Type) where
  init : State
  step : State → Byte → State
  finish : State → Out

namespace StreamMachine

/-- Feed a single byte chunk through the streaming machine. -/
def feedChunk {State Out : Type} (m : StreamMachine State Out)
    (s : State) (chunk : ByteStream) : State :=
  chunk.foldl m.step s

/-- Feed an arbitrary sequence of chunks through the streaming machine. -/
def feedChunks {State Out : Type} (m : StreamMachine State Out)
    (s : State) (chunks : ChunkedStream) : State :=
  chunks.foldl m.feedChunk s

/-- Run the machine on a contiguous byte stream. -/
def runContiguous {State Out : Type} (m : StreamMachine State Out)
    (bs : ByteStream) : Out :=
  m.finish (m.feedChunk m.init bs)

/-- Run the machine on an arbitrarily chunked byte stream. -/
def runChunked {State Out : Type} (m : StreamMachine State Out)
    (chunks : ChunkedStream) : Out :=
  m.finish (m.feedChunks m.init chunks)

theorem feedChunk_nil {State Out : Type} (m : StreamMachine State Out) (s : State) :
    m.feedChunk s [] = s := rfl

theorem feedChunk_cons {State Out : Type} (m : StreamMachine State Out)
    (s : State) (b : Byte) (bs : ByteStream) :
    m.feedChunk s (b :: bs) = m.feedChunk (m.step s b) bs := rfl

theorem feedChunk_append {State Out : Type} (m : StreamMachine State Out)
    (s : State) (a b : ByteStream) :
    m.feedChunk s (a ++ b) = m.feedChunk (m.feedChunk s a) b := by
  simp [feedChunk, List.foldl_append]

theorem feedChunks_eq_feedChunk_flatten {State Out : Type} (m : StreamMachine State Out)
    (s : State) (chunks : ChunkedStream) :
    m.feedChunks s chunks = m.feedChunk s (flattenChunks chunks) := by
  induction chunks generalizing s with
  | nil => rfl
  | cons c cs ih =>
    simp only [feedChunks, List.foldl_cons, flattenChunks, feedChunk_append]
    exact ih (m.feedChunk s c)

/-- Universal chunk-boundary invariance for any byte-step streaming machine. -/
theorem runChunked_eq_runContiguous {State Out : Type} (m : StreamMachine State Out)
    (chunks : ChunkedStream) :
    m.runChunked chunks = m.runContiguous (flattenChunks chunks) := by
  simp [runChunked, runContiguous, feedChunks_eq_feedChunk_flatten]

/-- Any two arbitrary buffer splits of the same byte stream produce identical output. -/
theorem runChunked_invariant_across_splits {State Out : Type} (m : StreamMachine State Out)
    (c₁ c₂ : ChunkedStream) (hEq : flattenChunks c₁ = flattenChunks c₂) :
    m.runChunked c₁ = m.runChunked c₂ := by
  rw [runChunked_eq_runContiguous, runChunked_eq_runContiguous, hEq]

/-- Any two fixed buffer sizes `k₁, k₂` produce identical output. -/
theorem runChunked_chunkBy_invariant {State Out : Type} (m : StreamMachine State Out)
    (k₁ k₂ : Nat) (bs : ByteStream) :
    m.runChunked (chunkBy k₁ bs) = m.runChunked (chunkBy k₂ bs) := by
  rw [runChunked_eq_runContiguous, runChunked_eq_runContiguous,
      flattenChunks_chunkBy, flattenChunks_chunkBy]

end StreamMachine

/-! ## Section 2: RFC 3629 Strict Incremental UTF-8 Decoder -/

/-- Expected UTF-8 sequence length for a leading byte (`0` if invalid lead byte). -/
def utf8LeadLen (b : Byte) : Nat :=
  let n := b.toNat
  if n < 0x80 then 1
  else if 0xC2 ≤ n ∧ n ≤ 0xDF then 2
  else if 0xE0 ≤ n ∧ n ≤ 0xEF then 3
  else if 0xF0 ≤ n ∧ n ≤ 0xF4 then 4
  else 0

/-- Initial codepoint payload bits extracted from a valid multi-byte leading byte. -/
def utf8LeadPayload (b : Byte) : Nat :=
  let n := b.toNat
  if n < 0x80 then n
  else if 0xC2 ≤ n ∧ n ≤ 0xDF then n - 0xC0
  else if 0xE0 ≤ n ∧ n ≤ 0xEF then n - 0xE0
  else if 0xF0 ≤ n ∧ n ≤ 0xF4 then n - 0xF0
  else 0

/--
  Exact RFC 3629 continuation-byte bounds `(lo, hi)` for leading byte `b0` at
  1-based continuation position `pos` (directly matching `wc_utf8_cont_bounds` in
  `zed/lib/coreutils/wc_counts_helpers.zed`).
-/
def utf8ContBounds (b0 : Byte) (pos : Nat) : Nat × Nat :=
  if pos == 1 then
    if b0.toNat == 0xE0 then (0xA0, 0xBF)
    else if b0.toNat == 0xED then (0x80, 0x9F)
    else if b0.toNat == 0xF0 then (0x90, 0xBF)
    else if b0.toNat == 0xF4 then (0x80, 0x8F)
    else (0x80, 0xBF)
  else
    (0x80, 0xBF)

/-- Check whether byte `b` is a valid continuation byte at position `pos` after `b0`. -/
def utf8InContBounds (b0 : Byte) (pos : Nat) (b : Byte) : Bool :=
  let (lo, hi) := utf8ContBounds b0 pos
  decide (lo ≤ b.toNat ∧ b.toNat ≤ hi)

/-- Decoded UTF-8 stream token: either a valid Unicode scalar with its exact raw bytes,
    or a single rejected ill-formed byte. -/
inductive Utf8Token where
  | scalar (cp : Nat) (raw : ByteStream)
  | invalid (b : Byte)
  deriving DecidableEq, Repr

/-- Exact raw bytes represented by a decoded UTF-8 token. -/
def Utf8Token.bytes : Utf8Token → ByteStream
  | .scalar _ raw => raw
  | .invalid b => [b]

/-- Flatten a list of UTF-8 tokens back to its exact raw byte stream. -/
def flattenTokenBytes : List Utf8Token → ByteStream
  | [] => []
  | t :: ts => t.bytes ++ flattenTokenBytes ts

@[simp] theorem flattenTokenBytes_nil : flattenTokenBytes [] = [] := rfl

@[simp] theorem flattenTokenBytes_cons (t : Utf8Token) (ts : List Utf8Token) :
    flattenTokenBytes (t :: ts) = t.bytes ++ flattenTokenBytes ts := rfl

theorem flattenTokenBytes_append (ts₁ ts₂ : List Utf8Token) :
    flattenTokenBytes (ts₁ ++ ts₂) = flattenTokenBytes ts₁ ++ flattenTokenBytes ts₂ := by
  induction ts₁ with
  | nil => rfl
  | cons t ts ih => simp [flattenTokenBytes, ih, List.append_assoc]

/-- RFC 3629 scalar-value and minimal-encoding validity predicate for a decoded scalar. -/
def utf8ScalarValid (cp : Nat) (raw : ByteStream) : Prop :=
  cp ≤ 0x10FFFF ∧
  ¬ (0xD800 ≤ cp ∧ cp ≤ 0xDFFF) ∧
  ((raw.length = 1 ∧ cp < 0x80) ∨
   (raw.length = 2 ∧ 0x80 ≤ cp ∧ cp ≤ 0x7FF) ∨
   (raw.length = 3 ∧ 0x800 ≤ cp ∧ cp ≤ 0xFFFF) ∨
   (raw.length = 4 ∧ 0x10000 ≤ cp ∧ cp ≤ 0x10FFFF))

/-- A token satisfies `utf8TokenScalarValid` if any `.scalar` payload satisfies `utf8ScalarValid`. -/
def utf8TokenScalarValid : Utf8Token → Prop
  | .scalar cp raw => utf8ScalarValid cp raw
  | .invalid _ => True

/-- Incremental UTF-8 decoder state carrying incomplete multi-byte sequences across chunk boundaries. -/
structure Utf8DecoderState where
  exp : Nat := 0
  got : Nat := 0
  b0 : Byte := 0
  cp : Nat := 0
  pending : ByteStream := []
  emittedRev : List Utf8Token := []
  deriving DecidableEq, Repr

/-- Initial idle UTF-8 decoder state. -/
def utf8Init : Utf8DecoderState := {}

/-- Push every byte of a truncated pending buffer onto `emittedRev` as `.invalid` tokens. -/
def pushInvalidBytes : List Utf8Token → ByteStream → List Utf8Token
  | acc, [] => acc
  | acc, b :: bs => pushInvalidBytes (.invalid b :: acc) bs

theorem pushInvalidBytes_reverse (acc : List Utf8Token) (bs : ByteStream) :
    (pushInvalidBytes acc bs).reverse = acc.reverse ++ bs.map Utf8Token.invalid := by
  induction bs generalizing acc with
  | nil => simp [pushInvalidBytes]
  | cons b rest ih =>
    simp [pushInvalidBytes, ih, List.append_assoc]

theorem flattenTokenBytes_map_invalid (bs : ByteStream) :
    flattenTokenBytes (bs.map Utf8Token.invalid) = bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih => simp [Utf8Token.bytes, ih]

theorem pushInvalidBytes_preserves_valid (acc : List Utf8Token) (bs : ByteStream)
    (hAcc : ∀ t ∈ acc, utf8TokenScalarValid t) :
    ∀ t ∈ pushInvalidBytes acc bs, utf8TokenScalarValid t := by
  induction bs generalizing acc with
  | nil => exact hAcc
  | cons b rest ih =>
    apply ih
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · trivial
    · exact hAcc t ht

/-- Process a fresh start byte when the decoder is idle (`exp = 0`). -/
def utf8StepFresh (emittedRev : List Utf8Token) (b : Byte) : Utf8DecoderState :=
  let len := utf8LeadLen b
  if len == 1 then
    { exp := 0, got := 0, b0 := 0, cp := 0, pending := [],
      emittedRev := .scalar b.toNat [b] :: emittedRev }
  else if len == 2 || len == 3 || len == 4 then
    { exp := len, got := 1, b0 := b, cp := utf8LeadPayload b, pending := [b],
      emittedRev := emittedRev }
  else
    { exp := 0, got := 0, b0 := 0, cp := 0, pending := [],
      emittedRev := .invalid b :: emittedRev }

/-- Single-byte transition of the RFC 3629 incremental UTF-8 decoder. -/
def utf8Step (st : Utf8DecoderState) (b : Byte) : Utf8DecoderState :=
  if st.exp == 0 then
    utf8StepFresh st.emittedRev b
  else if utf8InContBounds st.b0 st.got b then
    let cp' := st.cp * 64 + (b.toNat - 0x80)
    let got' := st.got + 1
    let pend' := st.pending ++ [b]
    if got' == st.exp then
      { exp := 0, got := 0, b0 := 0, cp := 0, pending := [],
        emittedRev := .scalar cp' pend' :: st.emittedRev }
    else
      { exp := st.exp, got := got', b0 := st.b0, cp := cp', pending := pend',
        emittedRev := st.emittedRev }
  else
    let flushed := pushInvalidBytes st.emittedRev st.pending
    utf8StepFresh flushed b

/-- Finalize the UTF-8 decoder at EOF, flushing any incomplete trailing sequence as invalid bytes. -/
def utf8Finish (st : Utf8DecoderState) : List Utf8Token :=
  (pushInvalidBytes st.emittedRev st.pending).reverse

/-- Streaming machine wrapper for the RFC 3629 UTF-8 decoder. -/
def utf8DecoderMachine : StreamMachine Utf8DecoderState (List Utf8Token) where
  init := utf8Init
  step := utf8Step
  finish := utf8Finish

/-- Decode a contiguous byte stream into RFC 3629 UTF-8 tokens. -/
def utf8DecodeContiguous (bs : ByteStream) : List Utf8Token :=
  utf8DecoderMachine.runContiguous bs

/-- Decode an arbitrarily chunked byte stream into RFC 3629 UTF-8 tokens. -/
def utf8DecodeChunked (chunks : ChunkedStream) : List Utf8Token :=
  utf8DecoderMachine.runChunked chunks

/-- Chunk-boundary invariance of the RFC 3629 UTF-8 streaming decoder. -/
theorem utf8DecodeChunked_eq_contiguous (chunks : ChunkedStream) :
    utf8DecodeChunked chunks = utf8DecodeContiguous (flattenChunks chunks) :=
  utf8DecoderMachine.runChunked_eq_runContiguous chunks

/-! ### Section 2.1: Exact Byte Losslessness of `utf8Step` and `utf8Finish` -/

/-- Exact byte stream accounted for by a decoder state (emitted tokens + pending carry). -/
def utf8StateBytes (st : Utf8DecoderState) : ByteStream :=
  flattenTokenBytes st.emittedRev.reverse ++ st.pending

theorem utf8StepFresh_bytes (acc : List Utf8Token) (b : Byte) :
    utf8StateBytes (utf8StepFresh acc b) = flattenTokenBytes acc.reverse ++ [b] := by
  unfold utf8StepFresh utf8StateBytes
  dsimp only
  split
  · simp [flattenTokenBytes_append, Utf8Token.bytes]
  · split
    · simp
    · simp [flattenTokenBytes_append, Utf8Token.bytes]

/-! ### Section 2.2: Well-Formedness & RFC 3629 Scalar Range Invariants -/

/-- Exact accumulated codepoint range invariant for an in-progress multi-byte UTF-8 sequence. -/
def utf8PartialBounds (exp got : Nat) (b0 : Byte) (cp : Nat) : Prop :=
  (exp = 2 ∧ got = 1 ∧ 0xC2 ≤ b0.toNat ∧ b0.toNat ≤ 0xDF ∧ cp = b0.toNat - 0xC0) ∨
  (exp = 3 ∧ got = 1 ∧ 0xE0 ≤ b0.toNat ∧ b0.toNat ≤ 0xEF ∧ cp = b0.toNat - 0xE0) ∨
  (exp = 3 ∧ got = 2 ∧ ((32 ≤ cp ∧ cp ≤ 863) ∨ (896 ≤ cp ∧ cp ≤ 1023))) ∨
  (exp = 4 ∧ got = 1 ∧ 0xF0 ≤ b0.toNat ∧ b0.toNat ≤ 0xF4 ∧ cp = b0.toNat - 0xF0) ∨
  (exp = 4 ∧ got = 2 ∧ 16 ≤ cp ∧ cp ≤ 271) ∨
  (exp = 4 ∧ got = 3 ∧ 1024 ≤ cp ∧ cp ≤ 17407)

/-- Complete structural and RFC 3629 semantic invariant on `Utf8DecoderState`. -/
def utf8StateWf (st : Utf8DecoderState) : Prop :=
  ((st.exp = 0 ∧ st.got = 0 ∧ st.pending = []) ∨
   (st.pending.length = st.got ∧ utf8PartialBounds st.exp st.got st.b0 st.cp)) ∧
  (∀ t ∈ st.emittedRev, utf8TokenScalarValid t)

theorem utf8Init_wf : utf8StateWf utf8Init := by
  refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
  intro t ht
  cases ht

theorem utf8StepFresh_wf (acc : List Utf8Token) (b : Byte)
    (hAcc : ∀ t ∈ acc, utf8TokenScalarValid t) :
    utf8StateWf (utf8StepFresh acc b) := by
  unfold utf8StepFresh
  dsimp only
  split
  · rename_i hLen1
    have hLt : b.toNat < 0x80 := by
      unfold utf8LeadLen at hLen1
      simp only [beq_iff_eq] at hLen1
      split at hLen1
      · assumption
      · split at hLen1
        · omega
        · split at hLen1
          · omega
          · split at hLen1 <;> omega
    refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
    intro t ht
    simp only [List.mem_cons] at ht
    rcases ht with rfl | ht
    · unfold utf8TokenScalarValid utf8ScalarValid
      refine ⟨by omega, by omega, Or.inl ⟨rfl, hLt⟩⟩
    · exact hAcc t ht
  · split
    · rename_i hNot1 hLen234
      refine ⟨Or.inr ⟨rfl, ?_⟩, hAcc⟩
      unfold utf8LeadLen at hNot1 hLen234 ⊢
      unfold utf8LeadPayload
      simp only [Bool.or_eq_true, beq_iff_eq] at hNot1 hLen234
      split at hLen234
      · omega
      · rename_i hNotLt
        split at hLen234
        · rename_i h2
          simp only [hNotLt, h2, ↓reduceIte]
          exact Or.inl ⟨rfl, rfl, h2.1, h2.2, rfl⟩
        · rename_i hNot2
          split at hLen234
          · rename_i h3
            simp only [hNotLt, hNot2, h3, ↓reduceIte]
            exact Or.inr (Or.inl ⟨rfl, rfl, h3.1, h3.2, rfl⟩)
          · rename_i hNot3
            split at hLen234
            · rename_i h4
              simp only [hNotLt, hNot2, hNot3, h4, ↓reduceIte]
              exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl, h4.1, h4.2, rfl⟩)))
            · omega
    · refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
      intro t ht
      simp only [List.mem_cons] at ht
      rcases ht with rfl | ht
      · trivial
      · exact hAcc t ht

theorem utf8Step_preserves_wf (st : Utf8DecoderState) (b : Byte)
    (hWf : utf8StateWf st) :
    utf8StateWf (utf8Step st b) := by
  rcases hWf with ⟨hStruct, hEmit⟩
  unfold utf8Step
  split
  · exact utf8StepFresh_wf st.emittedRev b hEmit
  · rename_i hExpNe
    have hExpNe0 : st.exp ≠ 0 := by
      simp only [beq_iff_eq] at hExpNe
      exact hExpNe
    rcases hStruct with ⟨hExp0, _, _⟩ | ⟨hPendLen, hBounds⟩
    · exact absurd hExp0 hExpNe0
    · split
      · rename_i hCont
        unfold utf8InContBounds utf8ContBounds at hCont
        rcases hBounds with
          ⟨hExp, hGot, hbLo, hbHi, hCp⟩ |
          ⟨hExp, hGot, hbLo, hbHi, hCp⟩ |
          ⟨hExp, hGot, hCp⟩ |
          ⟨hExp, hGot, hbLo, hbHi, hCp⟩ |
          ⟨hExp, hGot, hCpLo, hCpHi⟩ |
          ⟨hExp, hGot, hCpLo, hCpHi⟩
        · -- exp = 2, got = 1 → complete 2-byte scalar
          have hbRange : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF := by
            simp only [hGot, beq_self_eq_true, ↓reduceIte] at hCont
            have hne1 : (st.b0.toNat == 0xE0) = false := by
              rw [beq_eq_false_iff_ne]; omega
            have hne2 : (st.b0.toNat == 0xED) = false := by
              rw [beq_eq_false_iff_ne]; omega
            have hne3 : (st.b0.toNat == 0xF0) = false := by
              rw [beq_eq_false_iff_ne]; omega
            have hne4 : (st.b0.toNat == 0xF4) = false := by
              rw [beq_eq_false_iff_ne]; omega
            simp only [hne1, hne2, hne3, hne4, Bool.false_eq_true, ↓reduceIte,
              decide_eq_true_eq] at hCont
            exact hCont
          simp only [hExp, hGot, beq_self_eq_true, ↓reduceIte]
          refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · unfold utf8TokenScalarValid utf8ScalarValid
            refine ⟨by omega, by omega, Or.inr (Or.inl ⟨by simp [hPendLen, hGot], by omega, by omega⟩)⟩
          · exact hEmit t ht
        · -- exp = 3, got = 1 → advance to got = 2
          simp only [hExp, hGot]
          have hStepNe : ((1 + 1) == 3) = false := rfl
          simp only [hStepNe, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Or.inr ⟨by simp [hPendLen, hGot], ?_⟩, hEmit⟩
          apply Or.inr ∘ Or.inr ∘ Or.inl
          refine ⟨rfl, rfl, ?_⟩
          dsimp only
          simp only [hGot, beq_self_eq_true, ↓reduceIte] at hCont
          by_cases hE0 : st.b0.toNat = 0xE0
          · simp only [hE0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hCont
            left; omega
          · by_cases hED : st.b0.toNat = 0xED
            · have h237 : (237 == 224) = false := rfl
              simp only [hED, beq_self_eq_true, h237, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at hCont
              left; omega
            · have hne1 : (st.b0.toNat == 0xE0) = false := by rw [beq_eq_false_iff_ne]; omega
              have hne2 : (st.b0.toNat == 0xED) = false := by rw [beq_eq_false_iff_ne]; omega
              have hne3 : (st.b0.toNat == 0xF0) = false := by rw [beq_eq_false_iff_ne]; omega
              have hne4 : (st.b0.toNat == 0xF4) = false := by rw [beq_eq_false_iff_ne]; omega
              simp only [hne1, hne2, hne3, hne4, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at hCont
              by_cases hLo : st.b0.toNat ≤ 0xEC
              · left; omega
              · right; omega
        · -- exp = 3, got = 2 → complete 3-byte scalar
          have hbRange : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF := by
            simp only [hGot, decide_eq_true_eq] at hCont
            exact hCont
          simp only [hExp, hGot, beq_self_eq_true, ↓reduceIte]
          refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · unfold utf8TokenScalarValid utf8ScalarValid
            rcases hCp with ⟨hLo, hHi⟩ | ⟨hLo, hHi⟩
            · refine ⟨by omega, by omega,
                Or.inr (Or.inr (Or.inl ⟨by simp [hPendLen, hGot], by omega, by omega⟩))⟩
            · refine ⟨by omega, by omega,
                Or.inr (Or.inr (Or.inl ⟨by simp [hPendLen, hGot], by omega, by omega⟩))⟩
          · exact hEmit t ht
        · -- exp = 4, got = 1 → advance to got = 2
          simp only [hExp, hGot]
          have hStepNe : ((1 + 1) == 4) = false := rfl
          simp only [hStepNe, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Or.inr ⟨by simp [hPendLen, hGot], ?_⟩, hEmit⟩
          apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inl
          refine ⟨rfl, rfl, ?_⟩
          dsimp only
          simp only [hGot, beq_self_eq_true, ↓reduceIte] at hCont
          have hne1 : (st.b0.toNat == 0xE0) = false := by rw [beq_eq_false_iff_ne]; omega
          have hne2 : (st.b0.toNat == 0xED) = false := by rw [beq_eq_false_iff_ne]; omega
          simp only [hne1, hne2, Bool.false_eq_true, ↓reduceIte] at hCont
          by_cases hF0 : st.b0.toNat = 0xF0
          · simp only [hF0, beq_self_eq_true, ↓reduceIte, decide_eq_true_eq] at hCont
            omega
          · by_cases hF4 : st.b0.toNat = 0xF4
            · have h244 : (244 == 240) = false := rfl
              simp only [hF4, beq_self_eq_true, h244, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at hCont
              omega
            · have hne3 : (st.b0.toNat == 0xF0) = false := by rw [beq_eq_false_iff_ne]; omega
              have hne4 : (st.b0.toNat == 0xF4) = false := by rw [beq_eq_false_iff_ne]; omega
              simp only [hne3, hne4, Bool.false_eq_true, ↓reduceIte,
                decide_eq_true_eq] at hCont
              omega
        · -- exp = 4, got = 2 → advance to got = 3
          have hbRange : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF := by
            simp only [hGot, decide_eq_true_eq] at hCont
            exact hCont
          simp only [hExp, hGot]
          have hStepNe : ((2 + 1) == 4) = false := rfl
          simp only [hStepNe, Bool.false_eq_true, ↓reduceIte]
          refine ⟨Or.inr ⟨by simp [hPendLen, hGot], ?_⟩, hEmit⟩
          apply Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr ∘ Or.inr
          dsimp only
          refine ⟨rfl, rfl, by omega, by omega⟩
        · -- exp = 4, got = 3 → complete 4-byte scalar
          have hbRange : 0x80 ≤ b.toNat ∧ b.toNat ≤ 0xBF := by
            simp only [hGot, decide_eq_true_eq] at hCont
            exact hCont
          simp only [hExp, hGot, beq_self_eq_true, ↓reduceIte]
          refine ⟨Or.inl ⟨rfl, rfl, rfl⟩, ?_⟩
          intro t ht
          simp only [List.mem_cons] at ht
          rcases ht with rfl | ht
          · unfold utf8TokenScalarValid utf8ScalarValid
            refine ⟨by omega, by omega,
              Or.inr (Or.inr (Or.inr ⟨by simp [hPendLen, hGot], by omega, by omega⟩))⟩
          · exact hEmit t ht
      · -- invalid continuation: flush pending as invalid and restart with b
        exact utf8StepFresh_wf (pushInvalidBytes st.emittedRev st.pending) b
          (pushInvalidBytes_preserves_valid st.emittedRev st.pending hEmit)

theorem utf8Feed_preserves_wf (st : Utf8DecoderState) (bs : ByteStream)
    (hWf : utf8StateWf st) :
    utf8StateWf (utf8DecoderMachine.feedChunk st bs) := by
  induction bs generalizing st with
  | nil => exact hWf
  | cons b rest ih =>
    exact ih (utf8Step st b) (utf8Step_preserves_wf st b hWf)

/-- Every scalar emitted by `utf8DecodeContiguous` satisfies strict RFC 3629 validity. -/
theorem utf8Decode_all_scalars_valid (bs : ByteStream) :
    ∀ t ∈ utf8DecodeContiguous bs, utf8TokenScalarValid t := by
  have hWf := utf8Feed_preserves_wf utf8Init bs utf8Init_wf
  intro t ht
  unfold utf8DecodeContiguous StreamMachine.runContiguous utf8DecoderMachine utf8Finish at ht
  simp only [List.mem_reverse] at ht
  exact pushInvalidBytes_preserves_valid _ _ hWf.2 t ht

/-- Exact byte-preservation step lemma under well-formed state. -/
theorem utf8Step_bytes_of_wf (st : Utf8DecoderState) (b : Byte) (hWf : utf8StateWf st) :
    utf8StateBytes (utf8Step st b) = utf8StateBytes st ++ [b] := by
  unfold utf8Step
  split
  · rename_i hExp
    have hExp0 : st.exp = 0 := by simpa [beq_iff_eq] using hExp
    have hPend : st.pending = [] := by
      rcases hWf.1 with ⟨_, _, hP⟩ | ⟨_, hB⟩
      · exact hP
      · rcases hB with ⟨hE, _⟩ | ⟨hE, _⟩ | ⟨hE, _⟩ | ⟨hE, _⟩ | ⟨hE, _⟩ | ⟨hE, _⟩ <;> omega
    rw [utf8StepFresh_bytes]
    simp [utf8StateBytes, hPend]
  · split
    · dsimp only
      split
      · simp [utf8StateBytes, flattenTokenBytes_append, Utf8Token.bytes, List.append_assoc]
      · simp [utf8StateBytes, List.append_assoc]
    · rw [utf8StepFresh_bytes, pushInvalidBytes_reverse, flattenTokenBytes_append,
          flattenTokenBytes_map_invalid]
      simp [utf8StateBytes, List.append_assoc]

theorem utf8Feed_bytes_of_wf (st : Utf8DecoderState) (bs : ByteStream) (hWf : utf8StateWf st) :
    utf8StateBytes (utf8DecoderMachine.feedChunk st bs) = utf8StateBytes st ++ bs := by
  induction bs generalizing st with
  | nil => simp [StreamMachine.feedChunk]
  | cons b rest ih =>
    change utf8StateBytes (utf8DecoderMachine.feedChunk (utf8Step st b) rest) = utf8StateBytes st ++ (b :: rest)
    rw [ih (utf8Step st b) (utf8Step_preserves_wf st b hWf),
        utf8Step_bytes_of_wf st b hWf, List.append_assoc]
    rfl

/-- Exact byte losslessness: flattening all decoded tokens reproduces the exact input bytes. -/
theorem utf8Decode_byte_lossless (bs : ByteStream) :
    flattenTokenBytes (utf8DecodeContiguous bs) = bs := by
  change flattenTokenBytes (pushInvalidBytes (utf8DecoderMachine.feedChunk utf8Init bs).emittedRev
    (utf8DecoderMachine.feedChunk utf8Init bs).pending).reverse = bs
  rw [pushInvalidBytes_reverse, flattenTokenBytes_append, flattenTokenBytes_map_invalid]
  change utf8StateBytes (utf8DecoderMachine.feedChunk utf8Init bs) = bs
  rw [utf8Feed_bytes_of_wf utf8Init bs utf8Init_wf]
  rfl

/-! ### Section 2.3: Valid UTF-8 Stream Predicate & Round-Trip Stability -/

/-- A token is a canonical RFC 3629 scalar if feeding its raw bytes from any idle state
    returns to an idle state and emits exactly that token. -/
def isCanonicalScalarToken (t : Utf8Token) : Prop :=
  ∃ cp raw, t = .scalar cp raw ∧
    utf8ScalarValid cp raw ∧
    ∀ acc : List Utf8Token,
      utf8DecoderMachine.feedChunk
        { exp := 0, got := 0, b0 := 0, cp := 0, pending := [], emittedRev := acc } raw =
      { exp := 0, got := 0, b0 := 0, cp := 0, pending := [], emittedRev := t :: acc }

/-- A byte stream is valid UTF-8 if it equals the flattened bytes of canonical scalar tokens. -/
def isValidUtf8TokenList (toks : List Utf8Token) : Prop :=
  ∀ t ∈ toks, isCanonicalScalarToken t

theorem utf8Feed_canonical_tokens (acc : List Utf8Token) (toks : List Utf8Token)
    (hValid : isValidUtf8TokenList toks) :
    utf8DecoderMachine.feedChunk
      { exp := 0, got := 0, b0 := 0, cp := 0, pending := [], emittedRev := acc }
      (flattenTokenBytes toks) =
    { exp := 0, got := 0, b0 := 0, cp := 0, pending := [],
      emittedRev := toks.reverse ++ acc } := by
  induction toks generalizing acc with
  | nil => simp [flattenTokenBytes, StreamMachine.feedChunk]
  | cons t rest ih =>
    have ht : isCanonicalScalarToken t := hValid t (List.mem_cons_self ..)
    have hRest : isValidUtf8TokenList rest := fun u hu => hValid u (List.mem_cons_of_mem t hu)
    rcases ht with ⟨cp, raw, rfl, _, hStepRaw⟩
    simp only [flattenTokenBytes_cons, Utf8Token.bytes]
    rw [StreamMachine.feedChunk_append, hStepRaw acc, ih (.scalar cp raw :: acc) hRest]
    simp [List.reverse_cons, List.append_assoc]

/-- Decoding the flattened bytes of any valid canonical UTF-8 token list yields the exact token list. -/
theorem utf8Decode_flatten_valid (toks : List Utf8Token) (hValid : isValidUtf8TokenList toks) :
    utf8DecodeContiguous (flattenTokenBytes toks) = toks := by
  unfold utf8DecodeContiguous StreamMachine.runContiguous
  have h := utf8Feed_canonical_tokens [] toks hValid
  change utf8Finish (utf8DecoderMachine.feedChunk
    { exp := 0, got := 0, b0 := 0, cp := 0, pending := [], emittedRev := [] }
    (flattenTokenBytes toks)) = toks
  rw [h]
  simp [utf8Finish, pushInvalidBytes]

/-! ## Section 3: Pure-Zed `wc` Streaming UTF-8 Coreutil (`wc_counts.zed` Model) -/

/-- Configuration options for pure-Zed `wc` (`WcOpts` in `wc_counts.zed`). -/
structure WcOpts where
  tabWidth : Nat := 8
  unicodeWs : Bool := false
  deriving DecidableEq, Repr

/-- Finalized POSIX `wc` counts (`WcCounts` in `wc_counts.zed`). -/
structure WcCounts where
  lines : Nat := 0
  words : Nat := 0
  bytes : Nat := 0
  chars : Nat := 0
  maxLineWidth : Nat := 0
  invalidUtf8Bytes : Nat := 0
  deriving DecidableEq, Repr

/-- ASCII + optional Unicode whitespace predicate matching `wc_is_ws` in `wc_counts_helpers.zed`. -/
def wcIsWs (unicodeWs : Bool) (cp : Nat) : Bool :=
  cp == 0x09 || cp == 0x0A || cp == 0x0B || cp == 0x0C || cp == 0x0D || cp == 0x20 ||
  (unicodeWs && (cp == 0xA0 || cp == 0x1680 ||
    (0x2000 ≤ cp && cp ≤ 0x200A) || cp == 0x2028 || cp == 0x2029 ||
    cp == 0x202F || cp == 0x205F || cp == 0x3000))

/-- Next tab-stop column matching `wc_next_tab_col`. -/
def wcNextTabCol (col tabWidth : Nat) : Nat :=
  if tabWidth == 0 then col + 1
  else ((col / tabWidth) + 1) * tabWidth

/-- Display width of a single Unicode scalar (0 for C0/DEL control, 2 for East Asian Wide/Emoji, 1 otherwise). -/
def wcCpDisplayWidth (cp : Nat) : Nat :=
  if cp < 0x20 || cp == 0x7F then 0
  else if (0x1100 ≤ cp && cp ≤ 0x115F) || (0x2E80 ≤ cp && cp ≤ 0xA4CF) ||
          (0xAC00 ≤ cp && cp ≤ 0xD7A3) || (0xF900 ≤ cp && cp ≤ 0xFAFF) ||
          (0x1F300 ≤ cp && cp ≤ 0x1FAFF) then 2
  else 1

/-- Incremental token-level `wc` accumulator state. -/
structure WcAcc where
  lines : Nat := 0
  words : Nat := 0
  bytes : Nat := 0
  chars : Nat := 0
  maxLineWidth : Nat := 0
  curLineWidth : Nat := 0
  inWord : Bool := false
  invalidUtf8Bytes : Nat := 0
  deriving DecidableEq, Repr

/-- Advance `WcAcc` by a single decoded UTF-8 token. -/
def wcStepToken (opts : WcOpts) (acc : WcAcc) : Utf8Token → WcAcc
  | .invalid _ =>
    -- Ill-formed byte: counts toward bytes and invalidUtf8Bytes; non-whitespace word continuation
    let words' := if acc.inWord then acc.words else acc.words + 1
    { acc with
      bytes := acc.bytes + 1,
      words := words',
      inWord := true,
      invalidUtf8Bytes := acc.invalidUtf8Bytes + 1 }
  | .scalar cp raw =>
    let bytes' := acc.bytes + raw.length
    let chars' := acc.chars + 1
    let isWs := wcIsWs opts.unicodeWs cp
    let words' := if !isWs && !acc.inWord then acc.words + 1 else acc.words
    let inWord' := !isWs
    if cp == 0x0A then
      let maxW := max acc.maxLineWidth acc.curLineWidth
      { acc with
        lines := acc.lines + 1,
        words := words',
        bytes := bytes',
        chars := chars',
        maxLineWidth := maxW,
        curLineWidth := 0,
        inWord := false }
    else
      let curW :=
        if cp == 0x09 then wcNextTabCol acc.curLineWidth opts.tabWidth
        else if cp == 0x0D then 0
        else acc.curLineWidth + wcCpDisplayWidth cp
      { acc with
        words := words',
        bytes := bytes',
        chars := chars',
        curLineWidth := curW,
        inWord := inWord' }

/-- Extract finalized `WcCounts` from `WcAcc`. -/
def wcFinalizeAcc (acc : WcAcc) : WcCounts where
  lines := acc.lines
  words := acc.words
  bytes := acc.bytes
  chars := acc.chars
  maxLineWidth := max acc.maxLineWidth acc.curLineWidth
  invalidUtf8Bytes := acc.invalidUtf8Bytes

/-- Byte-level streaming `wc` state embedding the incremental UTF-8 carry decoder. -/
structure WcStreamState where
  utf8 : Utf8DecoderState := utf8Init
  deriving DecidableEq, Repr

/-- Byte-level streaming machine for pure-Zed `wc`. -/
def wcMachine (opts : WcOpts) : StreamMachine WcStreamState WcCounts where
  init := { utf8 := utf8Init }
  step := fun st b => { utf8 := utf8Step st.utf8 b }
  finish := fun st => wcFinalizeAcc ((utf8Finish st.utf8).foldl (wcStepToken opts) {})

/-- Run `wc` on a contiguous byte stream. -/
def wcRunContiguous (opts : WcOpts) (bs : ByteStream) : WcCounts :=
  (wcMachine opts).runContiguous bs

/-- Run `wc` on an arbitrarily chunked byte stream. -/
def wcRunChunked (opts : WcOpts) (chunks : ChunkedStream) : WcCounts :=
  (wcMachine opts).runChunked chunks

/-- Exact chunk-boundary invariance of pure-Zed `wc` across arbitrary splits. -/
theorem wcRunChunked_eq_contiguous (opts : WcOpts) (chunks : ChunkedStream) :
    wcRunChunked opts chunks = wcRunContiguous opts (flattenChunks chunks) :=
  (wcMachine opts).runChunked_eq_runContiguous chunks

/-- Exact buffer-size invariance of pure-Zed `wc` across any two buffer sizes `k₁, k₂`. -/
theorem wcRunChunked_chunkBy_invariant (opts : WcOpts) (k₁ k₂ : Nat) (bs : ByteStream) :
    wcRunChunked opts (chunkBy k₁ bs) = wcRunChunked opts (chunkBy k₂ bs) :=
  (wcMachine opts).runChunked_chunkBy_invariant k₁ k₂ bs

theorem wcStepToken_bytes_add (opts : WcOpts) (acc : WcAcc) (t : Utf8Token) :
    (wcStepToken opts acc t).bytes = acc.bytes + t.bytes.length := by
  cases t with
  | invalid b => simp [wcStepToken, Utf8Token.bytes]
  | scalar cp raw =>
    simp only [wcStepToken, Utf8Token.bytes]
    split <;> rfl

theorem wcFold_bytes_eq (opts : WcOpts) (acc : WcAcc) (toks : List Utf8Token) :
    (toks.foldl (wcStepToken opts) acc).bytes = acc.bytes + (flattenTokenBytes toks).length := by
  induction toks generalizing acc with
  | nil => simp [flattenTokenBytes]
  | cons t rest ih =>
    simp only [List.foldl_cons, flattenTokenBytes_cons, List.length_append]
    rw [ih, wcStepToken_bytes_add, Nat.add_assoc]

theorem wcFeed_utf8_eq (opts : WcOpts) (st : WcStreamState) (bs : ByteStream) :
    ((wcMachine opts).feedChunk st bs).utf8 = utf8DecoderMachine.feedChunk st.utf8 bs := by
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih =>
    exact ih { utf8 := utf8Step st.utf8 b }

/-- Exact byte-count conservation: `wc` always reports `bytes = bs.length`, even on invalid UTF-8. -/
theorem wc_bytes_eq_length (opts : WcOpts) (bs : ByteStream) :
    (wcRunContiguous opts bs).bytes = bs.length := by
  unfold wcRunContiguous StreamMachine.runContiguous
  simp only [wcMachine, wcFinalizeAcc]
  rw [wcFold_bytes_eq]
  change 0 + (flattenTokenBytes (utf8Finish ((wcMachine opts).feedChunk { utf8 := utf8Init } bs).utf8)).length = bs.length
  rw [wcFeed_utf8_eq]
  change 0 + (flattenTokenBytes (utf8DecodeContiguous bs)).length = bs.length
  rw [utf8Decode_byte_lossless]
  omega

/-! ## Section 4: Pure-Zed `rev` UTF-8-Safe Per-Line Streaming Reverser (`split_tac_rev.zed` Model) -/

/-- Test whether a decoded UTF-8 token is an ASCII newline (`0x0A`). -/
def isNewlineToken : Utf8Token → Bool
  | .scalar cp _ => cp == 0x0A
  | .invalid _ => false

/-- Reverse each `\n`-delimited line of UTF-8 tokens while preserving multi-byte sequences
    within every codepoint and keeping `\n` terminators in place. -/
def revLinesAux (curLineRev : List Utf8Token) (outAcc : List Utf8Token) :
    List Utf8Token → List Utf8Token
  | [] => outAcc ++ curLineRev
  | t :: rest =>
    if isNewlineToken t then
      revLinesAux [] (outAcc ++ curLineRev ++ [t]) rest
    else
      revLinesAux (t :: curLineRev) outAcc rest

/-- Reverse all lines of a UTF-8 token stream. -/
def revTokenLines (toks : List Utf8Token) : List Utf8Token :=
  revLinesAux [] [] toks

/-- Byte-level streaming `rev` state. -/
structure RevStreamState where
  utf8 : Utf8DecoderState := utf8Init
  deriving DecidableEq, Repr

/-- Byte-level streaming machine for UTF-8-safe per-line `rev`. -/
def revMachine : StreamMachine RevStreamState ByteStream where
  init := { utf8 := utf8Init }
  step := fun st b => { utf8 := utf8Step st.utf8 b }
  finish := fun st => flattenTokenBytes (revTokenLines (utf8Finish st.utf8))

/-- Run `rev` on a contiguous byte stream. -/
def revRunContiguous (bs : ByteStream) : ByteStream :=
  revMachine.runContiguous bs

/-- Run `rev` on an arbitrarily chunked byte stream. -/
def revRunChunked (chunks : ChunkedStream) : ByteStream :=
  revMachine.runChunked chunks

/-- Exact chunk-boundary invariance of pure-Zed `rev` across arbitrary splits. -/
theorem revRunChunked_eq_contiguous (chunks : ChunkedStream) :
    revRunChunked chunks = revRunContiguous (flattenChunks chunks) :=
  revMachine.runChunked_eq_runContiguous chunks

/-- Exact buffer-size invariance of pure-Zed `rev` across any two buffer sizes `k₁, k₂`. -/
theorem revRunChunked_chunkBy_invariant (k₁ k₂ : Nat) (bs : ByteStream) :
    revRunChunked (chunkBy k₁ bs) = revRunChunked (chunkBy k₂ bs) :=
  revMachine.runChunked_chunkBy_invariant k₁ k₂ bs

theorem revFeed_utf8_eq (st : RevStreamState) (bs : ByteStream) :
    (revMachine.feedChunk st bs).utf8 = utf8DecoderMachine.feedChunk st.utf8 bs := by
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih => exact ih { utf8 := utf8Step st.utf8 b }

theorem revRunContiguous_eq_tokens (bs : ByteStream) :
    revRunContiguous bs = flattenTokenBytes (revTokenLines (utf8DecodeContiguous bs)) := by
  unfold revRunContiguous StreamMachine.runContiguous
  change flattenTokenBytes (revTokenLines (utf8Finish (revMachine.feedChunk { utf8 := utf8Init } bs).utf8)) = _
  rw [revFeed_utf8_eq]
  rfl

theorem revLinesAux_shift (cur out toks : List Utf8Token) :
    revLinesAux cur out toks = out ++ revLinesAux cur [] toks := by
  induction toks generalizing cur out with
  | nil => simp [revLinesAux]
  | cons t rest ih =>
    unfold revLinesAux
    split
    · rw [ih [] (out ++ cur ++ [t]), ih [] ([] ++ cur ++ [t])]
      simp [List.append_assoc]
    · rw [ih (t :: cur) out]

theorem revLinesAux_preserves_pred (P : Utf8Token → Prop) (cur out toks : List Utf8Token)
    (hCur : ∀ t ∈ cur, P t) (hOut : ∀ t ∈ out, P t) (hToks : ∀ t ∈ toks, P t) :
    ∀ t ∈ revLinesAux cur out toks, P t := by
  induction toks generalizing cur out with
  | nil =>
    intro t ht
    simp only [revLinesAux, List.mem_append] at ht
    rcases ht with ht | ht
    · exact hOut t ht
    · exact hCur t ht
  | cons x rest ih =>
    unfold revLinesAux
    have hx : P x := hToks x (List.mem_cons_self ..)
    have hRest : ∀ t ∈ rest, P t := fun u hu => hToks u (List.mem_cons_of_mem x hu)
    split
    · apply ih [] (out ++ cur ++ [x])
      · intro t ht; cases ht
      · intro t ht
        simp only [List.mem_append, List.mem_singleton] at ht
        rcases ht with (ht | ht) | rfl
        · exact hOut t ht
        · exact hCur t ht
        · exact hx
      · exact hRest
    · apply ih (x :: cur) out
      · intro t ht
        simp only [List.mem_cons] at ht
        rcases ht with rfl | ht
        · exact hx
        · exact hCur t ht
      · exact hOut
      · exact hRest

/-- UTF-8 validity preservation: `rev` preserves canonical UTF-8 token validity on every line. -/
theorem revTokenLines_preserves_valid (toks : List Utf8Token)
    (hValid : isValidUtf8TokenList toks) :
    isValidUtf8TokenList (revTokenLines toks) :=
  revLinesAux_preserves_pred isCanonicalScalarToken [] [] toks
    (fun _ h => nomatch h) (fun _ h => nomatch h) hValid

theorem revLinesAux_append_nonNL (a b : List Utf8Token)
    (ha : ∀ t ∈ a, isNewlineToken t = false) (cur out : List Utf8Token) :
    revLinesAux cur out (a ++ b) = revLinesAux (a.reverse ++ cur) out b := by
  induction a generalizing cur with
  | nil => simp
  | cons x xs ih =>
    have hx : isNewlineToken x = false := ha x (List.mem_cons_self ..)
    have hxs : ∀ t ∈ xs, isNewlineToken t = false := fun u hu => ha u (List.mem_cons_of_mem x hu)
    simp only [List.cons_append, revLinesAux, hx, Bool.false_eq_true, ↓reduceIte]
    rw [ih hxs (x :: cur)]
    simp [List.reverse_cons, List.append_assoc]

theorem revTokenLines_involutive_aux (cur toks : List Utf8Token)
    (hCur : ∀ t ∈ cur, isNewlineToken t = false) :
    revTokenLines (revLinesAux cur [] toks) = cur.reverse ++ toks := by
  induction toks generalizing cur with
  | nil =>
    have h := revLinesAux_append_nonNL cur [] hCur [] []
    simpa [revTokenLines, revLinesAux] using h
  | cons t rest ih =>
    unfold revLinesAux
    by_cases hNL : isNewlineToken t = true
    · simp only [hNL, ↓reduceIte, List.nil_append]
      rw [revLinesAux_shift [] (cur ++ [t]) rest]
      unfold revTokenLines
      rw [List.append_assoc, revLinesAux_append_nonNL cur ([t] ++ revLinesAux [] [] rest) hCur [] []]
      simp only [List.append_nil, List.singleton_append, revLinesAux, hNL, ↓reduceIte,
                 List.nil_append]
      rw [revLinesAux_shift [] (cur.reverse ++ [t]) (revLinesAux [] [] rest)]
      have hRest := ih [] (fun _ h => nomatch h)
      unfold revTokenLines at hRest
      rw [hRest]
      simp [List.append_assoc]
    · have hNLf : isNewlineToken t = false := Bool.eq_false_iff.mpr hNL
      simp only [hNLf, Bool.false_eq_true, ↓reduceIte]
      have hCur' : ∀ u ∈ t :: cur, isNewlineToken u = false := by
        intro u hu
        simp only [List.mem_cons] at hu
        rcases hu with rfl | hu
        · exact hNLf
        · exact hCur u hu
      rw [ih (t :: cur) hCur']
      simp [List.reverse_cons, List.append_assoc]

/-- Exact token-level involutivity of `revTokenLines`. -/
theorem revTokenLines_involutive (toks : List Utf8Token) :
    revTokenLines (revTokenLines toks) = toks := by
  simpa [revTokenLines] using revTokenLines_involutive_aux [] toks (fun _ h => nomatch h)

/-- Exact byte-level involutivity of pure-Zed `rev` on all valid UTF-8 streams. -/
theorem revRun_involutive_on_validUtf8 (toks : List Utf8Token)
    (hValid : isValidUtf8TokenList toks) :
    revRunContiguous (revRunContiguous (flattenTokenBytes toks)) = flattenTokenBytes toks := by
  have h1 : revRunContiguous (flattenTokenBytes toks) = flattenTokenBytes (revTokenLines toks) := by
    rw [revRunContiguous_eq_tokens, utf8Decode_flatten_valid toks hValid]
  rw [h1, revRunContiguous_eq_tokens,
      utf8Decode_flatten_valid (revTokenLines toks) (revTokenLines_preserves_valid toks hValid),
      revTokenLines_involutive]

/-! ## Section 5: Pure-Zed `grep` Fixed-String Line-Buffered Matcher (`grep_bmh.zed` Model) -/

/-- Configuration options for pure-Zed `grep` (`GrepOptions` in `grep_bmh.zed`). -/
structure GrepOpts where
  ignoreCase : Bool := false
  invertMatch : Bool := false
  wholeLine : Bool := false
  deriving DecidableEq, Repr

/-- Summary of matched lines produced by streaming `grep`. -/
structure GrepSummary where
  totalLines : Nat := 0
  matchedCount : Nat := 0
  matchedLines : List ByteStream := []
  deriving DecidableEq, Repr

/-- Fold ASCII uppercase bytes (`A`..`Z`) to lowercase (`a`..`z`), matching `ascii_lower` in `grep_bmh.zed`. -/
def grepNormByte (ignoreCase : Bool) (b : Byte) : Byte :=
  if ignoreCase && 65 ≤ b.toNat && b.toNat ≤ 90 then UInt8.ofNat (b.toNat + 32) else b

/-- Normalize a byte sequence according to `ignoreCase`. -/
def grepNormBytes (ignoreCase : Bool) (bs : ByteStream) : ByteStream :=
  bs.map (grepNormByte ignoreCase)

/-- Decide whether `pat` is a prefix of `hay`. -/
def isBytePrefix : ByteStream → ByteStream → Bool
  | [], _ => true
  | _ :: _, [] => false
  | p :: ps, h :: hs => (p == h) && isBytePrefix ps hs

/-- Decide whether `pat` occurs as a contiguous substring of `hay`. -/
def containsBytes (pat : ByteStream) : ByteStream → Bool
  | [] => pat.isEmpty
  | h :: hs => isBytePrefix pat (h :: hs) || containsBytes pat hs

/-- Evaluate whether a single complete line matches `pat` under `opts`. -/
def grepLineMatches (opts : GrepOpts) (pat line : ByteStream) : Bool :=
  let np := grepNormBytes opts.ignoreCase pat
  let nl := grepNormBytes opts.ignoreCase line
  let rawMatch := if opts.wholeLine then nl == np else containsBytes np nl
  if opts.invertMatch then !rawMatch else rawMatch

/-- Split a byte stream into logical lines delimited by `0x0A` (`\n`).
    An empty stream has 0 lines; a trailing non-empty line without `\n` is preserved. -/
def splitLogicalLinesAux (curRev : ByteStream) (accRev : List ByteStream) :
    ByteStream → List ByteStream
  | [] =>
    if curRev.isEmpty then accRev.reverse
    else (curRev.reverse :: accRev).reverse
  | b :: rest =>
    if b == (0x0A : Byte) then
      splitLogicalLinesAux [] (curRev.reverse :: accRev) rest
    else
      splitLogicalLinesAux (b :: curRev) accRev rest

/-- Canonical line splitter for `grep`. -/
def splitLogicalLines (bs : ByteStream) : List ByteStream :=
  splitLogicalLinesAux [] [] bs

/-- Incremental byte-level streaming state for pure-Zed `grep`. -/
structure GrepStreamState where
  curLineRev : ByteStream := []
  totalLines : Nat := 0
  matchedRev : List ByteStream := []
  deriving DecidableEq, Repr

/-- Single-byte transition of the line-buffered streaming `grep` machine. -/
def grepStep (opts : GrepOpts) (pat : ByteStream) (st : GrepStreamState) (b : Byte) :
    GrepStreamState :=
  if b == (0x0A : Byte) then
    let line := st.curLineRev.reverse
    let matchedRev' := if grepLineMatches opts pat line then line :: st.matchedRev else st.matchedRev
    { curLineRev := [], totalLines := st.totalLines + 1, matchedRev := matchedRev' }
  else
    { st with curLineRev := b :: st.curLineRev }

/-- Finalize `grep` at EOF, flushing any non-empty unterminated trailing line. -/
def grepFinish (opts : GrepOpts) (pat : ByteStream) (st : GrepStreamState) : GrepSummary :=
  if st.curLineRev.isEmpty then
    let lines := st.matchedRev.reverse
    { totalLines := st.totalLines, matchedCount := lines.length, matchedLines := lines }
  else
    let line := st.curLineRev.reverse
    let matchedRev' := if grepLineMatches opts pat line then line :: st.matchedRev else st.matchedRev
    let lines := matchedRev'.reverse
    { totalLines := st.totalLines + 1, matchedCount := lines.length, matchedLines := lines }

/-- Byte-level streaming machine for pure-Zed `grep`. -/
def grepMachine (opts : GrepOpts) (pat : ByteStream) :
    StreamMachine GrepStreamState GrepSummary where
  init := {}
  step := grepStep opts pat
  finish := grepFinish opts pat

/-- Run `grep` on a contiguous byte stream. -/
def grepRunContiguous (opts : GrepOpts) (pat : ByteStream) (bs : ByteStream) : GrepSummary :=
  (grepMachine opts pat).runContiguous bs

/-- Run `grep` on an arbitrarily chunked byte stream. -/
def grepRunChunked (opts : GrepOpts) (pat : ByteStream) (chunks : ChunkedStream) : GrepSummary :=
  (grepMachine opts pat).runChunked chunks

/-- Exact chunk-boundary invariance of pure-Zed `grep` across arbitrary buffer splits. -/
theorem grepRunChunked_eq_contiguous (opts : GrepOpts) (pat : ByteStream) (chunks : ChunkedStream) :
    grepRunChunked opts pat chunks = grepRunContiguous opts pat (flattenChunks chunks) :=
  (grepMachine opts pat).runChunked_eq_runContiguous chunks

/-- Exact buffer-size invariance of pure-Zed `grep` across any two buffer sizes `k₁, k₂`. -/
theorem grepRunChunked_chunkBy_invariant (opts : GrepOpts) (pat : ByteStream)
    (k₁ k₂ : Nat) (bs : ByteStream) :
    grepRunChunked opts pat (chunkBy k₁ bs) = grepRunChunked opts pat (chunkBy k₂ bs) :=
  (grepMachine opts pat).runChunked_chunkBy_invariant k₁ k₂ bs

theorem grepFeed_pair_conservation (opts : GrepOpts) (pat : ByteStream)
    (s₁ s₂ : GrepStreamState) (bs : ByteStream)
    (hCur : s₁.curLineRev = s₂.curLineRev)
    (hTot : s₁.totalLines = s₂.totalLines)
    (hSum : s₁.matchedRev.length + s₂.matchedRev.length = s₁.totalLines) :
    let r₁ := (grepMachine { opts with invertMatch := false } pat).feedChunk s₁ bs
    let r₂ := (grepMachine { opts with invertMatch := true } pat).feedChunk s₂ bs
    r₁.curLineRev = r₂.curLineRev ∧
    r₁.totalLines = r₂.totalLines ∧
    r₁.matchedRev.length + r₂.matchedRev.length = r₁.totalLines := by
  induction bs generalizing s₁ s₂ with
  | nil => exact ⟨hCur, hTot, hSum⟩
  | cons b rest ih =>
    simp only [StreamMachine.feedChunk_cons, grepMachine]
    apply ih
    · unfold grepStep
      simp only [hCur]
      split <;> rfl
    · unfold grepStep
      simp only [hTot]
      split <;> rfl
    · unfold grepStep
      split
      · simp only [hCur, grepLineMatches, Bool.false_eq_true, ↓reduceIte]
        cases (if opts.wholeLine then
            grepNormBytes opts.ignoreCase s₂.curLineRev.reverse == grepNormBytes opts.ignoreCase pat
          else
            containsBytes (grepNormBytes opts.ignoreCase pat) (grepNormBytes opts.ignoreCase s₂.curLineRev.reverse)) <;>
        · simp; omega
      · exact hSum

/-- Exact complement partition soundness: normal matches + inverted matches = total lines. -/
theorem grep_invert_partition_conservation (opts : GrepOpts) (pat : ByteStream) (bs : ByteStream) :
    (grepRunContiguous { opts with invertMatch := false } pat bs).matchedCount +
    (grepRunContiguous { opts with invertMatch := true } pat bs).matchedCount =
    (grepRunContiguous { opts with invertMatch := false } pat bs).totalLines := by
  have h := grepFeed_pair_conservation opts pat {} {} bs rfl rfl rfl
  dsimp only at h
  rcases h with ⟨hCur, _, hSum⟩
  let s₁ := (grepMachine { opts with invertMatch := false } pat).feedChunk {} bs
  let s₂ := (grepMachine { opts with invertMatch := true } pat).feedChunk {} bs
  change (grepFinish { opts with invertMatch := false } pat s₁).matchedCount +
         (grepFinish { opts with invertMatch := true } pat s₂).matchedCount =
         (grepFinish { opts with invertMatch := false } pat s₁).totalLines
  have hSum' : s₁.matchedRev.length + s₂.matchedRev.length = s₁.totalLines := hSum
  unfold grepFinish
  rw [← hCur]
  split
  · simpa using hSum'
  · simp only [grepLineMatches, Bool.false_eq_true, ↓reduceIte]
    cases (if opts.wholeLine then
        grepNormBytes opts.ignoreCase s₁.curLineRev.reverse == grepNormBytes opts.ignoreCase pat
      else
        containsBytes (grepNormBytes opts.ignoreCase pat)
          (grepNormBytes opts.ignoreCase s₁.curLineRev.reverse)) <;>
    · simp; omega

/-! ## Section 6: Pure-Zed `tr` UTF-8-Aware Streaming Translator (`tr_translate.zed` Model) -/

/-- Compiled POSIX `tr` program (`TrProgram` in `tr_translate.zed`) lifted to UTF-8 tokens. -/
structure TrProgram where
  translate : Bool := false
  delete : Bool := false
  squeeze : Bool := false
  mapFn : Utf8Token → Utf8Token := id
  delFn : Utf8Token → Bool := fun _ => false
  sqzFn : Utf8Token → Bool := fun _ => false

/-- Incremental token-level `tr` state carrying `lastEmitted` across chunk boundaries for `-s`. -/
structure TrTokenState where
  lastEmitted : Option Utf8Token := none
  outRev : List Utf8Token := []
  deriving DecidableEq, Repr

/-- Advance `TrTokenState` by one decoded UTF-8 token. -/
def trStepToken (prog : TrProgram) (st : TrTokenState) (t : Utf8Token) : TrTokenState :=
  if prog.delete && prog.delFn t then
    st
  else
    let t' := if prog.translate then prog.mapFn t else t
    if prog.squeeze && prog.sqzFn t' && (st.lastEmitted == some t') then
      st
    else
      { lastEmitted := some t', outRev := t' :: st.outRev }

/-- Run token-level `tr` on a list of UTF-8 tokens. -/
def trRunTokens (prog : TrProgram) (toks : List Utf8Token) : List Utf8Token :=
  (toks.foldl (trStepToken prog) {}).outRev.reverse

/-- Byte-level streaming `tr` state embedding the incremental UTF-8 carry decoder. -/
structure TrStreamState where
  utf8 : Utf8DecoderState := utf8Init
  deriving DecidableEq, Repr

/-- Byte-level streaming machine for pure-Zed `tr`. -/
def trMachine (prog : TrProgram) : StreamMachine TrStreamState ByteStream where
  init := { utf8 := utf8Init }
  step := fun st b => { utf8 := utf8Step st.utf8 b }
  finish := fun st => flattenTokenBytes (trRunTokens prog (utf8Finish st.utf8))

/-- Run `tr` on a contiguous byte stream. -/
def trRunContiguous (prog : TrProgram) (bs : ByteStream) : ByteStream :=
  (trMachine prog).runContiguous bs

/-- Run `tr` on an arbitrarily chunked byte stream. -/
def trRunChunked (prog : TrProgram) (chunks : ChunkedStream) : ByteStream :=
  (trMachine prog).runChunked chunks

/-- Exact chunk-boundary invariance of pure-Zed `tr` across arbitrary buffer splits. -/
theorem trRunChunked_eq_contiguous (prog : TrProgram) (chunks : ChunkedStream) :
    trRunChunked prog chunks = trRunContiguous prog (flattenChunks chunks) :=
  (trMachine prog).runChunked_eq_runContiguous chunks

/-- Exact buffer-size invariance of pure-Zed `tr` across any two buffer sizes `k₁, k₂`. -/
theorem trRunChunked_chunkBy_invariant (prog : TrProgram) (k₁ k₂ : Nat) (bs : ByteStream) :
    trRunChunked prog (chunkBy k₁ bs) = trRunChunked prog (chunkBy k₂ bs) :=
  (trMachine prog).runChunked_chunkBy_invariant k₁ k₂ bs

theorem trStepToken_length_le (prog : TrProgram) (st : TrTokenState) (t : Utf8Token) :
    (trStepToken prog st t).outRev.length ≤ st.outRev.length + 1 := by
  unfold trStepToken
  split
  · omega
  · dsimp only
    split <;> (split <;> simp)

theorem trFold_length_le (prog : TrProgram) (st : TrTokenState) (toks : List Utf8Token) :
    (toks.foldl (trStepToken prog) st).outRev.length ≤ st.outRev.length + toks.length := by
  induction toks generalizing st with
  | nil => simp
  | cons t rest ih =>
    simp only [List.foldl_cons, List.length_cons]
    have h1 := ih (trStepToken prog st t)
    have h2 := trStepToken_length_le prog st t
    omega

/-- Delete/filter token-count monotonicity: `tr` never increases the number of tokens. -/
theorem trRunTokens_length_le (prog : TrProgram) (toks : List Utf8Token) :
    (trRunTokens prog toks).length ≤ toks.length := by
  unfold trRunTokens
  simpa using trFold_length_le prog {} toks

/-- Delete-only byte-length monotonicity: when `translate = false`, output byte length `≤` input byte length. -/
theorem trStepToken_bytes_le (prog : TrProgram) (hNoTrans : prog.translate = false)
    (st : TrTokenState) (t : Utf8Token) :
    (flattenTokenBytes (trStepToken prog st t).outRev.reverse).length ≤
    (flattenTokenBytes st.outRev.reverse).length + t.bytes.length := by
  unfold trStepToken
  simp only [hNoTrans, Bool.false_eq_true, ↓reduceIte]
  split
  · omega
  · split
    · omega
    · simp [flattenTokenBytes_append]

theorem trFold_bytes_le (prog : TrProgram) (hNoTrans : prog.translate = false)
    (st : TrTokenState) (toks : List Utf8Token) :
    (flattenTokenBytes (toks.foldl (trStepToken prog) st).outRev.reverse).length ≤
    (flattenTokenBytes st.outRev.reverse).length + (flattenTokenBytes toks).length := by
  induction toks generalizing st with
  | nil => simp [flattenTokenBytes]
  | cons t rest ih =>
    simp only [List.foldl_cons, flattenTokenBytes_cons, List.length_append]
    have h1 := ih (trStepToken prog st t)
    have h2 := trStepToken_bytes_le prog hNoTrans st t
    omega

theorem trFeed_utf8_eq (prog : TrProgram) (st : TrStreamState) (bs : ByteStream) :
    ((trMachine prog).feedChunk st bs).utf8 = utf8DecoderMachine.feedChunk st.utf8 bs := by
  induction bs generalizing st with
  | nil => rfl
  | cons b rest ih => exact ih { utf8 := utf8Step st.utf8 b }

/-- Delete/squeeze-only byte-length monotonicity: `|tr(bs)| ≤ |bs|` when `translate = false`. -/
theorem trRun_noTranslate_length_le (prog : TrProgram) (hNoTrans : prog.translate = false)
    (bs : ByteStream) :
    (trRunContiguous prog bs).length ≤ bs.length := by
  change (flattenTokenBytes (trRunTokens prog (utf8Finish ((trMachine prog).feedChunk { utf8 := utf8Init } bs).utf8))).length ≤ bs.length
  rw [trFeed_utf8_eq]
  change (flattenTokenBytes (trRunTokens prog (utf8DecodeContiguous bs))).length ≤ bs.length
  unfold trRunTokens
  have h := trFold_bytes_le prog hNoTrans {} (utf8DecodeContiguous bs)
  rw [utf8Decode_byte_lossless] at h
  simpa [flattenTokenBytes] using h

/-- Predicate: no two adjacent tokens in `toks` are equal and satisfy `sqzFn`. -/
def isSqueezed (sqzFn : Utf8Token → Bool) : Option Utf8Token → List Utf8Token → Prop
  | _, [] => True
  | prev, t :: rest =>
    ¬ (sqzFn t = true ∧ prev = some t) ∧ isSqueezed sqzFn (some t) rest

theorem trStepToken_squeeze_noop (sqzFn : Utf8Token → Bool) (st : TrTokenState)
    (toks : List Utf8Token)
    (hSqz : isSqueezed sqzFn st.lastEmitted toks) :
    let prog : TrProgram := { translate := false, delete := false, squeeze := true, sqzFn := sqzFn }
    (toks.foldl (trStepToken prog) st).outRev = toks.reverse ++ st.outRev := by
  induction toks generalizing st with
  | nil => simp
  | cons t rest ih =>
    rcases hSqz with ⟨hNe, hRest⟩
    have hCond : (sqzFn t && (st.lastEmitted == some t)) = false := by
      cases hS : sqzFn t
      · rfl
      · simp only [Bool.true_and, beq_eq_false_iff_ne]
        intro hEq
        exact hNe ⟨hS, hEq⟩
    simp only [List.foldl_cons, trStepToken, Bool.false_and, Bool.false_eq_true, ↓reduceIte,
               Bool.true_and, hCond]
    rw [ih { lastEmitted := some t, outRev := t :: st.outRev } hRest]
    simp [List.reverse_cons, List.append_assoc]

theorem trFold_produces_squeezed (sqzFn : Utf8Token → Bool) (st : TrTokenState)
    (toks : List Utf8Token) :
    let prog : TrProgram := { translate := false, delete := false, squeeze := true, sqzFn := sqzFn }
    let res := toks.foldl (trStepToken prog) st
    ∃ emitted : List Utf8Token,
      res.outRev = emitted.reverse ++ st.outRev ∧
      isSqueezed sqzFn st.lastEmitted emitted := by
  induction toks generalizing st with
  | nil =>
    exact ⟨[], by simp, trivial⟩
  | cons t rest ih =>
    let prog : TrProgram := { translate := false, delete := false, squeeze := true, sqzFn := sqzFn }
    by_cases hSkip : sqzFn t = true ∧ st.lastEmitted = some t
    · have hCond : (sqzFn t && (st.lastEmitted == some t)) = true := by
        simp [hSkip.1, hSkip.2]
      have hStep : trStepToken prog st t = st := by
        simp [prog, trStepToken, hCond]
      dsimp only
      simp only [List.foldl_cons]
      change ∃ emitted, (List.foldl (trStepToken prog) (trStepToken prog st t) rest).outRev =
        emitted.reverse ++ st.outRev ∧ isSqueezed sqzFn st.lastEmitted emitted
      rw [hStep]
      exact ih st
    · have hCond : (sqzFn t && (st.lastEmitted == some t)) = false := by
        cases hS : sqzFn t
        · rfl
        · simp only [Bool.true_and, beq_eq_false_iff_ne]
          intro hEq
          exact hSkip ⟨hS, hEq⟩
      have hStep : trStepToken prog st t = { lastEmitted := some t, outRev := t :: st.outRev } := by
        simp [prog, trStepToken, hCond]
      obtain ⟨emitted, hRev, hSqz⟩ := ih { lastEmitted := some t, outRev := t :: st.outRev }
      refine ⟨t :: emitted, ?_, ⟨hSkip, hSqz⟩⟩
      simp only [List.foldl_cons]
      change (List.foldl (trStepToken prog) (trStepToken prog st t) rest).outRev =
        (t :: emitted).reverse ++ st.outRev
      rw [hStep]
      change (List.foldl (trStepToken { translate := false, delete := false, squeeze := true, sqzFn := sqzFn })
        { lastEmitted := some t, outRev := t :: st.outRev } rest).outRev =
        (t :: emitted).reverse ++ st.outRev
      rw [hRev]
      simp [List.reverse_cons, List.append_assoc]

/-- Squeeze-only idempotence: running `tr -s` twice on a token stream equals running it once. -/
theorem trRunTokens_squeeze_idempotent (sqzFn : Utf8Token → Bool) (toks : List Utf8Token) :
    let prog : TrProgram := { translate := false, delete := false, squeeze := true, sqzFn := sqzFn }
    trRunTokens prog (trRunTokens prog toks) = trRunTokens prog toks := by
  change trRunTokens { translate := false, delete := false, squeeze := true, sqzFn := sqzFn }
      (trRunTokens { translate := false, delete := false, squeeze := true, sqzFn := sqzFn } toks) =
    trRunTokens { translate := false, delete := false, squeeze := true, sqzFn := sqzFn } toks
  obtain ⟨emitted, hRev, hSqz⟩ := trFold_produces_squeezed sqzFn {} toks
  have hOnce : trRunTokens { translate := false, delete := false, squeeze := true, sqzFn := sqzFn } toks = emitted := by
    unfold trRunTokens
    rw [hRev]
    simp
  rw [hOnce]
  unfold trRunTokens
  rw [trStepToken_squeeze_noop sqzFn {} emitted hSqz]
  simp

/-! ## Section 7: Multi-Stage Re-Chunked Pipeline & Fail-Closed Suite Verifier -/

/-- Complete configuration for the 4-utility pure-Zed UTF-8 streaming suite. -/
structure CoreutilsUtf8SuiteConfig where
  wcOpts : WcOpts
  grepOpts : GrepOpts
  grepPat : ByteStream
  trProg : TrProgram

/-- Fail-closed static eligibility verifier for a pure-Zed UTF-8 streaming suite configuration. -/
def verifyUtf8StreamSuiteConfig (cfg : CoreutilsUtf8SuiteConfig) : Bool :=
  (cfg.wcOpts.tabWidth > 0) && !cfg.grepPat.isEmpty

/-- Re-chunked 4-stage pipeline: `tr` (split `k₁`) → `grep` (split `k₂`) → `rev` (split `k₃`) → `wc` (split `k₄`). -/
def runRechunkedPipeline (cfg : CoreutilsUtf8SuiteConfig)
    (chunks : ChunkedStream) (k₂ k₃ k₄ : Nat) : WcCounts :=
  let afterTr := trRunChunked cfg.trProg chunks
  let afterGrep := grepRunChunked cfg.grepOpts cfg.grepPat (chunkBy k₂ afterTr)
  let grepBytes := flattenChunks (afterGrep.matchedLines.map (fun l => l ++ [0x0A]))
  let afterRev := revRunChunked (chunkBy k₃ grepBytes)
  wcRunChunked cfg.wcOpts (chunkBy k₄ afterRev)

/-- Canonical contiguous 4-stage pipeline on the flattened byte stream. -/
def runContiguousPipeline (cfg : CoreutilsUtf8SuiteConfig) (bs : ByteStream) : WcCounts :=
  let afterTr := trRunContiguous cfg.trProg bs
  let afterGrep := grepRunContiguous cfg.grepOpts cfg.grepPat afterTr
  let grepBytes := flattenChunks (afterGrep.matchedLines.map (fun l => l ++ [0x0A]))
  let afterRev := revRunContiguous grepBytes
  wcRunContiguous cfg.wcOpts afterRev

/-- End-to-end 4-stage re-chunked pipeline invariance across arbitrary input & intermediate splits. -/
theorem rechunkedPipeline_eq_contiguous (cfg : CoreutilsUtf8SuiteConfig)
    (chunks : ChunkedStream) (k₂ k₃ k₄ : Nat) :
    runRechunkedPipeline cfg chunks k₂ k₃ k₄ =
    runContiguousPipeline cfg (flattenChunks chunks) := by
  unfold runRechunkedPipeline runContiguousPipeline
  dsimp only
  rw [trRunChunked_eq_contiguous,
      grepRunChunked_eq_contiguous, flattenChunks_chunkBy,
      revRunChunked_eq_contiguous, flattenChunks_chunkBy,
      wcRunChunked_eq_contiguous, flattenChunks_chunkBy]

/-! ## Section 8: Executable Positive Witnesses & Negative-Control Refutations -/

/-- Sample UTF-8 byte sequence for `é` (`U+00E9` = `[0xC3, 0xA9]`). -/
def bytesEAcute : ByteStream := [0xC3, 0xA9]

/-- Sample UTF-8 byte sequence for `€` (`U+20AC` = `[0xE2, 0x82, 0xAC]`). -/
def bytesEuro : ByteStream := [0xE2, 0x82, 0xAC]

/-- Sample UTF-8 byte sequence for `😀` (`U+1F600` = `[0xF0, 0x9F, 0x98, 0x80]`). -/
def bytesGrin : ByteStream := [0xF0, 0x9F, 0x98, 0x80]

/-- Positive witness 1: 4-byte emoji `😀` split across 4 separate 1-byte chunks decodes to
    1 valid UTF-8 char, 0 invalid bytes, 1 word, 4 bytes, display width 2. -/
theorem witness_pos1_wc_split_4byte_emoji :
    wcRunChunked {} [[0xF0], [0x9F], [0x98], [0x80]] =
    { lines := 0, words := 1, bytes := 4, chars := 1, maxLineWidth := 2, invalidUtf8Bytes := 0 } := by
  decide

/-- Positive witness 2: `rev` on `"é€😀\n"` split mid-character across 3 chunks reverses by
    UTF-8 scalar (`"😀€é\n"`) without corrupting multi-byte encodings. -/
theorem witness_pos2_rev_split_multibyte_line :
    revRunChunked [[0xC3], [0xA9, 0xE2, 0x82], [0xAC, 0xF0, 0x9F], [0x98, 0x80, 0x0A]] =
    bytesGrin ++ bytesEuro ++ bytesEAcute ++ [0x0A] := by
  decide

/-- Positive witness 3: `grep` finds multi-byte UTF-8 pattern `"€"` even when split across chunks. -/
theorem witness_pos3_grep_split_euro_pattern :
    (grepRunChunked {} bytesEuro [[0x61, 0xE2], [0x82, 0xAC, 0x0A]]).matchedCount = 1 := by
  decide

/-- Positive witness 4: `tr -s` squeezes repeated `"é"` across a chunk boundary. -/
theorem witness_pos4_tr_squeeze_across_chunk_boundary :
    let prog : TrProgram := { squeeze := true, sqzFn := fun t => t == .scalar 0xE9 bytesEAcute }
    trRunChunked prog [[0xC3, 0xA9], [0xC3, 0xA9]] = bytesEAcute := by
  decide

/-! ### Negative-Control Counterexample / Refutation Theorems -/

/-- Naive boundary-blind `wc` that decodes each chunk independently without carrying UTF-8 state. -/
def naiveWcChunked (opts : WcOpts) (chunks : ChunkedStream) : WcCounts :=
  chunks.foldl (fun acc c =>
    let r := wcRunContiguous opts c
    { lines := acc.lines + r.lines,
      words := acc.words + r.words,
      bytes := acc.bytes + r.bytes,
      chars := acc.chars + r.chars,
      maxLineWidth := max acc.maxLineWidth r.maxLineWidth,
      invalidUtf8Bytes := acc.invalidUtf8Bytes + r.invalidUtf8Bytes }) {}

/-- Negative Control 1: Splitting `😀` across `[0xF0, 0x9F]` and `[0x98, 0x80]` causes a naive
    per-chunk `wc` to misreport 0 chars and 4 invalid bytes, diverging from contiguous `wc`. -/
theorem neg_ctrl_1_naive_wc_splits_multibyte_utf8 :
    let splitChunks : ChunkedStream := [[0xF0, 0x9F], [0x98, 0x80]]
    naiveWcChunked {} splitChunks ≠ wcRunContiguous {} (flattenChunks splitChunks) := by
  decide

/-- Naive byte-wise `rev` that reverses raw bytes before `\n` instead of UTF-8 scalars. -/
def naiveByteRevLine (bs : ByteStream) : ByteStream :=
  match bs.reverse with
  | 0x0A :: rest => rest ++ [0x0A]
  | other => other

/-- Negative Control 2: Byte-wise `rev` on `"é\n"` (`[0xC3, 0xA9, 0x0A]`) corrupts valid UTF-8
    into `[0xA9, 0xC3, 0x0A]` (2 invalid UTF-8 bytes), diverging from UTF-8-safe `rev`. -/
theorem neg_ctrl_2_naive_byte_rev_corrupts_utf8 :
    let line : ByteStream := bytesEAcute ++ [0x0A]
    naiveByteRevLine line ≠ revRunContiguous line ∧
    (wcRunContiguous {} (naiveByteRevLine line)).invalidUtf8Bytes = 2 ∧
    (wcRunContiguous {} (revRunContiguous line)).invalidUtf8Bytes = 0 := by
  decide

/-- Naive boundary-blind `grep` that runs line matching independently on each chunk. -/
def naiveGrepChunked (opts : GrepOpts) (pat : ByteStream) (chunks : ChunkedStream) : Nat :=
  chunks.foldl (fun acc c => acc + (grepRunContiguous opts pat c).matchedCount) 0

/-- Negative Control 3: Splitting `"€\n"` across `[0xE2, 0x82]` and `[0xAC, 0x0A]` causes naive
    per-chunk `grep` to miss the match (0 vs 1). -/
theorem neg_ctrl_3_naive_grep_misses_split_utf8_pattern :
    let splitChunks : ChunkedStream := [[0xE2, 0x82], [0xAC, 0x0A]]
    naiveGrepChunked {} bytesEuro splitChunks = 0 ∧
    (grepRunContiguous {} bytesEuro (flattenChunks splitChunks)).matchedCount = 1 ∧
    naiveGrepChunked {} bytesEuro splitChunks ≠
      (grepRunContiguous {} bytesEuro (flattenChunks splitChunks)).matchedCount := by
  decide

/-- Naive boundary-blind `tr -s` that resets `lastEmitted` at every chunk boundary. -/
def naiveTrChunked (prog : TrProgram) (chunks : ChunkedStream) : ByteStream :=
  flattenChunks (chunks.map (trRunContiguous prog))

/-- Negative Control 4: Splitting `"éé"` across `[0xC3, 0xA9]` and `[0xC3, 0xA9]` causes naive
    per-chunk `tr -s` to fail to squeeze the duplicate across the boundary. -/
theorem neg_ctrl_4_naive_tr_squeeze_fails_across_boundary :
    let prog : TrProgram := { squeeze := true, sqzFn := fun t => t == .scalar 0xE9 bytesEAcute }
    let splitChunks : ChunkedStream := [bytesEAcute, bytesEAcute]
    naiveTrChunked prog splitChunks ≠ trRunContiguous prog (flattenChunks splitChunks) := by
  decide

/-- Negative Control 5: Strict RFC 3629 decoder rejects overlong 2-byte NUL `[0xC0, 0x80]`,
    overlong 3-byte `/` `[0xE0, 0x80, 0xAF]`, UTF-16 surrogate `U+D800` `[0xED, 0xA0, 0x80]`,
    and out-of-range `U+110000` `[0xF4, 0x90, 0x80, 0x80]` with 0 valid scalars. -/
theorem neg_ctrl_5_rfc3629_rejects_overlong_surrogate_and_oob :
    (wcRunContiguous {} [0xC0, 0x80]).chars = 0 ∧
    (wcRunContiguous {} [0xC0, 0x80]).invalidUtf8Bytes = 2 ∧
    (wcRunContiguous {} [0xE0, 0x80, 0xAF]).chars = 0 ∧
    (wcRunContiguous {} [0xE0, 0x80, 0xAF]).invalidUtf8Bytes = 3 ∧
    (wcRunContiguous {} [0xED, 0xA0, 0x80]).chars = 0 ∧
    (wcRunContiguous {} [0xED, 0xA0, 0x80]).invalidUtf8Bytes = 3 ∧
    (wcRunContiguous {} [0xF4, 0x90, 0x80, 0x80]).chars = 0 ∧
    (wcRunContiguous {} [0xF4, 0x90, 0x80, 0x80]).invalidUtf8Bytes = 4 := by
  decide

/-! ## Section 9: Master Soundness Theorem & Zero-Trust Axiom Audit -/

/--
  Master Soundness Theorem for Pure-Zed Coreutils (`wc`, `rev`, `grep`, `tr`) Streaming
  Chunk-Boundary UTF-8 Invariance.
-/
theorem master_pure_zed_coreutils_utf8_streaming_soundness :
    -- 1. RFC 3629 UTF-8 decoder: chunk invariance, byte losslessness, and strict scalar validity
    (∀ chunks : ChunkedStream,
      utf8DecodeChunked chunks = utf8DecodeContiguous (flattenChunks chunks)) ∧
    (∀ bs : ByteStream,
      flattenTokenBytes (utf8DecodeContiguous bs) = bs ∧
      ∀ t ∈ utf8DecodeContiguous bs, utf8TokenScalarValid t) ∧
    -- 2. Pure-Zed `wc`: arbitrary split invariance, buffer-size invariance, byte conservation
    (∀ (opts : WcOpts) (chunks : ChunkedStream),
      wcRunChunked opts chunks = wcRunContiguous opts (flattenChunks chunks)) ∧
    (∀ (opts : WcOpts) (k₁ k₂ : Nat) (bs : ByteStream),
      wcRunChunked opts (chunkBy k₁ bs) = wcRunChunked opts (chunkBy k₂ bs) ∧
      (wcRunContiguous opts bs).bytes = bs.length) ∧
    -- 3. Pure-Zed `rev`: arbitrary split invariance + valid-UTF-8 preservation & involutivity
    (∀ chunks : ChunkedStream,
      revRunChunked chunks = revRunContiguous (flattenChunks chunks)) ∧
    (∀ toks : List Utf8Token, isValidUtf8TokenList toks →
      isValidUtf8TokenList (revTokenLines toks) ∧
      revRunContiguous (revRunContiguous (flattenTokenBytes toks)) = flattenTokenBytes toks) ∧
    -- 4. Pure-Zed `grep`: arbitrary split invariance + invert-match complement conservation
    (∀ (opts : GrepOpts) (pat : ByteStream) (chunks : ChunkedStream),
      grepRunChunked opts pat chunks = grepRunContiguous opts pat (flattenChunks chunks)) ∧
    (∀ (opts : GrepOpts) (pat bs : ByteStream),
      (grepRunContiguous { opts with invertMatch := false } pat bs).matchedCount +
      (grepRunContiguous { opts with invertMatch := true } pat bs).matchedCount =
      (grepRunContiguous { opts with invertMatch := false } pat bs).totalLines) ∧
    -- 5. Pure-Zed `tr`: arbitrary split invariance, squeeze idempotence, delete length bound
    (∀ (prog : TrProgram) (chunks : ChunkedStream),
      trRunChunked prog chunks = trRunContiguous prog (flattenChunks chunks)) ∧
    (∀ (sqzFn : Utf8Token → Bool) (toks : List Utf8Token),
      let prog : TrProgram := { translate := false, delete := false, squeeze := true, sqzFn := sqzFn }
      trRunTokens prog (trRunTokens prog toks) = trRunTokens prog toks) ∧
    (∀ (prog : TrProgram) (bs : ByteStream),
      prog.translate = false → (trRunContiguous prog bs).length ≤ bs.length) ∧
    -- 6. End-to-end 4-stage re-chunked pipeline (`tr → grep → rev → wc`) invariance
    (∀ (cfg : CoreutilsUtf8SuiteConfig) (chunks : ChunkedStream) (k₂ k₃ k₄ : Nat),
      runRechunkedPipeline cfg chunks k₂ k₃ k₄ =
      runContiguousPipeline cfg (flattenChunks chunks)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact utf8DecodeChunked_eq_contiguous
  · intro bs
    exact ⟨utf8Decode_byte_lossless bs, utf8Decode_all_scalars_valid bs⟩
  · exact wcRunChunked_eq_contiguous
  · intro opts k₁ k₂ bs
    exact ⟨wcRunChunked_chunkBy_invariant opts k₁ k₂ bs, wc_bytes_eq_length opts bs⟩
  · exact revRunChunked_eq_contiguous
  · intro toks hValid
    exact ⟨revTokenLines_preserves_valid toks hValid, revRun_involutive_on_validUtf8 toks hValid⟩
  · exact grepRunChunked_eq_contiguous
  · exact grep_invert_partition_conservation
  · exact trRunChunked_eq_contiguous
  · exact trRunTokens_squeeze_idempotent
  · intro prog bs hNoTrans
    exact trRun_noTranslate_length_le prog hNoTrans bs
  · exact rechunkedPipeline_eq_contiguous

end ZedVerify.PureZedCoreutilsUtf8StreamingSound

#print axioms ZedVerify.PureZedCoreutilsUtf8StreamingSound.master_pure_zed_coreutils_utf8_streaming_soundness
