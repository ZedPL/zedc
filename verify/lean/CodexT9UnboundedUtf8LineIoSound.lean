/-
  CodexT9UnboundedUtf8LineIoSound.lean

  Zero-trust Lean 4.36 formalization for `w71_lean_CodexT9UnboundedUtf8LineIoSound`:
  **Dynamic chunked line reader preserves exact multi-byte UTF-8 byte sequences across
  arbitrary 4096-byte buffer splits and distinguishes empty line vs EOF.**

  Structure:
  - Part 1: Bytes, newline delimiter (`LF = 0x0A`), and RFC 3629 UTF-8 byte-sequence
    validity (2-, 3-, and 4-byte sequences, overlong/surrogate rejection, and closure
    under concatenation).
  - Part 2: Unbounded reference line-reader specification (`refSplitLine`, `refReadLine`,
    `refReadAllLines`) with explicit `LineResult` separating `.eof` from `.line [] true`.
  - Part 3: Concrete operational model of a dynamic chunked line reader (`ReaderState`,
    `refillNext`, `chunkedScan`, `chunkedReadLine`, `chunkedReadAllLines`) plus fixed
    4096-byte chunking (`CHUNK_CAP = 4096`, `chunkBy`, `chunk4096`).
  - Part 4: Positive soundness theorems:
      1. `chunkedScan_equiv_refSplitLine` — inductive simulation invariant across refills.
      2. `chunkedReadLine_equiv_refReadLine` — single-line equivalence to reference spec.
      3. `chunkedReadLine_chunk_invariance` — invariance across arbitrary chunk schedules.
      4. `chunkedReadAllLines_equiv_refReadAllLines` & `chunkedReadAllLines_4096_exact` —
         full-stream exactness for arbitrary and 4096-byte buffer splits.
      5. `utf8_multibyte_preserved_across_arbitrary_split` &
         `utf8_4byte_split_at_4096_preserved` — exact multi-byte UTF-8 preservation
         across arbitrary and 4096-byte-straddling splits.
      6. `empty_line_distinct_from_eof` — strict separation of empty line vs EOF.
      7. `trailing_nonempty_line_without_newline_then_eof` — final unterminated line
         followed by EOF.
      8. `consecutive_empty_lines_counted_exactly` — exact count of `n` blank lines.
      9. `chunkedReadAllLines_lossless_roundtrip` — byte-for-byte stream reconstruction.
  - Part 5: Fail-closed negative-control theorems:
     10. `buggy_fixed_4096_truncates_utf8_counterexample` (from generalized
         `buggy_fixed_buf_truncates_utf8_gen`) — fixed 4096-byte buffer corrupts a
         4-byte UTF-8 sequence straddling byte 4096.
     11. `buggy_empty_string_conflates_empty_line_and_eof` — bare-bytes API conflates
         empty line `"\n"` with EOF `""`.
     12. `buggy_per_chunk_utf8_check_false_reject_counterexample` — validating UTF-8
         per raw 4096-byte chunk falsely rejects valid multi-byte UTF-8 lines.
  - Part 6: Zero-trust kernel axiom audits (`#guard_msgs in #print axioms`).
-/

namespace CodexT9UnboundedUtf8LineIoSound

/-! ## Part 1: Bytes, Constants, and RFC 3629 UTF-8 Validity -/

/-- Raw byte type (`UInt8`). -/
abbrev Byte := UInt8

/-- ASCII Line Feed (`'\n'`, `0x0A`). -/
def LF : Byte := 0x0A

/-- Fixed OS read buffer chunk capacity (`4096` bytes). -/
def CHUNK_CAP : Nat := 4096

/-- RFC 3629 single-byte ASCII (`0x00..0x7F`). -/
def isAscii (b : Byte) : Bool :=
  b ≤ 0x7F

/-- RFC 3629 UTF-8 continuation byte (`0x80..0xBF`). -/
def isCont (b : Byte) : Bool :=
  0x80 ≤ b && b ≤ 0xBF

/-- RFC 3629 2-byte UTF-8 sequence (`C2..DF`, `80..BF`). -/
def isValidUtf8_2 (b0 b1 : Byte) : Bool :=
  0xC2 ≤ b0 && b0 ≤ 0xDF && isCont b1

/-- RFC 3629 3-byte UTF-8 sequence (excludes overlongs and UTF-16 surrogates). -/
def isValidUtf8_3 (b0 b1 b2 : Byte) : Bool :=
  isCont b2 &&
  ((b0 == 0xE0 && 0xA0 ≤ b1 && b1 ≤ 0xBF) ||
   (0xE1 ≤ b0 && b0 ≤ 0xEC && isCont b1) ||
   (b0 == 0xED && 0x80 ≤ b1 && b1 ≤ 0x9F) ||
   (0xEE ≤ b0 && b0 ≤ 0xEF && isCont b1))

/-- RFC 3629 4-byte UTF-8 sequence (`U+10000..U+10FFFF`, excludes overlongs and `> U+10FFFF`). -/
def isValidUtf8_4 (b0 b1 b2 b3 : Byte) : Bool :=
  isCont b2 && isCont b3 &&
  ((b0 == 0xF0 && 0x90 ≤ b1 && b1 ≤ 0xBF) ||
   (0xF1 ≤ b0 && b0 ≤ 0xF3 && isCont b1) ||
   (b0 == 0xF4 && 0x80 ≤ b1 && b1 ≤ 0x8F))

/-- Exact RFC 3629 UTF-8 validity checker over an arbitrary byte list. -/
def isValidUtf8 : List Byte → Bool
  | [] => true
  | b0 :: rest =>
    if isAscii b0 then
      isValidUtf8 rest
    else
      match rest with
      | b1 :: rest1 =>
        if isValidUtf8_2 b0 b1 then
          isValidUtf8 rest1
        else
          match rest1 with
          | b2 :: rest2 =>
            if isValidUtf8_3 b0 b1 b2 then
              isValidUtf8 rest2
            else
              match rest2 with
              | b3 :: rest3 =>
                if isValidUtf8_4 b0 b1 b2 b3 then
                  isValidUtf8 rest3
                else
                  false
              | [] => false
          | [] => false
      | [] => false

/-- Every valid 2-byte UTF-8 sequence has no `LF` byte. -/
theorem validUtf8_2_ne_lf {b0 b1 : Byte} (h : isValidUtf8_2 b0 b1 = true) :
    b0 ≠ LF ∧ b1 ≠ LF := by
  simp only [isValidUtf8_2, isCont, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨h0l, _⟩, h1l, _⟩ := h
  constructor
  · intro heq; subst heq; exact absurd h0l (by decide)
  · intro heq; subst heq; exact absurd h1l (by decide)

/-- Every valid 4-byte UTF-8 sequence has no `LF` byte. -/
theorem validUtf8_4_ne_lf {b0 b1 b2 b3 : Byte} (h : isValidUtf8_4 b0 b1 b2 b3 = true) :
    b0 ≠ LF ∧ b1 ≠ LF ∧ b2 ≠ LF ∧ b3 ≠ LF := by
  simp only [isValidUtf8_4, isCont, Bool.and_eq_true, Bool.or_eq_true,
    beq_iff_eq, decide_eq_true_eq] at h
  obtain ⟨⟨⟨h2l, _⟩, h3l, _⟩, h01⟩ := h
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro heq; subst heq
    rcases h01 with (⟨⟨h0, _⟩, _⟩ | ⟨⟨h0, _⟩, _⟩) | ⟨⟨h0, _⟩, _⟩
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
    · exact absurd h0 (by decide)
  · intro heq; subst heq
    rcases h01 with (⟨⟨_, h1⟩, _⟩ | ⟨_, h1, _⟩) | ⟨⟨_, h1⟩, _⟩
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
    · exact absurd h1 (by decide)
  · intro heq; subst heq; exact absurd h2l (by decide)
  · intro heq; subst heq; exact absurd h3l (by decide)

/-- Helper: prepending a single ASCII byte preserves UTF-8 validity. -/
theorem isValidUtf8_ascii_cons {b : Byte} {xs : List Byte} (hb : isAscii b = true) :
    isValidUtf8 (b :: xs) = isValidUtf8 xs := by
  rw [isValidUtf8.eq_def]
  simp only [hb, ↓reduceIte]

/-- Helper: prepending `n` copies of an ASCII byte preserves UTF-8 validity. -/
theorem isValidUtf8_replicate_ascii_append {b : Byte} (hb : isAscii b = true)
    (n : Nat) (xs : List Byte) :
    isValidUtf8 (List.replicate n b ++ xs) = isValidUtf8 xs := by
  induction n with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ, List.cons_append, isValidUtf8_ascii_cons hb, ih]

/-- Helper: `LF` is not in `List.replicate n b` when `b ≠ LF`. -/
theorem lf_not_mem_replicate {b : Byte} (hb : b ≠ LF) (n : Nat) :
    LF ∉ List.replicate n b := by
  intro hmem
  exact hb (List.eq_of_mem_replicate hmem).symm

/-- Concatenation of two valid UTF-8 byte sequences is valid UTF-8. -/
theorem isValidUtf8_append (xs ys : List Byte)
    (hx : isValidUtf8 xs = true) (hy : isValidUtf8 ys = true) :
    isValidUtf8 (xs ++ ys) = true := by
  match xs with
  | [] => simpa using hy
  | b0 :: rest =>
    by_cases hA : isAscii b0 = true
    · rw [isValidUtf8.eq_def] at hx
      simp only [hA, ↓reduceIte] at hx
      rw [List.cons_append, isValidUtf8.eq_def]
      simp only [hA, ↓reduceIte]
      exact isValidUtf8_append rest ys hx hy
    · have hA' : isAscii b0 = false := Bool.eq_false_iff.mpr hA
      match rest with
      | [] =>
        rw [isValidUtf8.eq_def] at hx
        simp [hA'] at hx
      | b1 :: rest1 =>
        by_cases h2 : isValidUtf8_2 b0 b1 = true
        · rw [isValidUtf8.eq_def] at hx
          simp only [hA', Bool.false_eq_true, ↓reduceIte, h2] at hx
          rw [List.cons_append, List.cons_append, isValidUtf8.eq_def]
          simp only [hA', Bool.false_eq_true, ↓reduceIte, h2]
          exact isValidUtf8_append rest1 ys hx hy
        · have h2' : isValidUtf8_2 b0 b1 = false := Bool.eq_false_iff.mpr h2
          match rest1 with
          | [] =>
            rw [isValidUtf8.eq_def] at hx
            simp [hA', h2'] at hx
          | b2 :: rest2 =>
            by_cases h3 : isValidUtf8_3 b0 b1 b2 = true
            · rw [isValidUtf8.eq_def] at hx
              simp only [hA', Bool.false_eq_true, ↓reduceIte, h2', h3] at hx
              rw [List.cons_append, List.cons_append, List.cons_append, isValidUtf8.eq_def]
              simp only [hA', Bool.false_eq_true, ↓reduceIte, h2', h3]
              exact isValidUtf8_append rest2 ys hx hy
            · have h3' : isValidUtf8_3 b0 b1 b2 = false := Bool.eq_false_iff.mpr h3
              match rest2 with
              | [] =>
                rw [isValidUtf8.eq_def] at hx
                simp [hA', h2', h3'] at hx
              | b3 :: rest3 =>
                by_cases h4 : isValidUtf8_4 b0 b1 b2 b3 = true
                · rw [isValidUtf8.eq_def] at hx
                  simp only [hA', Bool.false_eq_true, ↓reduceIte, h2', h3', h4] at hx
                  rw [List.cons_append, List.cons_append, List.cons_append, List.cons_append,
                    isValidUtf8.eq_def]
                  simp only [hA', Bool.false_eq_true, ↓reduceIte, h2', h3', h4]
                  exact isValidUtf8_append rest3 ys hx hy
                · have h4' : isValidUtf8_4 b0 b1 b2 b3 = false := Bool.eq_false_iff.mpr h4
                  rw [isValidUtf8.eq_def] at hx
                  simp [hA', h2', h3', h4'] at hx
termination_by xs.length

/-! ## Part 2: Reference Unbounded Line-Reader Specification -/

/--
  Result of reading one line from a byte stream.
  Crucially, `.eof` (no bytes left) and `.line [] true` (an empty line terminated by `\n`)
  are distinct constructors.
-/
inductive LineResult where
  | eof : LineResult
  | line (bytes : List Byte) (hadNewline : Bool) : LineResult
  deriving Repr, DecidableEq

/-- Reference splitter: consumes bytes up to and including the first `LF` (or end of stream). -/
def refSplitLine : List Byte → List Byte × Bool × List Byte
  | [] => ([], false, [])
  | b :: rest =>
    if b == LF then
      ([], true, rest)
    else
      let (line, hadNl, rem) := refSplitLine rest
      (b :: line, hadNl, rem)

/-- Reference unbounded single-line reader. -/
def refReadLine : List Byte → LineResult × List Byte
  | [] => (.eof, [])
  | b :: rest =>
    let (line, hadNl, rem) := refSplitLine (b :: rest)
    (.line line hadNl, rem)

theorem refSplitLine_rem_length_le (xs : List Byte) :
    (refSplitLine xs).2.2.length ≤ xs.length := by
  induction xs with
  | nil => simp [refSplitLine]
  | cons b rest ih =>
    simp only [refSplitLine]
    split
    · simp
    · exact Nat.le_succ_of_le ih

theorem refSplitLine_cons_rem_length_lt (b : Byte) (rest : List Byte) :
    (refSplitLine (b :: rest)).2.2.length < (b :: rest).length := by
  simp only [refSplitLine]
  split
  · simp
  · exact Nat.lt_succ_of_le (refSplitLine_rem_length_le rest)

/-- Reference reader that consumes an entire byte stream into a list of `(line, hadNewline)` pairs. -/
def refReadAllLines (xs : List Byte) : List (List Byte × Bool) :=
  match xs with
  | [] => []
  | b :: rest =>
    match _h : refSplitLine (b :: rest) with
    | (line, hadNl, rem) =>
      (line, hadNl) :: refReadAllLines rem
termination_by xs.length
decreasing_by
  have hlt := refSplitLine_cons_rem_length_lt b rest
  rw [_h] at hlt
  exact hlt

theorem refReadAllLines_nil : refReadAllLines [] = [] := by
  rw [refReadAllLines]

theorem refReadAllLines_cons (b : Byte) (rest : List Byte) :
    refReadAllLines (b :: rest) =
      let (line, hadNl, rem) := refSplitLine (b :: rest)
      (line, hadNl) :: refReadAllLines rem := by
  rw [refReadAllLines]

/-- Helper: `refSplitLine` on `prefix ++ [LF] ++ tail` when `LF ∉ prefix`. -/
theorem refSplitLine_no_lf_append_lf (pfx tail : List Byte) (h : LF ∉ pfx) :
    refSplitLine (pfx ++ LF :: tail) = (pfx, true, tail) := by
  induction pfx with
  | nil => simp [refSplitLine]
  | cons b bs ih =>
    have hb : b ≠ LF := fun heq => h (by simp [heq])
    have hbs : LF ∉ bs := fun hmem => h (List.mem_cons_of_mem b hmem)
    have hbeq : (b == LF) = false := beq_false_of_ne hb
    simp [refSplitLine, hbeq, ih hbs]

/-- Helper: `refSplitLine` on `xs` containing no `LF` returns `(xs, false, [])`. -/
theorem refSplitLine_no_lf (xs : List Byte) (h : LF ∉ xs) :
    refSplitLine xs = (xs, false, []) := by
  induction xs with
  | nil => simp [refSplitLine]
  | cons b bs ih =>
    have hb : b ≠ LF := fun heq => h (by simp [heq])
    have hbs : LF ∉ bs := fun hmem => h (List.mem_cons_of_mem b hmem)
    have hbeq : (b == LF) = false := beq_false_of_ne hb
    simp [refSplitLine, hbeq, ih hbs]

/-- Serialize a list of `(line, hadNewline)` records back into raw bytes. -/
def serializeLines : List (List Byte × Bool) → List Byte
  | [] => []
  | (line, true) :: rest => line ++ LF :: serializeLines rest
  | (line, false) :: rest => line ++ serializeLines rest

theorem refSplitLine_reconstruct (xs : List Byte) :
    let (line, hadNl, rem) := refSplitLine xs
    (if hadNl then line ++ LF :: rem else line ++ rem) = xs := by
  induction xs with
  | nil => simp [refSplitLine]
  | cons b rest ih =>
    simp only [refSplitLine]
    split
    · rename_i hbeq
      have hb : b = LF := eq_of_beq hbeq
      subst hb
      simp
    · cases hsp : refSplitLine rest with
      | mk line pair =>
        cases pair with
        | mk hadNl rem =>
          simp only [hsp] at ih
          cases hadNl <;> simpa using congrArg (b :: ·) ih

theorem refReadAllLines_reconstruct (xs : List Byte) :
    serializeLines (refReadAllLines xs) = xs := by
  match xs with
  | [] => simp [refReadAllLines_nil, serializeLines]
  | b :: rest =>
    rw [refReadAllLines_cons]
    have hlt := refSplitLine_cons_rem_length_lt b rest
    have hrec := refSplitLine_reconstruct (b :: rest)
    cases hsp : refSplitLine (b :: rest) with
    | mk line pair =>
      cases pair with
      | mk hadNl rem =>
        simp only [hsp] at hlt hrec ⊢
        have ih := refReadAllLines_reconstruct rem
        cases hadNl
        · simp only [Bool.false_eq_true, ↓reduceIte] at hrec
          simpa [serializeLines, ih] using hrec
        · simp only [↓reduceIte] at hrec
          simpa [serializeLines, ih] using hrec
termination_by xs.length
decreasing_by
  rw [hsp] at hlt
  exact hlt

theorem refReadAllLines_replicate_lf (n : Nat) :
    refReadAllLines (List.replicate n LF) = List.replicate n ([], true) := by
  induction n with
  | zero => exact refReadAllLines_nil
  | succ k ih =>
    rw [List.replicate_succ, refReadAllLines_cons]
    simp [refSplitLine, ih, List.replicate_succ]

/-! ## Part 3: Operational Model of Dynamic Chunked Line Reader (4096-byte Chunks) -/

/--
  Operational state of the dynamic chunked line reader:
  - `buf`: unread bytes remaining in the current fixed-size read buffer (e.g. 4096 bytes).
  - `upstream`: remaining chunks to be returned by subsequent OS `read()` syscalls.
-/
structure ReaderState where
  buf      : List Byte
  upstream : List (List Byte)
  deriving Repr, DecidableEq

/-- Total unread byte stream represented by a `ReaderState`. -/
def ReaderState.stream (st : ReaderState) : List Byte :=
  st.buf ++ st.upstream.flatten

/-- Construct an initial `ReaderState` from a schedule of upstream read chunks. -/
def ReaderState.ofChunks (chunks : List (List Byte)) : ReaderState :=
  { buf := [], upstream := chunks }

/--
  Pull the next byte from `buf`, refilling dynamically from `upstream` whenever `buf` is empty.
  Returns `none` if and only if the underlying stream is completely exhausted (true EOF).
-/
def refillNext (buf : List Byte) (upstream : List (List Byte)) :
    Option (Byte × List Byte × List (List Byte)) :=
  match buf with
  | b :: rest => some (b, rest, upstream)
  | [] =>
    match upstream with
    | [] => none
    | c :: cs => refillNext c cs
termination_by (upstream.flatten.length + buf.length, upstream.length)
decreasing_by
  have heq : cs.flatten.length + c.length = (c :: cs).flatten.length + 0 := by
    simp [List.flatten_cons, Nat.add_comm]
  rw [heq]
  exact Prod.Lex.right _ (Nat.lt_succ_self cs.length)

/--
  Dynamic accumulator scan: appends bytes from `buf` into the unbounded line accumulator `acc`,
  refilling dynamically from `upstream` across arbitrary chunk boundaries until `LF` or EOF.
-/
def chunkedScan (acc : List Byte) (buf : List Byte) (upstream : List (List Byte)) :
    List Byte × Bool × List Byte × List (List Byte) :=
  match buf with
  | b :: rest =>
    if b == LF then
      (acc, true, rest, upstream)
    else
      chunkedScan (acc ++ [b]) rest upstream
  | [] =>
    match upstream with
    | [] => (acc, false, [], [])
    | c :: cs => chunkedScan acc c cs
termination_by (upstream.flatten.length + buf.length, upstream.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · have heq : cs.flatten.length + c.length = (c :: cs).flatten.length + 0 := by
      simp [List.flatten_cons, Nat.add_comm]
    rw [heq]
    exact Prod.Lex.right _ (Nat.lt_succ_self cs.length)

/--
  Dynamic chunked single-line reader:
  - Returns `.eof` strictly when no bytes remain across `buf` and `upstream`.
  - Returns `.line [] true` on an empty line (`LF` as next byte).
  - Dynamically grows the line accumulator across arbitrarily many chunk refills.
-/
def chunkedReadLine (st : ReaderState) : LineResult × ReaderState :=
  match refillNext st.buf st.upstream with
  | none => (.eof, { buf := [], upstream := [] })
  | some (b, rest, up) =>
    if b == LF then
      (.line [] true, { buf := rest, upstream := up })
    else
      let (line, hadNl, remBuf, remUp) := chunkedScan [b] rest up
      (.line line hadNl, { buf := remBuf, upstream := remUp })

/-- Split any byte stream into fixed-size chunks of at most `cap` bytes (e.g., `4096`). -/
def chunkBy (cap : Nat) (hcap : 0 < cap) (bs : List Byte) : List (List Byte) :=
  match bs with
  | [] => []
  | b :: rest =>
    let chunk := (b :: rest).take cap
    let rem := (b :: rest).drop cap
    chunk :: chunkBy cap hcap rem
termination_by bs.length
decreasing_by
  simp [List.length_drop]
  omega

/-- Chunking by `cap > 0` preserves the exact concatenated byte stream. -/
theorem chunkBy_flatten (cap : Nat) (hcap : 0 < cap) (bs : List Byte) :
    (chunkBy cap hcap bs).flatten = bs := by
  match bs with
  | [] => simp [chunkBy]
  | b :: rest =>
    rw [chunkBy, List.flatten_cons]
    have ih := chunkBy_flatten cap hcap ((b :: rest).drop cap)
    rw [ih, List.take_append_drop]
termination_by bs.length
decreasing_by
  simp [List.length_drop]
  omega

/-- Every chunk emitted by `chunkBy cap` is non-empty and has length `≤ cap`. -/
theorem chunkBy_bounds (cap : Nat) (hcap : 0 < cap) (bs : List Byte) :
    ∀ c ∈ chunkBy cap hcap bs, 0 < c.length ∧ c.length ≤ cap := by
  match bs with
  | [] =>
    intro c hc
    simp [chunkBy] at hc
  | b :: rest =>
    intro c hc
    rw [chunkBy] at hc
    rcases List.mem_cons.mp hc with rfl | hmem
    · constructor
      · simp [List.length_take]; omega
      · exact List.length_take_le cap (b :: rest)
    · exact chunkBy_bounds cap hcap ((b :: rest).drop cap) c hmem
termination_by bs.length
decreasing_by
  simp [List.length_drop]
  omega

/-- 4096-byte chunker specialization. -/
def chunk4096 (bs : List Byte) : List (List Byte) :=
  chunkBy CHUNK_CAP (by decide) bs

/-! ## Part 4: Positive Soundness Theorems -/

/-- Exact stream characterization of `refillNext`. -/
theorem refillNext_spec (buf : List Byte) (upstream : List (List Byte)) :
    match refillNext buf upstream with
    | none => buf ++ upstream.flatten = []
    | some (b, rest, up) => buf ++ upstream.flatten = b :: (rest ++ up.flatten) := by
  match buf with
  | b :: rest =>
    simp [refillNext]
  | [] =>
    match upstream with
    | [] => simp [refillNext]
    | c :: cs =>
      have ih := refillNext_spec c cs
      simpa [refillNext, List.flatten_cons] using ih
termination_by (upstream.flatten.length + buf.length, upstream.length)
decreasing_by
  have heq : cs.flatten.length + c.length = (c :: cs).flatten.length + 0 := by
    simp [List.flatten_cons, Nat.add_comm]
  rw [heq]
  exact Prod.Lex.right _ (Nat.lt_succ_self cs.length)

/--
  Theorem 1 (Master Simulation Invariant):
  `chunkedScan` across arbitrary chunk refills computes the exact same line bytes,
  newline flag, and unread byte suffix as `refSplitLine` on the flattened stream.
-/
theorem chunkedScan_equiv_refSplitLine (acc buf : List Byte) (upstream : List (List Byte)) :
    let (line, hadNl, remBuf, remUp) := chunkedScan acc buf upstream
    let (refLine, refHadNl, refRem) := refSplitLine (buf ++ upstream.flatten)
    line = acc ++ refLine ∧ hadNl = refHadNl ∧ remBuf ++ remUp.flatten = refRem := by
  match buf with
  | b :: rest =>
    by_cases hbeq : (b == LF) = true
    · simp [chunkedScan, refSplitLine, hbeq]
    · have hbeq' : (b == LF) = false := Bool.eq_false_iff.mpr hbeq
      have ih := chunkedScan_equiv_refSplitLine (acc ++ [b]) rest upstream
      cases hcs : chunkedScan (acc ++ [b]) rest upstream with
      | mk line t1 =>
        cases t1 with
        | mk hadNl t2 =>
          cases t2 with
          | mk remBuf remUp =>
            cases hsp : refSplitLine (rest ++ upstream.flatten) with
            | mk refLine t3 =>
              cases t3 with
              | mk refHadNl refRem =>
                simp only [hcs, hsp] at ih
                obtain ⟨hl, hn, hr⟩ := ih
                simp [chunkedScan, refSplitLine, hbeq', hcs, hsp, hl, hn, hr, List.append_assoc]
  | [] =>
    match upstream with
    | [] =>
      simp [chunkedScan, refSplitLine]
    | c :: cs =>
      have ih := chunkedScan_equiv_refSplitLine acc c cs
      simpa [chunkedScan, List.flatten_cons] using ih
termination_by (upstream.flatten.length + buf.length, upstream.length)
decreasing_by
  · exact Prod.Lex.left _ _ (by simp)
  · have heq : cs.flatten.length + c.length = (c :: cs).flatten.length + 0 := by
      simp [List.flatten_cons, Nat.add_comm]
    rw [heq]
    exact Prod.Lex.right _ (Nat.lt_succ_self cs.length)

/--
  Theorem 2 (Single-Line Reader Soundness):
  For any `ReaderState`, `chunkedReadLine` produces the exact same `LineResult` and
  the exact same remaining unread byte stream as `refReadLine`.
-/
theorem chunkedReadLine_equiv_refReadLine (st : ReaderState) :
    let (res, st') := chunkedReadLine st
    let (refRes, refRem) := refReadLine st.stream
    res = refRes ∧ st'.stream = refRem := by
  have href := refillNext_spec st.buf st.upstream
  unfold chunkedReadLine ReaderState.stream
  cases hrn : refillNext st.buf st.upstream with
  | none =>
    simp only [hrn] at href
    simp [href, refReadLine]
  | some triple =>
    rcases triple with ⟨b, rest, up⟩
    simp only [hrn] at href
    rw [href]
    by_cases hbeq : (b == LF) = true
    · simp [hbeq, refReadLine, refSplitLine]
    · have hbeq' : (b == LF) = false := Bool.eq_false_iff.mpr hbeq
      have hscan := chunkedScan_equiv_refSplitLine [b] rest up
      cases hcs : chunkedScan [b] rest up with
      | mk line t1 =>
        cases t1 with
        | mk hadNl t2 =>
          cases t2 with
          | mk remBuf remUp =>
            cases hsp : refSplitLine (rest ++ up.flatten) with
            | mk refLine t3 =>
              cases t3 with
              | mk refHadNl refRem =>
                simp only [hcs, hsp] at hscan
                obtain ⟨hl, hn, hr⟩ := hscan
                simp [hbeq', hcs, refReadLine, refSplitLine, hsp, hl, hn, hr]

/--
  Theorem 3 (Arbitrary Chunk-Schedule Invariance):
  Two arbitrary chunk schedules with the same flattened byte stream yield identical
  `LineResult` and identical remaining stream after `chunkedReadLine`.
-/
theorem chunkedReadLine_chunk_invariance (c1 c2 : List (List Byte))
    (hflat : c1.flatten = c2.flatten) :
    (chunkedReadLine (ReaderState.ofChunks c1)).1 =
      (chunkedReadLine (ReaderState.ofChunks c2)).1 ∧
    (chunkedReadLine (ReaderState.ofChunks c1)).2.stream =
      (chunkedReadLine (ReaderState.ofChunks c2)).2.stream := by
  have h1 := chunkedReadLine_equiv_refReadLine (ReaderState.ofChunks c1)
  have h2 := chunkedReadLine_equiv_refReadLine (ReaderState.ofChunks c2)
  have hst : (ReaderState.ofChunks c1).stream = (ReaderState.ofChunks c2).stream := by
    simp [ReaderState.ofChunks, ReaderState.stream, hflat]
  rw [hst] at h1
  exact ⟨h1.1.trans h2.1.symm, h1.2.trans h2.2.symm⟩

/-- Strictly decreasing unread stream length when `chunkedReadLine` emits a line. -/
theorem chunkedReadLine_stream_length_lt (st : ReaderState) (line : List Byte) (hadNl : Bool)
    (st' : ReaderState) (h : chunkedReadLine st = (.line line hadNl, st')) :
    st'.stream.length < st.stream.length := by
  have heq := chunkedReadLine_equiv_refReadLine st
  rw [h] at heq
  cases hst : st.stream with
  | nil =>
    simp [hst, refReadLine] at heq
  | cons b rest =>
    simp only [hst, refReadLine] at heq
    have hlt := refSplitLine_cons_rem_length_lt b rest
    rw [heq.2]
    exact hlt

/-- Dynamic chunked reader draining an entire stream into `(line, hadNewline)` records. -/
def chunkedReadAllLines (st : ReaderState) : List (List Byte × Bool) :=
  match _h : chunkedReadLine st with
  | (.eof, _) => []
  | (.line line hadNl, st') => (line, hadNl) :: chunkedReadAllLines st'
termination_by st.stream.length
decreasing_by
  exact chunkedReadLine_stream_length_lt st line hadNl st' _h

/--
  Theorem 4 (Full-Stream Equivalence & 4096-Byte Exactness):
  Draining any `ReaderState` via `chunkedReadAllLines` equals `refReadAllLines st.stream`.
-/
theorem chunkedReadAllLines_equiv_refReadAllLines (st : ReaderState) :
    chunkedReadAllLines st = refReadAllLines st.stream := by
  rw [chunkedReadAllLines]
  have heq := chunkedReadLine_equiv_refReadLine st
  cases hrl : chunkedReadLine st with
  | mk res st' =>
    rw [hrl] at heq
    cases hst : st.stream with
    | nil =>
      simp only [hst, refReadLine] at heq
      rcases heq with ⟨rfl, _⟩
      exact refReadAllLines_nil.symm
    | cons b rest =>
      simp only [hst, refReadLine] at heq
      rcases heq with ⟨rfl, hrem⟩
      have _hlt := chunkedReadLine_stream_length_lt st
        (refSplitLine (b :: rest)).1 (refSplitLine (b :: rest)).2.1 st'
        (by rw [hrl])
      have ih := chunkedReadAllLines_equiv_refReadAllLines st'
      rw [hrem] at ih
      rw [refReadAllLines_cons]
      simp [ih]
termination_by st.stream.length

/-- Corollary 4b: 4096-byte chunked reading matches the unbounded reference reader on all streams. -/
theorem chunkedReadAllLines_4096_exact (stream : List Byte) :
    chunkedReadAllLines (ReaderState.ofChunks (chunk4096 stream)) = refReadAllLines stream := by
  rw [chunkedReadAllLines_equiv_refReadAllLines]
  simp [ReaderState.ofChunks, ReaderState.stream, chunk4096, chunkBy_flatten]

/--
  Theorem 5 (Arbitrary Multi-Byte UTF-8 Preservation Across Arbitrary Splits):
  For any valid UTF-8 line payload containing no `LF` and any chunk schedule whose
  flattening is `payload ++ [LF] ++ tail`, `chunkedReadLine` returns `.line payload true`
  with `isValidUtf8 payload = true` intact and leaves exact remainder `tail`.
-/
theorem utf8_multibyte_preserved_across_arbitrary_split
    (payload tail : List Byte) (chunks : List (List Byte))
    (hutf8 : isValidUtf8 payload = true)
    (hnolf : LF ∉ payload)
    (hflat : chunks.flatten = payload ++ LF :: tail) :
    let (res, st') := chunkedReadLine (ReaderState.ofChunks chunks)
    res = .line payload true ∧ isValidUtf8 payload = true ∧ st'.stream = tail := by
  have heq := chunkedReadLine_equiv_refReadLine (ReaderState.ofChunks chunks)
  have hst : (ReaderState.ofChunks chunks).stream = payload ++ LF :: tail := by
    simp [ReaderState.ofChunks, ReaderState.stream, hflat]
  rw [hst] at heq
  have hsp := refSplitLine_no_lf_append_lf payload tail hnolf
  cases payload with
  | nil =>
    simp only [List.nil_append, refReadLine, refSplitLine, beq_self_eq_true, ↓reduceIte] at heq
    exact ⟨heq.1, hutf8, heq.2⟩
  | cons b bs =>
    simp only [List.cons_append, refReadLine] at heq
    rw [← List.cons_append, hsp] at heq
    exact ⟨heq.1, hutf8, heq.2⟩

/-- Helper: any valid 4-byte UTF-8 sequence is accepted by `isValidUtf8`. -/
theorem isValidUtf8_of_valid4 {b0 b1 b2 b3 : Byte} (h4 : isValidUtf8_4 b0 b1 b2 b3 = true) :
    isValidUtf8 [b0, b1, b2, b3] = true := by
  have hb0_ge : 0xF0 ≤ b0.toNat := by
    simp only [isValidUtf8_4, Bool.and_eq_true, Bool.or_eq_true, beq_iff_eq,
      decide_eq_true_eq] at h4
    rcases h4.2 with (⟨⟨h0, _⟩, _⟩ | ⟨⟨h0, _⟩, _⟩) | ⟨⟨h0, _⟩, _⟩
    · subst h0; decide
    · exact Nat.le_trans (by decide : 0xF0 ≤ (0xF1 : Byte).toNat) h0
    · subst h0; decide
  have hA : isAscii b0 = false := by
    simp only [isAscii, decide_eq_false_iff_not]
    intro hle
    have hle' : b0.toNat ≤ 0x7F := hle
    omega
  have h2f : isValidUtf8_2 b0 b1 = false := by
    simp only [isValidUtf8_2, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    left; right
    intro hle
    have hle' : b0.toNat ≤ 0xDF := hle
    omega
  have h3f : isValidUtf8_3 b0 b1 b2 = false := by
    simp only [isValidUtf8_3, Bool.and_eq_false_iff, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne, decide_eq_false_iff_not]
    right
    refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
    · left; left; intro heq; subst heq; exact absurd hb0_ge (by decide)
    · left; right; intro hle; have hle' : b0.toNat ≤ 0xEC := hle; omega
    · left; left; intro heq; subst heq; exact absurd hb0_ge (by decide)
    · left; right; intro hle; have hle' : b0.toNat ≤ 0xEF := hle; omega
  rw [isValidUtf8.eq_def]
  simp only [hA, Bool.false_eq_true, ↓reduceIte, h2f, h3f, h4]
  rfl

/--
  Theorem 5b (4-Byte UTF-8 Character Straddling the 4096-Byte Boundary):
  When a valid 4-byte UTF-8 sequence `[b0, b1, b2, b3]` is split right across byte 4096
  (chunk 1 has `4094` ASCII bytes + `[b0, b1]`, total `4096` bytes; chunk 2 starts with
  `[b2, b3]` + `[LF]`), the dynamic chunked reader reconstructs the exact full valid UTF-8
  line without corruption.
-/
theorem utf8_4byte_split_at_4096_preserved
    (b0 b1 b2 b3 : Byte) (h4 : isValidUtf8_4 b0 b1 b2 b3 = true) :
    let pfx := List.replicate 4094 (0x61 : Byte)
    let c1 := pfx ++ [b0, b1]
    let c2 := [b2, b3, LF]
    let fullLine := pfx ++ [b0, b1, b2, b3]
    c1.length = CHUNK_CAP ∧
    isValidUtf8 fullLine = true ∧
    (chunkedReadLine (ReaderState.ofChunks [c1, c2])).1 = .line fullLine true := by
  intro pfx c1 c2 fullLine
  have hlen : c1.length = CHUNK_CAP := by
    simp only [c1, pfx, CHUNK_CAP, List.length_append, List.length_replicate,
      List.length_cons, List.length_nil]
  have h4_valid : isValidUtf8 [b0, b1, b2, b3] = true := isValidUtf8_of_valid4 h4
  have hfull_valid : isValidUtf8 fullLine = true := by
    exact (isValidUtf8_replicate_ascii_append (by decide : isAscii 0x61 = true) 4094
      [b0, b1, b2, b3]).trans h4_valid
  have hnolf : LF ∉ fullLine := by
    have h4ne := validUtf8_4_ne_lf h4
    intro hmem
    simp only [fullLine, pfx, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hrep | rfl | rfl | rfl | rfl
    · exact lf_not_mem_replicate (by decide : (0x61 : Byte) ≠ LF) 4094 hrep
    · exact h4ne.1 rfl
    · exact h4ne.2.1 rfl
    · exact h4ne.2.2.1 rfl
    · exact h4ne.2.2.2 rfl
  have hflat : ([c1, c2] : List (List Byte)).flatten = fullLine ++ LF :: [] := by
    simp only [c1, c2, fullLine, List.flatten_cons, List.flatten_nil, List.append_nil,
      List.append_assoc, List.cons_append, List.nil_append]
  have hpres := utf8_multibyte_preserved_across_arbitrary_split fullLine [] [c1, c2]
    hfull_valid hnolf hflat
  exact ⟨hlen, hfull_valid, hpres.1⟩

/--
  Theorem 6 (Empty Line vs EOF Distinction):
  - An empty stream (under any chunking of empty chunks) produces `.eof`.
  - A stream starting with `LF` (under any chunking) produces `.line [] true` with the
    exact remaining bytes intact.
  - `.line [] true ≠ .eof`.
-/
theorem empty_line_distinct_from_eof (stEof stEmptyLine : ReaderState) (rest : List Byte)
    (heof : stEof.stream = [])
    (hempty : stEmptyLine.stream = LF :: rest) :
    (chunkedReadLine stEof).1 = .eof ∧
    (chunkedReadLine stEmptyLine).1 = .line [] true ∧
    (chunkedReadLine stEmptyLine).2.stream = rest ∧
    (chunkedReadLine stEof).1 ≠ (chunkedReadLine stEmptyLine).1 := by
  have h1 := chunkedReadLine_equiv_refReadLine stEof
  have h2 := chunkedReadLine_equiv_refReadLine stEmptyLine
  rw [heof] at h1
  rw [hempty] at h2
  simp only [refReadLine, refSplitLine, beq_self_eq_true, ↓reduceIte] at h1 h2
  refine ⟨h1.1, h2.1, h2.2, ?_⟩
  rw [h1.1, h2.1]
  intro hc
  cases hc

/--
  Theorem 7 (Trailing Non-Empty Unterminated Line Followed by EOF):
  If a stream contains a non-empty line `xs` with no `LF`, the first `chunkedReadLine`
  returns `.line xs false` and the subsequent `chunkedReadLine` returns `.eof`.
-/
theorem trailing_nonempty_line_without_newline_then_eof
    (st : ReaderState) (xs : List Byte) (hne : xs ≠ []) (hnolf : LF ∉ xs)
    (hst : st.stream = xs) :
    let (res1, st1) := chunkedReadLine st
    res1 = .line xs false ∧ (chunkedReadLine st1).1 = .eof := by
  have h1 := chunkedReadLine_equiv_refReadLine st
  rw [hst] at h1
  cases xs with
  | nil => exact absurd rfl hne
  | cons b bs =>
    have hsp := refSplitLine_no_lf (b :: bs) hnolf
    simp only [refReadLine, hsp] at h1
    cases hrl1 : chunkedReadLine st with
    | mk res1 st1 =>
      rw [hrl1] at h1
      have h2 := chunkedReadLine_equiv_refReadLine st1
      rw [h1.2] at h2
      simp only [refReadLine] at h2
      exact ⟨h1.1, h2.1⟩

/--
  Theorem 8 (Exact Count of Consecutive Empty Lines):
  A stream of `n` consecutive `LF` bytes under any chunk schedule yields exactly `n`
  empty lines `([], true)` — never collapsing or dropping blank lines before EOF.
-/
theorem consecutive_empty_lines_counted_exactly (n : Nat) (chunks : List (List Byte))
    (hflat : chunks.flatten = List.replicate n LF) :
    chunkedReadAllLines (ReaderState.ofChunks chunks) = List.replicate n ([], true) := by
  rw [chunkedReadAllLines_equiv_refReadAllLines]
  have hst : (ReaderState.ofChunks chunks).stream = List.replicate n LF := by
    simp [ReaderState.ofChunks, ReaderState.stream, hflat]
  rw [hst]
  exact refReadAllLines_replicate_lf n

/--
  Theorem 9 (Lossless Byte-for-Byte Stream Roundtrip):
  Re-serializing all lines produced by `chunkedReadAllLines` recovers the exact original
  byte stream `st.stream` without dropping or mutating a single byte.
-/
theorem chunkedReadAllLines_lossless_roundtrip (st : ReaderState) :
    serializeLines (chunkedReadAllLines st) = st.stream := by
  rw [chunkedReadAllLines_equiv_refReadAllLines]
  exact refReadAllLines_reconstruct st.stream

/-! ## Part 5: Fail-Closed Negative-Control Theorems (Broken Reader Counterexamples) -/

/--
  Buggy Model A: Fixed-size single-buffer line reader (e.g. fixed 4096-byte stack buffer
  without dynamic growth). Truncates any line exceeding `cap` bytes.
-/
def buggyFixedBufReadLine (cap : Nat) (stream : List Byte) : LineResult :=
  (refReadLine (stream.take cap)).1

/-- Helper: `refReadLine` on any non-empty stream with no `LF` returns `.line xs false`. -/
theorem refReadLine_nonempty_no_lf (xs : List Byte) (hne : xs ≠ []) (hnolf : LF ∉ xs) :
    (refReadLine xs).1 = .line xs false := by
  cases xs with
  | nil => exact absurd rfl hne
  | cons b bs =>
    have hsp := refSplitLine_no_lf (b :: bs) hnolf
    simp only [refReadLine, hsp]

/--
  Generalized Fixed-Buffer Truncation Theorem:
  For any prefix length `n`, a fixed buffer of capacity `n + 2` truncates a valid
  `n + 4`-byte UTF-8 line (`n` ASCII `'a'` bytes + 4-byte emoji `U+1F600` + `LF`)
  mid-codepoint after `[0xF0, 0x9F]`, producing invalid UTF-8 (`isValidUtf8 = false`),
  whereas `chunkedReadLine` on `chunkBy (n + 2)` preserves the exact valid line.
-/
theorem buggy_fixed_buf_truncates_utf8_gen (n : Nat) :
    let cap : Nat := n + 2
    let emoji : List Byte := [0xF0, 0x9F, 0x98, 0x80]
    let fullLine : List Byte := List.replicate n 0x61 ++ emoji
    let stream : List Byte := fullLine ++ [LF]
    let truncLine : List Byte := List.replicate n 0x61 ++ [0xF0, 0x9F]
    isValidUtf8 fullLine = true ∧
    buggyFixedBufReadLine cap stream = .line truncLine false ∧
    isValidUtf8 truncLine = false ∧
    (chunkedReadLine (ReaderState.ofChunks (chunkBy cap (Nat.succ_pos _) stream))).1 =
      .line fullLine true ∧
    buggyFixedBufReadLine cap stream ≠
      (chunkedReadLine (ReaderState.ofChunks (chunkBy cap (Nat.succ_pos _) stream))).1 := by
  intro cap emoji fullLine stream truncLine
  have h4 : isValidUtf8_4 0xF0 0x9F 0x98 0x80 = true := by decide
  have h4_valid : isValidUtf8 emoji = true := isValidUtf8_of_valid4 h4
  have hfull_valid : isValidUtf8 fullLine = true :=
    (isValidUtf8_replicate_ascii_append (by decide : isAscii 0x61 = true) n emoji).trans h4_valid
  have htake : stream.take cap = truncLine := by
    have h1 : (List.replicate n (0x61 : Byte)).length = n := List.length_replicate
    have hstream : stream = List.replicate n 0x61 ++ [0xF0, 0x9F, 0x98, 0x80, LF] := by
      simp only [stream, fullLine, emoji, List.append_assoc, List.cons_append, List.nil_append]
    rw [hstream, List.take_append, h1]
    have htake_rep : (List.replicate n (0x61 : Byte)).take cap = List.replicate n 0x61 :=
      List.take_of_length_le (by rw [List.length_replicate]; omega)
    have hsub : cap - n = 2 := by omega
    rw [htake_rep, hsub]
    rfl
  have hnolf_trunc : LF ∉ truncLine := by
    intro hmem
    simp only [truncLine, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hrep | h1 | h2
    · exact lf_not_mem_replicate (by decide : (0x61 : Byte) ≠ LF) n hrep
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
  have hbug : buggyFixedBufReadLine cap stream = .line truncLine false := by
    unfold buggyFixedBufReadLine
    rw [htake]
    have hne : truncLine ≠ [] := by
      intro hempty
      have hlen : truncLine.length = n + 2 := by
        simp only [truncLine, List.length_append, List.length_replicate,
          List.length_cons, List.length_nil]
      rw [hempty] at hlen
      simp at hlen
    exact refReadLine_nonempty_no_lf truncLine hne hnolf_trunc
  have htrunc_invalid : isValidUtf8 truncLine = false := by
    have hinv : isValidUtf8 ([0xF0, 0x9F] : List Byte) = false := by decide
    exact (isValidUtf8_replicate_ascii_append (by decide : isAscii 0x61 = true) n
      [0xF0, 0x9F]).trans hinv
  have hnolf_full : LF ∉ fullLine := by
    intro hmem
    simp only [fullLine, emoji, List.mem_append, List.mem_cons, List.not_mem_nil, or_false] at hmem
    rcases hmem with hrep | h1 | h2 | h3 | h4'
    · exact lf_not_mem_replicate (by decide : (0x61 : Byte) ≠ LF) n hrep
    · exact absurd h1 (by decide)
    · exact absurd h2 (by decide)
    · exact absurd h3 (by decide)
    · exact absurd h4' (by decide)
  have hchunked :
      (chunkedReadLine (ReaderState.ofChunks (chunkBy cap (Nat.succ_pos _) stream))).1 =
        .line fullLine true := by
    have hflat : (chunkBy cap (Nat.succ_pos _) stream).flatten = fullLine ++ LF :: [] :=
      chunkBy_flatten cap (Nat.succ_pos _) stream
    exact (utf8_multibyte_preserved_across_arbitrary_split fullLine []
      (chunkBy cap (Nat.succ_pos _) stream) hfull_valid hnolf_full hflat).1
  refine ⟨hfull_valid, hbug, htrunc_invalid, hchunked, ?_⟩
  rw [hbug, hchunked]
  intro hc
  exact absurd (LineResult.line.inj hc).2 (by decide)

/--
  Theorem 10 (Negative Control 1 — Fixed 4096-Byte Buffer Corrupts Split Multi-Byte UTF-8):
  Instantiation at `CHUNK_CAP = 4096` (`n = 4094`): `buggyFixedBufReadLine 4096` truncates
  the 4-byte emoji `U+1F600 = F0 9F 98 80` mid-codepoint after `[0xF0, 0x9F]`, producing
  invalid UTF-8 (`isValidUtf8 = false`), whereas `chunkedReadLine` on `chunk4096` preserves
  the exact valid 4098-byte UTF-8 line.
-/
theorem buggy_fixed_4096_truncates_utf8_counterexample :
    let emoji : List Byte := [0xF0, 0x9F, 0x98, 0x80]
    let fullLine : List Byte := List.replicate 4094 0x61 ++ emoji
    let stream : List Byte := fullLine ++ [LF]
    let truncLine : List Byte := List.replicate 4094 0x61 ++ [0xF0, 0x9F]
    isValidUtf8 fullLine = true ∧
    buggyFixedBufReadLine CHUNK_CAP stream = .line truncLine false ∧
    isValidUtf8 truncLine = false ∧
    (chunkedReadLine (ReaderState.ofChunks (chunk4096 stream))).1 = .line fullLine true ∧
    buggyFixedBufReadLine CHUNK_CAP stream ≠
      (chunkedReadLine (ReaderState.ofChunks (chunk4096 stream))).1 :=
  buggy_fixed_buf_truncates_utf8_gen 4094

/--
  Buggy Model B: Bare-bytes line reader that returns `[]` both for EOF and for an empty line.
-/
def buggyReadLineBare (stream : List Byte) : List Byte :=
  (refSplitLine stream).1

/--
  Theorem 11 (Negative Control 2 — Bare-Bytes API Conflates Empty Line and EOF):
  `buggyReadLineBare` returns `[]` identically for `[]` (EOF) and `[LF]` (empty line),
  making them indistinguishable, whereas `chunkedReadLine` strictly distinguishes them.
-/
theorem buggy_empty_string_conflates_empty_line_and_eof :
    buggyReadLineBare [] = buggyReadLineBare [LF] ∧
    (chunkedReadLine (ReaderState.ofChunks [])).1 ≠
      (chunkedReadLine (ReaderState.ofChunks [[LF]])).1 := by
  constructor
  · decide
  · have h := empty_line_distinct_from_eof
      (ReaderState.ofChunks []) (ReaderState.ofChunks [[LF]]) []
      (by simp [ReaderState.ofChunks, ReaderState.stream])
      (by simp [ReaderState.ofChunks, ReaderState.stream])
    exact h.2.2.2

/--
  Buggy Model C: Naive chunked reader that validates UTF-8 independently on every raw
  4096-byte chunk before line assembly.
-/
def buggyPerChunkUtf8Valid (chunks : List (List Byte)) : Bool :=
  chunks.all isValidUtf8

/--
  Theorem 12 (Negative Control 3 — Per-Chunk UTF-8 Validation Falsely Rejects Valid Lines):
  When a valid 4-byte UTF-8 character straddles the 4096-byte boundary, both raw chunks
  fail `isValidUtf8` individually (`buggyPerChunkUtf8Valid = false`), even though the
  assembled line from `chunkedReadLine` is 100% valid UTF-8.
-/
theorem buggy_per_chunk_utf8_check_false_reject_counterexample :
    let c1 : List Byte := List.replicate 4094 0x61 ++ [0xF0, 0x9F]
    let c2 : List Byte := [0x98, 0x80, LF]
    let fullLine : List Byte := List.replicate 4094 0x61 ++ [0xF0, 0x9F, 0x98, 0x80]
    c1.length = CHUNK_CAP ∧
    isValidUtf8 c1 = false ∧
    isValidUtf8 c2 = false ∧
    buggyPerChunkUtf8Valid [c1, c2] = false ∧
    (chunkedReadLine (ReaderState.ofChunks [c1, c2])).1 = .line fullLine true ∧
    isValidUtf8 fullLine = true := by
  intro c1 c2 fullLine
  have h4 : isValidUtf8_4 0xF0 0x9F 0x98 0x80 = true := by decide
  have hgood := utf8_4byte_split_at_4096_preserved 0xF0 0x9F 0x98 0x80 h4
  have hc1_inv : isValidUtf8 c1 = false := by
    have hinv : isValidUtf8 ([0xF0, 0x9F] : List Byte) = false := by decide
    exact (isValidUtf8_replicate_ascii_append (by decide : isAscii 0x61 = true) 4094
      [0xF0, 0x9F]).trans hinv
  have hc2_inv : isValidUtf8 c2 = false := by decide
  have hbug : buggyPerChunkUtf8Valid [c1, c2] = false := by
    simp only [buggyPerChunkUtf8Valid, List.all_cons, List.all_nil, hc1_inv, hc2_inv,
      Bool.and_self, Bool.and_true]
  exact ⟨hgood.1, hc1_inv, hc2_inv, hbug, hgood.2.2, hgood.2.1⟩

end CodexT9UnboundedUtf8LineIoSound

/-! ## Part 6: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/--
info: 'CodexT9UnboundedUtf8LineIoSound.chunkedScan_equiv_refSplitLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.chunkedScan_equiv_refSplitLine

/--
info: 'CodexT9UnboundedUtf8LineIoSound.chunkedReadLine_equiv_refReadLine' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.chunkedReadLine_equiv_refReadLine

/--
info: 'CodexT9UnboundedUtf8LineIoSound.chunkedReadLine_chunk_invariance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.chunkedReadLine_chunk_invariance

/--
info: 'CodexT9UnboundedUtf8LineIoSound.chunkedReadAllLines_4096_exact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.chunkedReadAllLines_4096_exact

/--
info: 'CodexT9UnboundedUtf8LineIoSound.utf8_multibyte_preserved_across_arbitrary_split' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.utf8_multibyte_preserved_across_arbitrary_split

/--
info: 'CodexT9UnboundedUtf8LineIoSound.utf8_4byte_split_at_4096_preserved' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.utf8_4byte_split_at_4096_preserved

/--
info: 'CodexT9UnboundedUtf8LineIoSound.empty_line_distinct_from_eof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.empty_line_distinct_from_eof

/--
info: 'CodexT9UnboundedUtf8LineIoSound.trailing_nonempty_line_without_newline_then_eof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.trailing_nonempty_line_without_newline_then_eof

/--
info: 'CodexT9UnboundedUtf8LineIoSound.consecutive_empty_lines_counted_exactly' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.consecutive_empty_lines_counted_exactly

/--
info: 'CodexT9UnboundedUtf8LineIoSound.chunkedReadAllLines_lossless_roundtrip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.chunkedReadAllLines_lossless_roundtrip

/--
info: 'CodexT9UnboundedUtf8LineIoSound.buggy_fixed_4096_truncates_utf8_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.buggy_fixed_4096_truncates_utf8_counterexample

/--
info: 'CodexT9UnboundedUtf8LineIoSound.buggy_empty_string_conflates_empty_line_and_eof' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.buggy_empty_string_conflates_empty_line_and_eof

/--
info: 'CodexT9UnboundedUtf8LineIoSound.buggy_per_chunk_utf8_check_false_reject_counterexample' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms CodexT9UnboundedUtf8LineIoSound.buggy_per_chunk_utf8_check_false_reject_counterexample
