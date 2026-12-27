/-!
# POSIX `wc` Byte-Count & Newline-Count Additivity over Byte Lists

Standalone zero-trust Lean 4 formalization (`Init` only, no Mathlib, zero custom
axioms) of `wc -c` (byte count) and `wc -l` (ASCII LF `0x0A` newline count) over
arbitrary byte lists `List UInt8`:

1. **Core additivity**:
   - `bytes (a ++ b) = bytes a + bytes b`
   - `lines (a ++ b) = lines a + lines b`
   - Combined monoid homomorphism: `wc (a ++ b) = WcCounts.add (wc a) (wc b)`
     into the commutative monoid `(WcCounts, WcCounts.zero, WcCounts.add)`.
2. **Equivalences & structural invariants**:
   - `lines xs = xs.count LF` and `lines xs = (xs.filter isNewline).length`
   - `lines xs ≤ bytes xs`, with exact characterizations of `lines xs = bytes xs`
     and `lines xs = 0`
   - Order invariance: `bytes xs.reverse = bytes xs` and `lines xs.reverse = lines xs`
3. **Streaming, chunked, and parallel reduction soundness**:
   - Tail-recursive streaming accumulator `wcFoldl` equals `wc`
   - Arbitrary index split: `wc (xs.take k) + wc (xs.drop k) = wc xs`
   - Multi-chunk flattening: `wc chunks.flatten = wcChunks chunks`
   - Arbitrary binary reduction tree: `wc t.flatten = wcTree t`
4. **Negative / necessity controls**:
   - Trailing-unterminated-line ("logical line") counting violates additivity
   - CRLF (`0x0D 0x0A`) boundary-crossing counting violates additivity
   - ASCII word counting (`wc -w`) violates naive additivity across chunk boundaries
-/

namespace W103WcLineByteAdditive

/-! ## 1. Core Definitions -/

/-- ASCII Line Feed (`'\n'`, `0x0A`). -/
def LF : UInt8 := 0x0A

/-- ASCII Carriage Return (`'\r'`, `0x0D`). -/
def CR : UInt8 := 0x0D

/-- Predicate testing whether a byte is an ASCII newline (`0x0A`). -/
def isNewline (b : UInt8) : Bool := b == LF

/-- Byte count (`wc -c`) of a byte list. -/
def bytes (xs : List UInt8) : Nat := xs.length

/-- Newline count (`wc -l`) of a byte list: total occurrences of `0x0A`. -/
def lines : List UInt8 → Nat
  | [] => 0
  | b :: bs => (if isNewline b then 1 else 0) + lines bs

/-- Combined `(bytes, lines)` summary produced by `wc -cl`. -/
structure WcCounts where
  byteCount : Nat
  lineCount : Nat
  deriving DecidableEq, Repr

/-- Identity element of `WcCounts` (empty byte stream). -/
def WcCounts.zero : WcCounts := { byteCount := 0, lineCount := 0 }

/-- Componentwise addition of two `WcCounts` summaries. -/
def WcCounts.add (c1 c2 : WcCounts) : WcCounts :=
  { byteCount := c1.byteCount + c2.byteCount
  , lineCount := c1.lineCount + c2.lineCount }

/-- Combined `wc` specification mapping a byte list to its `(bytes, lines)` pair. -/
def wc (xs : List UInt8) : WcCounts :=
  { byteCount := bytes xs, lineCount := lines xs }

/-! ## 2. Basic Lemmas & Core Additivity Theorems -/

theorem bytes_nil : bytes [] = 0 := rfl

theorem bytes_singleton (b : UInt8) : bytes [b] = 1 := rfl

theorem bytes_cons (b : UInt8) (bs : List UInt8) :
    bytes (b :: bs) = 1 + bytes bs := by
  simp only [bytes, List.length_cons]
  omega

/-- **Main Theorem 1 (Byte Additivity)**: `bytes (a ++ b) = bytes a + bytes b`. -/
theorem bytes_append (a b : List UInt8) :
    bytes (a ++ b) = bytes a + bytes b := by
  simp only [bytes, List.length_append]

theorem lines_nil : lines [] = 0 := rfl

theorem lines_cons (b : UInt8) (bs : List UInt8) :
    lines (b :: bs) = (if isNewline b then 1 else 0) + lines bs := rfl

theorem lines_singleton (b : UInt8) :
    lines [b] = if isNewline b then 1 else 0 := by
  simp only [lines, Nat.add_zero]

theorem lines_singleton_lf : lines [LF] = 1 := rfl

theorem lines_singleton_ne {b : UInt8} (h : b ≠ LF) : lines [b] = 0 := by
  simp only [lines_singleton, isNewline]
  have hbeq : (b == LF) = false := beq_eq_false_iff_ne.mpr h
  simp [hbeq]

/-- **Main Theorem 2 (Newline Additivity)**: `lines (a ++ b) = lines a + lines b`. -/
theorem lines_append (a b : List UInt8) :
    lines (a ++ b) = lines a + lines b := by
  induction a with
  | nil =>
      simp only [List.nil_append, lines_nil, Nat.zero_add]
  | cons x xs ih =>
      simp only [List.cons_append, lines_cons, ih, Nat.add_assoc]

/-! ## 3. Commutative Monoid Structure & Combined Homomorphism -/

theorem WcCounts.add_zero (c : WcCounts) : WcCounts.add c WcCounts.zero = c := by
  cases c
  simp only [WcCounts.add, WcCounts.zero, Nat.add_zero]

theorem WcCounts.zero_add (c : WcCounts) : WcCounts.add WcCounts.zero c = c := by
  cases c
  simp only [WcCounts.add, WcCounts.zero, Nat.zero_add]

theorem WcCounts.add_assoc (c1 c2 c3 : WcCounts) :
    WcCounts.add (WcCounts.add c1 c2) c3 = WcCounts.add c1 (WcCounts.add c2 c3) := by
  cases c1; cases c2; cases c3
  simp only [WcCounts.add, Nat.add_assoc]

theorem WcCounts.add_comm (c1 c2 : WcCounts) :
    WcCounts.add c1 c2 = WcCounts.add c2 c1 := by
  cases c1; cases c2
  simp only [WcCounts.add, Nat.add_comm]

theorem wc_nil : wc [] = WcCounts.zero := rfl

/-- `wc` is a monoid homomorphism from `(List UInt8, [], ++)` to `(WcCounts, zero, add)`. -/
theorem wc_append (a b : List UInt8) :
    wc (a ++ b) = WcCounts.add (wc a) (wc b) := by
  simp only [wc, WcCounts.add, bytes_append, lines_append]

/-! ## 4. Alternative Characterizations & Structural Invariants -/

/-- `lines xs` equals the length of `xs.filter isNewline`. -/
theorem lines_eq_length_filter (xs : List UInt8) :
    lines xs = (xs.filter isNewline).length := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      simp only [lines_cons, List.filter_cons, ih]
      cases isNewline x with
      | true => simp [Nat.add_comm]
      | false => simp

/-- `lines xs` equals `xs.count LF`. -/
theorem lines_eq_count_lf (xs : List UInt8) :
    lines xs = xs.count LF := by
  induction xs with
  | nil => simp [lines]
  | cons x xs ih =>
      simp only [lines_cons, List.count_cons, isNewline, ih]
      exact Nat.add_comm _ _

/-- Fundamental bound: newline count never exceeds byte count. -/
theorem lines_le_bytes (xs : List UInt8) : lines xs ≤ bytes xs := by
  induction xs with
  | nil => exact Nat.le_refl 0
  | cons x xs ih =>
      rw [lines_cons, bytes_cons]
      cases isNewline x <;> simp <;> omega

/-- `lines xs = bytes xs` iff every byte in `xs` is `LF`. -/
theorem lines_eq_bytes_iff (xs : List UInt8) :
    lines xs = bytes xs ↔ ∀ b ∈ xs, b = LF := by
  induction xs with
  | nil =>
      simp [lines, bytes]
  | cons x xs ih =>
      constructor
      · intro h b hb
        rw [lines_cons, bytes_cons] at h
        have hle := lines_le_bytes xs
        cases hnl : isNewline x with
        | false =>
            rw [hnl] at h
            simp at h
            omega
        | true =>
            rw [hnl] at h
            simp at h
            have hxs : lines xs = bytes xs := by omega
            have hx : x = LF := beq_iff_eq.mp hnl
            cases List.mem_cons.mp hb with
            | inl hbx => rw [hbx, hx]
            | inr hbxs => exact ih.mp hxs b hbxs
      · intro hall
        rw [lines_cons, bytes_cons]
        have hx : x = LF := hall x (List.mem_cons_self)
        have hxs : ∀ b ∈ xs, b = LF := fun b hb => hall b (List.mem_cons_of_mem x hb)
        rw [ih.mpr hxs, hx]
        rfl

/-- `lines xs = 0` iff no byte in `xs` is `LF`. -/
theorem lines_eq_zero_iff (xs : List UInt8) :
    lines xs = 0 ↔ ∀ b ∈ xs, b ≠ LF := by
  induction xs with
  | nil =>
      simp [lines]
  | cons x xs ih =>
      constructor
      · intro h b hb
        rw [lines_cons] at h
        cases hnl : isNewline x with
        | true =>
            rw [hnl] at h
            simp at h
        | false =>
            rw [hnl] at h
            simp at h
            have hx : x ≠ LF := beq_eq_false_iff_ne.mp hnl
            cases List.mem_cons.mp hb with
            | inl hbx => rw [hbx]; exact hx
            | inr hbxs => exact ih.mp h b hbxs
      · intro hall
        rw [lines_cons]
        have hx : x ≠ LF := hall x List.mem_cons_self
        have hxs : ∀ b ∈ xs, b ≠ LF := fun b hb => hall b (List.mem_cons_of_mem x hb)
        have hnl : isNewline x = false := beq_eq_false_iff_ne.mpr hx
        rw [hnl, ih.mpr hxs]
        rfl

/-- Reversing a byte buffer preserves `bytes`. -/
theorem bytes_reverse (xs : List UInt8) : bytes xs.reverse = bytes xs := by
  simp only [bytes, List.length_reverse]

/-- Reversing a byte buffer preserves `lines`. -/
theorem lines_reverse (xs : List UInt8) : lines xs.reverse = lines xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      rw [List.reverse_cons, lines_append, ih, lines_singleton, lines_cons, Nat.add_comm]

/-- Reversing a byte buffer preserves `wc`. -/
theorem wc_reverse (xs : List UInt8) : wc xs.reverse = wc xs := by
  simp only [wc, bytes_reverse, lines_reverse]

/-! ## 5. Streaming, Chunked, and Parallel Tree Reduction Soundness -/

/-- Single-byte streaming update step for a buffered `wc` loop. -/
def wcStep (acc : WcCounts) (b : UInt8) : WcCounts :=
  { byteCount := acc.byteCount + 1
  , lineCount := acc.lineCount + (if isNewline b then 1 else 0) }

/-- Tail-recursive streaming scanner over a byte buffer. -/
def wcFoldl (acc : WcCounts) : List UInt8 → WcCounts
  | [] => acc
  | b :: bs => wcFoldl (wcStep acc b) bs

/-- Streaming accumulation invariant: `wcFoldl acc xs = acc + wc xs`. -/
theorem wcFoldl_eq (acc : WcCounts) (xs : List UInt8) :
    wcFoldl acc xs = WcCounts.add acc (wc xs) := by
  induction xs generalizing acc with
  | nil =>
      simp only [wcFoldl, wc_nil, WcCounts.add_zero]
  | cons x xs ih =>
      simp only [wcFoldl, ih]
      cases acc with
      | mk bc lc =>
          simp only [wcStep, wc, WcCounts.add, bytes_cons, lines_cons]
          congr 1 <;> omega

/-- Starting from `WcCounts.zero`, the streaming scanner is exact. -/
theorem wcFoldl_zero (xs : List UInt8) :
    wcFoldl WcCounts.zero xs = wc xs := by
  rw [wcFoldl_eq, WcCounts.zero_add]

/-- Arbitrary split soundness: splitting a buffer at any byte offset `k` preserves `bytes`. -/
theorem bytes_take_add_drop (k : Nat) (xs : List UInt8) :
    bytes (xs.take k) + bytes (xs.drop k) = bytes xs := by
  rw [← bytes_append, List.take_append_drop]

/-- Arbitrary split soundness: splitting a buffer at any byte offset `k` preserves `lines`. -/
theorem lines_take_add_drop (k : Nat) (xs : List UInt8) :
    lines (xs.take k) + lines (xs.drop k) = lines xs := by
  rw [← lines_append, List.take_append_drop]

/-- Arbitrary split soundness for combined `wc`. -/
theorem wc_take_add_drop (k : Nat) (xs : List UInt8) :
    WcCounts.add (wc (xs.take k)) (wc (xs.drop k)) = wc xs := by
  rw [← wc_append, List.take_append_drop]

/-- Sum a list of natural numbers. -/
def sumNat : List Nat → Nat
  | [] => 0
  | n :: ns => n + sumNat ns

/-- Multi-chunk reduction summing per-chunk `wc` summaries. -/
def wcChunks : List (List UInt8) → WcCounts
  | [] => WcCounts.zero
  | c :: cs => WcCounts.add (wc c) (wcChunks cs)

/-- Multi-chunk byte additivity over arbitrary buffer chunkings. -/
theorem bytes_flatten (chunks : List (List UInt8)) :
    bytes chunks.flatten = sumNat (chunks.map bytes) := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.flatten_cons, List.map_cons, sumNat, bytes_append, ih]

/-- Multi-chunk newline additivity over arbitrary buffer chunkings. -/
theorem lines_flatten (chunks : List (List UInt8)) :
    lines chunks.flatten = sumNat (chunks.map lines) := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.flatten_cons, List.map_cons, sumNat, lines_append, ih]

/-- Multi-chunk combined `wc` soundness: chunked `read()` equals whole-file `wc`. -/
theorem wc_flatten (chunks : List (List UInt8)) :
    wc chunks.flatten = wcChunks chunks := by
  induction chunks with
  | nil => rfl
  | cons c cs ih =>
      simp only [List.flatten_cons, wcChunks, wc_append, ih]

/-- Binary work-stealing reduction tree over byte chunks. -/
inductive ByteTree where
  | leaf (xs : List UInt8)
  | node (left right : ByteTree)

/-- Flatten a binary chunk tree in left-to-right order. -/
def ByteTree.flatten : ByteTree → List UInt8
  | .leaf xs => xs
  | .node l r => l.flatten ++ r.flatten

/-- Parallel tree reduction computing `wc` at leaves and combining with `WcCounts.add`. -/
def wcTree : ByteTree → WcCounts
  | .leaf xs => wc xs
  | .node l r => WcCounts.add (wcTree l) (wcTree r)

/-- Parallel tree reduction is bit-exact with sequential `wc` regardless of tree shape. -/
theorem wcTree_sound (t : ByteTree) :
    wc t.flatten = wcTree t := by
  induction t with
  | leaf xs => rfl
  | node l r ihl ihr =>
      simp only [ByteTree.flatten, wcTree, wc_append, ihl, ihr]

/-! ## 6. Negative / Necessity Controls -/

/-- Alternative "logical line" counter that counts a non-empty trailing unterminated
    line as an extra line (editor semantics rather than POSIX `wc -l`). -/
def logicalLines (xs : List UInt8) : Nat :=
  if xs.isEmpty then 0
  else lines xs + (if xs.getLast? == some LF then 0 else 1)

/-- **Negative Control 1**: Editor-style `logicalLines` is NOT additive across
    concatenation, proving why POSIX `wc -l` counts `0x0A` delimiters. -/
theorem logicalLines_not_additive :
    ∃ a b : List UInt8, logicalLines (a ++ b) ≠ logicalLines a + logicalLines b :=
  ⟨[0x61], [0x62], by decide⟩

/-- Alternative CRLF (`0x0D 0x0A`) pair counter. -/
def crlfCount : List UInt8 → Nat
  | [] => 0
  | [_] => 0
  | b1 :: b2 :: rest =>
      if b1 == CR && b2 == LF then 1 + crlfCount rest
      else crlfCount (b2 :: rest)

/-- **Negative Control 2**: Multi-byte `CRLF` line-ending counting is NOT additive
    when a chunk boundary splits `0x0D` from `0x0A`. -/
theorem crlfCount_not_additive :
    ∃ a b : List UInt8, crlfCount (a ++ b) ≠ crlfCount a + crlfCount b :=
  ⟨[CR], [LF], by decide⟩

/-- ASCII whitespace predicate (`' '`, `'\t'`, `'\n'`, `'\r'`). -/
def isAsciiSpace (b : UInt8) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0D

/-- Word-count state machine (`wc -w`) tracking whether the scanner is inside a word. -/
def countWordsAux (inWord : Bool) : List UInt8 → Nat
  | [] => 0
  | b :: bs =>
      if isAsciiSpace b then countWordsAux false bs
      else (if inWord then 0 else 1) + countWordsAux true bs

/-- ASCII word count (`wc -w`). -/
def words (xs : List UInt8) : Nat := countWordsAux false xs

/-- **Negative Control 3**: Word count (`wc -w`) is NOT purely additive over
    concatenation without carrying boundary state (`a = "a"`, `b = "b"`). -/
theorem words_not_additive :
    ∃ a b : List UInt8, words (a ++ b) ≠ words a + words b :=
  ⟨[0x61], [0x62], by decide⟩

/-! ## 7. Executable Sanity Checks -/

private example : bytes [] = 0 ∧ lines [] = 0 := ⟨rfl, rfl⟩
private example : bytes [0x68, 0x69, LF, 0x21, LF] = 5 := rfl
private example : lines [0x68, 0x69, LF, 0x21, LF] = 2 := rfl
private example :
    wcFoldl WcCounts.zero [0x61, LF, 0x62, 0x63, LF] =
    wcChunks [[0x61, LF], [0x62], [0x63, LF]] := rfl

end W103WcLineByteAdditive
