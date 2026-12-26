/-
  Wave 69 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/ZediReplMultiLineEditorCursorSound.lean

  Formalizes the `zedi` multi-line UTF-8 REPL editor (`zed/selfhost/zedc_full/repl_editor.zed`
  and `zed/selfhost/zedc_full/repl_editor_ops.zed`):
    1. UTF-8 lead-byte offset table (`utf8CpOffsets`) and total bounds-safe byte slicing
       (`cpSliceOffs_total_safe`) proving zero out-of-bounds slices for arbitrary indices.
    2. Multi-line buffer line-start index (`lineStarts`), flat-position mapping (`toFlatPos` /
       `fromFlatPos`), step law (`lineStarts_succ`), and exact cursor round-trip bijection.
    3. Multi-line cursor motion (`moveLeft`, `moveRight`, `moveUp`, `moveDown`) preserving the
       cursor bounds invariant (`EditorState.wf`) and sticky `preferredCol` across short lines.
    4. GNU Readline `Ctrl-T` codepoint/grapheme transposition (`transposeChar`) including the
       end-of-line case (`ab|` -> `ba|`), proving total slice safety, length preservation, and
       arbitrary-trace invariant preservation (`runOps_wf_and_safe`).
    5. Five negative-control counterexample theorems proving every precondition and guard is
       mandatory.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/ZediReplMultiLineEditorCursorSound.lean
-/

namespace ZedVerify.ZediReplMultiLineEditorCursorSound

/-! ## Section 1: UTF-8 Codepoint Offset Table & Total Bounds-Safe Slicing -/

/-- A UTF-8 byte is a codepoint lead byte iff `b < 128 || b ≥ 192` (non-continuation). -/
def isLeadByte (b : Nat) : Bool :=
  decide (b < 128) || decide (192 ≤ b)

/-- Count UTF-8 codepoints in a byte sequence (matches `utf8_cp_len`). -/
def utf8CpLen : List Nat → Nat
  | [] => 0
  | b :: bs => (if isLeadByte b then 1 else 0) + utf8CpLen bs

/-- Collect byte offsets of every codepoint boundary plus terminal `idx` (matches `utf8_cp_offsets`). -/
def utf8CpOffsetsAux : List Nat → Nat → List Nat
  | [], idx => [idx]
  | b :: bs, idx =>
    if isLeadByte b then idx :: utf8CpOffsetsAux bs (idx + 1)
    else utf8CpOffsetsAux bs (idx + 1)

def utf8CpOffsets (bs : List Nat) : List Nat :=
  utf8CpOffsetsAux bs 0

/-- Checked slice `[lo, hi)` of any list; returns `none` on any out-of-bounds request. -/
def checkedSlice {α : Type} (xs : List α) (lo hi : Nat) : Option (List α) :=
  if lo ≤ hi ∧ hi ≤ xs.length then some ((xs.drop lo).take (hi - lo)) else none

/-- Strictly increasing list predicate. -/
def StrictlyInc : List Nat → Prop
  | [] => True
  | [_] => True
  | x :: y :: rest => x < y ∧ StrictlyInc (y :: rest)

theorem utf8CpOffsetsAux_length (bs : List Nat) (idx : Nat) :
    (utf8CpOffsetsAux bs idx).length = utf8CpLen bs + 1 := by
  induction bs generalizing idx with
  | nil => simp [utf8CpOffsetsAux, utf8CpLen]
  | cons b bs ih =>
    simp only [utf8CpOffsetsAux, utf8CpLen]
    cases isLeadByte b <;> simp [ih] <;> omega

theorem utf8CpOffsets_length (bs : List Nat) :
    (utf8CpOffsets bs).length = utf8CpLen bs + 1 :=
  utf8CpOffsetsAux_length bs 0

theorem utf8CpOffsetsAux_bounds (bs : List Nat) (idx : Nat) :
    ∀ x ∈ utf8CpOffsetsAux bs idx, idx ≤ x ∧ x ≤ idx + bs.length := by
  induction bs generalizing idx with
  | nil => intro x hx; simp [utf8CpOffsetsAux] at hx; omega
  | cons b bs ih =>
    intro x hx
    simp only [utf8CpOffsetsAux] at hx
    cases h : isLeadByte b
    · rw [h] at hx; simp only [Bool.false_eq_true, ↓reduceIte] at hx
      have ⟨h1, h2⟩ := ih (idx + 1) x hx; simp only [List.length_cons]; omega
    · rw [h] at hx; simp only [↓reduceIte, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · simp only [List.length_cons]; omega
      · have ⟨h1, h2⟩ := ih (idx + 1) x hx'; simp only [List.length_cons]; omega

theorem utf8CpOffsets_bounds (bs : List Nat) :
    ∀ x ∈ utf8CpOffsets bs, x ≤ bs.length := by
  intro x hx
  have ⟨_, h2⟩ := utf8CpOffsetsAux_bounds bs 0 x hx
  omega

theorem utf8CpOffsetsAux_head_ge (bs : List Nat) (idx : Nat) :
    ∃ h rest, utf8CpOffsetsAux bs idx = h :: rest ∧ idx ≤ h := by
  induction bs generalizing idx with
  | nil => exact ⟨idx, [], rfl, Nat.le_refl idx⟩
  | cons b bs ih =>
    simp only [utf8CpOffsetsAux]
    cases isLeadByte b
    · simp only [Bool.false_eq_true, ↓reduceIte]
      obtain ⟨h, rest, heq, hge⟩ := ih (idx + 1)
      exact ⟨h, rest, heq, by omega⟩
    · simp only [↓reduceIte]
      exact ⟨idx, utf8CpOffsetsAux bs (idx + 1), rfl, Nat.le_refl idx⟩

theorem utf8CpOffsetsAux_strictInc (bs : List Nat) (idx : Nat) :
    StrictlyInc (utf8CpOffsetsAux bs idx) := by
  induction bs generalizing idx with
  | nil => simp [utf8CpOffsetsAux, StrictlyInc]
  | cons b bs ih =>
    simp only [utf8CpOffsetsAux]
    cases isLeadByte b
    · simp only [Bool.false_eq_true, ↓reduceIte]; exact ih (idx + 1)
    · simp only [↓reduceIte]
      obtain ⟨h, rest, heq, hge⟩ := utf8CpOffsetsAux_head_ge bs (idx + 1)
      have hinc := ih (idx + 1)
      rw [heq] at hinc ⊢
      exact ⟨by omega, hinc⟩

theorem strictlyInc_getElem_le {xs : List Nat} (hinc : StrictlyInc xs)
    {i j : Nat} (hi : i < xs.length) (hj : j < xs.length) (hij : i ≤ j) :
    xs[i] ≤ xs[j] := by
  induction xs generalizing i j with
  | nil => simp at hi
  | cons x rest ih =>
    cases rest with
    | nil =>
      have hi0 : i = 0 := by simp at hi; omega
      have hj0 : j = 0 := by simp at hj; omega
      subst hi0; subst hj0; exact Nat.le_refl x
    | cons y ys =>
      obtain ⟨hxy, hrest⟩ := hinc
      cases i with
      | zero =>
        cases j with
        | zero => exact Nat.le_refl x
        | succ j' =>
          have hj' : j' < (y :: ys).length := by simp at hj ⊢; omega
          have hle := ih hrest (by simp : 0 < (y :: ys).length) hj' (Nat.zero_le j')
          simp only [List.getElem_cons_zero, List.getElem_cons_succ] at hle ⊢; omega
      | succ i' =>
        cases j with
        | zero => omega
        | succ j' =>
          have hi' : i' < (y :: ys).length := by simp at hi ⊢; omega
          have hj' : j' < (y :: ys).length := by simp at hj ⊢; omega
          simpa only [List.getElem_cons_succ] using ih hrest hi' hj' (by omega)

/-- Codepoint-indexed slice using precomputed UTF-8 offset table (matches `cp_slice_offs`). -/
def cpSliceOffs (bs : List Nat) (offs : List Nat) (lo hi : Nat) : Option (List Nat) :=
  let n := offs.length - 1
  let a := min lo n
  let b := min (max a hi) n
  match offs[a]?, offs[b]? with
  | some loB, some hiB => checkedSlice bs loB hiB
  | _, _ => none

/-- Total UTF-8 Slice Safety: for any byte buffer and any `(lo, hi)` codepoint indices,
    `cpSliceOffs` never produces an out-of-bounds byte slice. -/
theorem cpSliceOffs_total_safe (bs : List Nat) (lo hi : Nat) :
    ∃ out, cpSliceOffs bs (utf8CpOffsets bs) lo hi = some out := by
  unfold cpSliceOffs
  dsimp only
  have hlen : (utf8CpOffsets bs).length = utf8CpLen bs + 1 := utf8CpOffsets_length bs
  have ha : min lo ((utf8CpOffsets bs).length - 1) < (utf8CpOffsets bs).length := by omega
  have hb : min (max (min lo ((utf8CpOffsets bs).length - 1)) hi)
      ((utf8CpOffsets bs).length - 1) < (utf8CpOffsets bs).length := by omega
  have hab : min lo ((utf8CpOffsets bs).length - 1) ≤
      min (max (min lo ((utf8CpOffsets bs).length - 1)) hi)
        ((utf8CpOffsets bs).length - 1) := by omega
  rw [List.getElem?_eq_getElem ha, List.getElem?_eq_getElem hb]
  have hinc : StrictlyInc (utf8CpOffsets bs) := utf8CpOffsetsAux_strictInc bs 0
  have hle := strictlyInc_getElem_le hinc ha hb hab
  have hbound := utf8CpOffsets_bounds bs _ (List.getElem_mem hb)
  unfold checkedSlice
  dsimp only
  simp only [hle, hbound, and_self, ↓reduceIte]
  exact ⟨_, rfl⟩

/-! ## Section 2: Multi-Line Buffer, Line-Start Index & Flat-Position Bijection -/

/-- Abstract Unicode codepoint / grapheme unit stored on a line. -/
abbrev Cp := Nat

/-- Multi-line buffer: a non-empty list of codepoint lines. -/
abbrev LineBuf := List (List Cp)

/-- Line-start flat codepoint index table (counting 1 `\n` separator between adjacent lines). -/
def lineStartsAux : LineBuf → Nat → List Nat
  | [], _ => []
  | l :: rest, acc => acc :: lineStartsAux rest (acc + l.length + 1)

def lineStarts (lines : LineBuf) : List Nat :=
  lineStartsAux lines 0

/-- Total flat codepoint length of `lines` joined by `\n`. -/
def flatLen : LineBuf → Nat
  | [] => 0
  | [l] => l.length
  | l :: rest => l.length + 1 + flatLen rest

/-- Map `(row, col)` to flat codepoint offset using `lineStarts` (matches `ed_to_flat`). -/
def toFlatPos (lines : LineBuf) (row col : Nat) : Nat :=
  (lineStarts lines).getD row 0 + col

/-- Map flat codepoint offset back to `(row, col)` (matches `ed_from_flat`). -/
def fromFlatPosAux : LineBuf → Nat → Nat → Nat × Nat
  | [], r, _ => (r, 0)
  | [l], r, rem => (r, min rem l.length)
  | l :: rest, r, rem =>
    if rem ≤ l.length then (r, rem)
    else fromFlatPosAux rest (r + 1) (rem - (l.length + 1))

def fromFlatPos (lines : LineBuf) (pos : Nat) : Nat × Nat :=
  fromFlatPosAux lines 0 pos

theorem lineStartsAux_cons (l : List Cp) (rest : LineBuf) (acc : Nat) :
    lineStartsAux (l :: rest) acc = acc :: lineStartsAux rest (acc + l.length + 1) := rfl

theorem lineStartsAux_length (lines : LineBuf) (acc : Nat) :
    (lineStartsAux lines acc).length = lines.length := by
  induction lines generalizing acc with
  | nil => rfl
  | cons l rest ih => simp [lineStartsAux, ih]

theorem lineStarts_length (lines : LineBuf) :
    (lineStarts lines).length = lines.length :=
  lineStartsAux_length lines 0

theorem lineStartsAux_getD_add (lines : LineBuf) (acc row : Nat) (hrow : row < lines.length) :
    (lineStartsAux lines acc).getD row 0 = acc + (lineStartsAux lines 0).getD row 0 := by
  induction lines generalizing acc row with
  | nil => simp at hrow
  | cons l rest ih =>
    cases row with
    | zero => simp [lineStartsAux]
    | succ r' =>
      have hr' : r' < rest.length := by simp at hrow; omega
      rw [lineStartsAux_cons, lineStartsAux_cons]
      simp only [List.getD_cons_succ]
      rw [ih (acc + l.length + 1) r' hr', ih (0 + l.length + 1) r' hr']; omega

theorem lineStarts_succ (lines : LineBuf) (row : Nat) (hlt : row + 1 < lines.length) :
    (lineStarts lines).getD (row + 1) 0 =
      (lineStarts lines).getD row 0 + (lines.getD row []).length + 1 := by
  unfold lineStarts
  induction lines generalizing row with
  | nil => simp at hlt
  | cons l rest ih =>
    cases row with
    | zero =>
      cases rest with
      | nil => simp at hlt
      | cons l2 rest2 =>
        rw [lineStartsAux_cons, lineStartsAux_cons]
        simp only [List.getD_cons_zero, List.getD_cons_succ]
    | succ r' =>
      have hlt' : r' + 1 < rest.length := by simp at hlt; omega
      have hrow' : r' < rest.length := by omega
      rw [lineStartsAux_cons]
      simp only [List.getD_cons_succ]
      rw [lineStartsAux_getD_add rest (0 + l.length + 1) (r' + 1) hlt']
      rw [lineStartsAux_getD_add rest (0 + l.length + 1) r' hrow']
      have hrec := ih r' hlt'; omega

theorem toFlatPos_le_flatLen (lines : LineBuf) (row col : Nat)
    (hrow : row < lines.length) (hcol : col ≤ (lines.getD row []).length) :
    toFlatPos lines row col ≤ flatLen lines := by
  unfold toFlatPos lineStarts
  induction lines generalizing row with
  | nil => simp at hrow
  | cons l rest ih =>
    cases rest with
    | nil =>
      have hr0 : row = 0 := by simp at hrow; omega
      subst hr0; simp only [lineStartsAux, flatLen, List.getD_cons_zero] at hcol ⊢; omega
    | cons l2 rest2 =>
      cases row with
      | zero => simp only [lineStartsAux, flatLen, List.getD_cons_zero] at hcol ⊢; omega
      | succ r' =>
        have hr' : r' < (l2 :: rest2).length := by simp at hrow ⊢; omega
        have hcol' : col ≤ ((l2 :: rest2).getD r' []).length := by
          simpa only [List.getD_cons_succ] using hcol
        rw [lineStartsAux_cons]
        simp only [List.getD_cons_succ, flatLen]
        rw [lineStartsAux_getD_add (l2 :: rest2) (0 + l.length + 1) r' hr']
        have hrec := ih r' hr' hcol'; omega

theorem fromFlatPosAux_bounds (lines : LineBuf) (r0 pos : Nat) (hne : lines.length > 0) :
    let rc := fromFlatPosAux lines r0 pos
    r0 ≤ rc.1 ∧ rc.1 < r0 + lines.length ∧
    rc.2 ≤ (lines.getD (rc.1 - r0) []).length := by
  induction lines generalizing r0 pos with
  | nil => simp at hne
  | cons l rest ih =>
    cases rest with
    | nil =>
      simp only [fromFlatPosAux, List.length_cons, List.length_nil, Nat.sub_self,
        List.getD_cons_zero]; omega
    | cons l2 rest2 =>
      simp only [fromFlatPosAux]
      split
      · simp only [Nat.sub_self, List.getD_cons_zero, List.length_cons]; omega
      · have hrec := ih (r0 + 1) (pos - (l.length + 1)) (by simp)
        dsimp only at hrec ⊢
        have hsub : (fromFlatPosAux (l2 :: rest2) (r0 + 1) (pos - (l.length + 1))).1 - r0 =
            ((fromFlatPosAux (l2 :: rest2) (r0 + 1) (pos - (l.length + 1))).1 - (r0 + 1)) + 1 := by
          omega
        refine ⟨by omega, by simp only [List.length_cons] at hrec ⊢; omega, ?_⟩
        rw [hsub]; simpa only [List.getD_cons_succ] using hrec.2.2

theorem fromFlatPos_bounds (lines : LineBuf) (pos : Nat) (hne : lines.length > 0) :
    let rc := fromFlatPos lines pos
    rc.1 < lines.length ∧ rc.2 ≤ (lines.getD rc.1 []).length := by
  have h := fromFlatPosAux_bounds lines 0 pos hne
  dsimp only [fromFlatPos] at h ⊢
  exact ⟨by omega, by simpa using h.2.2⟩

theorem fromFlatPosAux_toFlatPos (lines : LineBuf) (r0 row col : Nat)
    (hrow : row < lines.length) (hcol : col ≤ (lines.getD row []).length) :
    fromFlatPosAux lines r0 ((lineStarts lines).getD row 0 + col) = (r0 + row, col) := by
  induction lines generalizing r0 row with
  | nil => simp at hrow
  | cons l rest ih =>
    cases rest with
    | nil =>
      have hr0 : row = 0 := by simp at hrow; omega
      subst hr0
      simp only [lineStarts, lineStartsAux, fromFlatPosAux, List.getD_cons_zero] at hcol ⊢
      exact Prod.ext (by omega) (by simp [Nat.min_eq_left hcol])
    | cons l2 rest2 =>
      cases row with
      | zero =>
        simp only [lineStarts, lineStartsAux, fromFlatPosAux, List.getD_cons_zero] at hcol ⊢
        simp [hcol]
      | succ r' =>
        have hr' : r' < (l2 :: rest2).length := by simp at hrow ⊢; omega
        have hcol' : col ≤ ((l2 :: rest2).getD r' []).length := by
          simpa only [List.getD_cons_succ] using hcol
        unfold lineStarts
        rw [lineStartsAux_cons]
        simp only [List.getD_cons_succ]
        rw [lineStartsAux_getD_add (l2 :: rest2) (0 + l.length + 1) r' hr']
        simp only [fromFlatPosAux]
        have hgt : ¬ (0 + l.length + 1 + (lineStartsAux (l2 :: rest2) 0).getD r' 0 + col ≤ l.length) := by
          omega
        simp only [hgt, ↓reduceIte]
        have hsub : 0 + l.length + 1 + (lineStartsAux (l2 :: rest2) 0).getD r' 0 + col - (l.length + 1) =
            (lineStarts (l2 :: rest2)).getD r' 0 + col := by unfold lineStarts; omega
        rw [hsub, ih (r0 + 1) r' hr' hcol']
        exact Prod.ext (by omega) rfl

/-- Exact round-trip bijection: `fromFlatPos lines (toFlatPos lines row col) = (row, col)`. -/
theorem fromFlatPos_toFlatPos_roundtrip (lines : LineBuf) (row col : Nat)
    (hrow : row < lines.length) (hcol : col ≤ (lines.getD row []).length) :
    fromFlatPos lines (toFlatPos lines row col) = (row, col) := by
  simpa [fromFlatPos, toFlatPos] using fromFlatPosAux_toFlatPos lines 0 row col hrow hcol

/-! ## Section 3: Multi-Line Editor State, Cursor Bounds & Sticky-Column Motion -/

/-- Pure multi-line REPL editor cursor state (matches `ReplEditor` core fields). -/
structure EditorState where
  lines        : LineBuf
  row          : Nat
  col          : Nat
  preferredCol : Option Nat
  deriving DecidableEq, Repr

/-- Core cursor bounds invariant: non-empty line buffer, valid `row`, and `col ≤ line.length`. -/
def EditorState.wf (ed : EditorState) : Prop :=
  ed.lines.length > 0 ∧ ed.row < ed.lines.length ∧ ed.col ≤ (ed.lines.getD ed.row []).length

/-- Move cursor left by 1 codepoint, wrapping to end of `row - 1` (matches `op_move_left`). -/
def moveLeft (ed : EditorState) : EditorState :=
  if ed.col > 0 then { ed with col := ed.col - 1, preferredCol := none }
  else if ed.row > 0 then
    let nr := ed.row - 1
    { ed with row := nr, col := (ed.lines.getD nr []).length, preferredCol := none }
  else { ed with preferredCol := none }

/-- Move cursor right by 1 codepoint, wrapping to col 0 of `row + 1` (matches `op_move_right`). -/
def moveRight (ed : EditorState) : EditorState :=
  let n := (ed.lines.getD ed.row []).length
  if ed.col < n then { ed with col := ed.col + 1, preferredCol := none }
  else if ed.row + 1 < ed.lines.length then
    { ed with row := ed.row + 1, col := 0, preferredCol := none }
  else { ed with preferredCol := none }

/-- Move cursor up to `row - 1`, preserving sticky `preferredCol` (matches `op_move_up`). -/
def moveUp (ed : EditorState) : EditorState :=
  if ed.row > 0 then
    let pcol := ed.preferredCol.getD ed.col
    let nr := ed.row - 1
    { ed with row := nr, col := min pcol (ed.lines.getD nr []).length, preferredCol := some pcol }
  else ed

/-- Move cursor down to `row + 1`, preserving sticky `preferredCol` (matches `op_move_down`). -/
def moveDown (ed : EditorState) : EditorState :=
  if ed.row + 1 < ed.lines.length then
    let pcol := ed.preferredCol.getD ed.col
    let nr := ed.row + 1
    { ed with row := nr, col := min pcol (ed.lines.getD nr []).length, preferredCol := some pcol }
  else ed

theorem moveLeft_wf {ed : EditorState} (hwf : ed.wf) : (moveLeft ed).wf := by
  obtain ⟨hne, hrow, hcol⟩ := hwf
  unfold moveLeft EditorState.wf
  split
  · dsimp only; exact ⟨hne, hrow, by omega⟩
  · split
    · dsimp only; exact ⟨hne, by omega, Nat.le_refl _⟩
    · dsimp only; exact ⟨hne, hrow, hcol⟩

theorem moveRight_wf {ed : EditorState} (hwf : ed.wf) : (moveRight ed).wf := by
  obtain ⟨hne, hrow, hcol⟩ := hwf
  unfold moveRight EditorState.wf
  dsimp only
  split
  · dsimp only; exact ⟨hne, hrow, by omega⟩
  · split
    · rename_i _ hlt; dsimp only; exact ⟨hne, hlt, Nat.zero_le _⟩
    · dsimp only; exact ⟨hne, hrow, hcol⟩

theorem moveUp_wf {ed : EditorState} (hwf : ed.wf) : (moveUp ed).wf := by
  obtain ⟨hne, hrow, hcol⟩ := hwf
  unfold moveUp EditorState.wf
  split
  · dsimp only; exact ⟨hne, by omega, Nat.min_le_right _ _⟩
  · exact ⟨hne, hrow, hcol⟩

theorem moveDown_wf {ed : EditorState} (hwf : ed.wf) : (moveDown ed).wf := by
  obtain ⟨hne, hrow, hcol⟩ := hwf
  unfold moveDown EditorState.wf
  split
  · rename_i hlt; dsimp only; exact ⟨hne, hlt, Nat.min_le_right _ _⟩
  · exact ⟨hne, hrow, hcol⟩

theorem moveUp_preserves_sticky {ed : EditorState} (hrow : ed.row > 0) :
    (moveUp ed).preferredCol = some (ed.preferredCol.getD ed.col) ∧
    (moveUp ed).col = min (ed.preferredCol.getD ed.col) (ed.lines.getD (ed.row - 1) []).length := by
  simp [moveUp, hrow]

theorem moveDown_preserves_sticky {ed : EditorState} (hrow : ed.row + 1 < ed.lines.length) :
    (moveDown ed).preferredCol = some (ed.preferredCol.getD ed.col) ∧
    (moveDown ed).col = min (ed.preferredCol.getD ed.col) (ed.lines.getD (ed.row + 1) []).length := by
  simp [moveDown, hrow]

theorem moveLeft_clears_sticky (ed : EditorState) : (moveLeft ed).preferredCol = none := by
  unfold moveLeft; split <;> (try split) <;> rfl

theorem moveRight_clears_sticky (ed : EditorState) : (moveRight ed).preferredCol = none := by
  unfold moveRight; dsimp only; split <;> (try split) <;> rfl

/-- Sticky-column preservation across a short intermediate line: moving down from row 0 (col `c`)
    onto a short row 1 clamps to `l1.length`, and moving down onto row 2 (`c ≤ l2.length`)
    restores `col = c` verbatim. -/
theorem sticky_col_restored_across_short_line (l0 l1 l2 : List Cp) (c : Nat) (hc2 : c ≤ l2.length) :
    let ed0 : EditorState := ⟨[l0, l1, l2], 0, c, none⟩
    let ed1 := moveDown ed0
    let ed2 := moveDown ed1
    ed1.col = min c l1.length ∧ ed2.row = 2 ∧ ed2.col = c ∧ ed2.preferredCol = some c := by
  simp [moveDown, Nat.min_eq_left hc2]

/-- Moving right when not at buffer end advances flat codepoint offset by exactly 1. -/
theorem moveRight_flat_step {ed : EditorState} (hwf : ed.wf)
    (hnotEnd : ed.col < (ed.lines.getD ed.row []).length ∨ ed.row + 1 < ed.lines.length) :
    toFlatPos (moveRight ed).lines (moveRight ed).row (moveRight ed).col =
      toFlatPos ed.lines ed.row ed.col + 1 := by
  obtain ⟨_, _, hcol⟩ := hwf
  unfold moveRight
  dsimp only
  split
  · simp [toFlatPos]; omega
  · rename_i hge
    have hlt : ed.row + 1 < ed.lines.length := by omega
    have hcolEq : ed.col = (ed.lines.getD ed.row []).length := by omega
    simp only [hlt, ↓reduceIte, toFlatPos]
    have hstep := lineStarts_succ ed.lines ed.row hlt
    omega

/-! ## Section 4: `Ctrl-T` Transposition (`ab|` -> `ba|`) & Total Trace Safety -/

/-- Replace element at index `idx` in `xs` (matches `replace_line`). -/
def replaceLine : LineBuf → Nat → List Cp → LineBuf
  | [], _, _ => []
  | _ :: xs, 0, val => val :: xs
  | x :: xs, idx + 1, val => x :: replaceLine xs idx val

theorem replaceLine_length (xs : LineBuf) (idx : Nat) (val : List Cp) :
    (replaceLine xs idx val).length = xs.length := by
  induction xs generalizing idx with
  | nil => rfl
  | cons _ rest ih =>
    cases idx with
    | zero => rfl
    | succ i => simp [replaceLine, ih]

theorem replaceLine_getD_same (xs : LineBuf) (idx : Nat) (val : List Cp) (h : idx < xs.length) :
    (replaceLine xs idx val).getD idx [] = val := by
  induction xs generalizing idx with
  | nil => simp at h
  | cons _ rest ih =>
    cases idx with
    | zero => rfl
    | succ i =>
      have hi : i < rest.length := by simp at h; omega
      simpa [replaceLine] using ih i hi

/-- Checked `Ctrl-T` transposition on a single line (matches `ed_op_transpose_char`). -/
def transposeLine (line : List Cp) (col : Nat) : Option (List Cp × Nat) :=
  let n := line.length
  if n < 2 then some (line, col)
  else
    let (i0, newCol) :=
      if col ≥ n then (n - 2, n)
      else if col = 0 then (0, 2)
      else (col - 1, col + 1)
    match checkedSlice line 0 i0,
          checkedSlice line i0 (i0 + 1),
          checkedSlice line (i0 + 1) (i0 + 2),
          checkedSlice line (i0 + 2) n with
    | some pre, some c0, some c1, some suf => some (pre ++ c1 ++ c0 ++ suf, newCol)
    | _, _, _, _ => none

/-- Checked `Ctrl-T` on a multi-line `EditorState`. -/
def transposeChar (ed : EditorState) : Option EditorState :=
  match ed.lines[ed.row]? with
  | none => none
  | some line =>
    match transposeLine line ed.col with
    | none => none
    | some (nextLine, newCol) =>
      some { ed with
        lines := replaceLine ed.lines ed.row nextLine
        col := newCol
        preferredCol := none }

theorem checkedSlice_some {α : Type} (xs : List α) (lo hi : Nat)
    (h1 : lo ≤ hi) (h2 : hi ≤ xs.length) :
    checkedSlice xs lo hi = some ((xs.drop lo).take (hi - lo)) := by
  simp [checkedSlice, h1, h2]

theorem checkedSlice_length {α : Type} (xs : List α) (lo hi : Nat)
    (h1 : lo ≤ hi) (h2 : hi ≤ xs.length) :
    ((xs.drop lo).take (hi - lo)).length = hi - lo := by
  simp [List.length_take, List.length_drop]; omega

/-- Total `Ctrl-T` Line Safety: `transposeLine` never faults (zero OOB slices), preserves
    line length, and keeps `newCol ≤ line'.length` whenever `col ≤ line.length`. -/
theorem transposeLine_total_safe (line : List Cp) (col : Nat) :
    ∃ line' newCol,
      transposeLine line col = some (line', newCol) ∧
      line'.length = line.length ∧
      (col ≤ line.length → newCol ≤ line'.length) := by
  unfold transposeLine
  dsimp only
  by_cases hlt : line.length < 2
  · exact ⟨line, col, by simp [hlt], rfl, fun hc => hc⟩
  · let p := if col ≥ line.length then (line.length - 2, line.length)
             else if col = 0 then (0, 2)
             else (col - 1, col + 1)
    have hcases : p.1 + 2 ≤ line.length ∧ p.2 ≤ line.length := by
      dsimp only [p]; split
      · omega
      · split <;> omega
    have hp1 : p.1 + 2 ≤ line.length := hcases.1
    have hp2 : p.2 ≤ line.length := hcases.2
    have hs1 := checkedSlice_some line 0 p.1 (Nat.zero_le _) (by omega)
    have hs2 := checkedSlice_some line p.1 (p.1 + 1) (by omega) (by omega)
    have hs3 := checkedSlice_some line (p.1 + 1) (p.1 + 2) (by omega) (by omega)
    have hs4 := checkedSlice_some line (p.1 + 2) line.length (by omega) (Nat.le_refl _)
    have hl1 := checkedSlice_length line 0 p.1 (Nat.zero_le _) (by omega)
    have hl2 := checkedSlice_length line p.1 (p.1 + 1) (by omega) (by omega)
    have hl3 := checkedSlice_length line (p.1 + 1) (p.1 + 2) (by omega) (by omega)
    have hl4 := checkedSlice_length line (p.1 + 2) line.length (by omega) (Nat.le_refl _)
    refine ⟨((line.drop 0).take (p.1 - 0)) ++
            ((line.drop (p.1 + 1)).take ((p.1 + 2) - (p.1 + 1))) ++
            ((line.drop p.1).take ((p.1 + 1) - p.1)) ++
            ((line.drop (p.1 + 2)).take (line.length - (p.1 + 2))), p.2, ?_, ?_, ?_⟩
    · simp only [hlt, ↓reduceIte]
      change (match p with
        | (i0, newCol) =>
          match checkedSlice line 0 i0, checkedSlice line i0 (i0 + 1),
                checkedSlice line (i0 + 1) (i0 + 2), checkedSlice line (i0 + 2) line.length with
          | some pre, some c0, some c1, some suf => some (pre ++ c1 ++ c0 ++ suf, newCol)
          | _, _, _, _ => none) = _
      simp [hs1, hs2, hs3, hs4]
    · simp only [List.length_append, hl1, hl2, hl3, hl4]; omega
    · intro _; simp only [List.length_append, hl1, hl2, hl3, hl4]; omega

/-- End-of-line `Ctrl-T` swaps the last two codepoints and keeps cursor at EOL (`pre ++ ab|` -> `pre ++ ba|`). -/
theorem transposeLine_eol_swaps_last_two (pre : List Cp) (a b : Cp) :
    transposeLine (pre ++ [a, b]) (pre.length + 2) = some (pre ++ [b, a], pre.length + 2) := by
  unfold transposeLine
  have hlen : (pre ++ [a, b]).length = pre.length + 2 := by simp
  dsimp only
  rw [hlen]
  have hnot : ¬ (pre.length + 2 < 2) := by omega
  have hge : pre.length + 2 ≥ pre.length + 2 := Nat.le_refl _
  have hsub : pre.length + 2 - 2 = pre.length := by omega
  simp only [hnot, ↓reduceIte, hge, hsub]
  have hs1 : checkedSlice (pre ++ [a, b]) 0 pre.length = some pre := by
    rw [checkedSlice_some _ _ _ (Nat.zero_le _) (by omega)]; simp
  have hs2 : checkedSlice (pre ++ [a, b]) pre.length (pre.length + 1) = some [a] := by
    rw [checkedSlice_some _ _ _ (by omega) (by omega)]; simp
  have hs3 : checkedSlice (pre ++ [a, b]) (pre.length + 1) (pre.length + 2) = some [b] := by
    rw [checkedSlice_some _ _ _ (by omega) (by omega)]
    have hdrop : (pre ++ [a, b]).drop (pre.length + 1) = [b] := by
      rw [List.drop_append]; simp
    simp [hdrop]
  have hs4 : checkedSlice (pre ++ [a, b]) (pre.length + 2) (pre.length + 2) = some [] := by
    rw [checkedSlice_some _ _ _ (Nat.le_refl _) (by omega)]; simp
  simp [hs1, hs2, hs3, hs4]

/-- Concrete witness: `ab|` at end of line transposes to `ba|`. -/
theorem transpose_ab_eol_witness :
    transposeLine [97, 98] 2 = some ([98, 97], 2) := by
  simpa using transposeLine_eol_swaps_last_two [] 97 98

/-- `transposeChar` is total (never faults) and preserves `EditorState.wf`. -/
theorem transposeChar_wf_and_safe {ed : EditorState} (hwf : ed.wf) :
    ∃ ed', transposeChar ed = some ed' ∧ ed'.wf ∧
      ed'.lines.length = ed.lines.length ∧ ed'.row = ed.row ∧ ed'.preferredCol = none := by
  obtain ⟨hne, hrow, hcol⟩ := hwf
  unfold transposeChar
  rw [List.getElem?_eq_getElem hrow]
  dsimp only
  have hgetD : ed.lines.getD ed.row [] = ed.lines[ed.row] := by
    simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hrow]
  rw [hgetD] at hcol
  obtain ⟨nextLine, newCol, htr, _, hcolLe⟩ := transposeLine_total_safe ed.lines[ed.row] ed.col
  rw [htr]
  refine ⟨{ ed with lines := replaceLine ed.lines ed.row nextLine, col := newCol, preferredCol := none },
    rfl, ?_, replaceLine_length ed.lines ed.row nextLine, rfl, rfl⟩
  refine ⟨by rw [replaceLine_length]; exact hne,
          by rw [replaceLine_length]; exact hrow, ?_⟩
  rw [replaceLine_getD_same ed.lines ed.row nextLine hrow]
  exact hcolLe hcol

/-- Supported cursor and transposition operations for arbitrary-length execution traces. -/
inductive EditorOp where
  | left | right | up | down | transposeChar
  deriving DecidableEq, Repr

def stepOp (ed : EditorState) : EditorOp → Option EditorState
  | .left => some (moveLeft ed)
  | .right => some (moveRight ed)
  | .up => some (moveUp ed)
  | .down => some (moveDown ed)
  | .transposeChar => transposeChar ed

def runOps (ed : EditorState) : List EditorOp → Option EditorState
  | [] => some ed
  | op :: rest =>
    match stepOp ed op with
    | none => none
    | some ed' => runOps ed' rest

/-- Total Trace Safety: any finite sequence of cursor moves and `Ctrl-T` transpositions from
    a well-formed `EditorState` succeeds with zero OOB slices and preserves `EditorState.wf`. -/
theorem runOps_wf_and_safe (ops : List EditorOp) :
    ∀ {ed : EditorState}, ed.wf → ∃ ed', runOps ed ops = some ed' ∧ ed'.wf := by
  induction ops with
  | nil => intro ed hwf; exact ⟨ed, rfl, hwf⟩
  | cons op rest ih =>
    intro ed hwf
    have hstep : ∃ ed1, stepOp ed op = some ed1 ∧ ed1.wf := by
      cases op with
      | left => exact ⟨moveLeft ed, rfl, moveLeft_wf hwf⟩
      | right => exact ⟨moveRight ed, rfl, moveRight_wf hwf⟩
      | up => exact ⟨moveUp ed, rfl, moveUp_wf hwf⟩
      | down => exact ⟨moveDown ed, rfl, moveDown_wf hwf⟩
      | transposeChar =>
        obtain ⟨ed1, htr, hwf1, _⟩ := transposeChar_wf_and_safe hwf
        exact ⟨ed1, htr, hwf1⟩
    obtain ⟨ed1, hstepEq, hwf1⟩ := hstep
    obtain ⟨ed2, hrun, hwf2⟩ := ih hwf1
    exact ⟨ed2, by simp [runOps, hstepEq, hrun], hwf2⟩

/-! ## Section 5: Negative-Control Counterexample Theorems -/

/-- Negative Control 1: Without `lines.length > 0`, `transposeChar` faults on an empty buffer. -/
theorem neg_ctrl_empty_buffer_faults :
    transposeChar ⟨[], 0, 0, none⟩ = none := rfl

/-- Negative Control 2: Without `row < lines.length`, `moveUp` does not restore bounds
    (e.g. `row = 2` on a 1-line buffer moves to `row = 1 ≥ 1`, still OOB). -/
theorem neg_ctrl_stale_row_stays_oob :
    let ed : EditorState := ⟨[[97, 98]], 2, 0, none⟩
    ¬ (moveUp ed).wf := by
  intro ed hwf
  have := hwf.2.1
  simp [ed, moveUp] at this

/-- Negative Control 3: Without the `n < 2` guard in `Ctrl-T`, slicing `[1..2)` on a 1-char
    line `[97]` causes an out-of-bounds slice fault (`none`). -/
theorem neg_ctrl_transpose_short_line_oob :
    checkedSlice [97] 1 2 = none := rfl

/-- Negative Control 4: Moving up from col 5 to a 2-char line without clamping `min pcol len`
    violates `col ≤ line.length` and faults on `checkedSlice`. -/
theorem neg_ctrl_unclamped_moveUp_oob :
    let unclamped : EditorState := ⟨[[97, 98], [99, 100, 101, 102, 103]], 0, 5, some 5⟩
    ¬ unclamped.wf ∧ checkedSlice (unclamped.lines.getD 0 []) 0 unclamped.col = none := by
  constructor
  · intro hwf
    have := hwf.2.2
    simp at this
  · rfl

/-- Negative Control 5: Without the `col ≥ n` end-of-line branch in `Ctrl-T`, applying the
    mid-line formula `i0 = col - 1` at `col = 2` on `[97, 98]` slices `[2..3)` out of bounds. -/
theorem neg_ctrl_transpose_eol_without_eol_branch_oob :
    let line : List Cp := [97, 98]
    let i0 := 2 - 1
    checkedSlice line (i0 + 1) (i0 + 2) = none := rfl

end ZedVerify.ZediReplMultiLineEditorCursorSound
