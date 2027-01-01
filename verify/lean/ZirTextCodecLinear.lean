/-
  ZIR Text Codec Single-Pass parts.concat("") Linear Equivalence
  Zero-trust Lean 4 proofs for ZedPL/zedc Wave 13.
-/
namespace ZedVerify.ZirTextCodecLinear

abbrev Bytes := List UInt8

def concatEmpty (parts : List Bytes) : Bytes :=
  parts.flatten

def iterAccum (parts : List Bytes) : Bytes :=
  parts.foldl (fun acc p => acc ++ p) []

def concatSep (sep : Bytes) : List Bytes → Bytes
  | []      => []
  | [p]     => p
  | p :: ps => p ++ sep ++ concatSep sep ps

/-- Render a scalar or an S-expression constructor whose child fragments are already formatted.
An empty constructor (such as an empty tuple) retains its parentheses. -/
def formatZirTypeSinglePass (name : Bytes) (args : Option (List Bytes)) : Bytes :=
  match args with
  | none => name
  | some xs => concatEmpty ([[40], name] ++ xs.map (fun x => 32 :: x) ++ [[41]])

/-- Render a scalar or an S-expression constructor whose child fragments are already formatted.
An empty constructor (such as an empty tuple) retains its parentheses. -/
def formatZirTypeIter (name : Bytes) (args : Option (List Bytes)) : Bytes :=
  match args with
  | none => name
  | some xs => iterAccum ([[40], name] ++ xs.map (fun x => 32 :: x) ++ [[41]])

def keypathShowSinglePass (segs : List Bytes) : Bytes :=
  concatEmpty [[91], concatSep [44, 32] segs, [93]]

def keypathShowIter (segs : List Bytes) : Bytes :=
  iterAccum [[91], concatSep [44, 32] segs, [93]]

/-- The body and optional handler are decimal region IDs. Each arm is the complete
escaped arm fragment, including its initial space, produced by the arm writer. -/
def writeElseHandleSinglePass (body : Bytes) (arms : List Bytes) (dflt : Option Bytes) : Bytes :=
  let target := match dflt with
    | none => "none".toUTF8.data.toList
    | some id => [114] ++ id
  concatEmpty (["(else-handle r".toUTF8.data.toList, body, " (arms".toUTF8.data.toList] ++
    arms ++ [") (default ".toUTF8.data.toList, target, "))".toUTF8.data.toList])

/-- The body and optional handler are decimal region IDs. Each arm is the complete
escaped arm fragment, including its initial space, produced by the arm writer. -/
def writeElseHandleIter (body : Bytes) (arms : List Bytes) (dflt : Option Bytes) : Bytes :=
  let target := match dflt with
    | none => "none".toUTF8.data.toList
    | some id => [114] ++ id
  iterAccum (["(else-handle r".toUTF8.data.toList, body, " (arms".toUTF8.data.toList] ++
    arms ++ [") (default ".toUTF8.data.toList, target, "))".toUTF8.data.toList])

/-- Theorem 1: Left-fold accumulation with prefix `acc` equals `acc ++ parts.flatten`. -/
theorem foldl_append_eq_flatten (acc : Bytes) (parts : List Bytes) :
    parts.foldl (fun a p => a ++ p) acc = acc ++ parts.flatten := by
  induction parts generalizing acc with
  | nil => simp
  | cons p ps ih =>
    simp only [List.foldl_cons, List.flatten_cons, ih, List.append_assoc]

/--
info: 'ZedVerify.ZirTextCodecLinear.foldl_append_eq_flatten' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.foldl_append_eq_flatten

/-- Theorem 2: Single-pass `parts.concat("")` equals iterative `acc = acc ++ part` accumulation. -/
theorem concat_empty_equiv_iter (parts : List Bytes) :
    concatEmpty parts = iterAccum parts := by
  unfold concatEmpty iterAccum
  rw [foldl_append_eq_flatten]
  simp

/--
info: 'ZedVerify.ZirTextCodecLinear.concat_empty_equiv_iter' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.concat_empty_equiv_iter

/-- Theorem 3: `concatEmpty` conserves exact total byte length (`(parts.map length).sum`). -/
theorem concat_empty_byte_len (parts : List Bytes) :
    (concatEmpty parts).length = (parts.map List.length).sum := by
  simp [concatEmpty, List.length_flatten]

/--
info: 'ZedVerify.ZirTextCodecLinear.concat_empty_byte_len' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.concat_empty_byte_len

/-- Theorem 4: `concatEmpty` is associative over chunk list concatenation. -/
theorem concat_empty_append (p1 p2 : List Bytes) :
    concatEmpty (p1 ++ p2) = concatEmpty p1 ++ concatEmpty p2 := by
  simp [concatEmpty, List.flatten_append]

/--
info: 'ZedVerify.ZirTextCodecLinear.concat_empty_append' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.concat_empty_append

example : formatZirTypeSinglePass "int".toUTF8.data.toList none = "int".toUTF8.data.toList := rfl
example : formatZirTypeSinglePass "tuple".toUTF8.data.toList (some []) =
    "(tuple)".toUTF8.data.toList := by decide
example : formatZirTypeSinglePass "map".toUTF8.data.toList
    (some ["int".toUTF8.data.toList, "(array str)".toUTF8.data.toList]) =
    "(map int (array str))".toUTF8.data.toList := by decide

/-- Theorem 5: Both accumulation strategies agree for scalar and compound ZIR type fragments. -/
theorem format_zir_type_equiv (name : Bytes) (args : Option (List Bytes)) :
    formatZirTypeSinglePass name args = formatZirTypeIter name args := by
  cases args with
  | none => rfl
  | some xs => exact concat_empty_equiv_iter _

/--
info: 'ZedVerify.ZirTextCodecLinear.format_zir_type_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.format_zir_type_equiv

example : keypathShowSinglePass [] = [91, 93] := rfl
example : keypathShowSinglePass [[97], [98]] = [91, 97, 44, 32, 98, 93] := rfl

/-- Theorem 6: `keypath_show` single-pass equals iterative formatting for all segment lists. -/
theorem keypath_show_equiv (segs : List Bytes) :
    keypathShowSinglePass segs = keypathShowIter segs :=
  concat_empty_equiv_iter _

/--
info: 'ZedVerify.ZirTextCodecLinear.keypath_show_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.keypath_show_equiv

example : writeElseHandleSinglePass [48] [] none =
    "(else-handle r0 (arms) (default none))".toUTF8.data.toList := by decide

example : writeElseHandleSinglePass [48] [" (arm \"eTag\" r4)".toUTF8.data.toList] (some [53]) =
    "(else-handle r0 (arms (arm \"eTag\" r4)) (default r5))".toUTF8.data.toList := by decide

/-- Theorem 7: Joining the writer's body, arm fragments and default agrees with appending them in order. -/
theorem write_else_handle_equiv (body : Bytes) (arms : List Bytes) (dflt : Option Bytes) :
    writeElseHandleSinglePass body arms dflt = writeElseHandleIter body arms dflt :=
  concat_empty_equiv_iter _

/--
info: 'ZedVerify.ZirTextCodecLinear.write_else_handle_equiv' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.write_else_handle_equiv

/-- Theorem 8: The encoding adds 33 fixed punctuation bytes plus the selected default target. -/
theorem write_else_handle_byte_len (body : Bytes) (arms : List Bytes) (dflt : Option Bytes) :
    (writeElseHandleSinglePass body arms dflt).length =
      33 + body.length + (arms.map List.length).sum +
        (match dflt with | none => 4 | some id => 1 + id.length) := by
  have fixed : "(else-handle r".utf8ByteSize = 14 ∧
      " (arms".utf8ByteSize = 6 ∧ ") (default ".utf8ByteSize = 11 ∧
      "))".utf8ByteSize = 2 ∧ "none".utf8ByteSize = 4 := by decide
  cases dflt <;> simp [writeElseHandleSinglePass, concat_empty_byte_len, List.sum_append,
    fixed.1, fixed.2.1, fixed.2.2.1, fixed.2.2.2.1, fixed.2.2.2.2] <;> omega

/--
info: 'ZedVerify.ZirTextCodecLinear.write_else_handle_byte_len' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.write_else_handle_byte_len

/-- Theorem 9: Empty parts list encodes to empty byte slice (`[]`). -/
theorem concat_empty_nil :
    concatEmpty [] = [] := by
  rfl

/--
info: 'ZedVerify.ZirTextCodecLinear.concat_empty_nil' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.concat_empty_nil

/-- Theorem 10: Canonical determinism — identical inputs always yield identical ZIR text bytes. -/
theorem codec_canonical_deterministic (p1 p2 : List Bytes) (h : p1 = p2) :
    concatEmpty p1 = concatEmpty p2 := by
  rw [h]

/--
info: 'ZedVerify.ZirTextCodecLinear.codec_canonical_deterministic' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.codec_canonical_deterministic

/-- Theorem 11 (Negative Control 1): Reversing non-identical parts breaks canonical output. -/
theorem neg_reversed_parts_break_canonical :
    concatEmpty [[65], [66]] ≠ concatEmpty [[66], [65]] := by
  decide

/--
info: 'ZedVerify.ZirTextCodecLinear.neg_reversed_parts_break_canonical' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.neg_reversed_parts_break_canonical

/-- Theorem 12 (Negative Control 2): Omitting brackets and the comma-space separator diverges from canonical keypath text. -/
theorem neg_missing_dot_prefix_diverges :
    keypathShowSinglePass [[97], [98]] ≠ concatSep [46] [[97], [98]] := by
  decide

/--
info: 'ZedVerify.ZirTextCodecLinear.neg_missing_dot_prefix_diverges' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.ZirTextCodecLinear.neg_missing_dot_prefix_diverges

end ZedVerify.ZirTextCodecLinear
