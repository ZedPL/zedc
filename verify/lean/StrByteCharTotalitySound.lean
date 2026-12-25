/-
  ZedVerify.StrByteCharTotalitySound — Zero-trust Lean 4 (`--trust=0`) soundness proofs
  for bounded `Utf8String.byte_at` and `Utf8String.char_at` static totality discharge
  (`zed/selfhost/check/coll_str.zed`, `zed/selfhost/check/rel_bounds/queries.zed`,
  `zed/selfhost/check/rel_bounds/tests/`):
  1. First-principles UTF-8 codepoint model (`1 ≤ cp.bytes.length ≤ 4`, every byte in `0..=255`):
     - `s.charLen ≤ s.byteLen ≤ 4 * s.charLen`,
     - `s.charLen = 0 ↔ s.byteLen = 0` (`!s.isEmpty ↔ 0 < s.charLen ↔ 0 < s.byteLen`),
     - every raw byte is bounded in `0..=255` (`int[0..=255]`).
  2. Direct totality discharge:
     - `0 ≤ i < s.byteLen` => `s.byte_at(i)` is total (`int[0..=255]`, never `#outOfBounds`),
     - `0 ≤ i < s.charLen` => `s.char_at(i)` is total (valid 1-codepoint `Utf8Char`, never `#outOfBounds`),
     - Cross-metric bridge: `0 ≤ i < s.charLen` ALSO proves `s.byte_at(i)` total via `charLen ≤ byteLen`,
     - Non-empty & edge offsets (`0`, `byteLen - 1`, `byteLen - 2`, `charLen - 1`),
     - Sum-offset guards (`start ≥ 0 ∧ i ≥ 0 ∧ start + i < s.byteLen` and `+ 1`),
     - Constant string literal interval guard (`coll_str::idx_proved_in_bounds`).
  3. Unified relational bounds query `provesStrCallInBounds` (mirroring `zed/selfhost/check/rel_bounds/queries.zed`)
     proved sound against concrete checked `byte_at`/`char_at` runtime semantics, plus
     `for i in 0..<bound` loop totality induction.
  4. Six fail-closed negative controls:
     - CRITICAL UTF-8 asymmetry: `0 ≤ i < s.byteLen` does NOT prove `s.char_at(i)` total (`"é"`),
     - off-by-one `i = s.byteLen` / `i = s.charLen`,
     - negative index `i = -1`,
     - potentially negative `start` in `start + i < s.byteLen`,
     - asymmetric strings `s1` vs `s2`,
     - empty string `""` constant literal.

  All proofs use Lean 4 core only (`lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.StrByteCharTotalitySound

/-! ## Section 1: First-Principles Valid UTF-8 String Model & Checked Accessors -/

/-- A single valid RFC 3629 UTF-8 encoded Unicode scalar value (`1..=4` bytes, each `≤ 255`). -/
structure Utf8Char where
  bytes    : List Nat
  len_pos  : 1 ≤ bytes.length
  len_le_4 : bytes.length ≤ 4
  bytes_u8 : ∀ b ∈ bytes, b ≤ 255

/-- A valid UTF-8 string represented as a sequence of valid UTF-8 codepoints. -/
abbrev Utf8Str := List Utf8Char

/-- Number of Unicode scalar values (`s.len` / `s.count`). -/
def Utf8Str.charLen (s : Utf8Str) : Nat := s.length

/-- Flattened UTF-8 byte sequence (`s.bytes`). -/
def Utf8Str.rawBytes (s : Utf8Str) : List Nat := s.flatMap (fun c => c.bytes)

/-- UTF-8 byte length (`s.byte_len`). -/
def Utf8Str.byteLen (s : Utf8Str) : Nat := s.rawBytes.length

/-- Emptiness test (`s.isEmpty`). -/
def Utf8Str.isEmptyStr (s : Utf8Str) : Bool := s.isEmpty

/-- Checked outcome of `byte_at` or `char_at`. -/
inductive StrRes (α : Type) where
  | ok (v : α)
  | outOfBounds
  deriving DecidableEq, Repr

/-- Checked `s.byte_at(i)` matching Zed `#outOfBounds` semantics. -/
def checkedByteAt (s : Utf8Str) (i : Int) : StrRes Nat :=
  if h : 0 ≤ i ∧ i.toNat < s.byteLen then
    .ok (s.rawBytes[i.toNat]'h.2)
  else
    .outOfBounds

/-- Checked `s.char_at(i)` matching Zed `#outOfBounds` semantics. -/
def checkedCharAt (s : Utf8Str) (i : Int) : StrRes Utf8Char :=
  if h : 0 ≤ i ∧ i.toNat < s.charLen then
    .ok (s[i.toNat]'h.2)
  else
    .outOfBounds

/-- Theorem 1 (Fundamental UTF-8 Length Inequality): For every valid UTF-8 string `s`,
    `s.charLen ≤ s.byteLen` and `s.byteLen ≤ 4 * s.charLen`. -/
theorem utf8_charLen_le_byteLen (s : Utf8Str) :
    s.charLen ≤ s.byteLen ∧ s.byteLen ≤ 4 * s.charLen := by
  induction s with
  | nil => simp [Utf8Str.charLen, Utf8Str.byteLen, Utf8Str.rawBytes]
  | cons c rest ih =>
      simp only [Utf8Str.charLen, Utf8Str.byteLen, Utf8Str.rawBytes,
        List.flatMap_cons, List.length_append, List.length_cons] at ih ⊢
      have h1 := c.len_pos
      have h4 := c.len_le_4
      omega
/--
info: 'ZedVerify.StrByteCharTotalitySound.utf8_charLen_le_byteLen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.utf8_charLen_le_byteLen

/-- Theorem 2 (UTF-8 Emptiness Equivalence): `s` has 0 characters iff it has 0 bytes,
    and `!s.isEmptyStr` iff `0 < s.charLen` iff `0 < s.byteLen`. -/
theorem utf8_empty_iff (s : Utf8Str) :
    (s.charLen = 0 ↔ s.byteLen = 0) ∧
    (0 < s.charLen ↔ 0 < s.byteLen) ∧
    (s.isEmptyStr = false ↔ 0 < s.charLen) := by
  have ⟨hle, h4⟩ := utf8_charLen_le_byteLen s
  refine ⟨⟨fun h => by omega, fun h => by omega⟩, ⟨fun h => by omega, fun h => by omega⟩, ?_⟩
  cases s with
  | nil => simp [Utf8Str.isEmptyStr, Utf8Str.charLen]
  | cons _ _ => simp [Utf8Str.isEmptyStr, Utf8Str.charLen]
/--
info: 'ZedVerify.StrByteCharTotalitySound.utf8_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.utf8_empty_iff

/-- Theorem 3 (UTF-8 Byte Domain `int[0..=255]`): Every raw byte in `s.rawBytes` is `≤ 255`. -/
theorem utf8_rawBytes_u8 (s : Utf8Str) (b : Nat) (hb : b ∈ s.rawBytes) : b ≤ 255 := by
  unfold Utf8Str.rawBytes at hb
  obtain ⟨c, _, hcb⟩ := List.mem_flatMap.mp hb
  exact c.bytes_u8 b hcb
/--
info: 'ZedVerify.StrByteCharTotalitySound.utf8_rawBytes_u8' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.utf8_rawBytes_u8

/-! ## Section 2: Direct Bounded Totality Theorems for `byte_at` & `char_at` -/

/-- Theorem 4 (`s.byte_at(i)` Totality from `byte_len`): `0 ≤ i < s.byteLen` proves
    `checkedByteAt s i = .ok b` with `b ≤ 255` (never `#outOfBounds`). -/
theorem byteAt_in_byteLen_total (s : Utf8Str) (i : Int)
    (h0 : 0 ≤ i) (hlt : i < (s.byteLen : Int)) :
    ∃ b, checkedByteAt s i = .ok b ∧ b ≤ 255 ∧ checkedByteAt s i ≠ .outOfBounds := by
  have hn : i.toNat < s.byteLen := by omega
  let b := s.rawBytes[i.toNat]'hn
  have hb : b ≤ 255 := utf8_rawBytes_u8 s b (List.getElem_mem hn)
  refine ⟨b, ?_, hb, ?_⟩
  · simp [checkedByteAt, h0, hn, b]
  · simp [checkedByteAt, h0, hn]
/--
info: 'ZedVerify.StrByteCharTotalitySound.byteAt_in_byteLen_total' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.byteAt_in_byteLen_total

/-- Theorem 5 (`s.char_at(i)` Totality from `len`): `0 ≤ i < s.charLen` proves
    `checkedCharAt s i = .ok c` with valid UTF-8 codepoint width `1..=4`. -/
theorem charAt_in_charLen_total (s : Utf8Str) (i : Int)
    (h0 : 0 ≤ i) (hlt : i < (s.charLen : Int)) :
    ∃ c, checkedCharAt s i = .ok c ∧ 1 ≤ c.bytes.length ∧ c.bytes.length ≤ 4 ∧
      checkedCharAt s i ≠ .outOfBounds := by
  have hn : i.toNat < s.charLen := by omega
  let c := s[i.toNat]'hn
  refine ⟨c, ?_, c.len_pos, c.len_le_4, ?_⟩
  · simp [checkedCharAt, h0, hn, c]
  · simp [checkedCharAt, h0, hn]
/--
info: 'ZedVerify.StrByteCharTotalitySound.charAt_in_charLen_total' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.charAt_in_charLen_total

/-- Theorem 6 (Cross-Metric Bridge — `char_len` Proves `byte_at` Total):
    `0 ≤ i < s.charLen` soundly discharges `s.byte_at(i)` because `s.charLen ≤ s.byteLen`. -/
theorem byteAt_in_charLen_total (s : Utf8Str) (i : Int)
    (h0 : 0 ≤ i) (hlt : i < (s.charLen : Int)) :
    ∃ b, checkedByteAt s i = .ok b ∧ b ≤ 255 ∧ checkedByteAt s i ≠ .outOfBounds := by
  have hle := (utf8_charLen_le_byteLen s).1
  exact byteAt_in_byteLen_total s i h0 (by omega)
/--
info: 'ZedVerify.StrByteCharTotalitySound.byteAt_in_charLen_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.byteAt_in_charLen_total

/-- Theorem 7 (Non-Empty & Edge-Index Totality): `!s.isEmptyStr` makes `byte_at(0)`,
    `byte_at(byteLen - 1)`, `char_at(0)`, and `char_at(charLen - 1)` total; `2 ≤ s.byteLen`
    additionally makes `byte_at(byteLen - 2)` total. -/
theorem nonempty_edge_indices_total (s : Utf8Str) :
    (s.isEmptyStr = false →
      checkedByteAt s 0 ≠ .outOfBounds ∧
      checkedByteAt s ((s.byteLen : Int) - 1) ≠ .outOfBounds ∧
      checkedCharAt s 0 ≠ .outOfBounds ∧
      checkedCharAt s ((s.charLen : Int) - 1) ≠ .outOfBounds) ∧
    (2 ≤ s.byteLen →
      checkedByteAt s ((s.byteLen : Int) - 1) ≠ .outOfBounds ∧
      checkedByteAt s ((s.byteLen : Int) - 2) ≠ .outOfBounds) := by
  refine ⟨fun hne => ?_, fun h2 => ?_⟩
  · have hcp : 0 < s.charLen := (utf8_empty_iff s).2.2.mp hne
    have hbp : 0 < s.byteLen := (utf8_empty_iff s).2.1.mp hcp
    obtain ⟨_, _, _, hb0⟩ := byteAt_in_byteLen_total s 0 (by omega) (by omega)
    obtain ⟨_, _, _, hbl⟩ := byteAt_in_byteLen_total s ((s.byteLen : Int) - 1) (by omega) (by omega)
    obtain ⟨_, _, _, _, hc0⟩ := charAt_in_charLen_total s 0 (by omega) (by omega)
    obtain ⟨_, _, _, _, hcl⟩ := charAt_in_charLen_total s ((s.charLen : Int) - 1) (by omega) (by omega)
    exact ⟨hb0, hbl, hc0, hcl⟩
  · obtain ⟨_, _, _, hb1⟩ := byteAt_in_byteLen_total s ((s.byteLen : Int) - 1) (by omega) (by omega)
    obtain ⟨_, _, _, hb2⟩ := byteAt_in_byteLen_total s ((s.byteLen : Int) - 2) (by omega) (by omega)
    exact ⟨hb1, hb2⟩
/--
info: 'ZedVerify.StrByteCharTotalitySound.nonempty_edge_indices_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StrByteCharTotalitySound.nonempty_edge_indices_total

/-- Theorem 8 (Sum-Offset & Adjacent-Byte Totality):
    - `0 ≤ start ∧ 0 ≤ i ∧ start + i < s.byteLen` makes `byte_at(start + i)` and `byte_at(i + start)` total.
    - `0 ≤ start ∧ 0 ≤ i ∧ start + i + 1 < s.byteLen` makes both `byte_at(start + i)` and `byte_at(start + i + 1)` total. -/
theorem sum_offset_byteAt_total (s : Utf8Str) (start i : Int)
    (hs : 0 ≤ start) (hi : 0 ≤ i) :
    (start + i < (s.byteLen : Int) →
      checkedByteAt s (start + i) ≠ .outOfBounds ∧
      checkedByteAt s (i + start) ≠ .outOfBounds) ∧
    (start + i + 1 < (s.byteLen : Int) →
      checkedByteAt s (start + i) ≠ .outOfBounds ∧
      checkedByteAt s (start + i + 1) ≠ .outOfBounds) := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · obtain ⟨_, _, _, h1⟩ := byteAt_in_byteLen_total s (start + i) (by omega) h
    obtain ⟨_, _, _, h2⟩ := byteAt_in_byteLen_total s (i + start) (by omega) (by omega)
    exact ⟨h1, h2⟩
  · obtain ⟨_, _, _, h1⟩ := byteAt_in_byteLen_total s (start + i) (by omega) (by omega)
    obtain ⟨_, _, _, h2⟩ := byteAt_in_byteLen_total s (start + i + 1) (by omega) h
    exact ⟨h1, h2⟩
/--
info: 'ZedVerify.StrByteCharTotalitySound.sum_offset_byteAt_total' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StrByteCharTotalitySound.sum_offset_byteAt_total

/-- Mirrors `coll_str::idx_proved_in_bounds`: finite integer interval `[lo, hi]` lies in `0..<len`. -/
def idxProvedInBounds (lo hi : Int) (len : Nat) : Bool :=
  decide (len > 0 ∧ 0 ≤ lo ∧ hi ≤ (len : Int) - 1)

/-- Theorem 9 (Constant String Literal Interval Soundness): Whenever `idxProvedInBounds lo hi len = true`,
    every `i ∈ [lo, hi]` discharges `byte_at` (for `len = s.byteLen`) and `char_at` (for `len = s.charLen`). -/
theorem const_literal_interval_sound (s : Utf8Str) (lo hi i : Int) (hmem : lo ≤ i ∧ i ≤ hi) :
    (idxProvedInBounds lo hi s.byteLen = true →
      ∃ b, checkedByteAt s i = .ok b ∧ b ≤ 255) ∧
    (idxProvedInBounds lo hi s.charLen = true →
      ∃ c, checkedCharAt s i = .ok c ∧ 1 ≤ c.bytes.length ∧ c.bytes.length ≤ 4) := by
  refine ⟨fun hg => ?_, fun hg => ?_⟩
  · unfold idxProvedInBounds at hg
    simp only [decide_eq_true_eq] at hg
    obtain ⟨b, hok, hu8, _⟩ := byteAt_in_byteLen_total s i (by omega) (by omega)
    exact ⟨b, hok, hu8⟩
  · unfold idxProvedInBounds at hg
    simp only [decide_eq_true_eq] at hg
    obtain ⟨c, hok, h1, h4, _⟩ := charAt_in_charLen_total s i (by omega) (by omega)
    exact ⟨c, hok, h1, h4⟩
/--
info: 'ZedVerify.StrByteCharTotalitySound.const_literal_interval_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StrByteCharTotalitySound.const_literal_interval_sound

/-! ## Section 3: Relational Bounds Discharge (`proves_str_call_in_bounds`) & Loop Induction -/

/-- Variable IDs for integer and string locals. -/
abbrev VarId := Nat

/-- Symbolic index expression mirroring `rel_bounds::SymTerm` (`c`, `x + off`, `x + y + off`). -/
inductive SymIdx where
  | const (c : Int)
  | varOff (x : VarId) (off : Int)
  | sumOff (x y : VarId) (off : Int)
  deriving DecidableEq, Repr

/-- Symbolic length metric of a string receiver (`s.len` vs `s.byte_len`). -/
inductive StrMetric where
  | charLen (s : VarId)
  | byteLen (s : VarId)
  deriving DecidableEq, Repr

/-- Symbolic relational fact in `StrBoundsEnv`. -/
inductive StrRelFact where
  | varLo (x : VarId) (lo : Int)
  | varHi (x : VarId) (hi : Int)
  | metricLo (m : StrMetric) (lo : Int)
  | diffLe (lhs : SymIdx) (m : StrMetric) (d : Int)
  deriving DecidableEq, Repr

/-- Concrete runtime store mapping integer and string variable IDs. -/
structure StrStore where
  ints : VarId → Int
  strs : VarId → Utf8Str

/-- Evaluates a `SymIdx` in `st`. -/
def evalSymIdx (st : StrStore) : SymIdx → Int
  | .const c => c
  | .varOff x off => st.ints x + off
  | .sumOff x y off => st.ints x + st.ints y + off

/-- Evaluates a `StrMetric` in `st`. -/
def evalStrMetric (st : StrStore) : StrMetric → Int
  | .charLen s => ((st.strs s).charLen : Int)
  | .byteLen s => ((st.strs s).byteLen : Int)

/-- Semantic soundness of a single relational fact against `st`. -/
def StrFactHolds (st : StrStore) : StrRelFact → Prop
  | .varLo x lo => lo ≤ st.ints x
  | .varHi x hi => st.ints x ≤ hi
  | .metricLo m lo => lo ≤ evalStrMetric st m
  | .diffLe lhs m d => evalSymIdx st lhs - evalStrMetric st m ≤ d

/-- Semantic soundness of a relational bounds environment. -/
def StrEnvSound (env : List StrRelFact) (st : StrStore) : Prop :=
  ∀ f ∈ env, StrFactHolds st f

/-- Queries whether `env` proves `lo ≤ x`. -/
def provesVarLo (env : List StrRelFact) (x : VarId) (need : Int) : Bool :=
  env.any (fun f => match f with | .varLo y lo => y == x && decide (need ≤ lo) | _ => false)

/-- Queries whether `env` proves `x ≤ hi` for some `hi` and returns a proved upper bound. -/
def provesVarHi (env : List StrRelFact) (x : VarId) (bound : Int) : Bool :=
  env.any (fun f => match f with | .varHi y hi => y == x && decide (hi ≤ bound) | _ => false)

/-- Queries whether `env` proves `need ≤ evalStrMetric m`. -/
def provesMetricLo (env : List StrRelFact) (m : StrMetric) (need : Int) : Bool :=
  env.any (fun f => match f with | .metricLo m' lo => m' == m && decide (need ≤ lo) | _ => false)

/-- Queries whether `env` proves `0 ≤ evalSymIdx idx`. -/
def provesIdxNonNeg (env : List StrRelFact) : SymIdx → Bool
  | .const c => decide (0 ≤ c)
  | .varOff x off => provesVarLo env x (-off)
  | .sumOff x y off =>
      -- Sound decomposition: `0 ≤ x ∧ 0 ≤ y ∧ 0 ≤ off` (or `x ≥ -off ∧ y ≥ 0`).
      (provesVarLo env x 0 && provesVarLo env y 0 && decide (0 ≤ off)) ||
      (provesVarLo env x (-off) && provesVarLo env y 0)

/-- Queries whether `env` proves `evalSymIdx idx < evalStrMetric m` (mirroring `proves_term_index_in_bounds`). -/
def provesTermInBounds (env : List StrRelFact) (m : StrMetric) (idx : SymIdx) : Bool :=
  if !provesIdxNonNeg env idx then false
  else
    match idx with
    | .const c => provesMetricLo env m (c + 1)
    | _ =>
        env.any (fun f => match f with
          | .diffLe lhs m' d => lhs == idx && m' == m && decide (d ≤ -1)
          | _ => false) ||
        (match idx with
         | .varOff x off =>
             env.any (fun f => match f with
               | .metricLo m' lo => m' == m && provesVarHi env x (lo - 1 - off)
               | _ => false)
         | _ => false)

/-- Mirrors `zed/selfhost/check/rel_bounds/queries.zed::proves_str_call_in_bounds`:
    - `byChar = true` (`s.char_at`): requires bounds against `charLen s` ONLY.
    - `byChar = false` (`s.byte_at`): succeeds against `byteLen s` OR `charLen s`
      (since valid UTF-8 guarantees `s.charLen ≤ s.byteLen`). -/
def provesStrCallInBounds (env : List StrRelFact) (s : VarId) (idx : SymIdx) (byChar : Bool) : Bool :=
  if byChar then
    provesTermInBounds env (.charLen s) idx
  else
    provesTermInBounds env (.byteLen s) idx || provesTermInBounds env (.charLen s) idx

/-- Helper lemma: `provesVarLo` is sound against `StrEnvSound`. -/
theorem provesVarLo_sound (env : List StrRelFact) (st : StrStore) (x : VarId) (need : Int)
    (hs : StrEnvSound env st) (hp : provesVarLo env x need = true) :
    need ≤ st.ints x := by
  obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hp
  cases f with
  | varLo y lo =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      have hhold := hs (.varLo y lo) hf
      simp only [StrFactHolds] at hhold
      rw [hm.1] at hhold; omega
  | _ => cases hm
/--
info: 'ZedVerify.StrByteCharTotalitySound.provesVarLo_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.provesVarLo_sound

/-- Helper lemma: `provesVarHi` is sound against `StrEnvSound`. -/
theorem provesVarHi_sound (env : List StrRelFact) (st : StrStore) (x : VarId) (bound : Int)
    (hs : StrEnvSound env st) (hp : provesVarHi env x bound = true) :
    st.ints x ≤ bound := by
  obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hp
  cases f with
  | varHi y hi =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      have hhold := hs (.varHi y hi) hf
      simp only [StrFactHolds] at hhold
      rw [hm.1] at hhold; omega
  | _ => cases hm
/--
info: 'ZedVerify.StrByteCharTotalitySound.provesVarHi_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.provesVarHi_sound

/-- Helper lemma: `provesMetricLo` is sound against `StrEnvSound`. -/
theorem provesMetricLo_sound (env : List StrRelFact) (st : StrStore) (m : StrMetric) (need : Int)
    (hs : StrEnvSound env st) (hp : provesMetricLo env m need = true) :
    need ≤ evalStrMetric st m := by
  obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hp
  cases f with
  | metricLo m' lo =>
      simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
      have hhold := hs (.metricLo m' lo) hf
      simp only [StrFactHolds] at hhold
      rw [hm.1] at hhold; omega
  | _ => cases hm
/--
info: 'ZedVerify.StrByteCharTotalitySound.provesMetricLo_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StrByteCharTotalitySound.provesMetricLo_sound

/-- Helper lemma: `provesIdxNonNeg` is sound against `StrEnvSound`. -/
theorem provesIdxNonNeg_sound (env : List StrRelFact) (st : StrStore) (idx : SymIdx)
    (hs : StrEnvSound env st) (hp : provesIdxNonNeg env idx = true) :
    0 ≤ evalSymIdx st idx := by
  cases idx with
  | const c =>
      simp only [provesIdxNonNeg, decide_eq_true_eq] at hp
      exact hp
  | varOff x off =>
      have h := provesVarLo_sound env st x (-off) hs hp
      simp only [evalSymIdx]; omega
  | sumOff x y off =>
      simp only [provesIdxNonNeg, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at hp
      simp only [evalSymIdx]
      rcases hp with ⟨⟨hx, hy⟩, hoff⟩ | ⟨hx, hy⟩
      · have h1 := provesVarLo_sound env st x 0 hs hx
        have h2 := provesVarLo_sound env st y 0 hs hy
        omega
      · have h1 := provesVarLo_sound env st x (-off) hs hx
        have h2 := provesVarLo_sound env st y 0 hs hy
        omega
/--
info: 'ZedVerify.StrByteCharTotalitySound.provesIdxNonNeg_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.provesIdxNonNeg_sound

/-- Helper lemma: `provesTermInBounds` implies `0 ≤ evalSymIdx st idx < evalStrMetric st m`. -/
theorem provesTermInBounds_sound (env : List StrRelFact) (st : StrStore)
    (m : StrMetric) (idx : SymIdx)
    (hs : StrEnvSound env st) (hp : provesTermInBounds env m idx = true) :
    0 ≤ evalSymIdx st idx ∧ evalSymIdx st idx < evalStrMetric st m := by
  unfold provesTermInBounds at hp
  cases hnn : provesIdxNonNeg env idx with
  | false => simp [hnn] at hp
  | true =>
      have hge0 := provesIdxNonNeg_sound env st idx hs hnn
      simp only [hnn, Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hp
      refine ⟨hge0, ?_⟩
      cases idx with
      | const c =>
          have hlo := provesMetricLo_sound env st m (c + 1) hs hp
          simp only [evalSymIdx]; omega
      | varOff x off =>
          rcases Bool.or_eq_true_iff.mp hp with hdiff | hhi
          · obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hdiff
            cases f with
            | diffLe lhs m' d =>
                simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
                have hhold := hs (.diffLe lhs m' d) hf
                simp only [StrFactHolds] at hhold
                rw [hm.1.1, hm.1.2] at hhold; omega
            | _ => cases hm
          · obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hhi
            cases f with
            | metricLo m' lo =>
                simp only [Bool.and_eq_true, beq_iff_eq] at hm
                have hhold := hs (.metricLo m' lo) hf
                simp only [StrFactHolds] at hhold
                rw [hm.1] at hhold
                have hxhi := provesVarHi_sound env st x (lo - 1 - off) hs hm.2
                simp only [evalSymIdx]; omega
            | _ => cases hm
      | sumOff x y off =>
          simp only [Bool.or_false] at hp
          obtain ⟨f, hf, hm⟩ := List.any_eq_true.mp hp
          cases f with
          | diffLe lhs m' d =>
              simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hm
              have hhold := hs (.diffLe lhs m' d) hf
              simp only [StrFactHolds] at hhold
              rw [hm.1.1, hm.1.2] at hhold; omega
          | _ => cases hm
/--
info: 'ZedVerify.StrByteCharTotalitySound.provesTermInBounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.provesTermInBounds_sound

/-- Theorem 10 (Master Soundness of `provesStrCallInBounds`): Every string call discharged
    by `provesStrCallInBounds` evaluates without `#outOfBounds` (`char_at` produces a valid
    UTF-8 codepoint; `byte_at` produces a byte `≤ 255`). -/
theorem provesStrCallInBounds_sound (env : List StrRelFact) (st : StrStore)
    (s : VarId) (idx : SymIdx) (byChar : Bool)
    (hs : StrEnvSound env st) (hp : provesStrCallInBounds env s idx byChar = true) :
    match byChar with
    | true =>
        ∃ c, checkedCharAt (st.strs s) (evalSymIdx st idx) = .ok c ∧
          1 ≤ c.bytes.length ∧ c.bytes.length ≤ 4
    | false =>
        ∃ b, checkedByteAt (st.strs s) (evalSymIdx st idx) = .ok b ∧ b ≤ 255 := by
  cases byChar with
  | true =>
      unfold provesStrCallInBounds at hp
      simp only [↓reduceIte] at hp
      obtain ⟨h0, hlt⟩ := provesTermInBounds_sound env st (.charLen s) idx hs hp
      obtain ⟨c, hok, h1, h4, _⟩ := charAt_in_charLen_total (st.strs s) (evalSymIdx st idx) h0 hlt
      exact ⟨c, hok, h1, h4⟩
  | false =>
      unfold provesStrCallInBounds at hp
      simp only [Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hp
      rcases hp with hb | hc
      · obtain ⟨h0, hlt⟩ := provesTermInBounds_sound env st (.byteLen s) idx hs hb
        obtain ⟨b, hok, hu8, _⟩ := byteAt_in_byteLen_total (st.strs s) (evalSymIdx st idx) h0 hlt
        exact ⟨b, hok, hu8⟩
      · obtain ⟨h0, hlt⟩ := provesTermInBounds_sound env st (.charLen s) idx hs hc
        obtain ⟨b, hok, hu8, _⟩ := byteAt_in_charLen_total (st.strs s) (evalSymIdx st idx) h0 hlt
        exact ⟨b, hok, hu8⟩
/--
info: 'ZedVerify.StrByteCharTotalitySound.provesStrCallInBounds_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StrByteCharTotalitySound.provesStrCallInBounds_sound

/-- Executable byte-sum loop over `0..<n` (`for i in 0..<s.byte_len { s.byte_at(i) }`). -/
def sumBytesRange (s : Utf8Str) : Nat → StrRes Nat
  | 0 => .ok 0
  | k + 1 =>
      match sumBytesRange s k, checkedByteAt s (k : Int) with
      | .ok acc, .ok b => .ok (acc + b)
      | _, _ => .outOfBounds

/-- Theorem 11 (Loop Range Totality): `for i in 0..<s.byte_len { s.byte_at(i) }` never
    faults `#outOfBounds` for any prefix `n ≤ s.byteLen`, and `0..<s.charLen` never faults
    either `char_at` or `byte_at`. -/
theorem range_loop_str_total (s : Utf8Str) :
    (∀ n, n ≤ s.byteLen → ∃ acc, sumBytesRange s n = .ok acc) ∧
    (∀ k : Nat, k < s.charLen →
      checkedCharAt s (k : Int) ≠ .outOfBounds ∧
      checkedByteAt s (k : Int) ≠ .outOfBounds) := by
  refine ⟨fun n hn => ?_, fun k hk => ?_⟩
  · induction n with
    | zero => exact ⟨0, rfl⟩
    | succ m ih =>
        obtain ⟨acc, hacc⟩ := ih (by omega)
        obtain ⟨b, hb, _, _⟩ := byteAt_in_byteLen_total s (m : Int) (by omega) (by omega)
        exact ⟨acc + b, by simp [sumBytesRange, hacc, hb]⟩
  · obtain ⟨_, _, _, _, hc⟩ := charAt_in_charLen_total s (k : Int) (by omega) (by omega)
    obtain ⟨_, _, _, hb⟩ := byteAt_in_charLen_total s (k : Int) (by omega) (by omega)
    exact ⟨hc, hb⟩
/--
info: 'ZedVerify.StrByteCharTotalitySound.range_loop_str_total' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms ZedVerify.StrByteCharTotalitySound.range_loop_str_total

/-! ## Section 4: Fail-Closed Negative Controls (UTF-8 Asymmetry & Boundary Violations) -/

/-- Valid 2-byte UTF-8 character `'é'` (`U+00E9` = `[0xC3, 0xA9]`). -/
def utf8EAcute : Utf8Char :=
  { bytes := [0xC3, 0xA9]
    len_pos := by decide
    len_le_4 := by decide
    bytes_u8 := by decide }

/-- Single-character, 2-byte UTF-8 string `"é"` (`charLen = 1`, `byteLen = 2`). -/
def strEAcute : Utf8Str := [utf8EAcute]

/-- Single ASCII character `'a'` (`[0x61]`, `charLen = 1`, `byteLen = 1`). -/
def utf8AsciiA : Utf8Char :=
  { bytes := [0x61]
    len_pos := by decide
    len_le_4 := by decide
    bytes_u8 := by decide }

/-- Negative Control 1 (CRITICAL UTF-8 Asymmetry): `0 ≤ i < s.byte_len` MUST NEVER prove
    `s.char_at(i)` total! On `"é"` (`charLen = 1`, `byteLen = 2`) at `i = 1`:
    `byte_at(1) = .ok 0xA9` succeeds, `char_at(1) = .outOfBounds` faults, and
    `provesStrCallInBounds` accepts `byChar = false` while rejecting `byChar = true`. -/
theorem neg_byteLen_never_proves_charAt_total :
    let env : List StrRelFact := [.varLo 1 0, .diffLe (.varOff 1 0) (.byteLen 0) (-1)]
    strEAcute.charLen = 1 ∧
    strEAcute.byteLen = 2 ∧
    checkedByteAt strEAcute 1 = .ok 0xA9 ∧
    checkedCharAt strEAcute 1 = .outOfBounds ∧
    provesStrCallInBounds env 0 (.varOff 1 0) false = true ∧
    provesStrCallInBounds env 0 (.varOff 1 0) true = false := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/--
info: 'ZedVerify.StrByteCharTotalitySound.neg_byteLen_never_proves_charAt_total' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.neg_byteLen_never_proves_charAt_total

/-- Negative Control 2 (Off-by-one `i ≤ s.byte_len` / `i = s.char_len`): Both fault
    `#outOfBounds` and are rejected by `provesStrCallInBounds`. -/
theorem neg_off_by_one_str_bounds :
    let envByte : List StrRelFact := [.varLo 1 0, .diffLe (.varOff 1 0) (.byteLen 0) 0]
    let envChar : List StrRelFact := [.varLo 1 0, .diffLe (.varOff 1 0) (.charLen 0) 0]
    checkedByteAt strEAcute 2 = .outOfBounds ∧
    checkedCharAt strEAcute 1 = .outOfBounds ∧
    provesStrCallInBounds envByte 0 (.varOff 1 0) false = false ∧
    provesStrCallInBounds envChar 0 (.varOff 1 0) true = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩
/--
info: 'ZedVerify.StrByteCharTotalitySound.neg_off_by_one_str_bounds' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.neg_off_by_one_str_bounds

/-- Negative Control 3 (Potentially negative `i` with only `i < s.byte_len`): Faults
    `#outOfBounds` at `i = -1` and is rejected by `provesStrCallInBounds`. -/
theorem neg_negative_idx_str_bounds :
    let env : List StrRelFact := [.diffLe (.varOff 1 0) (.byteLen 0) (-1)]
    checkedByteAt strEAcute (-1) = .outOfBounds ∧
    checkedCharAt strEAcute (-1) = .outOfBounds ∧
    provesStrCallInBounds env 0 (.varOff 1 0) false = false ∧
    provesStrCallInBounds env 0 (.varOff 1 0) true = false := by
  exact ⟨rfl, rfl, rfl, rfl⟩
/--
info: 'ZedVerify.StrByteCharTotalitySound.neg_negative_idx_str_bounds' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.neg_negative_idx_str_bounds

/-- Negative Control 4 (Potentially negative `start` in `start + i < s.byte_len`):
    `start = -5, i = 2` satisfies `i ≥ 0 ∧ start + i < 2`, yet `byte_at(-3) = .outOfBounds`
    and `provesStrCallInBounds` rejects fail-closed. -/
theorem neg_negative_start_sum_offset :
    let env : List StrRelFact := [.varLo 2 0, .diffLe (.sumOff 1 2 0) (.byteLen 0) (-1)]
    checkedByteAt strEAcute ((-5 : Int) + 2) = .outOfBounds ∧
    provesStrCallInBounds env 0 (.sumOff 1 2 0) false = false := by
  decide
/--
info: 'ZedVerify.StrByteCharTotalitySound.neg_negative_start_sum_offset' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.neg_negative_start_sum_offset

/-- Negative Control 5 (Asymmetric strings `s1` vs `s2`): `0 ≤ i < s1.byte_len` never
    proves `s2.byte_at(i)` total when `s1 ≠ s2`. -/
theorem neg_asymmetric_strings_no_bleed :
    let s1 : Utf8Str := [utf8AsciiA, utf8AsciiA, utf8AsciiA]
    let s2 : Utf8Str := [utf8AsciiA]
    let env : List StrRelFact := [.varLo 2 0, .diffLe (.varOff 2 0) (.byteLen 0) (-1)]
    checkedByteAt s1 2 = .ok 0x61 ∧
    checkedByteAt s2 2 = .outOfBounds ∧
    provesStrCallInBounds env 0 (.varOff 2 0) false = true ∧
    provesStrCallInBounds env 1 (.varOff 2 0) false = false := by
  decide
/--
info: 'ZedVerify.StrByteCharTotalitySound.neg_asymmetric_strings_no_bleed' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.neg_asymmetric_strings_no_bleed

/-- Negative Control 6 (Empty string `""` constant literal): `idxProvedInBounds 0 0 0 = false`
    and both `byte_at(0)` and `char_at(0)` fault `#outOfBounds`. -/
theorem neg_empty_string_faults :
    let emptyStr : Utf8Str := []
    idxProvedInBounds 0 0 emptyStr.byteLen = false ∧
    idxProvedInBounds 0 0 emptyStr.charLen = false ∧
    checkedByteAt emptyStr 0 = .outOfBounds ∧
    checkedCharAt emptyStr 0 = .outOfBounds := by
  exact ⟨rfl, rfl, rfl, rfl⟩
/--
info: 'ZedVerify.StrByteCharTotalitySound.neg_empty_string_faults' does not depend on any axioms
-/
#guard_msgs in
#print axioms ZedVerify.StrByteCharTotalitySound.neg_empty_string_faults

end ZedVerify.StrByteCharTotalitySound
