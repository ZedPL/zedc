/-
  Wave w90 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/TomlTableHierarchyKeyConflictSound.lean

  CLAUDE_AUDIT Z25 — TOML Table / Inline-Table Key-Path Uniqueness & Escape Round-Trip Soundness:
  Formalizes and machine-proves in pure Lean 4.36 (Init only, zero external libraries, fully machine-checked):

    1. Collision-Free Length-Prefixed Canonical Key-Path Encoding (`encodePathKey`):
       Models `encode_path_key` from `zed/lib/codec/toml_lite_aux.zed` (`len:seg/` per segment)
       and proves strict injectivity over arbitrary byte-sequence key paths (`encodePathKey_injective`).
    2. TOML Table Hierarchy, Path Kinds & Key-Path Uniqueness:
       Models `PK_NONE`, `PK_HEADER`, `PK_DOTTED`, `PK_SEALED`, `TomlVal` AST, `insertPath`,
       `applyHeader`, `applyKv`, `evalInlineTableEntries`, and `evalDoc` matching
       `zed/lib/codec/toml_lite.zed`. Proves:
         - Recursive key uniqueness (`noDupEntries` / `noDupVal`) is an invariant of `insertPath`,
           `applyHeader`, `applyKv`, `evalInlineTableEntries`, and `evalDoc`.
         - Duplicate keys, scalar-vs-table collisions, redefined `[table]` headers, `[table]`
           redefining a dotted-key table, header or dotted-key extensions of `PK_SEALED` inline
           tables, and dotted-key extensions of `PK_HEADER` tables are all rejected with
           `.error .duplicateKey`.
         - Implicit super-table promotion (`[a.b]` followed by `[a]`) is permitted.
         - Exact AST insertion and disjoint-path preservation (`insertPath_lookup_inserted`,
           `insertPath_lookup_disjoint`).
    3. TOML v1.0 Basic String Escape / Unescape Round-Trip Soundness:
       Models `escape_toml_str` (`\b`, `\t`, `\n`, `\f`, `\r`, `\"`, `\\`, `\u00XX`, verbatim
       printable/UTF-8 bytes) and its strict parser `unescapeTomlStr` / `parseTomlKey`.
       Proves exact byte-for-byte round-trip (`unescapeTomlStr_escapeTomlStr_roundtrip`),
       injectivity (`escapeTomlStr_injective`), rejection of invalid/unterminated escapes,
       and `parseTomlKey (formatTomlKey k) = .ok k`.
    4. Five Concrete Negative-Control Refutation Theorems (`¬ ...`) proving buggy variants
       (naive slash encoding, overwrite-on-duplicate, missing `PK_SEALED` check, missing
       `PK_HEADER` redefinition check, and unescaped-backslash bug) violate soundness.
    5. Eight Executable `rfl` / `decide` Witnesses exercising positive and negative Z25 cases.
    6. Zero-Trust Axiom Audits (`#print axioms`) confirming only standard Lean axioms.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/TomlTableHierarchyKeyConflictSound.lean
-/

namespace ZedVerify.TomlTableHierarchyKeyConflictSound

-- ============================================================================
-- Section 1: Core Types, Error Atoms & Byte Constants
-- ============================================================================

/-- Byte sequence representing a UTF-8 TOML key or string payload. -/
abbrev Bytes := List Nat

/-- Hierarchical key path (e.g., `["a", "b", "c"]` for `a.b.c`). -/
abbrev KeyPath := List Bytes

/-- Typed failure atoms matching `TomlLiteErr` in `zed/lib/codec/toml_lite.zed`. -/
inductive TomlErr where
  | duplicateKey
  | invalidEscape
  | invalidKey
  | unterminated
  | syntaxError
  deriving DecidableEq, Repr

/-- Path kinds matching `PK_NONE`, `PK_HEADER`, `PK_DOTTED`, `PK_SEALED`. -/
inductive PathKind where
  | none
  | header
  | dotted
  | sealed
  deriving DecidableEq, Repr

/-- Lossless TOML subset value AST matching `TomlLiteVal`. -/
inductive TomlVal where
  | tlBool (b : Bool)
  | tlInt (n : Int)
  | tlStr (s : Bytes)
  | tlArr (xs : List TomlVal)
  | tlTable (es : List (Bytes × TomlVal))

/-- Key-value entry list representing a TOML table. -/
abbrev TomlEntries := List (Bytes × TomlVal)

/-- ASCII byte constants matching `toml_lite_aux.zed`. -/
abbrev chBS     : Nat := 8
abbrev chTAB    : Nat := 9
abbrev chLF     : Nat := 10
abbrev chFF     : Nat := 12
abbrev chCR     : Nat := 13
abbrev chSP     : Nat := 32
abbrev chDQ     : Nat := 34
abbrev chDASH   : Nat := 45
abbrev chSLASH  : Nat := 47
abbrev chZERO   : Nat := 48
abbrev chNINE   : Nat := 57
abbrev chCOLON  : Nat := 58
abbrev chUA     : Nat := 65
abbrev chUF     : Nat := 70
abbrev chUZ     : Nat := 90
abbrev chBSLASH : Nat := 92
abbrev chUNDER  : Nat := 95
abbrev chLA     : Nat := 97
abbrev chLB     : Nat := 98
abbrev chLF_CH  : Nat := 102
abbrev chLN     : Nat := 110
abbrev chLR     : Nat := 114
abbrev chLT     : Nat := 116
abbrev chLU     : Nat := 117
abbrev chLZ     : Nat := 122
abbrev chDEL    : Nat := 127

/-- Predicate asserting every element of a byte list is a valid 8-bit byte (`< 256`). -/
def ValidBytes (bs : Bytes) : Prop :=
  ∀ b ∈ bs, b < 256

-- ============================================================================
-- Section 2: Collision-Free Length-Prefixed Path Encoding (`encodePathKey`)
-- ============================================================================

/-- Converts a natural number into its canonical base-10 ASCII digit bytes using explicit fuel. -/
def natToDigitsAux : Nat → Nat → Bytes
  | 0, _ => []
  | fuel + 1, n =>
      if n < 10 then [chZERO + n]
      else natToDigitsAux fuel (n / 10) ++ [chZERO + (n % 10)]

/-- Canonical base-10 ASCII representation of `n : Nat`. -/
def natToAsciiDigits (n : Nat) : Bytes :=
  natToDigitsAux (n + 1) n

/-- Parses a sequence of ASCII digit bytes back into a natural number. -/
def digitsToNatAcc (acc : Nat) : Bytes → Nat
  | [] => acc
  | c :: cs => digitsToNatAcc (acc * 10 + (c - chZERO)) cs

/-- Parses base-10 ASCII digit bytes into a natural number. -/
def digitsToNat (ds : Bytes) : Nat :=
  digitsToNatAcc 0 ds

/-- Length-prefixed encoding of a single path segment: `<len>:<seg>/`. -/
def encodeSegment (seg : Bytes) : Bytes :=
  natToAsciiDigits seg.length ++ [chCOLON] ++ seg ++ [chSLASH]

/-- Collision-free canonical path key encoding matching `encode_path_key`. -/
def encodePathKey : KeyPath → Bytes
  | [] => []
  | seg :: rest => encodeSegment seg ++ encodePathKey rest

private theorem digitsToNatAcc_append (acc : Nat) (xs ys : Bytes) :
    digitsToNatAcc acc (xs ++ ys) = digitsToNatAcc (digitsToNatAcc acc xs) ys := by
  induction xs generalizing acc with
  | nil => rfl
  | cons c cs ih =>
      change digitsToNatAcc (acc * 10 + (c - chZERO)) (cs ++ ys) =
             digitsToNatAcc (digitsToNatAcc (acc * 10 + (c - chZERO)) cs) ys
      exact ih (acc * 10 + (c - chZERO))

private theorem natToDigitsAux_all_lt_colon (fuel n : Nat) :
    ∀ c ∈ natToDigitsAux fuel n, c < chCOLON := by
  induction fuel generalizing n with
  | zero =>
      intro c hc
      cases hc
  | succ f ih =>
      intro c hc
      unfold natToDigitsAux at hc
      by_cases hlt : n < 10
      · simp only [hlt, ↓reduceIte, List.mem_singleton] at hc
        dsimp [chZERO, chCOLON] at hc ⊢
        omega
      · simp only [hlt, ↓reduceIte, List.mem_append, List.mem_singleton] at hc
        cases hc with
        | inl h1 => exact ih (n / 10) c h1
        | inr h2 =>
            dsimp [chZERO, chCOLON] at h2 ⊢
            omega

theorem natToAsciiDigits_no_colon (n : Nat) :
    chCOLON ∉ natToAsciiDigits n := by
  intro hmem
  have hlt := natToDigitsAux_all_lt_colon (n + 1) n chCOLON hmem
  omega

private theorem digitsToNat_natToDigitsAux (fuel n : Nat) (h : n < fuel) :
    digitsToNat (natToDigitsAux fuel n) = n := by
  induction fuel generalizing n with
  | zero => omega
  | succ f ih =>
      unfold digitsToNat
      conv => lhs; arg 2; unfold natToDigitsAux
      by_cases hlt : n < 10
      · simp only [hlt, ↓reduceIte]
        change 0 * 10 + (chZERO + n - chZERO) = n
        dsimp [chZERO]
        omega
      · simp only [hlt, ↓reduceIte]
        rw [digitsToNatAcc_append]
        have hdiv : n / 10 < f := by omega
        have hih := ih (n / 10) hdiv
        unfold digitsToNat at hih
        rw [hih]
        change (n / 10) * 10 + (chZERO + n % 10 - chZERO) = n
        dsimp [chZERO]
        omega

theorem digitsToNat_natToAsciiDigits (n : Nat) :
    digitsToNat (natToAsciiDigits n) = n :=
  digitsToNat_natToDigitsAux (n + 1) n (Nat.lt_succ_self n)

theorem natToAsciiDigits_injective {m n : Nat}
    (h : natToAsciiDigits m = natToAsciiDigits n) : m = n := by
  have h1 := congrArg digitsToNat h
  rw [digitsToNat_natToAsciiDigits, digitsToNat_natToAsciiDigits] at h1
  exact h1

/-- Splitting at a delimiter byte that cannot appear in either prefix is unique. -/
theorem split_at_delim_unique {d : Nat} {a₁ a₂ b₁ b₂ : Bytes}
    (ha₁ : d ∉ a₁) (ha₂ : d ∉ a₂)
    (heq : a₁ ++ d :: b₁ = a₂ ++ d :: b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
      cases a₂ with
      | nil =>
          simp only [List.nil_append, List.cons.injEq] at heq
          exact ⟨rfl, heq.2⟩
      | cons x xs =>
          simp only [List.nil_append, List.cons_append, List.cons.injEq] at heq
          exact False.elim (ha₂ (heq.1 ▸ List.Mem.head xs))
  | cons x xs ih =>
      cases a₂ with
      | nil =>
          simp only [List.cons_append, List.nil_append, List.cons.injEq] at heq
          exact False.elim (ha₁ (heq.1.symm ▸ List.Mem.head xs))
      | cons y ys =>
          simp only [List.cons_append, List.cons.injEq] at heq
          have hxs : d ∉ xs := fun h => ha₁ (List.Mem.tail x h)
          have hys : d ∉ ys := fun h => ha₂ (List.Mem.tail y h)
          obtain ⟨h1, h2⟩ := ih hxs hys heq.2
          exact ⟨by rw [heq.1, h1], h2⟩

/-- Equal-length prefixes in an equality of appended lists must be equal. -/
theorem list_append_eq_of_length_eq {α : Type} {a₁ a₂ b₁ b₂ : List α}
    (hlen : a₁.length = a₂.length) (heq : a₁ ++ b₁ = a₂ ++ b₂) :
    a₁ = a₂ ∧ b₁ = b₂ := by
  induction a₁ generalizing a₂ with
  | nil =>
      cases a₂ with
      | nil => exact ⟨rfl, heq⟩
      | cons _ _ => simp at hlen
  | cons x xs ih =>
      cases a₂ with
      | nil => simp at hlen
      | cons y ys =>
          simp only [List.length_cons, Nat.succ.injEq] at hlen
          simp only [List.cons_append, List.cons.injEq] at heq
          obtain ⟨h1, h2⟩ := ih hlen heq.2
          exact ⟨by rw [heq.1, h1], h2⟩

theorem encodeSegment_prefix_injective {s₁ s₂ r₁ r₂ : Bytes}
    (heq : encodeSegment s₁ ++ r₁ = encodeSegment s₂ ++ r₂) :
    s₁ = s₂ ∧ r₁ = r₂ := by
  unfold encodeSegment at heq
  simp only [List.append_assoc, List.singleton_append] at heq
  obtain ⟨hd, hrest⟩ := split_at_delim_unique
    (natToAsciiDigits_no_colon s₁.length)
    (natToAsciiDigits_no_colon s₂.length)
    heq
  have hlen : s₁.length = s₂.length := natToAsciiDigits_injective hd
  obtain ⟨hs, htail⟩ := list_append_eq_of_length_eq hlen hrest
  simp only [List.cons.injEq] at htail
  exact ⟨hs, htail.2⟩

/-- Main Path-Encoding Soundness Theorem: `encodePathKey` is strictly injective on all key paths. -/
theorem encodePathKey_injective {p₁ p₂ : KeyPath}
    (heq : encodePathKey p₁ = encodePathKey p₂) : p₁ = p₂ := by
  induction p₁ generalizing p₂ with
  | nil =>
      cases p₂ with
      | nil => rfl
      | cons seg rest =>
          exfalso
          simp only [encodePathKey, encodeSegment, List.append_assoc] at heq
          have hmem : chCOLON ∈ ([] : Bytes) := by
            rw [heq]
            simp
          cases hmem
  | cons s₁ r₁ ih =>
      cases p₂ with
      | nil =>
          exfalso
          simp only [encodePathKey, encodeSegment, List.append_assoc] at heq
          have hmem : chCOLON ∈ ([] : Bytes) := by
            rw [← heq]
            simp
          cases hmem
      | cons s₂ r₂ =>
          simp only [encodePathKey] at heq
          obtain ⟨hs, hr⟩ := encodeSegment_prefix_injective heq
          rw [hs, ih hr]

-- ============================================================================
-- Section 3: TOML Table Hierarchy, Path Kinds & Key-Path Uniqueness
-- ============================================================================

/-- Looks up the first entry matching key `k` in a table entry list. -/
def lookupEntry (k : Bytes) : TomlEntries → Option TomlVal
  | [] => none
  | (k', v) :: rest => if k' == k then some v else lookupEntry k rest

/-- Looks up a full hierarchical key path inside a table entry list. -/
def lookupPath : TomlEntries → KeyPath → Option TomlVal
  | _, [] => none
  | es, [k] => lookupEntry k es
  | es, k :: rest =>
      match lookupEntry k es with
      | some (.tlTable sub) => lookupPath sub rest
      | _ => none

/-- Decidable check that key `k` does not appear in entry list `es`. -/
def keyAbsent (k : Bytes) : TomlEntries → Bool
  | [] => true
  | (k', _) :: rest => (k' != k) && keyAbsent k rest

-- Recursive key-uniqueness invariant on a TOML value AST and entry list.
mutual
  def noDupVal : TomlVal → Bool
    | .tlBool _ => true
    | .tlInt _ => true
    | .tlStr _ => true
    | .tlArr xs => noDupValList xs
    | .tlTable es => noDupEntries es

  def noDupValList : List TomlVal → Bool
    | [] => true
    | v :: vs => noDupVal v && noDupValList vs

  def noDupEntries : TomlEntries → Bool
    | [] => true
    | (k, v) :: rest => keyAbsent k rest && noDupVal v && noDupEntries rest
end

/-- Updates the value of an existing key `k` in-place while preserving entry order. -/
def replaceEntry (k : Bytes) (v : TomlVal) : TomlEntries → TomlEntries
  | [] => []
  | (k', v') :: rest =>
      if k' == k then (k', v) :: rest
      else (k', v') :: replaceEntry k v rest

/-- Inserts a leaf value (`leaf = true`) or ensures a table hierarchy (`leaf = false`) at `path`. -/
def insertPath (es : TomlEntries) (path : KeyPath) (val : TomlVal) (leaf : Bool) :
    Except TomlErr TomlEntries :=
  match path with
  | [] => .error .invalidKey
  | [k] =>
      if leaf then
        match lookupEntry k es with
        | some _ => .error .duplicateKey
        | none => .ok (es ++ [(k, val)])
      else
        match lookupEntry k es with
        | none => .ok (es ++ [(k, .tlTable [])])
        | some (.tlTable _) => .ok es
        | some _ => .error .duplicateKey
  | k :: rest =>
      match lookupEntry k es with
      | none =>
          match insertPath [] rest val leaf with
          | .error e => .error e
          | .ok sub' => .ok (es ++ [(k, .tlTable sub')])
      | some (.tlTable sub) =>
          match insertPath sub rest val leaf with
          | .error e => .error e
          | .ok sub' => .ok (replaceEntry k (.tlTable sub') es)
      | some _ => .error .duplicateKey

/-- Association-list map of encoded path keys to `PathKind`. -/
abbrev KindMap := List (Bytes × PathKind)

/-- Looks up the recorded `PathKind` for `path`, defaulting to `.none`. -/
def getPathKind (km : KindMap) (path : KeyPath) : PathKind :=
  let ek := encodePathKey path
  match km.find? (fun p => p.1 == ek) with
  | some (_, kind) => kind
  | none => .none

/-- Updates `km` so `path` maps to `kind`. -/
def setPathKind (km : KindMap) (path : KeyPath) (kind : PathKind) : KindMap :=
  (encodePathKey path, kind) :: km

/-- Strict non-empty intermediate prefixes extending `base` by `ksegs` (excluding full `base ++ ksegs`). -/
def strictExtendedPrefixes (base : KeyPath) : KeyPath → List KeyPath
  | [] => []
  | [_] => []
  | seg :: rest =>
      let next := base ++ [seg]
      next :: strictExtendedPrefixes next rest

/-- Returns `true` iff any strict prefix extending `base` by `ksegs` has kind `want`. -/
def hasPrefixKind (base ksegs : KeyPath) (km : KindMap) (want : PathKind) : Bool :=
  (strictExtendedPrefixes base ksegs).any (fun p => getPathKind km p == want)

/-- Records intermediate dotted-key table prefixes as `.dotted` when previously `.none`. -/
def recordDottedPrefixes (base ksegs : KeyPath) (km : KindMap) : KindMap :=
  (strictExtendedPrefixes base ksegs).foldl
    (fun acc p => if getPathKind acc p == .none then setPathKind acc p .dotted else acc)
    km

/-- Document parser state matching `DocState` in `zed/lib/codec/toml_lite.zed`. -/
structure DocState where
  root : TomlEntries := []
  kinds : KindMap := []
  cur : KeyPath := []

/-- Document statement AST: `[table.header]` or `k1.k2 = value`. -/
inductive DocStmt where
  | header (path : KeyPath)
  | kv (ksegs : KeyPath) (val : TomlVal)

/-- Applies a `[path]` table header to `st`, rejecting redefined headers and sealed prefixes. -/
def applyHeader (st : DocState) (path : KeyPath) : Except TomlErr DocState :=
  match path with
  | [] => .error .invalidKey
  | _ =>
      let hkKind := getPathKind st.kinds path
      let conflict := (hkKind != .none) || hasPrefixKind [] path st.kinds .sealed
      if conflict then
        .error .duplicateKey
      else
        match insertPath st.root path (.tlBool false) false with
        | .error e => .error e
        | .ok root' =>
            .ok { root := root', kinds := setPathKind st.kinds path .header, cur := path }

/-- Applies a `ksegs = val` assignment under `st.cur`, rejecting header/sealed prefix conflicts. -/
def applyKv (st : DocState) (ksegs : KeyPath) (val : TomlVal) : Except TomlErr DocState :=
  match ksegs with
  | [] => .error .invalidKey
  | _ =>
      if !noDupVal val then
        .error .duplicateKey
      else if hasPrefixKind st.cur ksegs st.kinds .header
              || hasPrefixKind st.cur ksegs st.kinds .sealed then
        .error .duplicateKey
      else
        let fullPath := st.cur ++ ksegs
        match insertPath st.root fullPath val true with
        | .error e => .error e
        | .ok root' =>
            let k1 := recordDottedPrefixes st.cur ksegs st.kinds
            let k2 := match val with
              | .tlTable _ => setPathKind k1 fullPath .sealed
              | _ => k1
            .ok { root := root', kinds := k2, cur := st.cur }

/-- Evaluates a sequence of document statements starting from an initial `DocState`. -/
def evalDocFrom (st : DocState) : List DocStmt → Except TomlErr DocState
  | [] => .ok st
  | .header p :: rest =>
      match applyHeader st p with
      | .error e => .error e
      | .ok st' => evalDocFrom st' rest
  | .kv ks v :: rest =>
      match applyKv st ks v with
      | .error e => .error e
      | .ok st' => evalDocFrom st' rest

/-- Evaluates a full TOML document from an empty root table. -/
def evalDoc (stmts : List DocStmt) : Except TomlErr DocState :=
  evalDocFrom {} stmts

/-- Evaluates a single-line inline table `{ k1 = v1, ... }` with local `PK_SEALED` enforcement. -/
def evalInlineTableEntriesGo (ar : TomlEntries) (sealed : KindMap) :
    List (KeyPath × TomlVal) → Except TomlErr TomlEntries
  | [] => .ok ar
  | (ks, v) :: rest =>
      match ks with
      | [] => .error .invalidKey
      | _ =>
          if !noDupVal v then
            .error .duplicateKey
          else if hasPrefixKind [] ks sealed .sealed then
            .error .duplicateKey
          else
            match insertPath ar ks v true with
            | .error e => .error e
            | .ok ar' =>
                let sealed' := match v with
                  | .tlTable _ => setPathKind sealed ks .sealed
                  | _ => sealed
                evalInlineTableEntriesGo ar' sealed' rest

def evalInlineTableEntries (entries : List (KeyPath × TomlVal)) : Except TomlErr TomlEntries :=
  evalInlineTableEntriesGo [] [] entries

-- ============================================================================
-- Section 4: Key-Path Uniqueness, Rejection & Exact AST Preservation Proofs
-- ============================================================================

theorem keyAbsent_iff_lookupEntry_none (k : Bytes) (es : TomlEntries) :
    keyAbsent k es = true ↔ lookupEntry k es = none := by
  induction es with
  | nil => simp [keyAbsent, lookupEntry]
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      simp only [keyAbsent, lookupEntry, Bool.and_eq_true, bne_iff_ne]
      by_cases h : k' = k
      · subst h
        simp
      · have hbeq : (k' == k) = false := beq_false_of_ne h
        simp [h, hbeq, ih]

theorem keyAbsent_append_singleton {k k0 : Bytes} {v0 : TomlVal} {es : TomlEntries}
    (ha : keyAbsent k es = true) (hne : k0 ≠ k) :
    keyAbsent k (es ++ [(k0, v0)]) = true := by
  induction es with
  | nil =>
      simp [keyAbsent, bne_iff_ne, hne]
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      simp only [List.cons_append, keyAbsent, Bool.and_eq_true] at ha ⊢
      exact ⟨ha.1, ih ha.2⟩

theorem noDupEntries_append_singleton {es : TomlEntries} {k : Bytes} {v : TomlVal}
    (hnd : noDupEntries es = true)
    (habs : lookupEntry k es = none)
    (hv : noDupVal v = true) :
    noDupEntries (es ++ [(k, v)]) = true := by
  induction es with
  | nil =>
      simp [noDupEntries, keyAbsent, hv]
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      simp only [noDupEntries, Bool.and_eq_true] at hnd
      simp only [lookupEntry] at habs
      by_cases h : k' = k
      · subst h
        simp at habs
      · have hbeq : (k' == k) = false := beq_false_of_ne h
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at habs
        simp only [List.cons_append, noDupEntries, Bool.and_eq_true]
        refine ⟨⟨?_, hnd.1.2⟩, ih hnd.2 habs⟩
        exact keyAbsent_append_singleton hnd.1.1 (Ne.symm h)

theorem keyAbsent_replaceEntry {k k0 : Bytes} {v0 : TomlVal} {es : TomlEntries}
    (ha : keyAbsent k es = true) :
    keyAbsent k (replaceEntry k0 v0 es) = true := by
  induction es with
  | nil => simp [replaceEntry, keyAbsent]
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      simp only [keyAbsent, Bool.and_eq_true] at ha
      unfold replaceEntry
      split
      · simp only [keyAbsent, Bool.and_eq_true]
        exact ha
      · simp only [keyAbsent, Bool.and_eq_true]
        exact ⟨ha.1, ih ha.2⟩

theorem noDupEntries_replaceEntry {es : TomlEntries} {k : Bytes} {v : TomlVal}
    (hnd : noDupEntries es = true) (hv : noDupVal v = true) :
    noDupEntries (replaceEntry k v es) = true := by
  induction es with
  | nil => simp [replaceEntry, noDupEntries]
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      simp only [noDupEntries, Bool.and_eq_true] at hnd
      unfold replaceEntry
      split
      · simp only [noDupEntries, Bool.and_eq_true]
        exact ⟨⟨hnd.1.1, hv⟩, hnd.2⟩
      · simp only [noDupEntries, Bool.and_eq_true]
        exact ⟨⟨keyAbsent_replaceEntry hnd.1.1, hnd.1.2⟩, ih hnd.2⟩

theorem noDupVal_of_lookupEntry {es : TomlEntries} {k : Bytes} {v : TomlVal}
    (hnd : noDupEntries es = true) (hl : lookupEntry k es = some v) :
    noDupVal v = true := by
  induction es with
  | nil => simp [lookupEntry] at hl
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      simp only [noDupEntries, Bool.and_eq_true] at hnd
      simp only [lookupEntry] at hl
      split at hl
      · injection hl with hv
        subst hv
        exact hnd.1.2
      · exact ih hnd.2 hl

/-- Theorem 1: `insertPath` preserves recursive key uniqueness across all nesting levels. -/
theorem insertPath_preserves_noDup {es es' : TomlEntries} {path : KeyPath}
    {val : TomlVal} {leaf : Bool}
    (hnd : noDupEntries es = true)
    (hv : noDupVal val = true)
    (hins : insertPath es path val leaf = .ok es') :
    noDupEntries es' = true := by
  induction path generalizing es es' with
  | nil =>
      simp [insertPath] at hins
  | cons k rest ih =>
      cases rest with
      | nil =>
          simp only [insertPath] at hins
          cases leaf with
          | true =>
              simp only [↓reduceIte] at hins
              cases hlu : lookupEntry k es with
              | some _ => simp [hlu] at hins
              | none =>
                  simp [hlu] at hins
                  subst hins
                  exact noDupEntries_append_singleton hnd hlu hv
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte] at hins
              cases hlu : lookupEntry k es with
              | none =>
                  simp [hlu] at hins
                  subst hins
                  exact noDupEntries_append_singleton hnd hlu (by simp [noDupVal, noDupEntries])
              | some v0 =>
                  cases v0 with
                  | tlTable sub =>
                      simp [hlu] at hins
                      subst hins
                      exact hnd
                  | tlBool _ | tlInt _ | tlStr _ | tlArr _ =>
                      simp [hlu] at hins
      | cons k2 rest2 =>
          simp only [insertPath] at hins
          cases hlu : lookupEntry k es with
          | none =>
              simp only [hlu] at hins
              cases hrec : insertPath [] (k2 :: rest2) val leaf with
              | error e => simp [hrec] at hins
              | ok sub' =>
                  simp only [hrec, Except.ok.injEq] at hins
                  subst hins
                  have hsub : noDupEntries sub' = true := ih (by simp [noDupEntries]) hrec
                  exact noDupEntries_append_singleton hnd hlu (by simpa [noDupVal] using hsub)
          | some v0 =>
              simp only [hlu] at hins
              cases v0 with
              | tlTable sub =>
                  cases hrec : insertPath sub (k2 :: rest2) val leaf with
                  | error e => simp [hrec] at hins
                  | ok sub' =>
                      simp only [hrec, Except.ok.injEq] at hins
                      subst hins
                      have hsub0 : noDupEntries sub = true := by
                        have hval := noDupVal_of_lookupEntry hnd hlu
                        simpa [noDupVal] using hval
                      have hsub' : noDupEntries sub' = true := ih hsub0 hrec
                      exact noDupEntries_replaceEntry hnd (by simpa [noDupVal] using hsub')
              | tlBool _ | tlInt _ | tlStr _ | tlArr _ =>
                  simp at hins

/-- Theorem 2: `applyHeader` preserves recursive key uniqueness. -/
theorem applyHeader_preserves_noDup {st st' : DocState} {path : KeyPath}
    (hnd : noDupEntries st.root = true)
    (h : applyHeader st path = .ok st') :
    noDupEntries st'.root = true := by
  cases path with
  | nil => simp [applyHeader] at h
  | cons k rest =>
      simp only [applyHeader] at h
      split at h
      · simp at h
      · cases hins : insertPath st.root (k :: rest) (.tlBool false) false with
        | error e => simp [hins] at h
        | ok root' =>
            simp [hins] at h
            subst h
            exact insertPath_preserves_noDup hnd (by simp [noDupVal]) hins

/-- Theorem 3: `applyKv` preserves recursive key uniqueness. -/
theorem applyKv_preserves_noDup {st st' : DocState} {ksegs : KeyPath} {val : TomlVal}
    (hnd : noDupEntries st.root = true)
    (h : applyKv st ksegs val = .ok st') :
    noDupEntries st'.root = true := by
  cases ksegs with
  | nil => simp [applyKv] at h
  | cons k rest =>
      simp only [applyKv] at h
      split at h
      · simp at h
      · rename_i hnv
        have hv : noDupVal val = true := by
          cases hval : noDupVal val
          · simp [hval] at hnv
          · rfl
        split at h
        · simp at h
        · cases hins : insertPath st.root (st.cur ++ k :: rest) val true with
          | error e => simp [hins] at h
          | ok root' =>
              simp [hins] at h
              subst h
              exact insertPath_preserves_noDup hnd hv hins

private theorem evalDocFrom_preserves_noDup {stmts : List DocStmt} {st0 st : DocState}
    (hnd : noDupEntries st0.root = true)
    (h : evalDocFrom st0 stmts = .ok st) :
    noDupEntries st.root = true := by
  induction stmts generalizing st0 with
  | nil =>
      simp [evalDocFrom] at h
      subst h
      exact hnd
  | cons stmt rest ih =>
      cases stmt with
      | header p =>
          simp only [evalDocFrom] at h
          cases hap : applyHeader st0 p with
          | error e => simp [hap] at h
          | ok st1 =>
              simp only [hap] at h
              exact ih (applyHeader_preserves_noDup hnd hap) h
      | kv ks v =>
          simp only [evalDocFrom] at h
          cases hap : applyKv st0 ks v with
          | error e => simp [hap] at h
          | ok st1 =>
              simp only [hap] at h
              exact ih (applyKv_preserves_noDup hnd hap) h

/-- Theorem 4: Every accepted TOML document produces a recursively duplicate-free AST. -/
theorem evalDoc_preserves_noDup {stmts : List DocStmt} {st : DocState}
    (h : evalDoc stmts = .ok st) :
    noDupVal (.tlTable st.root) = true := by
  simpa [noDupVal] using evalDocFrom_preserves_noDup (by simp [noDupEntries]) h

private theorem evalInlineTableEntriesGo_preserves_noDup
    {entries : List (KeyPath × TomlVal)} {ar es : TomlEntries} {sealed : KindMap}
    (hnd : noDupEntries ar = true)
    (h : evalInlineTableEntriesGo ar sealed entries = .ok es) :
    noDupEntries es = true := by
  induction entries generalizing ar sealed with
  | nil =>
      simp [evalInlineTableEntriesGo] at h
      subst h
      exact hnd
  | cons entry rest ih =>
      rcases entry with ⟨ks, v⟩
      cases ks with
      | nil => simp [evalInlineTableEntriesGo] at h
      | cons k krest =>
          simp only [evalInlineTableEntriesGo] at h
          split at h
          · simp at h
          · rename_i hnv
            have hv : noDupVal v = true := by
              cases hv' : noDupVal v
              · simp [hv'] at hnv
              · rfl
            split at h
            · simp at h
            · cases hins : insertPath ar (k :: krest) v true with
              | error e => simp [hins] at h
              | ok ar' =>
                  simp only [hins] at h
                  exact ih (insertPath_preserves_noDup hnd hv hins) h

/-- Theorem 5: Every accepted inline table `{ ... }` has strictly unique keys at every depth. -/
theorem evalInlineTableEntries_preserves_noDup {entries : List (KeyPath × TomlVal)} {es : TomlEntries}
    (h : evalInlineTableEntries entries = .ok es) :
    noDupEntries es = true :=
  evalInlineTableEntriesGo_preserves_noDup (by simp [noDupEntries]) h

-- Helper lemmas for `getPathKind` and `setPathKind`

theorem getPathKind_setPathKind_same (km : KindMap) (p : KeyPath) (k : PathKind) :
    getPathKind (setPathKind km p k) p = k := by
  simp [getPathKind, setPathKind]

theorem getPathKind_setPathKind_other (km : KindMap) {p q : KeyPath} (hne : p ≠ q) (k : PathKind) :
    getPathKind (setPathKind km p k) q = getPathKind km q := by
  have henc : encodePathKey p ≠ encodePathKey q := fun h => hne (encodePathKey_injective h)
  have hbeq : (encodePathKey p == encodePathKey q) = false := beq_false_of_ne henc
  simp [getPathKind, setPathKind, hbeq]

/-- Theorem 6: Redefining an already declared `[path]` header ALWAYS fails with `.duplicateKey`. -/
theorem applyHeader_rejects_redefined_header {st st1 : DocState} {path : KeyPath}
    (h1 : applyHeader st path = .ok st1) :
    applyHeader st1 path = .error .duplicateKey := by
  cases path with
  | nil => simp [applyHeader] at h1
  | cons k rest =>
      simp only [applyHeader] at h1
      split at h1
      · simp at h1
      · cases hins : insertPath st.root (k :: rest) (.tlBool false) false with
        | error e => simp [hins] at h1
        | ok root' =>
            simp [hins] at h1
            subst h1
            simp [applyHeader, getPathKind_setPathKind_same]

/-- Theorem 7: Declaring `[a]` after dotted-key assignment `a.b = v` ALWAYS fails with `.duplicateKey`. -/
theorem applyHeader_rejects_dotted_table {st st1 : DocState} {a b : Bytes} {val : TomlVal}
    (hcur : st.cur = [])
    (h1 : applyKv st [a, b] val = .ok st1) :
    applyHeader st1 [a] = .error .duplicateKey := by
  simp only [applyKv] at h1
  split at h1
  · simp at h1
  · split at h1
    · simp at h1
    · cases hins : insertPath st.root (st.cur ++ [a, b]) val true with
      | error e => simp [hins] at h1
      | ok root' =>
          simp [hins] at h1
          subst h1
          have hkind : getPathKind (recordDottedPrefixes [] [a, b] st.kinds) [a] ≠ .none := by
            simp only [recordDottedPrefixes, strictExtendedPrefixes, List.nil_append, List.foldl]
            cases hk : getPathKind st.kinds [a] with
            | none => simp [getPathKind_setPathKind_same]
            | header | dotted | sealed => simp [hk]
          have hne_ab : [a, b] ≠ [a] := by
            intro h
            injection h with _ h2
            cases h2
          cases val with
          | tlTable _ =>
              simp only [applyHeader, hcur, List.nil_append]
              rw [getPathKind_setPathKind_other _ hne_ab]
              have hne_b : (getPathKind (recordDottedPrefixes [] [a, b] st.kinds) [a] != .none) = true :=
                bne_iff_ne.mpr hkind
              simp [hne_b]
          | tlBool _ | tlInt _ | tlStr _ | tlArr _ =>
              simp only [applyHeader, hcur]
              have hne_b : (getPathKind (recordDottedPrefixes [] [a, b] st.kinds) [a] != .none) = true :=
                bne_iff_ne.mpr hkind
              simp [hne_b]

/-- Theorem 8: Declaring `[a.b]` under a sealed inline table `a = { ... }` ALWAYS fails with `.duplicateKey`. -/
theorem applyHeader_rejects_under_sealed {st st1 : DocState} {a b : Bytes} {es : TomlEntries}
    (hcur : st.cur = [])
    (h1 : applyKv st [a] (.tlTable es) = .ok st1) :
    applyHeader st1 [a, b] = .error .duplicateKey := by
  simp only [applyKv] at h1
  split at h1
  · simp at h1
  · split at h1
    · simp at h1
    · cases hins : insertPath st.root (st.cur ++ [a]) (.tlTable es) true with
      | error e => simp [hins] at h1
      | ok root' =>
          simp [hins] at h1
          subst h1
          simp [applyHeader, hcur, hasPrefixKind, strictExtendedPrefixes,
                getPathKind_setPathKind_same]

/-- Theorem 9: Mutating a sealed inline table via dotted key `a.b = v` ALWAYS fails with `.duplicateKey`. -/
theorem applyKv_rejects_sealed_mutation {st st1 : DocState} {a b : Bytes}
    {es : TomlEntries} {val : TomlVal}
    (hcur : st.cur = [])
    (hv : noDupVal val = true)
    (h1 : applyKv st [a] (.tlTable es) = .ok st1) :
    applyKv st1 [a, b] val = .error .duplicateKey := by
  simp only [applyKv] at h1
  split at h1
  · simp at h1
  · split at h1
    · simp at h1
    · cases hins : insertPath st.root (st.cur ++ [a]) (.tlTable es) true with
      | error e => simp [hins] at h1
      | ok root' =>
          simp [hins] at h1
          subst h1
          simp [applyKv, hcur, hv, hasPrefixKind, strictExtendedPrefixes,
                getPathKind_setPathKind_same]

/-- Theorem 10: Extending an explicit `[a]` header via root dotted key `a.b = v` fails with `.duplicateKey`. -/
theorem applyKv_rejects_header_prefix_extension {st : DocState} {a b : Bytes} {val : TomlVal}
    (hcur : st.cur = [])
    (hhdr : getPathKind st.kinds [a] = .header)
    (hv : noDupVal val = true) :
    applyKv st [a, b] val = .error .duplicateKey := by
  simp [applyKv, hcur, hv, hasPrefixKind, strictExtendedPrefixes, hhdr]

-- Lookup & Exact AST Preservation Lemmas

theorem lookupEntry_append_new {es : TomlEntries} {k : Bytes} {v : TomlVal}
    (habs : lookupEntry k es = none) :
    lookupEntry k (es ++ [(k, v)]) = some v := by
  induction es with
  | nil => simp [lookupEntry]
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      simp only [lookupEntry] at habs
      by_cases h : k' = k
      · subst h
        simp at habs
      · have hbeq : (k' == k) = false := beq_false_of_ne h
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at habs
        simp [lookupEntry, hbeq, ih habs]

theorem lookupEntry_append_other {es : TomlEntries} {k q : Bytes} {v : TomlVal}
    (hne : k ≠ q) :
    lookupEntry q (es ++ [(k, v)]) = lookupEntry q es := by
  induction es with
  | nil =>
      have hbeq : (k == q) = false := beq_false_of_ne hne
      simp [lookupEntry, hbeq]
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      simp only [List.cons_append, lookupEntry]
      split
      · rfl
      · exact ih

theorem lookupEntry_replaceEntry_same {es : TomlEntries} {k : Bytes} {v0 v : TomlVal}
    (hex : lookupEntry k es = some v0) :
    lookupEntry k (replaceEntry k v es) = some v := by
  induction es with
  | nil => simp [lookupEntry] at hex
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      simp only [lookupEntry] at hex
      by_cases h : k' = k
      · subst h
        simp [replaceEntry, lookupEntry]
      · have hbeq : (k' == k) = false := beq_false_of_ne h
        simp only [hbeq, Bool.false_eq_true, ↓reduceIte] at hex
        simp [replaceEntry, lookupEntry, hbeq, ih hex]

theorem lookupEntry_replaceEntry_other {es : TomlEntries} {k q : Bytes} {v : TomlVal}
    (hne : k ≠ q) :
    lookupEntry q (replaceEntry k v es) = lookupEntry q es := by
  induction es with
  | nil => simp [replaceEntry, lookupEntry]
  | cons head tail ih =>
      rcases head with ⟨k', v'⟩
      by_cases h : k' = k
      · subst h
        have hbeq : (k' == q) = false := beq_false_of_ne hne
        simp [replaceEntry, lookupEntry, hbeq]
      · have hbeq : (k' == k) = false := beq_false_of_ne h
        simp only [replaceEntry, hbeq, Bool.false_eq_true, ↓reduceIte, lookupEntry]
        split
        · rfl
        · exact ih

theorem lookupPath_nil (q : KeyPath) : lookupPath [] q = none := by
  cases q with
  | nil => rfl
  | cons k rest =>
      cases rest with
      | nil => rfl
      | cons _ _ => rfl

/-- Theorem 11: Exact AST Insertion Preservation — inserting `val` at `path` makes `lookupPath` return `some val`. -/
theorem insertPath_lookup_inserted {es es' : TomlEntries} {path : KeyPath} {val : TomlVal}
    (hins : insertPath es path val true = .ok es') :
    lookupPath es' path = some val := by
  induction path generalizing es es' with
  | nil => simp [insertPath] at hins
  | cons k rest ih =>
      cases rest with
      | nil =>
          simp only [insertPath, ↓reduceIte] at hins
          cases hlu : lookupEntry k es with
          | some _ => simp [hlu] at hins
          | none =>
              simp [hlu] at hins
              subst hins
              simp [lookupPath, lookupEntry_append_new hlu]
      | cons k2 rest2 =>
          simp only [insertPath] at hins
          cases hlu : lookupEntry k es with
          | none =>
              simp only [hlu] at hins
              cases hrec : insertPath [] (k2 :: rest2) val true with
              | error e => simp [hrec] at hins
              | ok sub' =>
                  simp only [hrec, Except.ok.injEq] at hins
                  subst hins
                  simp [lookupPath, lookupEntry_append_new hlu, ih hrec]
          | some v0 =>
              simp only [hlu] at hins
              cases v0 with
              | tlTable sub =>
                  cases hrec : insertPath sub (k2 :: rest2) val true with
                  | error e => simp [hrec] at hins
                  | ok sub' =>
                      simp only [hrec, Except.ok.injEq] at hins
                      subst hins
                      simp [lookupPath, lookupEntry_replaceEntry_same hlu, ih hrec]
              | tlBool _ | tlInt _ | tlStr _ | tlArr _ =>
                  simp at hins

/-- Theorem 12: Duplicate Leaf Rejection — inserting a second leaf at the same `path` ALWAYS fails with `.duplicateKey`. -/
theorem insertPath_rejects_duplicate_leaf {es es1 : TomlEntries} {path : KeyPath} {v1 v2 : TomlVal}
    (h1 : insertPath es path v1 true = .ok es1) :
    insertPath es1 path v2 true = .error .duplicateKey := by
  induction path generalizing es es1 with
  | nil => simp [insertPath] at h1
  | cons k rest ih =>
      cases rest with
      | nil =>
          simp only [insertPath, ↓reduceIte] at h1
          cases hlu : lookupEntry k es with
          | some _ => simp [hlu] at h1
          | none =>
              simp [hlu] at h1
              subst h1
              simp [insertPath, lookupEntry_append_new hlu]
      | cons k2 rest2 =>
          simp only [insertPath] at h1
          cases hlu : lookupEntry k es with
          | none =>
              simp only [hlu] at h1
              cases hrec : insertPath [] (k2 :: rest2) v1 true with
              | error e => simp [hrec] at h1
              | ok sub' =>
                  simp only [hrec, Except.ok.injEq] at h1
                  subst h1
                  simp [insertPath, lookupEntry_append_new hlu, ih hrec]
          | some v0 =>
              simp only [hlu] at h1
              cases v0 with
              | tlTable sub =>
                  cases hrec : insertPath sub (k2 :: rest2) v1 true with
                  | error e => simp [hrec] at h1
                  | ok sub' =>
                      simp only [hrec, Except.ok.injEq] at h1
                      subst h1
                      simp [insertPath, lookupEntry_replaceEntry_same hlu, ih hrec]
              | tlBool _ | tlInt _ | tlStr _ | tlArr _ =>
                  simp at h1

/-- Theorem 13: Scalar-vs-Table Conflict Rejection — descending through a scalar leaf fails with `.duplicateKey`. -/
theorem insertPath_rejects_scalar_descent {es es1 : TomlEntries} {k sub : Bytes} {n : Int} {v2 : TomlVal}
    (h1 : insertPath es [k] (.tlInt n) true = .ok es1) :
    insertPath es1 [k, sub] v2 true = .error .duplicateKey := by
  simp only [insertPath, ↓reduceIte] at h1
  cases hlu : lookupEntry k es with
  | some _ => simp [hlu] at h1
  | none =>
      simp [hlu] at h1
      subst h1
      simp [insertPath, lookupEntry_append_new hlu]

/-- Disjointness predicate: two paths diverge at some segment before either terminates. -/
def DisjointPaths : KeyPath → KeyPath → Prop
  | [], _ => False
  | _, [] => False
  | k1 :: r1, k2 :: r2 => k1 ≠ k2 ∨ DisjointPaths r1 r2

private theorem insertPath_lookupEntry_other {es es' : TomlEntries} {k1 k2 : Bytes}
    {r1 : KeyPath} {val : TomlVal} {leaf : Bool}
    (hne : k1 ≠ k2)
    (hins : insertPath es (k1 :: r1) val leaf = .ok es') :
    lookupEntry k2 es' = lookupEntry k2 es := by
  cases r1 with
  | nil =>
      simp only [insertPath] at hins
      cases leaf with
      | true =>
          simp only [↓reduceIte] at hins
          cases hlu : lookupEntry k1 es with
          | some _ => simp [hlu] at hins
          | none =>
              simp [hlu] at hins
              subst hins
              exact lookupEntry_append_other hne
      | false =>
          simp only [Bool.false_eq_true, ↓reduceIte] at hins
          cases hlu : lookupEntry k1 es with
          | none =>
              simp [hlu] at hins
              subst hins
              exact lookupEntry_append_other hne
          | some v0 =>
              cases v0 with
              | tlTable _ =>
                  simp [hlu] at hins
                  subst hins
                  rfl
              | tlBool _ | tlInt _ | tlStr _ | tlArr _ =>
                  simp [hlu] at hins
  | cons k1' r1' =>
      simp only [insertPath] at hins
      cases hlu : lookupEntry k1 es with
      | none =>
          simp only [hlu] at hins
          cases hrec : insertPath [] (k1' :: r1') val leaf with
          | error e => simp [hrec] at hins
          | ok sub' =>
              simp only [hrec, Except.ok.injEq] at hins
              subst hins
              exact lookupEntry_append_other hne
      | some v0 =>
          simp only [hlu] at hins
          cases v0 with
          | tlTable sub =>
              cases hrec : insertPath sub (k1' :: r1') val leaf with
              | error e => simp [hrec] at hins
              | ok sub' =>
                  simp only [hrec, Except.ok.injEq] at hins
                  subst hins
                  exact lookupEntry_replaceEntry_other hne
          | tlBool _ | tlInt _ | tlStr _ | tlArr _ =>
              simp at hins

/-- Theorem 14: Exact Disjoint-Path AST Preservation — inserting at `p` leaves every disjoint path `q` untouched. -/
theorem insertPath_lookup_disjoint {es es' : TomlEntries} {p q : KeyPath} {val : TomlVal} {leaf : Bool}
    (hdisj : DisjointPaths p q)
    (hins : insertPath es p val leaf = .ok es') :
    lookupPath es' q = lookupPath es q := by
  induction p generalizing es es' q with
  | nil => cases hdisj
  | cons k1 r1 ih =>
      cases q with
      | nil => cases hdisj
      | cons k2 r2 =>
          by_cases hk : k1 = k2
          · subst hk
            have hsub_disj : DisjointPaths r1 r2 := by
              cases hdisj with
              | inl hne => exact False.elim (hne rfl)
              | inr hs => exact hs
            cases r1 with
            | nil => cases hsub_disj
            | cons k1' r1' =>
                cases r2 with
                | nil => cases hsub_disj
                | cons k2' r2' =>
                    simp only [insertPath] at hins
                    cases hlu : lookupEntry k1 es with
                    | none =>
                        simp only [hlu] at hins
                        cases hrec : insertPath [] (k1' :: r1') val leaf with
                        | error e => simp [hrec] at hins
                        | ok sub' =>
                            simp only [hrec, Except.ok.injEq] at hins
                            subst hins
                            have hih := ih hsub_disj hrec
                            simp [lookupPath, lookupEntry_append_new hlu, hlu, hih, lookupPath_nil]
                    | some v0 =>
                        simp only [hlu] at hins
                        cases v0 with
                        | tlTable sub =>
                            cases hrec : insertPath sub (k1' :: r1') val leaf with
                            | error e => simp [hrec] at hins
                            | ok sub' =>
                                simp only [hrec, Except.ok.injEq] at hins
                                subst hins
                                have hih := ih hsub_disj hrec
                                simp [lookupPath, lookupEntry_replaceEntry_same hlu, hlu, hih]
                        | tlBool _ | tlInt _ | tlStr _ | tlArr _ =>
                            simp at hins
          · have htop := insertPath_lookupEntry_other hk hins
            cases r2 with
            | nil => simp [lookupPath, htop]
            | cons k2' r2' => simp [lookupPath, htop]

/-- Theorem 15: Implicit Super-Table Promotion — `[a.b]` followed by `[a]` succeeds cleanly. -/
theorem applyHeader_allows_implicit_supertable (a b : Bytes) :
    ∃ st1 st2,
      applyHeader {} [a, b] = .ok st1 ∧
      applyHeader st1 [a] = .ok st2 ∧
      st2.cur = [a] := by
  refine ⟨{ root := [(a, .tlTable [(b, .tlTable [])])],
            kinds := setPathKind [] [a, b] .header,
            cur := [a, b] },
          { root := [(a, .tlTable [(b, .tlTable [])])],
            kinds := setPathKind (setPathKind [] [a, b] .header) [a] .header,
            cur := [a] },
          ?_, ?_, rfl⟩
  · simp [applyHeader, getPathKind, hasPrefixKind, strictExtendedPrefixes, insertPath, lookupEntry]
  · have hne : [a, b] ≠ [a] := by
      intro h
      injection h with _ h2
      cases h2
    have hkind : getPathKind (setPathKind [] [a, b] .header) [a] = .none := by
      rw [getPathKind_setPathKind_other _ hne]
      rfl
    simp [applyHeader, hkind, hasPrefixKind, strictExtendedPrefixes, insertPath, lookupEntry]

-- ============================================================================
-- Section 5: TOML v1.0 String Escape / Unescape & Key Round-Trip Soundness
-- ============================================================================

/-- Converts a nibble `0..15` to its uppercase ASCII hex byte (`'0'..'9'`, `'A'..'F'`). -/
def hexNibbleUpper (n : Nat) : Nat :=
  if n < 10 then chZERO + n else chUA + (n - 10)

/-- Parses an ASCII hex byte (`'0'..'9'`, `'A'..'F'`, `'a'..'f'`) into `0..15`. -/
def parseHexNibble (b : Nat) : Option Nat :=
  if chZERO ≤ b ∧ b ≤ chNINE then some (b - chZERO)
  else if chUA ≤ b ∧ b ≤ chUF then some (10 + (b - chUA))
  else if chLA ≤ b ∧ b ≤ chLF_CH then some (10 + (b - chLA))
  else none

/-- Escapes a single byte according to TOML v1.0 basic string rules (`escape_toml_str`). -/
def escapeByte (b : Nat) : Bytes :=
  if b == chBS then [chBSLASH, chLB]
  else if b == chTAB then [chBSLASH, chLT]
  else if b == chLF then [chBSLASH, chLN]
  else if b == chFF then [chBSLASH, chLF_CH]
  else if b == chCR then [chBSLASH, chLR]
  else if b == chDQ then [chBSLASH, chDQ]
  else if b == chBSLASH then [chBSLASH, chBSLASH]
  else if b < chSP || b == chDEL then
    [chBSLASH, chLU, chZERO, chZERO, hexNibbleUpper (b / 16), hexNibbleUpper (b % 16)]
  else [b]

/-- Escapes all bytes of a string payload (without outer quotes). -/
def escapeBytes : Bytes → Bytes
  | [] => []
  | b :: rest => escapeByte b ++ escapeBytes rest

/-- Canonical TOML v1.0 basic double-quoted string literal (`escape_toml_str`). -/
def escapeTomlStr (s : Bytes) : Bytes :=
  [chDQ] ++ escapeBytes s ++ [chDQ]

/-- Strict TOML v1.0 basic string body unescaper (`\b`, `\t`, `\n`, `\f`, `\r`, `\"`, `\\`, `\uXXXX`). -/
def unescapeTomlBody : Bytes → Except TomlErr Bytes
  | [] => .ok []
  | b :: rest =>
      if b == chBSLASH then
        match rest with
        | [] => .error .unterminated
        | c :: rest' =>
            if c == chLB then (unescapeTomlBody rest').map (chBS :: ·)
            else if c == chLT then (unescapeTomlBody rest').map (chTAB :: ·)
            else if c == chLN then (unescapeTomlBody rest').map (chLF :: ·)
            else if c == chLF_CH then (unescapeTomlBody rest').map (chFF :: ·)
            else if c == chLR then (unescapeTomlBody rest').map (chCR :: ·)
            else if c == chDQ then (unescapeTomlBody rest').map (chDQ :: ·)
            else if c == chBSLASH then (unescapeTomlBody rest').map (chBSLASH :: ·)
            else if c == chLU then
              match rest' with
              | h1 :: h2 :: h3 :: h4 :: tail =>
                  match parseHexNibble h1, parseHexNibble h2, parseHexNibble h3, parseHexNibble h4 with
                  | some n1, some n2, some n3, some n4 =>
                      let cp := n1 * 4096 + n2 * 256 + n3 * 16 + n4
                      (unescapeTomlBody tail).map (cp :: ·)
                  | _, _, _, _ => .error .invalidEscape
              | _ => .error .unterminated
            else .error .invalidEscape
      else if b == chDQ then
        .error .syntaxError
      else if b < chSP || b == chDEL then
        .error .invalidEscape
      else
        (unescapeTomlBody rest).map (b :: ·)

/-- Extracts the inner body of a double-quoted basic string literal `"..."`. -/
def stripOuterQuotes (bs : Bytes) : Except TomlErr Bytes :=
  match bs with
  | c :: rest =>
      if c != chDQ then .error .syntaxError
      else
        match rest.reverse with
        | last :: revBody =>
            if last != chDQ then .error .unterminated
            else .ok revBody.reverse
        | [] => .error .unterminated
  | [] => .error .syntaxError

/-- Strict TOML v1.0 basic double-quoted string parser. -/
def unescapeTomlStr (bs : Bytes) : Except TomlErr Bytes :=
  match stripOuterQuotes bs with
  | .error e => .error e
  | .ok body => unescapeTomlBody body

/-- Predicate for valid TOML bare key bytes: `[A-Za-z0-9_-]`. -/
def isBareKeyByte (b : Nat) : Bool :=
  (chUA ≤ b && b ≤ chUZ) || (chLA ≤ b && b ≤ chLZ) ||
  (chZERO ≤ b && b ≤ chNINE) || (b == chDASH) || (b == chUNDER)

/-- Checks whether a key can be formatted as a bare TOML key. -/
def isBareKey (k : Bytes) : Bool :=
  !k.isEmpty && k.all isBareKeyByte

/-- Formats a TOML key as bare when valid, or as an escaped basic string otherwise (`format_toml_key`). -/
def formatTomlKey (k : Bytes) : Bytes :=
  if isBareKey k then k else escapeTomlStr k

/-- Parses a single TOML key (either double-quoted basic string or bare key). -/
def parseTomlKey (bs : Bytes) : Except TomlErr Bytes :=
  match bs with
  | [] => .error .invalidKey
  | c :: _ =>
      if c == chDQ then unescapeTomlStr bs
      else if isBareKey bs then .ok bs
      else .error .invalidKey

/-- Theorem 16: Uppercase hex nibble encoding round-trips through `parseHexNibble`. -/
theorem parseHexNibble_hexNibbleUpper {n : Nat} (hn : n < 16) :
    parseHexNibble (hexNibbleUpper n) = some n := by
  match n, hn with
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _
  | 8, _ | 9, _ | 10, _ | 11, _ | 12, _ | 13, _ | 14, _ | 15, _ => rfl
  | _ + 16, h => omega

/-- Theorem 17: Single-byte escape/unescape composition lemma for every byte `b < 256`. -/
theorem unescapeTomlBody_escapeByte_append {b : Nat} (hb : b < 256) (rest : Bytes) :
    unescapeTomlBody (escapeByte b ++ rest) = (unescapeTomlBody rest).map (b :: ·) := by
  by_cases h8 : b = chBS
  · subst h8
    change unescapeTomlBody (chBSLASH :: chLB :: rest) = _
    conv => lhs; unfold unescapeTomlBody
    rfl
  by_cases h9 : b = chTAB
  · subst h9
    change unescapeTomlBody (chBSLASH :: chLT :: rest) = _
    conv => lhs; unfold unescapeTomlBody
    rfl
  by_cases h10 : b = chLF
  · subst h10
    change unescapeTomlBody (chBSLASH :: chLN :: rest) = _
    conv => lhs; unfold unescapeTomlBody
    rfl
  by_cases h12 : b = chFF
  · subst h12
    change unescapeTomlBody (chBSLASH :: chLF_CH :: rest) = _
    conv => lhs; unfold unescapeTomlBody
    rfl
  by_cases h13 : b = chCR
  · subst h13
    change unescapeTomlBody (chBSLASH :: chLR :: rest) = _
    conv => lhs; unfold unescapeTomlBody
    rfl
  by_cases h34 : b = chDQ
  · subst h34
    change unescapeTomlBody (chBSLASH :: chDQ :: rest) = _
    conv => lhs; unfold unescapeTomlBody
    rfl
  by_cases h92 : b = chBSLASH
  · subst h92
    change unescapeTomlBody (chBSLASH :: chBSLASH :: rest) = _
    conv => lhs; unfold unescapeTomlBody
    rfl
  by_cases hctrl : b < chSP ∨ b = chDEL
  · have hctrlB : (b < chSP || b == chDEL) = true := by
      cases hctrl with
      | inl hlt => simp [hlt]
      | inr heq => simp [heq]
    have hesc : escapeByte b =
        [chBSLASH, chLU, chZERO, chZERO, hexNibbleUpper (b / 16), hexNibbleUpper (b % 16)] := by
      unfold escapeByte
      simp [h8, h9, h10, h12, h13, h34, h92, hctrlB]
    rw [hesc]
    have hhi : b / 16 < 16 := by omega
    have hlo : b % 16 < 16 := by omega
    have hp0 : parseHexNibble chZERO = some 0 := by decide
    have hphi := parseHexNibble_hexNibbleUpper hhi
    have hplo := parseHexNibble_hexNibbleUpper hlo
    have hcp : 0 * 4096 + 0 * 256 + (b / 16) * 16 + b % 16 = b := by omega
    simp only [List.cons_append, List.nil_append]
    conv => lhs; unfold unescapeTomlBody
    simp only [beq_self_eq_true, ↓reduceIte, hp0, hphi, hplo, hcp,
               chBSLASH, chLU, chLB, chLT, chLN, chLF_CH, chLR, chDQ]
    rfl
  · have hctrlB : (b < chSP || b == chDEL) = false := by
      simp only [Bool.or_eq_false_iff, decide_eq_false_iff_not, beq_eq_false_iff_ne]
      exact ⟨fun h => hctrl (Or.inl h), fun h => hctrl (Or.inr h)⟩
    have hesc : escapeByte b = [b] := by
      unfold escapeByte
      simp [h8, h9, h10, h12, h13, h34, h92, hctrlB]
    rw [hesc]
    simp only [List.singleton_append]
    conv => lhs; unfold unescapeTomlBody
    simp [h34, h92, hctrlB]

/-- Theorem 18: Exact Body Escape/Unescape Round-Trip for all valid byte sequences. -/
theorem unescapeTomlBody_escapeBytes_roundtrip {bs : Bytes} (hv : ValidBytes bs) :
    unescapeTomlBody (escapeBytes bs) = .ok bs := by
  induction bs with
  | nil => rfl
  | cons b rest ih =>
      have hb : b < 256 := hv b (List.Mem.head rest)
      have hrest : ValidBytes rest := fun x hx => hv x (List.Mem.tail b hx)
      simp only [escapeBytes]
      rw [unescapeTomlBody_escapeByte_append hb (escapeBytes rest), ih hrest]
      rfl

theorem stripOuterQuotes_escapeTomlStr (bs : Bytes) :
    stripOuterQuotes (escapeTomlStr bs) = .ok (escapeBytes bs) := by
  unfold stripOuterQuotes escapeTomlStr
  simp

/-- Theorem 19: Exact Quoted TOML String Escape/Unescape Round-Trip (`unescapeTomlStr ∘ escapeTomlStr = ok`). -/
theorem unescapeTomlStr_escapeTomlStr_roundtrip {bs : Bytes} (hv : ValidBytes bs) :
    unescapeTomlStr (escapeTomlStr bs) = .ok bs := by
  unfold unescapeTomlStr
  rw [stripOuterQuotes_escapeTomlStr]
  exact unescapeTomlBody_escapeBytes_roundtrip hv

/-- Theorem 20: Canonical TOML String Escaping is Strictly Injective on all valid byte sequences. -/
theorem escapeTomlStr_injective {bs₁ bs₂ : Bytes}
    (hv₁ : ValidBytes bs₁) (hv₂ : ValidBytes bs₂)
    (heq : escapeTomlStr bs₁ = escapeTomlStr bs₂) :
    bs₁ = bs₂ := by
  have h1 := congrArg unescapeTomlStr heq
  rw [unescapeTomlStr_escapeTomlStr_roundtrip hv₁,
      unescapeTomlStr_escapeTomlStr_roundtrip hv₂] at h1
  injection h1

/-- Theorem 21: `formatTomlKey` round-trips losslessly through `parseTomlKey` for every valid byte key. -/
theorem parseTomlKey_formatTomlKey_roundtrip {k : Bytes} (hv : ValidBytes k) :
    parseTomlKey (formatTomlKey k) = .ok k := by
  unfold formatTomlKey
  by_cases hbare : isBareKey k = true
  · simp only [hbare, ↓reduceIte]
    cases k with
    | nil => simp [isBareKey] at hbare
    | cons c cs =>
        unfold parseTomlKey
        have hc : isBareKeyByte c = true := by
          simp [isBareKey] at hbare
          exact hbare.1
        have hneq : (c == chDQ) = false := by
          unfold isBareKeyByte at hc
          simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hc
          apply beq_false_of_ne
          dsimp [chDQ, chUA, chUZ, chLA, chLZ, chZERO, chNINE, chDASH, chUNDER] at hc ⊢
          omega
        simp [hneq, hbare]
  · have hfalse : isBareKey k = false := Bool.eq_false_iff.mpr hbare
    simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
    have hparse : parseTomlKey (escapeTomlStr k) = unescapeTomlStr (escapeTomlStr k) := rfl
    rw [hparse]
    exact unescapeTomlStr_escapeTomlStr_roundtrip hv

/-- Theorem 22: `unescapeTomlBody` rejects unknown escape sequences (e.g., `\q`) with `.invalidEscape`. -/
theorem unescapeTomlBody_rejects_unknown_escape (rest : Bytes) :
    unescapeTomlBody (chBSLASH :: 113 :: rest) = .error .invalidEscape := by
  conv => lhs; unfold unescapeTomlBody
  rfl

/-- Theorem 23: `unescapeTomlBody` rejects a dangling trailing backslash with `.unterminated`. -/
theorem unescapeTomlBody_rejects_trailing_backslash :
    unescapeTomlBody [chBSLASH] = .error .unterminated := rfl

/-- Theorem 24: Combined Z25 Document & Escape Preservation Theorem —
    a valid document preserves recursive key uniqueness, exact AST lookup, and lossless string escaping. -/
theorem z25_document_and_escape_soundness {stmts : List DocStmt} {st : DocState}
    {path : KeyPath} {s : Bytes}
    (hdoc : evalDoc stmts = .ok st)
    (hlu : lookupPath st.root path = some (.tlStr s))
    (hs : ValidBytes s) :
    noDupVal (.tlTable st.root) = true ∧
    unescapeTomlStr (escapeTomlStr s) = .ok s ∧
    lookupPath st.root path = some (.tlStr s) :=
  ⟨evalDoc_preserves_noDup hdoc, unescapeTomlStr_escapeTomlStr_roundtrip hs, hlu⟩

-- ============================================================================
-- Section 6: Negative-Control Refutation Theorems (`¬ ...`)
-- ============================================================================

/-- Buggy Variant 1: Naive slash-delimited path encoding without length prefixes. -/
def buggySlashEncode : KeyPath → Bytes
  | [] => []
  | seg :: rest => seg ++ [chSLASH] ++ buggySlashEncode rest

/-- Negative Control 1: Naive slash-delimited path encoding is NOT injective (collides `["a/b"]` with `["a", "b"]`). -/
theorem neg_buggy_slash_encode_not_injective :
    ¬ (∀ p₁ p₂ : KeyPath, buggySlashEncode p₁ = buggySlashEncode p₂ → p₁ = p₂) := by
  intro hall
  have hcoll : buggySlashEncode [[97, chSLASH, 98]] = buggySlashEncode [[97], [98]] := rfl
  have heq := hall [[97, chSLASH, 98]] [[97], [98]] hcoll
  cases heq

/-- Buggy Variant 2: Single-key insertion that silently overwrites duplicate keys instead of rejecting them. -/
def buggyOverwriteInsert (es : TomlEntries) (k : Bytes) (v : TomlVal) : Except TomlErr TomlEntries :=
  match lookupEntry k es with
  | some _ => .ok (replaceEntry k v es)
  | none => .ok (es ++ [(k, v)])

/-- Negative Control 2: Overwrite-on-duplicate fails the duplicate-key rejection soundness property. -/
theorem neg_buggy_overwrite_fails_dup_rejection :
    ¬ (∀ (es es1 : TomlEntries) (k : Bytes) (v1 v2 : TomlVal),
        buggyOverwriteInsert es k v1 = .ok es1 →
        buggyOverwriteInsert es1 k v2 = .error .duplicateKey) := by
  intro hall
  have h1 : buggyOverwriteInsert [] [97] (.tlInt 1) = .ok [([97], .tlInt 1)] := rfl
  have h2 := hall [] [([97], .tlInt 1)] [97] (.tlInt 1) (.tlInt 2) h1
  cases h2

/-- Buggy Variant 3: Header application that omits the `PK_SEALED` prefix check. -/
def buggyHeaderNoSealedCheck (st : DocState) (path : KeyPath) : Except TomlErr DocState :=
  match path with
  | [] => .error .invalidKey
  | _ =>
      if getPathKind st.kinds path != .none then
        .error .duplicateKey
      else
        match insertPath st.root path (.tlBool false) false with
        | .error e => .error e
        | .ok root' =>
            .ok { root := root', kinds := setPathKind st.kinds path .header, cur := path }

/-- Negative Control 3: Omitting `PK_SEALED` prefix check allows `[a.b]` to extend sealed inline table `a = { x = 1 }`. -/
theorem neg_buggy_header_no_sealed_check_unsound :
    ¬ (∀ (st st1 : DocState) (a b : Bytes) (es : TomlEntries),
        st.cur = [] →
        applyKv st [a] (.tlTable es) = .ok st1 →
        buggyHeaderNoSealedCheck st1 [a, b] = .error .duplicateKey) := by
  intro hall
  let a : Bytes := [97]
  let b : Bytes := [98]
  let x : Bytes := [120]
  have h1 : applyKv {} [a] (.tlTable [(x, .tlInt 1)]) =
      .ok { root := [(a, .tlTable [(x, .tlInt 1)])],
            kinds := setPathKind [] [a] .sealed,
            cur := [] } := rfl
  have h2 := hall {} _ a b [(x, .tlInt 1)] rfl h1
  cases h2

/-- Buggy Variant 4: Header application that omits `PK_HEADER` redefinition check. -/
def buggyHeaderNoRedefCheck (st : DocState) (path : KeyPath) : Except TomlErr DocState :=
  match path with
  | [] => .error .invalidKey
  | _ =>
      match insertPath st.root path (.tlBool false) false with
      | .error e => .error e
      | .ok root' =>
          .ok { root := root', kinds := setPathKind st.kinds path .header, cur := path }

/-- Negative Control 4: Omitting `PK_HEADER` check permits redefining `[a]` twice without error. -/
theorem neg_buggy_header_no_redef_check_unsound :
    ¬ (∀ (st st1 : DocState) (p : KeyPath),
        buggyHeaderNoRedefCheck st p = .ok st1 →
        buggyHeaderNoRedefCheck st1 p = .error .duplicateKey) := by
  intro hall
  let a : Bytes := [97]
  have h1 : buggyHeaderNoRedefCheck {} [a] =
      .ok { root := [(a, .tlTable [])],
            kinds := setPathKind [] [a] .header,
            cur := [a] } := rfl
  have h2 := hall {} _ [a] h1
  cases h2

/-- Buggy Variant 5: Escaper that forgets to escape backslash (`\`). -/
def buggyEscapeByteNoBackslash (b : Nat) : Bytes :=
  if b == chDQ then [chBSLASH, chDQ] else [b]

def buggyEscapeBytesNoBackslash : Bytes → Bytes
  | [] => []
  | b :: rest => buggyEscapeByteNoBackslash b ++ buggyEscapeBytesNoBackslash rest

/-- Negative Control 5: Forgetting to escape `\` breaks `unescapeTomlBody` round-trip (e.g., on `"\n"`). -/
theorem neg_buggy_escape_no_backslash_breaks_roundtrip :
    ¬ (∀ bs : Bytes, ValidBytes bs →
        unescapeTomlBody (buggyEscapeBytesNoBackslash bs) = .ok bs) := by
  intro hall
  have hv : ValidBytes [chBSLASH, chLN] := by
    intro b hb
    simp [chBSLASH, chLN] at hb
    omega
  have hrt := hall [chBSLASH, chLN] hv
  have hcomp : unescapeTomlBody (buggyEscapeBytesNoBackslash [chBSLASH, chLN]) = .ok [chLF] := rfl
  rw [hcomp] at hrt
  cases hrt

-- ============================================================================
-- Section 7: Executable `rfl` / `decide` Witnesses
-- ============================================================================

private def kA : Bytes := [97]       -- "a"
private def kB : Bytes := [98]       -- "b"
private def kX : Bytes := [120]      -- "x"
private def kY : Bytes := [121]      -- "y"

/-- Witness 1: Implicit super-table `[a.b]` followed by `[a]` succeeds and preserves both values. -/
theorem witness_implicit_supertable_and_lookup :
    (do
      let st ← evalDoc [
        .header [kA, kB],
        .kv [kX] (.tlInt 1),
        .header [kA],
        .kv [kY] (.tlInt 2)
      ]
      pure (lookupPath st.root [kA, kB, kX], lookupPath st.root [kA, kY], noDupVal (.tlTable st.root)))
    = .ok (some (.tlInt 1), some (.tlInt 2), true) := rfl

/-- Witness 2: Duplicate key in the same table is rejected with `.duplicateKey`. -/
theorem witness_duplicate_key_rejected :
    evalDoc [.kv [kA] (.tlInt 1), .kv [kA] (.tlInt 2)] = .error .duplicateKey := rfl

/-- Witness 3: Redefined `[a]` table header is rejected with `.duplicateKey`. -/
theorem witness_redefined_header_rejected :
    evalDoc [.header [kA], .kv [kX] (.tlInt 1), .header [kA]] = .error .duplicateKey := rfl

/-- Witness 4: Sealed inline table mutation (`a = { x = 1 }` then `a.y = 2` or `[a.y]`) is rejected. -/
theorem witness_sealed_inline_table_immutable :
    evalDoc [.kv [kA] (.tlTable [(kX, .tlInt 1)]), .kv [kA, kY] (.tlInt 2)] = .error .duplicateKey ∧
    evalDoc [.kv [kA] (.tlTable [(kX, .tlInt 1)]), .header [kA, kY]] = .error .duplicateKey :=
  ⟨rfl, rfl⟩

/-- Witness 5: Inline table `{ a = { x = 1 }, a.y = 2 }` rejects mutating its nested inline table. -/
theorem witness_inline_table_nested_sealed_rejected :
    evalInlineTableEntries [([kA], .tlTable [(kX, .tlInt 1)]), ([kA, kY], .tlInt 2)]
    = .error .duplicateKey := rfl

/-- Witness 6: Length-prefixed `encodePathKey` separates `["a/b"]` from `["a", "b"]` and `["a:b", "c"]` from `["a", "b:c"]`. -/
theorem witness_encodePathKey_collision_free :
    encodePathKey [[97, chSLASH, 98]] ≠ encodePathKey [[97], [98]] ∧
    encodePathKey [[97, chCOLON, 98], [99]] ≠ encodePathKey [[97], [98, chCOLON, 99]] := by decide

/-- Witness 7: Escape/unescape round-trip preserves control chars, quotes, backslashes, NUL, DEL, and UTF-8 `é`. -/
theorem witness_escape_unescape_full_roundtrip :
    let sample : Bytes := [0, chBS, chTAB, chLF, chFF, chCR, chDQ, chBSLASH, 65, chDEL, 195, 169]
    unescapeTomlStr (escapeTomlStr sample) = .ok sample := rfl

/-- Witness 8: `formatTomlKey` / `parseTomlKey` round-trips both bare keys and quoted keys with punctuation. -/
theorem witness_key_format_parse_roundtrip :
    let bare : Bytes := [115, 101, 114, 118, 101, 114, chUNDER, 49] -- "server_1"
    let quoted : Bytes := [97, 46, 98, chDQ, chBSLASH, 99]          -- a.b"\c
    parseTomlKey (formatTomlKey bare) = .ok bare ∧
    parseTomlKey (formatTomlKey quoted) = .ok quoted := ⟨rfl, rfl⟩

-- ============================================================================
-- Section 8: Zero-Trust Kernel Axiom Audits
-- ============================================================================

#print axioms encodePathKey_injective
#print axioms evalDoc_preserves_noDup
#print axioms evalInlineTableEntries_preserves_noDup
#print axioms applyHeader_rejects_redefined_header
#print axioms applyHeader_rejects_dotted_table
#print axioms applyHeader_rejects_under_sealed
#print axioms applyKv_rejects_sealed_mutation
#print axioms insertPath_lookup_inserted
#print axioms insertPath_lookup_disjoint
#print axioms unescapeTomlStr_escapeTomlStr_roundtrip
#print axioms escapeTomlStr_injective
#print axioms parseTomlKey_formatTomlKey_roundtrip
#print axioms z25_document_and_escape_soundness

end ZedVerify.TomlTableHierarchyKeyConflictSound
