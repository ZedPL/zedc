/-
  Wave 41 — Stage 1 C35 Static Type-Directed `serializeText` Lowering Soundness.
  Models static type-directed `serializeText` lowering (replacing legacy untyped
  `s1_serialize_text` pointer-sniffing in `lower_builtins_ext.zed`, `lower_builtins_rt.zed`,
  and `rt_shim.c`):
  1. Canonical UTF-8 byte-level string escaping (`escapeBytes` / `quoteEscape` / `parseQuoted`):
     - Escapes `"`, `\`, `\n`, `\r`, `\t`, and all ASCII control bytes `< 0x20` / `0x7F` as `\xHH`.
     - Passes all multi-byte UTF-8 bytes (`≥ 0x80`) through byte-for-byte unchanged.
     - Proves unconditional prefix-free round-trip `parseQuoted (quoteEscape bs ++ rest) = some (bs, rest)`,
       injectivity, and zero delimiter collision.
  2. Canonical scalar codecs (`Int`, `Bool`, `F64` exact IEEE-754 bitpattern, `Atom`):
     - Prefix-free streaming parsers and exact round-trip theorems.
     - Pairwise disjoint top-level leading tags (no ambiguity between `int`, `bool`, `f64`,
       `str`, `atom`, `arr`, and `struct`).
  3. Compile-time serializability gate (`lowerSerializeText : S1Type → Except SerErr SerPlan`):
     - Rejects non-serializable types (`tFn`, `tRawPtr`, `tPort`, `tVoid`) and any array/struct
       transitively containing them, as well as invalid or duplicate struct/field identifiers.
     - Proves exact soundness and completeness (`∃ p, lowerSerializeText τ = .ok p ↔ IsSerializableType τ`).
  4. Recursive type-directed execution (`execPlan`) & canonical parsing (`parseWithPlan`):
     - Proves totality on all well-typed serializable values, full recursive round-trip,
       injectivity, and top-level tag preservation (`classifyLeadingTag`).
  5. Zero pointer-sniffing & heap non-interference:
     - Proves C35 performs `0` pointer-sniffing heap dereferences, never faults on heap-range
       integer bitpatterns (`0x10000`, `0x5A45444249040001`), and is invariant to heap layout.
  6. Unified master soundness theorem + concrete `decide` positive and negative witnesses.
  Standalone zero-trust Lean 4.36 proof (zero external imports, zero `sorry`/`admit`/`axiom`/`opaque`/`native_decide`).
-/

namespace ZedVerify.Stage1C35StaticSerializeTextSound

/-! ============================================================================
    PART 1: ASCII / UTF-8 BYTE CONSTANTS & HEX NIBBLE CODEC
    ============================================================================ -/

def B_TAB    : UInt8 := 0x09  -- '\t'
def B_LF     : UInt8 := 0x0A  -- '\n'
def B_CR     : UInt8 := 0x0D  -- '\r'
def B_SPACE  : UInt8 := 0x20  -- ' '
def B_QUOTE  : UInt8 := 0x22  -- '"'
def B_HASH   : UInt8 := 0x23  -- '#'
def B_LPAREN : UInt8 := 0x28  -- '('
def B_RPAREN : UInt8 := 0x29  -- ')'
def B_COMMA  : UInt8 := 0x2C  -- ','
def B_MINUS  : UInt8 := 0x2D  -- '-'
def B_ZERO   : UInt8 := 0x30  -- '0'
def B_FOUR   : UInt8 := 0x34  -- '4'
def B_SIX    : UInt8 := 0x36  -- '6'
def B_NINE   : UInt8 := 0x39  -- '9'
def B_COLON  : UInt8 := 0x3A  -- ':'
def B_LBRACK : UInt8 := 0x5B  -- '['
def B_BSLASH : UInt8 := 0x5C  -- '\\'
def B_RBRACK : UInt8 := 0x5D  -- ']'
def B_A_LO   : UInt8 := 0x61  -- 'a'
def B_E_LO   : UInt8 := 0x65  -- 'e'
def B_F_LO   : UInt8 := 0x66  -- 'f'
def B_L_LO   : UInt8 := 0x6C  -- 'l'
def B_N_LO   : UInt8 := 0x6E  -- 'n'
def B_R_LO   : UInt8 := 0x72  -- 'r'
def B_S_LO   : UInt8 := 0x73  -- 's'
def B_T_LO   : UInt8 := 0x74  -- 't'
def B_U_LO   : UInt8 := 0x75  -- 'u'
def B_X_LO   : UInt8 := 0x78  -- 'x'
def B_LBRACE : UInt8 := 0x7B  -- '{'
def B_RBRACE : UInt8 := 0x7D  -- '}'
def B_DEL    : UInt8 := 0x7F  -- DEL

/-- Lowercase hex ASCII digit for a nibble `n < 16`. -/
def hexDigit (n : Nat) : UInt8 :=
  if n < 10 then UInt8.ofNat (0x30 + n) else UInt8.ofNat (0x61 + (n - 10))

/-- Parses a lowercase hex ASCII digit (`'0'..'9'` or `'a'..'f'`) into its nibble value. -/
def fromHexDigit (b : UInt8) : Option Nat :=
  if 0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39 then some (b.toNat - 0x30)
  else if 0x61 ≤ b.toNat ∧ b.toNat ≤ 0x66 then some (b.toNat - 0x61 + 10)
  else none

/-- High hex nibble byte of `b`. -/
def hexHi (b : UInt8) : UInt8 := hexDigit (b.toNat / 16)

/-- Low hex nibble byte of `b`. -/
def hexLo (b : UInt8) : UInt8 := hexDigit (b.toNat % 16)

/-- Recombines two lowercase hex ASCII bytes into a `UInt8`. -/
def decodeHexByte (hi lo : UInt8) : Option UInt8 :=
  match fromHexDigit hi, fromHexDigit lo with
  | some h, some l => some (UInt8.ofNat (h * 16 + l))
  | _, _ => none

theorem hexDigit_ge_space (n : Nat) (hn : n < 16) :
    0x20 ≤ (hexDigit n).toNat ∧ (hexDigit n).toNat ≠ 0x7F := by
  unfold hexDigit
  split
  · have h1 : 0x30 + n < 256 := by omega
    simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt h1]
    omega
  · have h1 : 0x61 + (n - 10) < 256 := by omega
    simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt h1]
    omega

theorem fromHexDigit_hexDigit (n : Nat) (hn : n < 16) :
    fromHexDigit (hexDigit n) = some n := by
  unfold hexDigit fromHexDigit
  split
  · have h1 : 0x30 + n < 256 := by omega
    have hto : (UInt8.ofNat (0x30 + n)).toNat = 0x30 + n := by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt h1]
    rw [hto]
    have hc : 0x30 ≤ 0x30 + n ∧ 0x30 + n ≤ 0x39 := by omega
    simp [hc]
  · have h1 : 0x61 + (n - 10) < 256 := by omega
    have hto : (UInt8.ofNat (0x61 + (n - 10))).toNat = 0x61 + (n - 10) := by
      simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt h1]
    rw [hto]
    have hc1 : ¬ (0x30 ≤ 0x61 + (n - 10) ∧ 0x61 + (n - 10) ≤ 0x39) := by omega
    have hc2 : 0x61 ≤ 0x61 + (n - 10) ∧ 0x61 + (n - 10) ≤ 0x66 := by omega
    simp [hc1, hc2]
    omega

theorem decodeHexByte_roundtrip (b : UInt8) :
    decodeHexByte (hexHi b) (hexLo b) = some b := by
  unfold decodeHexByte hexHi hexLo
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  have hhi : b.toNat / 16 < 16 := by omega
  have hlo : b.toNat % 16 < 16 := Nat.mod_lt _ (by decide)
  rw [fromHexDigit_hexDigit _ hhi, fromHexDigit_hexDigit _ hlo]
  dsimp only
  have hrec : b.toNat / 16 * 16 + b.toNat % 16 = b.toNat := by omega
  rw [hrec, UInt8.ofNat_toNat]

/-! ============================================================================
    PART 2: CANONICAL UTF-8 STRING ESCAPING & PREFIX-FREE QUOTED CODEC
    ============================================================================ -/

/-- Canonical single-byte escaper for UTF-8 strings:
    - `"` → `\"`, `\` → `\\`, `\n` → `\n`, `\r` → `\r`, `\t` → `\t`
    - Other ASCII control bytes (`< 0x20` or `0x7F`) → `\xHH`
    - Printable ASCII and all multi-byte UTF-8 bytes (`≥ 0x80`) → pass-through `[b]`. -/
def escapeByte (b : UInt8) : List UInt8 :=
  if b == B_QUOTE then [B_BSLASH, B_QUOTE]
  else if b == B_BSLASH then [B_BSLASH, B_BSLASH]
  else if b == B_LF then [B_BSLASH, B_N_LO]
  else if b == B_CR then [B_BSLASH, B_R_LO]
  else if b == B_TAB then [B_BSLASH, B_T_LO]
  else if b.toNat < 0x20 || b == B_DEL then [B_BSLASH, B_X_LO, hexHi b, hexLo b]
  else [b]

/-- Canonical byte-stream escaping over an arbitrary UTF-8 byte sequence. -/
def escapeBytes : List UInt8 → List UInt8
  | [] => []
  | b :: tl => escapeByte b ++ escapeBytes tl

/-- Canonical double-quoted UTF-8 string encoding: `"<escaped>"`. -/
def quoteEscape (bs : List UInt8) : List UInt8 :=
  B_QUOTE :: (escapeBytes bs ++ [B_QUOTE])

/-- Streaming parser for the body of a canonical quoted UTF-8 string up to the closing `"`. -/
def parseEscapedBody : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: tl =>
    if b == B_QUOTE then
      some ([], tl)
    else if b == B_BSLASH then
      match tl with
      | [] => none
      | e :: tl1 =>
        if e == B_QUOTE then
          match parseEscapedBody tl1 with
          | some (acc, rest) => some (B_QUOTE :: acc, rest)
          | none => none
        else if e == B_BSLASH then
          match parseEscapedBody tl1 with
          | some (acc, rest) => some (B_BSLASH :: acc, rest)
          | none => none
        else if e == B_N_LO then
          match parseEscapedBody tl1 with
          | some (acc, rest) => some (B_LF :: acc, rest)
          | none => none
        else if e == B_R_LO then
          match parseEscapedBody tl1 with
          | some (acc, rest) => some (B_CR :: acc, rest)
          | none => none
        else if e == B_T_LO then
          match parseEscapedBody tl1 with
          | some (acc, rest) => some (B_TAB :: acc, rest)
          | none => none
        else if e == B_X_LO then
          match tl1 with
          | hi :: lo :: tl2 =>
            match decodeHexByte hi lo with
            | some decoded =>
              match parseEscapedBody tl2 with
              | some (acc, rest) => some (decoded :: acc, rest)
              | none => none
            | none => none
          | _ => none
        else none
    else if b.toNat < 0x20 || b == B_DEL then
      none
    else
      match parseEscapedBody tl with
      | some (acc, rest) => some (b :: acc, rest)
      | none => none

/-- Streaming parser for a canonical double-quoted UTF-8 string (`"..."`). -/
def parseQuoted : List UInt8 → Option (List UInt8 × List UInt8)
  | b :: tl => if b == B_QUOTE then parseEscapedBody tl else none
  | [] => none

/-- Safety property: `escapeByte b` never emits any raw ASCII control byte (`< 0x20` or `0x7F`). -/
theorem escapeByte_no_control_bytes (b c : UInt8) (hc : c ∈ escapeByte b) :
    0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F := by
  unfold escapeByte at hc
  by_cases h1 : b == B_QUOTE
  · simp [h1] at hc
    rcases hc with rfl | rfl <;> decide
  · simp only [h1, Bool.false_eq_true, ite_false] at hc
    by_cases h2 : b == B_BSLASH
    · simp [h2] at hc
      rcases hc with rfl | rfl <;> decide
    · simp only [h2, Bool.false_eq_true, ite_false] at hc
      by_cases h3 : b == B_LF
      · simp [h3] at hc
        rcases hc with rfl | rfl <;> decide
      · simp only [h3, Bool.false_eq_true, ite_false] at hc
        by_cases h4 : b == B_CR
        · simp [h4] at hc
          rcases hc with rfl | rfl <;> decide
        · simp only [h4, Bool.false_eq_true, ite_false] at hc
          by_cases h5 : b == B_TAB
          · simp [h5] at hc
            rcases hc with rfl | rfl <;> decide
          · simp only [h5, Bool.false_eq_true, ite_false] at hc
            by_cases h6 : (b.toNat < 0x20 || b == B_DEL) = true
            · simp [h6] at hc
              have hlt : b.toNat < 256 := b.toBitVec.isLt
              rcases hc with rfl | rfl | rfl | rfl
              · decide
              · decide
              · exact hexDigit_ge_space (b.toNat / 16) (by omega)
              · exact hexDigit_ge_space (b.toNat % 16) (Nat.mod_lt _ (by decide))
            · simp only [h6, Bool.false_eq_true, ite_false, List.mem_singleton] at hc
              subst hc
              have hnotlt : ¬ (c.toNat < 0x20) := by
                intro hlt'
                apply h6
                simp [hlt']
              have hnotdel : c ≠ B_DEL := by
                intro heq
                apply h6
                simp [heq]
              constructor
              · omega
              · intro hto
                apply hnotdel
                have : c.toNat = B_DEL.toNat := hto
                exact UInt8.eq_of_toBitVec_eq (BitVec.eq_of_toNat_eq this)

/-- Safety property: `escapeBytes bs` contains zero raw ASCII control bytes. -/
theorem escapeBytes_no_control_bytes (bs : List UInt8) (c : UInt8) (hc : c ∈ escapeBytes bs) :
    0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F := by
  induction bs with
  | nil => simp [escapeBytes] at hc
  | cons b tl ih =>
    simp only [escapeBytes, List.mem_append] at hc
    rcases hc with h1 | h2
    · exact escapeByte_no_control_bytes b c h1
    · exact ih h2

/-- Multi-byte UTF-8 pass-through: every byte `b ≥ 0x80` passes through unchanged. -/
theorem escapeByte_utf8_passthrough (b : UInt8) (hb : b.toNat ≥ 0x80) :
    escapeByte b = [b] := by
  have hne : ∀ (k : UInt8), k.toNat < 0x80 → (b == k) = false := by
    intro k hk
    cases h : (b == k)
    · rfl
    · exfalso
      have heq : b = k := beq_iff_eq.mp h
      rw [heq] at hb
      omega
  unfold escapeByte
  have h1 : (b == B_QUOTE) = false := hne B_QUOTE (by decide)
  have h2 : (b == B_BSLASH) = false := hne B_BSLASH (by decide)
  have h3 : (b == B_LF) = false := hne B_LF (by decide)
  have h4 : (b == B_CR) = false := hne B_CR (by decide)
  have h5 : (b == B_TAB) = false := hne B_TAB (by decide)
  have h6 : (b == B_DEL) = false := hne B_DEL (by decide)
  have h7 : decide (b.toNat < 0x20) = false := by
    simp only [decide_eq_false_iff_not]; omega
  simp [h1, h2, h3, h4, h5, h6, h7]

/-- Multi-byte UTF-8 sequence pass-through: any sequence of bytes `≥ 0x80` is preserved verbatim. -/
theorem escapeBytes_utf8_passthrough (bs : List UInt8) (hbs : ∀ b ∈ bs, b.toNat ≥ 0x80) :
    escapeBytes bs = bs := by
  induction bs with
  | nil => rfl
  | cons b tl ih =>
    simp only [escapeBytes]
    rw [escapeByte_utf8_passthrough b (hbs b (List.Mem.head _))]
    rw [ih (fun x hx => hbs x (List.Mem.tail _ hx))]
    rfl

/-- Core inductive lemma: `parseEscapedBody` inverts `escapeBytes` for ANY suffix `rest`. -/
theorem parseEscapedBody_escapeBytes_append (bs rest : List UInt8) :
    parseEscapedBody (escapeBytes bs ++ B_QUOTE :: rest) = some (bs, rest) := by
  induction bs with
  | nil =>
    simp only [escapeBytes, List.nil_append]
    rw [parseEscapedBody.eq_def]
    simp
  | cons b tl ih =>
    simp only [escapeBytes, List.append_assoc]
    unfold escapeByte
    by_cases h1 : (b == B_QUOTE) = true
    · have hb : b = B_QUOTE := beq_iff_eq.mp h1
      subst hb
      simp only [beq_self_eq_true, ite_true, List.cons_append]
      rw [parseEscapedBody.eq_def]
      have hne : (B_BSLASH == B_QUOTE) = false := by decide
      simp [hne, ih]
    · simp only [h1, Bool.false_eq_true, ite_false]
      by_cases h2 : (b == B_BSLASH) = true
      · have hb : b = B_BSLASH := beq_iff_eq.mp h2
        subst hb
        simp only [beq_self_eq_true, ite_true, List.cons_append]
        rw [parseEscapedBody.eq_def]
        have hne : (B_BSLASH == B_QUOTE) = false := by decide
        simp [hne, ih]
      · simp only [h2, Bool.false_eq_true, ite_false]
        by_cases h3 : (b == B_LF) = true
        · have hb : b = B_LF := beq_iff_eq.mp h3
          subst hb
          simp only [beq_self_eq_true, ite_true, List.cons_append]
          rw [parseEscapedBody.eq_def]
          have h1' : (B_BSLASH == B_QUOTE) = false := by decide
          have h2' : (B_N_LO == B_QUOTE) = false := by decide
          have h3' : (B_N_LO == B_BSLASH) = false := by decide
          simp [h1', h2', h3', ih]
        · simp only [h3, Bool.false_eq_true, ite_false]
          by_cases h4 : (b == B_CR) = true
          · have hb : b = B_CR := beq_iff_eq.mp h4
            subst hb
            simp only [beq_self_eq_true, ite_true, List.cons_append]
            rw [parseEscapedBody.eq_def]
            have h1' : (B_BSLASH == B_QUOTE) = false := by decide
            have h2' : (B_R_LO == B_QUOTE) = false := by decide
            have h3' : (B_R_LO == B_BSLASH) = false := by decide
            have h4' : (B_R_LO == B_N_LO) = false := by decide
            simp [h1', h2', h3', h4', ih]
          · simp only [h4, Bool.false_eq_true, ite_false]
            by_cases h5 : (b == B_TAB) = true
            · have hb : b = B_TAB := beq_iff_eq.mp h5
              subst hb
              simp only [beq_self_eq_true, ite_true, List.cons_append]
              rw [parseEscapedBody.eq_def]
              have h1' : (B_BSLASH == B_QUOTE) = false := by decide
              have h2' : (B_T_LO == B_QUOTE) = false := by decide
              have h3' : (B_T_LO == B_BSLASH) = false := by decide
              have h4' : (B_T_LO == B_N_LO) = false := by decide
              have h5' : (B_T_LO == B_R_LO) = false := by decide
              simp [h1', h2', h3', h4', h5', ih]
            · simp only [h5, Bool.false_eq_true, ite_false]
              by_cases h6 : (b.toNat < 0x20 || b == B_DEL) = true
              · simp only [h6, ite_true, List.cons_append]
                rw [parseEscapedBody.eq_def]
                have h1' : (B_BSLASH == B_QUOTE) = false := by decide
                have h2' : (B_X_LO == B_QUOTE) = false := by decide
                have h3' : (B_X_LO == B_BSLASH) = false := by decide
                have h4' : (B_X_LO == B_N_LO) = false := by decide
                have h5' : (B_X_LO == B_R_LO) = false := by decide
                have h6' : (B_X_LO == B_T_LO) = false := by decide
                simp [h1', h2', h3', h4', h5', h6', decodeHexByte_roundtrip, ih]
              · simp only [h6, Bool.false_eq_true, ite_false, List.cons_append]
                rw [parseEscapedBody.eq_def]
                simp [h1, h2, h6, ih]

/-- **Theorem (Prefix-Free UTF-8 String Round-Trip)**:
    For ANY byte sequence `bs` and ANY trailing bytes `rest`, `parseQuoted` recovers
    `bs` and leaves `rest` untouched. -/
theorem parseQuoted_quoteEscape_append (bs rest : List UInt8) :
    parseQuoted (quoteEscape bs ++ rest) = some (bs, rest) := by
  unfold quoteEscape parseQuoted
  simp only [List.cons_append, List.append_assoc, List.nil_append, beq_self_eq_true, ite_true]
  exact parseEscapedBody_escapeBytes_append bs rest

/-- **Theorem (Canonical String Escaping Injectivity)**:
    Distinct UTF-8 strings never produce the same canonical quoted representation. -/
theorem quoteEscape_injective {bs1 bs2 : List UInt8} (h : quoteEscape bs1 = quoteEscape bs2) :
    bs1 = bs2 := by
  have h1 := parseQuoted_quoteEscape_append bs1 []
  have h2 := parseQuoted_quoteEscape_append bs2 []
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hpair
  exact (Prod.mk.inj hpair).1

/-- **Theorem (Zero Delimiter / Concatenation Ambiguity)**:
    If `quoteEscape bs1 ++ r1 = quoteEscape bs2 ++ r2`, then `bs1 = bs2` and `r1 = r2`. -/
theorem quoteEscape_no_prefix_collision {bs1 bs2 r1 r2 : List UInt8}
    (h : quoteEscape bs1 ++ r1 = quoteEscape bs2 ++ r2) :
    bs1 = bs2 ∧ r1 = r2 := by
  have h1 := parseQuoted_quoteEscape_append bs1 r1
  have h2 := parseQuoted_quoteEscape_append bs2 r2
  rw [h] at h1
  rw [h1] at h2
  injection h2 with hpair
  exact Prod.mk.inj hpair

/-! ============================================================================
    PART 3: CANONICAL SCALAR CODECS (`Int`, `Bool`, `F64`, `Atom`, `Ident`)
    ============================================================================ -/

/-- ASCII digit predicate (`'0'..'9'`). -/
def isAsciiDigit (b : UInt8) : Bool :=
  decide (0x30 ≤ b.toNat ∧ b.toNat ≤ 0x39)

/-- ASCII identifier start predicate (`[A-Za-z_]`). -/
def isIdentStart (b : UInt8) : Bool :=
  decide ((0x41 ≤ b.toNat ∧ b.toNat ≤ 0x5A) ∨ (0x61 ≤ b.toNat ∧ b.toNat ≤ 0x7A) ∨ b.toNat = 0x5F)

/-- ASCII identifier continuation predicate (`[A-Za-z0-9_]`). -/
def isIdentCont (b : UInt8) : Bool :=
  isIdentStart b || isAsciiDigit b

/-- Valid identifier byte sequence: non-empty, starts with `[A-Za-z_]`, continues with `[A-Za-z0-9_]`. -/
def isValidIdent : List UInt8 → Bool
  | [] => false
  | b :: tl => isIdentStart b && tl.all isIdentCont

/-- Delimiter-safe trailing byte stream: empty, or starts with a non-ident-continue delimiter
    (e.g., `,`, `]`, `}`, `)`). -/
def isDelimSafe : List UInt8 → Prop
  | [] => True
  | b :: _ => isIdentCont b = false

theorem isDelimSafe_nil : isDelimSafe [] := trivial
theorem isDelimSafe_comma (rest : List UInt8) : isDelimSafe (B_COMMA :: rest) := by
  change isIdentCont B_COMMA = false; decide
theorem isDelimSafe_rbrack (rest : List UInt8) : isDelimSafe (B_RBRACK :: rest) := by
  change isIdentCont B_RBRACK = false; decide
theorem isDelimSafe_rbrace (rest : List UInt8) : isDelimSafe (B_RBRACE :: rest) := by
  change isIdentCont B_RBRACE = false; decide

def notStartsWithDigit : List UInt8 → Prop
  | [] => True
  | b :: _ => isAsciiDigit b = false

theorem isDelimSafe_not_digit {rest : List UInt8} (h : isDelimSafe rest) :
    notStartsWithDigit rest := by
  cases rest with
  | nil => trivial
  | cons b tl =>
    simp only [isDelimSafe, isIdentCont, Bool.or_eq_false_iff] at h
    exact h.2

/-- Structurally recursive positive decimal digit encoder (`fuel ≥ n` guarantees full emission). -/
def encodeNatFuel : Nat → Nat → List UInt8 → List UInt8
  | 0, _, acc => acc
  | _, 0, acc => acc
  | fuel + 1, n + 1, acc =>
    let k := n + 1
    let d := UInt8.ofNat (0x30 + (k % 10))
    encodeNatFuel fuel (k / 10) (d :: acc)

/-- Canonical decimal encoding of a `Nat` (`0` → `"0"`, `n > 0` → minimal digits). -/
def encodeNat (n : Nat) : List UInt8 :=
  if n == 0 then [B_ZERO] else encodeNatFuel n n []

/-- Canonical decimal encoding of an `Int` (optional `'-'` followed by canonical `Nat` digits). -/
def encodeInt (z : Int) : List UInt8 :=
  if z ≥ 0 then encodeNat z.toNat
  else B_MINUS :: encodeNat (-z).toNat

/-- Streaming accumulator for decimal digits. -/
def parseNatDigitsAcc (acc : Nat) : List UInt8 → Nat × List UInt8
  | [] => (acc, [])
  | b :: tl =>
    if isAsciiDigit b then
      parseNatDigitsAcc (acc * 10 + (b.toNat - 0x30)) tl
    else
      (acc, b :: tl)

/-- Streaming parser for canonical `Nat` decimal representation. -/
def parseNat : List UInt8 → Option (Nat × List UInt8)
  | [] => none
  | b :: tl =>
    if isAsciiDigit b then
      some (parseNatDigitsAcc (b.toNat - 0x30) tl)
    else
      none

/-- Streaming parser for canonical `Int` decimal representation. -/
def parseInt : List UInt8 → Option (Int × List UInt8)
  | [] => none
  | b :: tl =>
    if b == B_MINUS then
      match parseNat tl with
      | some (n, rest) =>
        if n == 0 then none else some (-(Int.ofNat n), rest)
      | none => none
    else
      match parseNat (b :: tl) with
      | some (n, rest) => some (Int.ofNat n, rest)
      | none => none

theorem digitByte_isAsciiDigit (d : Nat) (hd : d < 10) :
    isAsciiDigit (UInt8.ofNat (0x30 + d)) = true := by
  unfold isAsciiDigit
  have hlt : 0x30 + d < 256 := by omega
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  omega

theorem digitByte_val (d : Nat) (hd : d < 10) :
    (UInt8.ofNat (0x30 + d)).toNat - 0x30 = d := by
  have hlt : 0x30 + d < 256 := by omega
  simp [UInt8.toNat_ofNat, Nat.mod_eq_of_lt hlt]

theorem parseNatDigitsAcc_nonDigit (acc : Nat) (rest : List UInt8)
    (hrest : notStartsWithDigit rest) :
    parseNatDigitsAcc acc rest = (acc, rest) := by
  cases rest with
  | nil => rfl
  | cons b tl =>
    simp only [notStartsWithDigit] at hrest
    simp [parseNatDigitsAcc, hrest]

theorem encodeNatFuel_all_digits (fuel n : Nat) (acc : List UInt8)
    (hacc : ∀ d ∈ acc, isAsciiDigit d = true) :
    ∀ d ∈ encodeNatFuel fuel n acc, isAsciiDigit d = true := by
  induction fuel generalizing n acc with
  | zero => simpa [encodeNatFuel] using hacc
  | succ f ih =>
    cases n with
    | zero => simpa [encodeNatFuel] using hacc
    | succ m =>
      simp only [encodeNatFuel]
      apply ih ((m + 1) / 10)
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hmem
      · exact digitByte_isAsciiDigit ((m + 1) % 10) (Nat.mod_lt _ (by decide))
      · exact hacc d hmem

theorem encodeNatFuel_nonempty (fuel n : Nat) (acc : List UInt8)
    (h : (fuel ≥ n ∧ n > 0) ∨ acc ≠ []) :
    encodeNatFuel fuel n acc ≠ [] := by
  induction fuel generalizing n acc with
  | zero =>
    simp only [encodeNatFuel]
    rcases h with ⟨hge, hgt⟩ | hne
    · omega
    · exact hne
  | succ f ih =>
    cases n with
    | zero =>
      simp only [encodeNatFuel]
      rcases h with ⟨_, hgt⟩ | hne
      · omega
      · exact hne
    | succ m =>
      simp only [encodeNatFuel]
      exact ih ((m + 1) / 10) _ (Or.inr (List.cons_ne_nil _ _))

theorem encodeNatFuel_length (fuel n : Nat) (xs : List UInt8) :
    (encodeNatFuel fuel n xs).length = (encodeNatFuel fuel n []).length + xs.length := by
  induction fuel generalizing n xs with
  | zero => simp [encodeNatFuel]
  | succ f ih =>
    cases n with
    | zero => simp [encodeNatFuel]
    | succ m =>
      simp only [encodeNatFuel]
      rw [ih ((m + 1) / 10) _, ih ((m + 1) / 10) [_]]
      simp; omega

theorem parseNatDigitsAcc_encodeNatFuel (fuel n init : Nat) (acc rest : List UInt8)
    (hle : n ≤ fuel) (hacc : ∀ d ∈ acc, isAsciiDigit d = true) :
    parseNatDigitsAcc init (encodeNatFuel fuel n acc ++ rest) =
      parseNatDigitsAcc (init * (10 ^ (encodeNatFuel fuel n []).length) + n) (acc ++ rest) := by
  induction fuel generalizing n init acc with
  | zero =>
    have hn : n = 0 := by omega
    subst hn
    simp [encodeNatFuel]
  | succ f ih =>
    cases n with
    | zero =>
      simp [encodeNatFuel]
    | succ m =>
      let k := m + 1
      let d := UInt8.ofNat (0x30 + k % 10)
      have hd : isAsciiDigit d = true := digitByte_isAsciiDigit (k % 10) (Nat.mod_lt _ (by decide))
      have hdv : d.toNat - 0x30 = k % 10 := digitByte_val (k % 10) (Nat.mod_lt _ (by decide))
      have hacc' : ∀ x ∈ d :: acc, isAsciiDigit x = true := by
        intro x hx
        rcases List.mem_cons.mp hx with rfl | hm
        · exact hd
        · exact hacc x hm
      have hdiv_le : k / 10 ≤ f := by omega
      simp only [encodeNatFuel]
      rw [ih (k / 10) init (d :: acc) hdiv_le hacc']
      simp only [List.cons_append, parseNatDigitsAcc, hd, ite_true, hdv]
      rw [encodeNatFuel_length f (k / 10) [d]]
      simp only [List.length_singleton, Nat.pow_succ]
      have hmul :
          (init * 10 ^ (encodeNatFuel f (k / 10) []).length + k / 10) * 10 + k % 10 =
            init * (10 ^ (encodeNatFuel f (k / 10) []).length * 10) + k := by
        have hdiv : (k / 10) * 10 + k % 10 = k := by omega
        rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, hdiv]
      rw [hmul]

/-- **Theorem (Canonical `Nat` Streaming Round-Trip)**:
    For any `n : Nat` and delimiter-safe suffix `rest`, `parseNat` recovers `n` and `rest`. -/
theorem parseNat_encodeNat_append (n : Nat) (rest : List UInt8) (hrest : isDelimSafe rest) :
    parseNat (encodeNat n ++ rest) = some (n, rest) := by
  have hnd := isDelimSafe_not_digit hrest
  unfold encodeNat
  cases n with
  | zero =>
    simp only [beq_self_eq_true, ite_true, List.cons_append, List.nil_append, parseNat]
    have hz : isAsciiDigit B_ZERO = true := by decide
    have hzv : B_ZERO.toNat - 0x30 = 0 := by decide
    simp only [hz, ite_true, hzv]
    rw [parseNatDigitsAcc_nonDigit 0 rest hnd]
  | succ m =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    have hne : encodeNatFuel (m + 1) (m + 1) [] ≠ [] :=
      encodeNatFuel_nonempty (m + 1) (m + 1) [] (Or.inl ⟨Nat.le_refl _, by omega⟩)
    have hall : ∀ d ∈ encodeNatFuel (m + 1) (m + 1) [], isAsciiDigit d = true :=
      encodeNatFuel_all_digits (m + 1) (m + 1) [] (fun _ h => nomatch h)
    have hstep := parseNatDigitsAcc_encodeNatFuel (m + 1) (m + 1) 0 [] rest (Nat.le_refl _) (fun _ h => nomatch h)
    simp only [Nat.zero_mul, Nat.zero_add, List.nil_append] at hstep
    cases hEq : encodeNatFuel (m + 1) (m + 1) [] with
    | nil => exact absurd hEq hne
    | cons d tl =>
      have hd : isAsciiDigit d = true := hall d (by rw [hEq]; exact List.Mem.head _)
      simp only [List.cons_append, parseNat, hd, ite_true]
      rw [hEq] at hstep
      simp only [List.cons_append, parseNatDigitsAcc, hd, ite_true, Nat.zero_mul, Nat.zero_add] at hstep
      rw [hstep, parseNatDigitsAcc_nonDigit (m + 1) rest hnd]

theorem encodeNat_head_digit (n : Nat) :
    match encodeNat n with
    | [] => False
    | b :: _ => isAsciiDigit b = true := by
  unfold encodeNat
  cases n with
  | zero =>
    simp only [beq_self_eq_true, ite_true]
    decide
  | succ m =>
    simp only [Nat.succ_ne_zero, beq_iff_eq, ite_false]
    have hne := encodeNatFuel_nonempty (m + 1) (m + 1) [] (Or.inl ⟨Nat.le_refl _, by omega⟩)
    have hall := encodeNatFuel_all_digits (m + 1) (m + 1) [] (fun _ h => nomatch h)
    cases hEq : encodeNatFuel (m + 1) (m + 1) [] with
    | nil => exact absurd hEq hne
    | cons b _ => exact hall b (by rw [hEq]; exact List.Mem.head _)

/-- **Theorem (Canonical `Int` Streaming Round-Trip)**:
    For any `z : Int` and delimiter-safe suffix `rest`, `parseInt` recovers `z` and `rest`. -/
theorem parseInt_encodeInt_append (z : Int) (rest : List UInt8) (hrest : isDelimSafe rest) :
    parseInt (encodeInt z ++ rest) = some (z, rest) := by
  unfold encodeInt
  by_cases hge : z ≥ 0
  · simp only [hge, ite_true]
    have hhd := encodeNat_head_digit z.toNat
    cases hEq : encodeNat z.toNat with
    | nil => rw [hEq] at hhd; exact False.elim hhd
    | cons b tl =>
      rw [hEq] at hhd
      dsimp only at hhd
      have hneMinus : (b == B_MINUS) = false := by
        cases hm : (b == B_MINUS)
        · rfl
        · exfalso
          have heq : b = B_MINUS := beq_iff_eq.mp hm
          rw [heq] at hhd
          exact absurd hhd (by decide)
      simp only [List.cons_append, parseInt, hneMinus, Bool.false_eq_true, ite_false]
      have hpn := parseNat_encodeNat_append z.toNat rest hrest
      rw [hEq] at hpn
      simp only [List.cons_append] at hpn
      rw [hpn]
      dsimp only
      have hz : Int.ofNat z.toNat = z := Int.toNat_of_nonneg hge
      rw [hz]
  · simp only [hge, ite_false, List.cons_append, parseInt, beq_self_eq_true, ite_true]
    rw [parseNat_encodeNat_append (-z).toNat rest hrest]
    dsimp only
    have hpos : (-z).toNat ≠ 0 := by omega
    have hbeq : ((-z).toNat == 0) = false := by simp [hpos]
    simp only [hbeq, Bool.false_eq_true, ite_false]
    have hneg : Int.ofNat (-z).toNat = -z := Int.toNat_of_nonneg (by omega)
    rw [hneg, Int.neg_neg]

/-- Canonical `Bool` encoding (`"true"` / `"false"`). -/
def encodeBool : Bool → List UInt8
  | true  => [B_T_LO, B_R_LO, B_U_LO, B_E_LO]
  | false => [B_F_LO, B_A_LO, B_L_LO, B_S_LO, B_E_LO]

/-- Streaming parser for canonical `Bool`. -/
def parseBool : List UInt8 → Option (Bool × List UInt8)
  | b1 :: b2 :: b3 :: b4 :: rest =>
    if b1 == B_T_LO && b2 == B_R_LO && b3 == B_U_LO && b4 == B_E_LO then
      some (true, rest)
    else
      match rest with
      | b5 :: rest' =>
        if b1 == B_F_LO && b2 == B_A_LO && b3 == B_L_LO && b4 == B_S_LO && b5 == B_E_LO then
          some (false, rest')
        else none
      | [] => none
  | _ => none

theorem parseBool_encodeBool_append (b : Bool) (rest : List UInt8) :
    parseBool (encodeBool b ++ rest) = some (b, rest) := by
  cases b <;> simp [encodeBool, parseBool, B_T_LO, B_R_LO, B_U_LO, B_E_LO, B_F_LO, B_A_LO, B_L_LO, B_S_LO]

/-- Fixed-width `k`-nibble big-endian lowercase hex encoder (structural recursion on `k`). -/
def encodeHexDigits : Nat → Nat → List UInt8
  | 0, _ => []
  | k + 1, n => encodeHexDigits k (n / 16) ++ [hexDigit (n % 16)]

/-- Fixed-width `k`-nibble big-endian lowercase hex decoder. -/
def decodeHexDigitsAcc (acc : Nat) : Nat → List UInt8 → Option (Nat × List UInt8)
  | 0, rest => some (acc, rest)
  | k + 1, b :: tl =>
    match fromHexDigit b with
    | some d => decodeHexDigitsAcc (acc * 16 + d) k tl
    | none => none
  | _ + 1, [] => none

theorem decodeHexDigitsAcc_add (m k acc : Nat) (inp : List UInt8) :
    decodeHexDigitsAcc acc (m + k) inp =
      match decodeHexDigitsAcc acc m inp with
      | some (v, rest) => decodeHexDigitsAcc v k rest
      | none => none := by
  induction m generalizing acc inp with
  | zero =>
    simp [decodeHexDigitsAcc]
  | succ m ih =>
    cases inp with
    | nil =>
      simp [decodeHexDigitsAcc, Nat.succ_add]
    | cons b tl =>
      simp only [Nat.succ_add, decodeHexDigitsAcc]
      cases fromHexDigit b with
      | none => rfl
      | some d => exact ih (acc * 16 + d) tl

theorem decodeHexDigitsAcc_encodeHexDigits (k n acc : Nat) (rest : List UInt8) :
    decodeHexDigitsAcc acc k (encodeHexDigits k n ++ rest) =
      some (acc * 16 ^ k + n % 16 ^ k, rest) := by
  induction k generalizing n acc rest with
  | zero =>
    simp [encodeHexDigits, decodeHexDigitsAcc, Nat.mod_one]
  | succ k ih =>
    simp only [encodeHexDigits, List.append_assoc, List.singleton_append]
    rw [decodeHexDigitsAcc_add k 1 acc _]
    rw [ih (n / 16) acc (hexDigit (n % 16) :: rest)]
    simp only [decodeHexDigitsAcc, fromHexDigit_hexDigit _ (Nat.mod_lt _ (by decide))]
    have hpow : 16 ^ (k + 1) = 16 ^ k * 16 := Nat.pow_succ 16 k
    have hmod : (n / 16) % 16 ^ k * 16 + n % 16 = n % (16 ^ k * 16) := by
      have h1 : 16 ^ k * ((n / 16) / 16 ^ k) + (n / 16) % 16 ^ k = n / 16 :=
        Nat.div_add_mod (n / 16) (16 ^ k)
      have h2 : 16 * (n / 16) + n % 16 = n := Nat.div_add_mod n 16
      have hlt : (n / 16) % 16 ^ k * 16 + n % 16 < 16 ^ k * 16 := by
        have ha : (n / 16) % 16 ^ k < 16 ^ k := Nat.mod_lt _ (Nat.pow_pos (by decide))
        have hb : n % 16 < 16 := Nat.mod_lt _ (by decide)
        omega
      have h3 : n = (16 ^ k * 16) * ((n / 16) / 16 ^ k) + ((n / 16) % 16 ^ k * 16 + n % 16) := by
        calc n = 16 * (n / 16) + n % 16 := h2.symm
          _ = 16 * (16 ^ k * ((n / 16) / 16 ^ k) + (n / 16) % 16 ^ k) + n % 16 :=
            congrArg (fun x => 16 * x + n % 16) h1.symm
          _ = 16 * (16 ^ k * ((n / 16) / 16 ^ k)) + 16 * ((n / 16) % 16 ^ k) + n % 16 := by
            rw [Nat.mul_add]
          _ = (16 ^ k * 16) * ((n / 16) / 16 ^ k) + ((n / 16) % 16 ^ k * 16 + n % 16) := by
            have ha1 : 16 * (16 ^ k * ((n / 16) / 16 ^ k)) = (16 ^ k * 16) * ((n / 16) / 16 ^ k) := by
              rw [← Nat.mul_assoc, Nat.mul_comm 16 (16 ^ k)]
            have ha2 : 16 * ((n / 16) % 16 ^ k) = (n / 16) % 16 ^ k * 16 := Nat.mul_comm _ _
            rw [ha1, ha2, Nat.add_assoc]
      have h4 := congrArg (· % (16 ^ k * 16)) h3
      rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hlt] at h4
      exact h4.symm
    have halg : (acc * 16 ^ k + n / 16 % 16 ^ k) * 16 + n % 16 =
        acc * 16 ^ (k + 1) + n % 16 ^ (k + 1) := by
      rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc, hmod, ← hpow]
    rw [halg]

/-- Canonical exact IEEE-754 `f64` bitpattern encoding: `f64(<16 lowercase hex digits>)`. -/
def encodeF64 (bits : UInt64) : List UInt8 :=
  [B_F_LO, B_SIX, B_FOUR, B_LPAREN] ++ encodeHexDigits 16 bits.toNat ++ [B_RPAREN]

/-- Streaming parser for canonical `f64(...)`. -/
def parseF64 : List UInt8 → Option (UInt64 × List UInt8)
  | b1 :: b2 :: b3 :: b4 :: tl =>
    if b1 == B_F_LO && b2 == B_SIX && b3 == B_FOUR && b4 == B_LPAREN then
      match decodeHexDigitsAcc 0 16 tl with
      | some (n, rp :: rest) =>
        if rp == B_RPAREN then some (UInt64.ofNat n, rest) else none
      | _ => none
    else none
  | _ => none

/-- **Theorem (Canonical `F64` Exact Bitpattern Prefix-Free Round-Trip)**:
    Preserves every IEEE-754 bitpattern (`-0.0`, `NaN`, `±Inf`, subnormals) unconditionally. -/
theorem parseF64_encodeF64_append (bits : UInt64) (rest : List UInt8) :
    parseF64 (encodeF64 bits ++ rest) = some (bits, rest) := by
  unfold encodeF64 parseF64
  simp only [List.append_assoc, List.cons_append, List.nil_append,
    beq_self_eq_true, Bool.and_self, ite_true]
  rw [decodeHexDigitsAcc_encodeHexDigits 16 bits.toNat 0 (B_RPAREN :: rest)]
  have hlt : bits.toNat < 16 ^ 16 := bits.toBitVec.isLt
  simp only [Nat.zero_mul, Nat.zero_add, Nat.mod_eq_of_lt hlt, UInt64.ofNat_toNat,
    beq_self_eq_true, ite_true]

/-- Canonical `#atom` encoding: `#<ident>`. -/
def encodeAtom (name : List UInt8) : List UInt8 :=
  B_HASH :: name

/-- Streaming identifier scanner. -/
def scanIdentCont : List UInt8 → List UInt8 × List UInt8
  | [] => ([], [])
  | b :: tl =>
    if isIdentCont b then
      let (idRest, tail) := scanIdentCont tl
      (b :: idRest, tail)
    else
      ([], b :: tl)

def parseIdent : List UInt8 → Option (List UInt8 × List UInt8)
  | [] => none
  | b :: tl =>
    if isIdentStart b then
      let (idRest, tail) := scanIdentCont tl
      some (b :: idRest, tail)
    else none

def parseAtom : List UInt8 → Option (List UInt8 × List UInt8)
  | b :: tl => if b == B_HASH then parseIdent tl else none
  | [] => none

theorem scanIdentCont_append (cs rest : List UInt8) (hcs : cs.all isIdentCont = true)
    (hrest : isDelimSafe rest) :
    scanIdentCont (cs ++ rest) = (cs, rest) := by
  induction cs with
  | nil =>
    cases rest with
    | nil => rfl
    | cons b tl =>
      simp only [isDelimSafe] at hrest
      simp [scanIdentCont, hrest]
  | cons c tl ih =>
    simp only [List.all_cons, Bool.and_eq_true] at hcs
    simp only [List.cons_append, scanIdentCont, hcs.1, ite_true]
    rw [ih hcs.2]

theorem parseIdent_append (nm rest : List UInt8) (hnm : isValidIdent nm = true)
    (hrest : isDelimSafe rest) :
    parseIdent (nm ++ rest) = some (nm, rest) := by
  cases nm with
  | nil => simp [isValidIdent] at hnm
  | cons b tl =>
    simp only [isValidIdent, Bool.and_eq_true] at hnm
    simp only [List.cons_append, parseIdent, hnm.1, ite_true]
    rw [scanIdentCont_append tl rest hnm.2 hrest]

theorem parseAtom_encodeAtom_append (nm rest : List UInt8) (hnm : isValidIdent nm = true)
    (hrest : isDelimSafe rest) :
    parseAtom (encodeAtom nm ++ rest) = some (nm, rest) := by
  unfold encodeAtom parseAtom
  simp only [List.cons_append, beq_self_eq_true, ite_true]
  exact parseIdent_append nm rest hnm hrest

/-! ============================================================================
    PART 4: STATIC TYPE SYSTEM, COMPILE-TIME SERIALIZABILITY GATE, & LOWERING
    ============================================================================ -/

/-- Stage 1 static type AST (covering serializable scalars/compounds and non-serializable types). -/
inductive S1Type where
  | tInt
  | tBool
  | tF64
  | tStr
  | tAtom
  | tArr (elem : S1Type)
  | tStruct (name : List UInt8) (fields : List (List UInt8 × S1Type))
  | tFn (arg : S1Type) (ret : S1Type)
  | tRawPtr (pointee : S1Type)
  | tPort (capId : Nat)
  | tVoid
  deriving Repr

/-- Structured compile-time error returned by C35 `lowerSerializeText`. -/
inductive SerErr where
  | nonSerializableFn
  | nonSerializableRawPtr
  | nonSerializablePort (capId : Nat)
  | nonSerializableVoid
  | invalidStructName (name : List UInt8)
  | invalidFieldName (field : List UInt8)
  | duplicateFieldName (field : List UInt8)
  | inArrayElem (inner : SerErr)
  | inStructField (field : List UInt8) (inner : SerErr)
  deriving DecidableEq, Repr

/-- Static type-directed serialization plan emitted at compile time (zero runtime type tags
    or pointer sniffing required). -/
inductive SerPlan where
  | pInt
  | pBool
  | pF64
  | pStr
  | pAtom
  | pArr (elemPlan : SerPlan)
  | pStruct (name : List UInt8) (fieldPlans : List (List UInt8 × SerPlan))
  deriving Repr

mutual
  def SerPlan.decEq : (a b : SerPlan) → Decidable (a = b)
    | .pInt, .pInt => isTrue rfl
    | .pBool, .pBool => isTrue rfl
    | .pF64, .pF64 => isTrue rfl
    | .pStr, .pStr => isTrue rfl
    | .pAtom, .pAtom => isTrue rfl
    | .pArr a, .pArr b =>
      match SerPlan.decEq a b with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro he; injection he; exact h ‹_›)
    | .pStruct nx fxs, .pStruct ny fys =>
      if hn : nx = ny then
        match SerPlan.decEqFields fxs fys with
        | isTrue hf => isTrue (by rw [hn, hf])
        | isFalse hf => isFalse (by intro he; injection he; exact hf ‹_›)
      else isFalse (by intro he; injection he; exact hn ‹_›)
    | .pInt, .pBool | .pInt, .pF64 | .pInt, .pStr | .pInt, .pAtom | .pInt, .pArr _ | .pInt, .pStruct _ _
    | .pBool, .pInt | .pBool, .pF64 | .pBool, .pStr | .pBool, .pAtom | .pBool, .pArr _ | .pBool, .pStruct _ _
    | .pF64, .pInt | .pF64, .pBool | .pF64, .pStr | .pF64, .pAtom | .pF64, .pArr _ | .pF64, .pStruct _ _
    | .pStr, .pInt | .pStr, .pBool | .pStr, .pF64 | .pStr, .pAtom | .pStr, .pArr _ | .pStr, .pStruct _ _
    | .pAtom, .pInt | .pAtom, .pBool | .pAtom, .pF64 | .pAtom, .pStr | .pAtom, .pArr _ | .pAtom, .pStruct _ _
    | .pArr _, .pInt | .pArr _, .pBool | .pArr _, .pF64 | .pArr _, .pStr | .pArr _, .pAtom | .pArr _, .pStruct _ _
    | .pStruct _ _, .pInt | .pStruct _ _, .pBool | .pStruct _ _, .pF64 | .pStruct _ _, .pStr | .pStruct _ _, .pAtom | .pStruct _ _, .pArr _ =>
      isFalse (by intro h; cases h)

  def SerPlan.decEqFields : (xs ys : List (List UInt8 × SerPlan)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | (nx, px) :: xs, (ny, py) :: ys =>
      if hn : nx = ny then
        match SerPlan.decEq px py with
        | isFalse hp => isFalse (by intro he; injection he with h1 _; injection h1; exact hp ‹_›)
        | isTrue hp =>
          match SerPlan.decEqFields xs ys with
          | isTrue htl => isTrue (by rw [hn, hp, htl])
          | isFalse htl => isFalse (by intro he; injection he; exact htl ‹_›)
      else isFalse (by intro he; injection he with h1 _; injection h1; exact hn ‹_›)
end

instance : DecidableEq SerPlan := SerPlan.decEq

instance instDecidableEqExcept {ε α : Type} [DecidableEq ε] [DecidableEq α] :
    DecidableEq (Except ε α)
  | .error e1, .error e2 =>
    if h : e1 = e2 then isTrue (by rw [h]) else isFalse (by intro he; injection he; exact h ‹_›)
  | .ok a1, .ok a2 =>
    if h : a1 = a2 then isTrue (by rw [h]) else isFalse (by intro he; injection he; exact h ‹_›)
  | .error _, .ok _ => isFalse (by intro h; cases h)
  | .ok _, .error _ => isFalse (by intro h; cases h)

/-- Checks whether a list of field names has a duplicate (returning the first duplicate). -/
def hasDupName : List (List UInt8) → Option (List UInt8)
  | [] => none
  | nm :: tl => if tl.contains nm then some nm else hasDupName tl

mutual
  /-- Compile-time C35 lowering from static `S1Type` to a type-directed `SerPlan`.
      Rejects `tFn`, `tRawPtr`, `tPort`, `tVoid`, invalid/duplicate struct/field identifiers,
      and any compound type transitively containing a non-serializable type. -/
  def lowerSerializeText : S1Type → Except SerErr SerPlan
    | .tInt => .ok .pInt
    | .tBool => .ok .pBool
    | .tF64 => .ok .pF64
    | .tStr => .ok .pStr
    | .tAtom => .ok .pAtom
    | .tArr elem =>
      match lowerSerializeText elem with
      | .ok ep => .ok (.pArr ep)
      | .error e => .error (.inArrayElem e)
    | .tStruct name fields =>
      if !isValidIdent name then
        .error (.invalidStructName name)
      else
        match hasDupName (fields.map Prod.fst) with
        | some dup => .error (.duplicateFieldName dup)
        | none =>
          match lowerFields fields with
          | .ok fps => .ok (.pStruct name fps)
          | .error e => .error e
    | .tFn _ _ => .error .nonSerializableFn
    | .tRawPtr _ => .error .nonSerializableRawPtr
    | .tPort capId => .error (.nonSerializablePort capId)
    | .tVoid => .error .nonSerializableVoid

  def lowerFields : List (List UInt8 × S1Type) → Except SerErr (List (List UInt8 × SerPlan))
    | [] => .ok []
    | (fnm, fty) :: tl =>
      if !isValidIdent fnm then
        .error (.invalidFieldName fnm)
      else
        match lowerSerializeText fty with
        | .error e => .error (.inStructField fnm e)
        | .ok fp =>
          match lowerFields tl with
          | .error e => .error e
          | .ok rest => .ok ((fnm, fp) :: rest)
end

mutual
  /-- Inductive specification of statically serializable Stage 1 types. -/
  inductive IsSerializableType : S1Type → Prop where
    | sInt : IsSerializableType .tInt
    | sBool : IsSerializableType .tBool
    | sF64 : IsSerializableType .tF64
    | sStr : IsSerializableType .tStr
    | sAtom : IsSerializableType .tAtom
    | sArr {elem} : IsSerializableType elem → IsSerializableType (.tArr elem)
    | sStruct {name fields} :
        isValidIdent name = true →
        hasDupName (fields.map Prod.fst) = none →
        IsSerializableFields fields →
        IsSerializableType (.tStruct name fields)

  inductive IsSerializableFields : List (List UInt8 × S1Type) → Prop where
    | nil : IsSerializableFields []
    | cons {fnm fty tl} :
        isValidIdent fnm = true →
        IsSerializableType fty →
        IsSerializableFields tl →
        IsSerializableFields ((fnm, fty) :: tl)
end

/-- Direct compile-time rejections for all four non-serializable base types. -/
theorem lowerSerializeText_rejects_fn (a r : S1Type) :
    lowerSerializeText (.tFn a r) = .error .nonSerializableFn := rfl
theorem lowerSerializeText_rejects_rawPtr (p : S1Type) :
    lowerSerializeText (.tRawPtr p) = .error .nonSerializableRawPtr := rfl
theorem lowerSerializeText_rejects_port (c : Nat) :
    lowerSerializeText (.tPort c) = .error (.nonSerializablePort c) := rfl
theorem lowerSerializeText_rejects_void :
    lowerSerializeText .tVoid = .error .nonSerializableVoid := rfl

theorem lowerSerializeText_rejects_nested_arr {elem : S1Type} {e : SerErr}
    (h : lowerSerializeText elem = .error e) :
    lowerSerializeText (.tArr elem) = .error (.inArrayElem e) := by
  simp [lowerSerializeText, h]

mutual
  theorem lowerSerializeText_sound : ∀ (τ : S1Type) (p : SerPlan),
      lowerSerializeText τ = .ok p → IsSerializableType τ
    | .tInt, _, _ => .sInt
    | .tBool, _, _ => .sBool
    | .tF64, _, _ => .sF64
    | .tStr, _, _ => .sStr
    | .tAtom, _, _ => .sAtom
    | .tArr elem, _, h => by
      simp only [lowerSerializeText] at h
      cases he : lowerSerializeText elem with
      | error e => simp [he] at h
      | ok ep => exact .sArr (lowerSerializeText_sound elem ep he)
    | .tStruct name fields, _, h => by
      simp only [lowerSerializeText] at h
      by_cases hnm : isValidIdent name = true
      · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at h
        cases hdup : hasDupName (fields.map Prod.fst) with
        | some d => simp [hdup] at h
        | none =>
          simp only [hdup] at h
          cases hf : lowerFields fields with
          | error e => simp [hf] at h
          | ok fps => exact .sStruct hnm hdup (lowerFields_sound fields fps hf)
      · have hnmf : isValidIdent name = false := Bool.eq_false_iff.mpr hnm
        simp [hnmf] at h
    | .tFn _ _, _, h => by simp [lowerSerializeText] at h
    | .tRawPtr _, _, h => by simp [lowerSerializeText] at h
    | .tPort _, _, h => by simp [lowerSerializeText] at h
    | .tVoid, _, h => by simp [lowerSerializeText] at h

  theorem lowerFields_sound : ∀ (fs : List (List UInt8 × S1Type)) (fps : List (List UInt8 × SerPlan)),
      lowerFields fs = .ok fps → IsSerializableFields fs
    | [], _, _ => .nil
    | (fnm, fty) :: tl, _, h => by
      simp only [lowerFields] at h
      by_cases hnm : isValidIdent fnm = true
      · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at h
        cases ht : lowerSerializeText fty with
        | error e => simp [ht] at h
        | ok fp =>
          simp only [ht] at h
          cases htl : lowerFields tl with
          | error e => simp [htl] at h
          | ok rps =>
            exact .cons hnm (lowerSerializeText_sound fty fp ht) (lowerFields_sound tl rps htl)
      · have hnmf : isValidIdent fnm = false := Bool.eq_false_iff.mpr hnm
        simp [hnmf] at h
end

mutual
  theorem lowerSerializeText_complete : ∀ {τ : S1Type},
      IsSerializableType τ → ∃ p, lowerSerializeText τ = .ok p
    | _, .sInt => ⟨.pInt, rfl⟩
    | _, .sBool => ⟨.pBool, rfl⟩
    | _, .sF64 => ⟨.pF64, rfl⟩
    | _, .sStr => ⟨.pStr, rfl⟩
    | _, .sAtom => ⟨.pAtom, rfl⟩
    | _, .sArr h => by
      rcases lowerSerializeText_complete h with ⟨ep, hep⟩
      exact ⟨.pArr ep, by simp [lowerSerializeText, hep]⟩
    | _, @IsSerializableType.sStruct name fields hnm hdup hfs => by
      rcases lowerFields_complete hfs with ⟨fps, hfps⟩
      exact ⟨.pStruct name fps, by simp [lowerSerializeText, hnm, hdup, hfps]⟩

  theorem lowerFields_complete : ∀ {fs : List (List UInt8 × S1Type)},
      IsSerializableFields fs → ∃ fps, lowerFields fs = .ok fps
    | _, .nil => ⟨[], rfl⟩
    | _, @IsSerializableFields.cons fnm fty tl hnm hty htl => by
      rcases lowerSerializeText_complete hty with ⟨fp, hfp⟩
      rcases lowerFields_complete htl with ⟨rps, hrps⟩
      exact ⟨(fnm, fp) :: rps, by simp [lowerFields, hnm, hfp, hrps]⟩
end

/-- **Theorem (Compile-Time Serializability Gate Soundness & Completeness)**:
    `lowerSerializeText τ` succeeds iff `τ` satisfies `IsSerializableType τ`. -/
theorem lowerSerializeText_ok_iff_serializable (τ : S1Type) :
    (∃ p, lowerSerializeText τ = .ok p) ↔ IsSerializableType τ :=
  ⟨fun ⟨p, hp⟩ => lowerSerializeText_sound τ p hp, lowerSerializeText_complete⟩

/-- **Corollary (Non-Serializable Types Always Rejected)**:
    Any type violating `IsSerializableType` is guaranteed to return `.error` at compile time. -/
theorem lowerSerializeText_error_of_not_serializable {τ : S1Type} (h : ¬ IsSerializableType τ) :
    ∃ e, lowerSerializeText τ = .error e := by
  cases hl : lowerSerializeText τ with
  | error e => exact ⟨e, rfl⟩
  | ok p => exact absurd (lowerSerializeText_sound τ p hl) h

/-! ============================================================================
    PART 5: TYPED VALUES, TYPE-DIRECTED EXECUTION, ROUND-TRIP, & TAG PRESERVATION
    ============================================================================ -/

/-- Typed runtime values in Stage 1. -/
inductive S1Val where
  | vInt (z : Int)
  | vBool (b : Bool)
  | vF64 (bits : UInt64)
  | vStr (bytes : List UInt8)
  | vAtom (name : List UInt8)
  | vArr (elems : List S1Val)
  | vStruct (name : List UInt8) (fields : List (List UInt8 × S1Val))
  | vOpaque (kind : Nat) (rawWord : UInt64)
  deriving Repr

mutual
  def S1Val.decEq : (a b : S1Val) → Decidable (a = b)
    | .vInt x, .vInt y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro he; injection he; exact h ‹_›)
    | .vBool x, .vBool y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro he; injection he; exact h ‹_›)
    | .vF64 x, .vF64 y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro he; injection he; exact h ‹_›)
    | .vStr x, .vStr y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro he; injection he; exact h ‹_›)
    | .vAtom x, .vAtom y => if h : x = y then isTrue (by rw [h]) else isFalse (by intro he; injection he; exact h ‹_›)
    | .vArr xs, .vArr ys =>
      match S1Val.decEqList xs ys with
      | isTrue h => isTrue (by rw [h])
      | isFalse h => isFalse (by intro he; injection he; exact h ‹_›)
    | .vStruct nx fxs, .vStruct ny fys =>
      if hn : nx = ny then
        match S1Val.decEqFields fxs fys with
        | isTrue hf => isTrue (by rw [hn, hf])
        | isFalse hf => isFalse (by intro he; injection he; exact hf ‹_›)
      else isFalse (by intro he; injection he; exact hn ‹_›)
    | .vOpaque k1 w1, .vOpaque k2 w2 =>
      if hk : k1 = k2 then
        if hw : w1 = w2 then isTrue (by rw [hk, hw]) else isFalse (by intro he; injection he; exact hw ‹_›)
      else isFalse (by intro he; injection he; exact hk ‹_›)
    | .vInt _, .vBool _ | .vInt _, .vF64 _ | .vInt _, .vStr _ | .vInt _, .vAtom _ | .vInt _, .vArr _ | .vInt _, .vStruct _ _ | .vInt _, .vOpaque _ _
    | .vBool _, .vInt _ | .vBool _, .vF64 _ | .vBool _, .vStr _ | .vBool _, .vAtom _ | .vBool _, .vArr _ | .vBool _, .vStruct _ _ | .vBool _, .vOpaque _ _
    | .vF64 _, .vInt _ | .vF64 _, .vBool _ | .vF64 _, .vStr _ | .vF64 _, .vAtom _ | .vF64 _, .vArr _ | .vF64 _, .vStruct _ _ | .vF64 _, .vOpaque _ _
    | .vStr _, .vInt _ | .vStr _, .vBool _ | .vStr _, .vF64 _ | .vStr _, .vAtom _ | .vStr _, .vArr _ | .vStr _, .vStruct _ _ | .vStr _, .vOpaque _ _
    | .vAtom _, .vInt _ | .vAtom _, .vBool _ | .vAtom _, .vF64 _ | .vAtom _, .vStr _ | .vAtom _, .vArr _ | .vAtom _, .vStruct _ _ | .vAtom _, .vOpaque _ _
    | .vArr _, .vInt _ | .vArr _, .vBool _ | .vArr _, .vF64 _ | .vArr _, .vStr _ | .vArr _, .vAtom _ | .vArr _, .vStruct _ _ | .vArr _, .vOpaque _ _
    | .vStruct _ _, .vInt _ | .vStruct _ _, .vBool _ | .vStruct _ _, .vF64 _ | .vStruct _ _, .vStr _ | .vStruct _ _, .vAtom _ | .vStruct _ _, .vArr _ | .vStruct _ _, .vOpaque _ _
    | .vOpaque _ _, .vInt _ | .vOpaque _ _, .vBool _ | .vOpaque _ _, .vF64 _ | .vOpaque _ _, .vStr _ | .vOpaque _ _, .vAtom _ | .vOpaque _ _, .vArr _ | .vOpaque _ _, .vStruct _ _ =>
      isFalse (by intro h; cases h)

  def S1Val.decEqList : (xs ys : List S1Val) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | x :: xs, y :: ys =>
      match S1Val.decEq x y with
      | isFalse h => isFalse (by intro he; injection he; exact h ‹_›)
      | isTrue hx =>
        match S1Val.decEqList xs ys with
        | isTrue hxs => isTrue (by rw [hx, hxs])
        | isFalse hxs => isFalse (by intro he; injection he; exact hxs ‹_›)

  def S1Val.decEqFields : (xs ys : List (List UInt8 × S1Val)) → Decidable (xs = ys)
    | [], [] => isTrue rfl
    | [], _ :: _ => isFalse (by intro h; cases h)
    | _ :: _, [] => isFalse (by intro h; cases h)
    | (nx, vx) :: xs, (ny, vy) :: ys =>
      if hn : nx = ny then
        match S1Val.decEq vx vy with
        | isFalse hv => isFalse (by intro he; injection he with h1 _; injection h1; exact hv ‹_›)
        | isTrue hv =>
          match S1Val.decEqFields xs ys with
          | isTrue htl => isTrue (by rw [hn, hv, htl])
          | isFalse htl => isFalse (by intro he; injection he; exact htl ‹_›)
      else isFalse (by intro he; injection he with h1 _; injection h1; exact hn ‹_›)
end

instance : DecidableEq S1Val := S1Val.decEq

mutual
  /-- Static well-typedness relation `HasType v τ`. -/
  inductive HasType : S1Val → S1Type → Prop where
    | htInt (z : Int) : HasType (.vInt z) .tInt
    | htBool (b : Bool) : HasType (.vBool b) .tBool
    | htF64 (bits : UInt64) : HasType (.vF64 bits) .tF64
    | htStr (bs : List UInt8) : HasType (.vStr bs) .tStr
    | htAtom {nm : List UInt8} : isValidIdent nm = true → HasType (.vAtom nm) .tAtom
    | htArr {xs : List S1Val} {elem : S1Type} :
        HasTypeList xs elem → HasType (.vArr xs) (.tArr elem)
    | htStruct {nm : List UInt8} {fvs : List (List UInt8 × S1Val)} {fts : List (List UInt8 × S1Type)} :
        HasTypeFields fvs fts → HasType (.vStruct nm fvs) (.tStruct nm fts)

  inductive HasTypeList : List S1Val → S1Type → Prop where
    | nil (elem : S1Type) : HasTypeList [] elem
    | cons {x : S1Val} {xs : List S1Val} {elem : S1Type} :
        HasType x elem → HasTypeList xs elem → HasTypeList (x :: xs) elem

  inductive HasTypeFields : List (List UInt8 × S1Val) → List (List UInt8 × S1Type) → Prop where
    | nil : HasTypeFields [] []
    | cons {fnm : List UInt8} {fv : S1Val} {ft : S1Type}
        {fvs : List (List UInt8 × S1Val)} {fts : List (List UInt8 × S1Type)} :
        HasType fv ft → HasTypeFields fvs fts →
        HasTypeFields ((fnm, fv) :: fvs) ((fnm, ft) :: fts)
end

mutual
  /-- Type-directed static `serializeText` executor for a compiled `SerPlan`. -/
  def execPlan : SerPlan → S1Val → Option (List UInt8)
    | .pInt, .vInt z => some (encodeInt z)
    | .pBool, .vBool b => some (encodeBool b)
    | .pF64, .vF64 bits => some (encodeF64 bits)
    | .pStr, .vStr bs => some (quoteEscape bs)
    | .pAtom, .vAtom nm => some (encodeAtom nm)
    | .pArr ep, .vArr xs =>
      match execArrElems ep xs with
      | some body => some (B_LBRACK :: body ++ [B_RBRACK])
      | none => none
    | .pStruct nm fps, .vStruct nm' fvs =>
      if nm == nm' then
        match execStructFields fps fvs with
        | some body => some (nm ++ (B_LBRACE :: body ++ [B_RBRACE]))
        | none => none
      else none
    | _, _ => none

  def execArrElems (ep : SerPlan) : List S1Val → Option (List UInt8)
    | [] => some []
    | [x] => execPlan ep x
    | x :: y :: tl =>
      match execPlan ep x, execArrElems ep (y :: tl) with
      | some bx, some btl => some (bx ++ (B_COMMA :: btl))
      | _, _ => none

  def execStructFields : List (List UInt8 × SerPlan) → List (List UInt8 × S1Val) → Option (List UInt8)
    | [], [] => some []
    | [(fnm, fp)], [(fnm', fv)] =>
      if fnm == fnm' then
        match execPlan fp fv with
        | some bv => some (fnm ++ (B_COLON :: bv))
        | none => none
      else none
    | (fnm, fp) :: p2 :: ptl, (fnm', fv) :: v2 :: vtl =>
      if fnm == fnm' then
        match execPlan fp fv, execStructFields (p2 :: ptl) (v2 :: vtl) with
        | some bv, some btl => some (fnm ++ (B_COLON :: (bv ++ (B_COMMA :: btl))))
        | _, _ => none
      else none
    | _, _ => none
end

/-- Matches a literal byte prefix `pfx` at the start of `inp`, returning the remaining bytes. -/
def stripPrefixBytes : List UInt8 → List UInt8 → Option (List UInt8)
  | [], inp => some inp
  | p :: ptl, b :: itl => if p == b then stripPrefixBytes ptl itl else none
  | _ :: _, [] => none

theorem stripPrefixBytes_append (pfx rest : List UInt8) :
    stripPrefixBytes pfx (pfx ++ rest) = some rest := by
  induction pfx with
  | nil => rfl
  | cons p tl ih =>
    simp only [List.cons_append, stripPrefixBytes, beq_self_eq_true, ite_true]
    exact ih

/-- Fuel-bounded array-element parser (bounded by `inp.length + 1` so termination is structural). -/
def parseArrTailWith (parseElem : List UInt8 → Option (S1Val × List UInt8)) :
    Nat → List UInt8 → Option (List S1Val × List UInt8)
  | 0, _ => none
  | fuel + 1, inp =>
    match parseElem inp with
    | none => none
    | some (v, rest) =>
      match rest with
      | b :: tl =>
        if b == B_RBRACK then
          some ([v], tl)
        else if b == B_COMMA then
          match parseArrTailWith parseElem fuel tl with
          | some (vs, rest') => some (v :: vs, rest')
          | none => none
        else none
      | [] => none

mutual
  /-- Type-directed canonical parser corresponding 1-to-1 with `execPlan`. -/
  def parseWithPlan : SerPlan → List UInt8 → Option (S1Val × List UInt8)
    | .pInt, inp =>
      match parseInt inp with
      | some (z, rest) => some (.vInt z, rest)
      | none => none
    | .pBool, inp =>
      match parseBool inp with
      | some (b, rest) => some (.vBool b, rest)
      | none => none
    | .pF64, inp =>
      match parseF64 inp with
      | some (bits, rest) => some (.vF64 bits, rest)
      | none => none
    | .pStr, inp =>
      match parseQuoted inp with
      | some (bs, rest) => some (.vStr bs, rest)
      | none => none
    | .pAtom, inp =>
      match parseAtom inp with
      | some (nm, rest) => some (.vAtom nm, rest)
      | none => none
    | .pArr ep, inp =>
      match inp with
      | b :: tl =>
        if b == B_LBRACK then
          match tl with
          | b2 :: tl2 =>
            if b2 == B_RBRACK then
              some (.vArr [], tl2)
            else
              match parseArrTailWith (parseWithPlan ep) (tl.length + 1) tl with
              | some (vs, rest) => some (.vArr vs, rest)
              | none => none
          | [] => none
        else none
      | [] => none
    | .pStruct nm fps, inp =>
      match stripPrefixBytes nm inp with
      | some (b :: tl) =>
        if b == B_LBRACE then
          match parseStructFields fps tl with
          | some (fvs, b2 :: rest) =>
            if b2 == B_RBRACE then some (.vStruct nm fvs, rest) else none
          | _ => none
        else none
      | _ => none

  def parseStructFields :
      List (List UInt8 × SerPlan) → List UInt8 → Option (List (List UInt8 × S1Val) × List UInt8)
    | [], inp => some ([], inp)
    | [(fnm, fp)], inp =>
      match stripPrefixBytes fnm inp with
      | some (b :: tl) =>
        if b == B_COLON then
          match parseWithPlan fp tl with
          | some (v, rest) => some ([(fnm, v)], rest)
          | none => none
        else none
      | _ => none
    | (fnm, fp) :: p2 :: ptl, inp =>
      match stripPrefixBytes fnm inp with
      | some (b :: tl) =>
        if b == B_COLON then
          match parseWithPlan fp tl with
          | some (v, c :: rest1) =>
            if c == B_COMMA then
              match parseStructFields (p2 :: ptl) rest1 with
              | some (fvs, rest2) => some ((fnm, v) :: fvs, rest2)
              | none => none
            else none
          | _ => none
        else none
      | _ => none
end

/- Totality: every well-typed serializable value lowers to a `SerPlan` that succeeds on `execPlan`. -/
mutual
  theorem execPlan_total_on_well_typed :
      ∀ {v : S1Val} {τ : S1Type} {p : SerPlan},
        HasType v τ → lowerSerializeText τ = .ok p → ∃ out, execPlan p v = some out
    | _, _, _, .htInt z, hp => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      exact ⟨encodeInt z, rfl⟩
    | _, _, _, .htBool b, hp => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      exact ⟨encodeBool b, rfl⟩
    | _, _, _, .htF64 bits, hp => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      exact ⟨encodeF64 bits, rfl⟩
    | _, _, _, .htStr bs, hp => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      exact ⟨quoteEscape bs, rfl⟩
    | _, _, _, .htAtom _, hp => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      exact ⟨encodeAtom _, rfl⟩
    | _, _, _, @HasType.htArr xs elem hxs, hp => by
      simp only [lowerSerializeText] at hp
      cases he : lowerSerializeText elem with
      | error e => simp [he] at hp
      | ok ep =>
        simp only [he, Except.ok.injEq] at hp; subst hp
        rcases execArrElems_total hxs he with ⟨body, hbody⟩
        exact ⟨B_LBRACK :: body ++ [B_RBRACK], by simp [execPlan, hbody]⟩
    | _, _, _, @HasType.htStruct nm fvs fts hfs, hp => by
      simp only [lowerSerializeText] at hp
      by_cases hnm : isValidIdent nm = true
      · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at hp
        cases hdup : hasDupName (fts.map Prod.fst) with
        | some d => simp [hdup] at hp
        | none =>
          simp only [hdup] at hp
          cases hf : lowerFields fts with
          | error e => simp [hf] at hp
          | ok fps =>
            simp only [hf, Except.ok.injEq] at hp; subst hp
            rcases execStructFields_total hfs hf with ⟨body, hbody⟩
            exact ⟨nm ++ (B_LBRACE :: body ++ [B_RBRACE]), by simp [execPlan, hbody]⟩
      · have hnmf : isValidIdent nm = false := Bool.eq_false_iff.mpr hnm
        simp [hnmf] at hp

  theorem execArrElems_total :
      ∀ {xs : List S1Val} {elem : S1Type} {ep : SerPlan},
        HasTypeList xs elem → lowerSerializeText elem = .ok ep →
        ∃ body, execArrElems ep xs = some body
    | _, _, _, .nil _, _ => ⟨[], rfl⟩
    | _, _, _, .cons hx (.nil _), hep => by
      rcases execPlan_total_on_well_typed hx hep with ⟨bx, hbx⟩
      exact ⟨bx, by simp [execArrElems, hbx]⟩
    | _, _, _, .cons hx (.cons hy htl), hep => by
      rcases execPlan_total_on_well_typed hx hep with ⟨bx, hbx⟩
      rcases execArrElems_total (.cons hy htl) hep with ⟨btl, hbtl⟩
      exact ⟨bx ++ (B_COMMA :: btl), by simp [execArrElems, hbx, hbtl]⟩

  theorem execStructFields_total :
      ∀ {fvs : List (List UInt8 × S1Val)} {fts : List (List UInt8 × S1Type)}
        {fps : List (List UInt8 × SerPlan)},
        HasTypeFields fvs fts → lowerFields fts = .ok fps →
        ∃ body, execStructFields fps fvs = some body
    | _, _, _, .nil, hfps => by
      simp only [lowerFields, Except.ok.injEq] at hfps; subst hfps
      exact ⟨[], rfl⟩
    | _, _, _, @HasTypeFields.cons fnm fv ft _ _ hfv .nil, hfps => by
      simp only [lowerFields] at hfps
      by_cases hnm : isValidIdent fnm = true
      · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at hfps
        cases ht : lowerSerializeText ft with
        | error e => simp [ht] at hfps
        | ok fp =>
          simp only [ht, Except.ok.injEq] at hfps; subst hfps
          rcases execPlan_total_on_well_typed hfv ht with ⟨bv, hbv⟩
          exact ⟨fnm ++ (B_COLON :: bv), by simp [execStructFields, hbv]⟩
      · have hnmf : isValidIdent fnm = false := Bool.eq_false_iff.mpr hnm
        simp [hnmf] at hfps
    | _, _, _, @HasTypeFields.cons fnm fv ft _ ((fnm2, ft2) :: fts2) hfv (.cons hfv2 htl), hfps => by
      rw [lowerFields.eq_def] at hfps; dsimp only at hfps
      by_cases hnm : isValidIdent fnm = true
      · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at hfps
        cases ht : lowerSerializeText ft with
        | error e => simp [ht] at hfps
        | ok fp =>
          simp only [ht] at hfps
          cases hrest : lowerFields ((fnm2, ft2) :: fts2) with
          | error e => simp [hrest] at hfps
          | ok rps =>
            simp only [hrest, Except.ok.injEq] at hfps; subst hfps
            rcases execPlan_total_on_well_typed hfv ht with ⟨bv, hbv⟩
            rcases execStructFields_total (.cons hfv2 htl) hrest with ⟨btl, hbtl⟩
            cases rps with
            | nil =>
              rw [lowerFields.eq_def] at hrest; dsimp only at hrest
              split at hrest
              · simp at hrest
              · cases hft2 : lowerSerializeText ft2 with
                | error _ => simp [hft2] at hrest
                | ok _ =>
                  simp only [hft2] at hrest
                  cases hfts2 : lowerFields fts2 <;> simp [hfts2] at hrest
            | cons p2 ptl =>
              exact ⟨fnm ++ (B_COLON :: (bv ++ (B_COMMA :: btl))), by
                simp [execStructFields, hbv, hbtl]⟩
      · have hnmf : isValidIdent fnm = false := Bool.eq_false_iff.mpr hnm
        simp [hnmf] at hfps
end

/-- First-byte invariant for any compiled `SerPlan`: emitted output is non-empty and
    never starts with `']'` (`B_RBRACK`). -/
theorem execPlan_nonempty_and_ne_rbrack {v : S1Val} {τ : S1Type} {p : SerPlan} {out : List UInt8}
    (ht : HasType v τ) (hp : lowerSerializeText τ = .ok p) (he : execPlan p v = some out) :
    ∃ b tl, out = b :: tl ∧ (b == B_RBRACK) = false := by
  cases ht with
  | htInt z =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, Option.some.injEq] at he; subst he
    unfold encodeInt
    split
    · have hhd := encodeNat_head_digit z.toNat
      cases hEq : encodeNat z.toNat with
      | nil => rw [hEq] at hhd; exact False.elim hhd
      | cons b tl =>
        rw [hEq] at hhd; dsimp only at hhd
        refine ⟨b, tl, rfl, ?_⟩
        cases hm : (b == B_RBRACK)
        · rfl
        · exfalso
          have hbe : b = B_RBRACK := beq_iff_eq.mp hm
          rw [hbe] at hhd; exact absurd hhd (by decide)
    · exact ⟨B_MINUS, encodeNat (-z).toNat, rfl, by decide⟩
  | htBool bv =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, Option.some.injEq] at he; subst he
    cases bv
    · exact ⟨B_F_LO, [B_A_LO, B_L_LO, B_S_LO, B_E_LO], rfl, by decide⟩
    · exact ⟨B_T_LO, [B_R_LO, B_U_LO, B_E_LO], rfl, by decide⟩
  | htF64 bits =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, encodeF64, List.append_assoc, List.cons_append, Option.some.injEq] at he
    subst he
    exact ⟨B_F_LO, _, rfl, by decide⟩
  | htStr bs =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, quoteEscape, Option.some.injEq] at he; subst he
    exact ⟨B_QUOTE, _, rfl, by decide⟩
  | htAtom _ =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, encodeAtom, Option.some.injEq] at he; subst he
    exact ⟨B_HASH, _, rfl, by decide⟩
  | @htArr xs elem _ =>
    simp only [lowerSerializeText] at hp
    cases hl : lowerSerializeText elem with
    | error e => simp [hl] at hp
    | ok ep =>
      simp only [hl, Except.ok.injEq] at hp; subst hp
      simp only [execPlan] at he
      cases ha : execArrElems ep xs with
      | none => simp [ha] at he
      | some body =>
        simp only [ha, Option.some.injEq] at he; subst he
        exact ⟨B_LBRACK, _, rfl, by decide⟩
  | @htStruct nm fvs fts _ =>
    simp only [lowerSerializeText] at hp
    by_cases hnm : isValidIdent nm = true
    · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at hp
      cases hdup : hasDupName (fts.map Prod.fst) with
      | some d => simp [hdup] at hp
      | none =>
        simp only [hdup] at hp
        cases hf : lowerFields fts with
        | error e => simp [hf] at hp
        | ok fps =>
          simp only [hf, Except.ok.injEq] at hp; subst hp
          simp only [execPlan, beq_self_eq_true, ite_true] at he
          cases hs : execStructFields fps fvs with
          | none => simp [hs] at he
          | some body =>
            simp only [hs, Option.some.injEq] at he; subst he
            cases nm with
            | nil => simp [isValidIdent] at hnm
            | cons c ctl =>
              simp only [isValidIdent, Bool.and_eq_true] at hnm
              refine ⟨c, ctl ++ (B_LBRACE :: body ++ [B_RBRACE]), rfl, ?_⟩
              cases hm : (c == B_RBRACK)
              · rfl
              · exfalso
                have hce : c = B_RBRACK := beq_iff_eq.mp hm
                have hst := hnm.1
                rw [hce] at hst; exact absurd hst (by decide)
    · have hnmf : isValidIdent nm = false := Bool.eq_false_iff.mpr hnm
      simp [hnmf] at hp

/-- Helper lemma: `execArrElems` on a non-empty list emits a non-empty byte stream whose first byte
    is never `']'`, and whose length is `≥ xs.length`. -/
theorem execArrElems_nonempty_and_len :
    ∀ {xs : List S1Val} {elem : S1Type} {ep : SerPlan} {body : List UInt8},
      HasTypeList xs elem → lowerSerializeText elem = .ok ep →
      execArrElems ep xs = some body →
      (xs ≠ [] → ∃ b tl, body = b :: tl ∧ (b == B_RBRACK) = false) ∧ body.length ≥ xs.length
  | _, _, _, _, .nil _, _, he => by
    simp only [execArrElems, Option.some.injEq] at he; subst he
    exact ⟨fun h => absurd rfl h, by simp⟩
  | _, _, ep, _, .cons hx (.nil _), hep, he => by
    simp only [execArrElems] at he
    have hne := execPlan_nonempty_and_ne_rbrack hx hep he
    rcases hne with ⟨b, tl, rfl, hnb⟩
    exact ⟨fun _ => ⟨b, tl, rfl, hnb⟩, by simp⟩
  | _, _, ep, _, @HasTypeList.cons x (y :: tl2) _ hx (.cons hy htl2), hep, he => by
    simp only [execArrElems] at he
    cases h1 : execPlan ep x with
    | none => simp [h1] at he
    | some bx =>
      cases h2 : execArrElems ep (y :: tl2) with
      | none => simp [h1, h2] at he
      | some btl =>
        simp only [h1, h2, Option.some.injEq] at he; subst he
        have hne := execPlan_nonempty_and_ne_rbrack hx hep h1
        rcases hne with ⟨b, tl1, rfl, hnb⟩
        have ⟨_, hlen2⟩ := execArrElems_nonempty_and_len (.cons hy htl2) hep h2
        refine ⟨fun _ => ⟨b, tl1 ++ (B_COMMA :: btl), rfl, hnb⟩, ?_⟩
        simp only [List.cons_append, List.length_cons, List.length_append] at hlen2 ⊢
        omega

/- Master Recursive Round-Trip Theorem (mutual over values, arrays, and struct fields). -/
mutual
  /-- **Master Recursive Round-Trip Theorem**:
      For ANY well-typed serializable value `v : S1Val` of type `τ`, ANY compiled plan `p`,
      and ANY delimiter-safe suffix `rest`, `parseWithPlan p (out ++ rest) = some (v, rest)`. -/
  theorem parseWithPlan_execPlan_roundtrip :
      ∀ {v : S1Val} {τ : S1Type} {p : SerPlan} {out rest : List UInt8},
        HasType v τ → lowerSerializeText τ = .ok p →
        execPlan p v = some out → isDelimSafe rest →
        parseWithPlan p (out ++ rest) = some (v, rest)
    | _, _, _, _, rest, .htInt z, hp, he, hrest => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      simp only [execPlan, Option.some.injEq] at he; subst he
      simp [parseWithPlan, parseInt_encodeInt_append z rest hrest]
    | _, _, _, _, rest, .htBool b, hp, he, _ => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      simp only [execPlan, Option.some.injEq] at he; subst he
      simp [parseWithPlan, parseBool_encodeBool_append b rest]
    | _, _, _, _, rest, .htF64 bits, hp, he, _ => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      simp only [execPlan, Option.some.injEq] at he; subst he
      simp [parseWithPlan, parseF64_encodeF64_append bits rest]
    | _, _, _, _, rest, .htStr bs, hp, he, _ => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      simp only [execPlan, Option.some.injEq] at he; subst he
      simp [parseWithPlan, parseQuoted_quoteEscape_append bs rest]
    | _, _, _, _, rest, .htAtom hnm, hp, he, hrest => by
      simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
      simp only [execPlan, Option.some.injEq] at he; subst he
      simp [parseWithPlan, parseAtom_encodeAtom_append _ rest hnm hrest]
    | _, _, _, _, rest, @HasType.htArr xs elem hxs, hp, he, _ => by
      simp only [lowerSerializeText] at hp
      cases hl : lowerSerializeText elem with
      | error e => simp [hl] at hp
      | ok ep =>
        simp only [hl, Except.ok.injEq] at hp; subst hp
        simp only [execPlan] at he
        cases ha : execArrElems ep xs with
        | none => simp [ha] at he
        | some body =>
          simp only [ha, Option.some.injEq] at he; subst he
          cases hxs with
          | nil _ =>
            simp only [execArrElems, Option.some.injEq] at ha; subst ha
            simp [parseWithPlan]
          | @cons x0 xs0 _ hx htl =>
            have ⟨hne, hlen⟩ := execArrElems_nonempty_and_len (.cons hx htl) hl ha
            rcases hne (List.cons_ne_nil _ _) with ⟨b0, btl0, hbodyEq, hnb0⟩
            simp only [List.cons_append, List.append_assoc, List.nil_append, parseWithPlan,
              beq_self_eq_true, ite_true]
            rw [hbodyEq]
            simp only [List.cons_append, hnb0, Bool.false_eq_true, ite_false]
            have hfuel : (b0 :: (btl0 ++ B_RBRACK :: rest)).length + 1 ≥ (x0 :: xs0).length := by
              have hb : (b0 :: btl0).length = body.length := congrArg List.length hbodyEq.symm
              simp only [List.length_cons, List.length_append] at hb hlen ⊢
              omega
            have htail := parseArrTail_execArrElems (.cons hx htl) hl ha
              ((b0 :: (btl0 ++ B_RBRACK :: rest)).length + 1) rest hfuel (List.cons_ne_nil _ _)
            rw [hbodyEq] at htail
            simp only [List.cons_append] at htail
            rw [htail]
    | _, _, _, _, rest, @HasType.htStruct nm fvs fts hfs, hp, he, _ => by
      simp only [lowerSerializeText] at hp
      by_cases hnm : isValidIdent nm = true
      · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at hp
        cases hdup : hasDupName (fts.map Prod.fst) with
        | some d => simp [hdup] at hp
        | none =>
          simp only [hdup] at hp
          cases hf : lowerFields fts with
          | error e => simp [hf] at hp
          | ok fps =>
            simp only [hf, Except.ok.injEq] at hp; subst hp
            simp only [execPlan, beq_self_eq_true, ite_true] at he
            cases hs : execStructFields fps fvs with
            | none => simp [hs] at he
            | some body =>
              simp only [hs, Option.some.injEq] at he; subst he
              simp only [List.append_assoc, List.cons_append, List.nil_append, parseWithPlan]
              rw [stripPrefixBytes_append]
              simp only [beq_self_eq_true, ite_true]
              rw [parseStructFields_execStructFields hfs hf hs (B_RBRACE :: rest) (isDelimSafe_rbrace rest)]
              simp only [beq_self_eq_true, ite_true]
      · have hnmf : isValidIdent nm = false := Bool.eq_false_iff.mpr hnm
        simp [hnmf] at hp

  theorem parseArrTail_execArrElems :
      ∀ {xs : List S1Val} {elem : S1Type} {ep : SerPlan} {body : List UInt8},
        HasTypeList xs elem → lowerSerializeText elem = .ok ep →
        execArrElems ep xs = some body →
        ∀ (fuel : Nat) (rest : List UInt8), fuel ≥ xs.length → xs ≠ [] →
        parseArrTailWith (parseWithPlan ep) fuel (body ++ B_RBRACK :: rest) = some (xs, rest)
    | _, _, _, _, .nil _, _, _, _, _, _, hne => absurd rfl hne
    | _, _, ep, _, .cons hx (.nil _), hep, he, fuel, rest, hfuel, _ => by
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        simp only [execArrElems] at he
        simp only [parseArrTailWith]
        rw [parseWithPlan_execPlan_roundtrip hx hep he (isDelimSafe_rbrack rest)]
        simp
    | _, _, ep, _, @HasTypeList.cons x (y :: tl2) _ hx (.cons hy htl), hep, he, fuel, rest, hfuel, _ => by
      cases fuel with
      | zero => simp at hfuel
      | succ f =>
        simp only [execArrElems] at he
        cases h1 : execPlan ep x with
        | none => simp [h1] at he
        | some bx =>
          cases h2 : execArrElems ep (y :: tl2) with
          | none => simp [h1, h2] at he
          | some btl =>
            simp only [h1, h2, Option.some.injEq] at he; subst he
            simp only [List.append_assoc, List.cons_append, parseArrTailWith]
            rw [parseWithPlan_execPlan_roundtrip hx hep h1 (isDelimSafe_comma _)]
            have hneC : (B_COMMA == B_RBRACK) = false := by decide
            simp only [hneC, Bool.false_eq_true, ite_false, beq_self_eq_true, ite_true]
            have hf' : f ≥ (y :: tl2).length := by simp at hfuel; omega
            rw [parseArrTail_execArrElems (.cons hy htl) hep h2 f rest hf' (List.cons_ne_nil _ _)]

  theorem parseStructFields_execStructFields :
      ∀ {fvs : List (List UInt8 × S1Val)} {fts : List (List UInt8 × S1Type)}
        {fps : List (List UInt8 × SerPlan)} {body : List UInt8},
        HasTypeFields fvs fts → lowerFields fts = .ok fps →
        execStructFields fps fvs = some body →
        ∀ (rest : List UInt8), isDelimSafe rest →
        parseStructFields fps (body ++ rest) = some (fvs, rest)
    | _, _, _, _, .nil, hfps, he, rest, _ => by
      simp only [lowerFields, Except.ok.injEq] at hfps; subst hfps
      simp only [execStructFields, Option.some.injEq] at he; subst he
      rfl
    | _, _, _, _, @HasTypeFields.cons fnm fv ft _ _ hfv .nil, hfps, he, rest, hrest => by
      simp only [lowerFields] at hfps
      by_cases hnm : isValidIdent fnm = true
      · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at hfps
        cases ht : lowerSerializeText ft with
        | error e => simp [ht] at hfps
        | ok fp =>
          simp only [ht, Except.ok.injEq] at hfps; subst hfps
          simp only [execStructFields, beq_self_eq_true, ite_true] at he
          cases hv : execPlan fp fv with
          | none => simp [hv] at he
          | some bv =>
            simp only [hv, Option.some.injEq] at he; subst he
            simp only [List.append_assoc, List.cons_append, parseStructFields]
            rw [stripPrefixBytes_append]
            simp only [beq_self_eq_true, ite_true]
            rw [parseWithPlan_execPlan_roundtrip hfv ht hv hrest]
      · have hnmf : isValidIdent fnm = false := Bool.eq_false_iff.mpr hnm
        simp [hnmf] at hfps
    | _, _, _, _, @HasTypeFields.cons fnm fv ft ((fnm2, fv2) :: fvs2) ((_, ft2) :: fts2) hfv (.cons hfv2 htl), hfps, he, rest, hrest => by
      rw [lowerFields.eq_def] at hfps; dsimp only at hfps
      by_cases hnm : isValidIdent fnm = true
      · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at hfps
        cases ht : lowerSerializeText ft with
        | error e => simp [ht] at hfps
        | ok fp =>
          simp only [ht] at hfps
          cases hrestF : lowerFields ((fnm2, ft2) :: fts2) with
          | error e => simp [hrestF] at hfps
          | ok rps =>
            simp only [hrestF, Except.ok.injEq] at hfps; subst hfps
            cases rps with
            | nil =>
              rw [lowerFields.eq_def] at hrestF; dsimp only at hrestF
              split at hrestF
              · simp at hrestF
              · cases hft2 : lowerSerializeText ft2 with
                | error _ => simp [hft2] at hrestF
                | ok _ =>
                  simp only [hft2] at hrestF
                  cases hfts2 : lowerFields fts2 <;> simp [hfts2] at hrestF
            | cons p2 ptl =>
              simp only [execStructFields, beq_self_eq_true, ite_true] at he
              cases hv : execPlan fp fv with
              | none => simp [hv] at he
              | some bv =>
                cases htlE : execStructFields (p2 :: ptl) ((fnm2, fv2) :: fvs2) with
                | none => simp [hv, htlE] at he
                | some btl =>
                  simp only [hv, htlE, Option.some.injEq] at he; subst he
                  simp only [List.append_assoc, List.cons_append, parseStructFields]
                  rw [stripPrefixBytes_append]
                  simp only [beq_self_eq_true, ite_true]
                  rw [parseWithPlan_execPlan_roundtrip hfv ht hv (isDelimSafe_comma _)]
                  simp only [beq_self_eq_true, ite_true]
                  rw [parseStructFields_execStructFields (.cons hfv2 htl) hrestF htlE rest hrest]
      · have hnmf : isValidIdent fnm = false := Bool.eq_false_iff.mpr hnm
        simp [hnmf] at hfps
end

/-- **Corollary (Injectivity / Zero Ambiguity Across All Well-Typed Values)**:
    No two distinct well-typed values of the same serializable type can serialize to the same text. -/
theorem execPlan_injective {v1 v2 : S1Val} {τ : S1Type} {p : SerPlan} {out : List UInt8}
    (ht1 : HasType v1 τ) (ht2 : HasType v2 τ) (hp : lowerSerializeText τ = .ok p)
    (he1 : execPlan p v1 = some out) (he2 : execPlan p v2 = some out) :
    v1 = v2 := by
  have h1 := parseWithPlan_execPlan_roundtrip ht1 hp he1 isDelimSafe_nil
  have h2 := parseWithPlan_execPlan_roundtrip ht2 hp he2 isDelimSafe_nil
  rw [h1] at h2
  injection h2 with hpair
  exact (Prod.mk.inj hpair).1

/-! ============================================================================
    PART 6: PAIRWISE-DISJOINT TOP-LEVEL TAG PRESERVATION (UNTYPED CLASSIFICATION)
    ============================================================================ -/

/-- Top-level syntactic tag kind recoverable directly from emitted bytes without runtime pointers. -/
inductive TopKind where
  | kInt
  | kBool
  | kF64
  | kStr
  | kAtom
  | kArr
  | kStruct
  deriving DecidableEq, Repr

/-- Maps a serializable `S1Type` to its expected canonical `TopKind`. -/
def typeTopKind : S1Type → Option TopKind
  | .tInt => some .kInt
  | .tBool => some .kBool
  | .tF64 => some .kF64
  | .tStr => some .kStr
  | .tAtom => some .kAtom
  | .tArr _ => some .kArr
  | .tStruct _ _ => some .kStruct
  | _ => none

/-- Purely syntactic leading-tag classifier inspecting ONLY the emitted UTF-8 byte stream
    (zero type info, zero pointer sniffing). -/
def classifyLeadingTag : List UInt8 → Option TopKind
  | [] => none
  | b :: tl =>
    if b == B_QUOTE then some .kStr
    else if b == B_LBRACK then some .kArr
    else if b == B_HASH then some .kAtom
    else if b == B_MINUS || isAsciiDigit b then some .kInt
    else if isIdentStart b then
      let (_, afterIdent) := scanIdentCont tl
      match afterIdent with
      | c :: _ =>
        if c == B_LBRACE then some .kStruct
        else if c == B_LPAREN then some .kF64
        else none
      | [] => some .kBool
    else none

/-- **Theorem (Untyped Top-Level Tag Preservation)**:
    For EVERY well-typed serializable value `v : S1Val` of type `τ`, `classifyLeadingTag`
    recovers `typeTopKind τ` directly from the emitted bytes — proving scalar (`int`/`bool`/`f64`/`str`/`atom`),
    array (`[...]`), and struct (`Name{...}`) tags are 100% preserved and pairwise disjoint. -/
theorem classifyLeadingTag_execPlan {v : S1Val} {τ : S1Type} {p : SerPlan} {out : List UInt8}
    (ht : HasType v τ) (hp : lowerSerializeText τ = .ok p) (he : execPlan p v = some out) :
    classifyLeadingTag out = typeTopKind τ := by
  cases ht with
  | htInt z =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, Option.some.injEq] at he; subst he
    unfold encodeInt
    split
    · have hhd := encodeNat_head_digit z.toNat
      cases hEq : encodeNat z.toNat with
      | nil => rw [hEq] at hhd; exact False.elim hhd
      | cons b tl =>
        rw [hEq] at hhd; dsimp only at hhd
        have hneQ : (b == B_QUOTE) = false := by
          cases hm : (b == B_QUOTE)
          · rfl
          · exfalso; rw [beq_iff_eq.mp hm] at hhd; exact absurd hhd (by decide)
        have hneL : (b == B_LBRACK) = false := by
          cases hm : (b == B_LBRACK)
          · rfl
          · exfalso; rw [beq_iff_eq.mp hm] at hhd; exact absurd hhd (by decide)
        have hneH : (b == B_HASH) = false := by
          cases hm : (b == B_HASH)
          · rfl
          · exfalso; rw [beq_iff_eq.mp hm] at hhd; exact absurd hhd (by decide)
        simp [classifyLeadingTag, typeTopKind, hneQ, hneL, hneH, hhd]
    · simp [classifyLeadingTag, typeTopKind, B_MINUS, B_QUOTE, B_LBRACK, B_HASH]
  | htBool b =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, Option.some.injEq] at he; subst he
    cases b <;> decide
  | htF64 bits =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, Option.some.injEq] at he; subst he
    simp [encodeF64, classifyLeadingTag, typeTopKind, scanIdentCont, isIdentStart, isIdentCont,
      isAsciiDigit, B_F_LO, B_SIX, B_FOUR, B_LPAREN, B_LBRACE, B_QUOTE, B_LBRACK, B_HASH, B_MINUS]
  | htStr bs =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, Option.some.injEq] at he; subst he
    simp [quoteEscape, classifyLeadingTag, typeTopKind]
  | htAtom _ =>
    simp only [lowerSerializeText, Except.ok.injEq] at hp; subst hp
    simp only [execPlan, Option.some.injEq] at he; subst he
    simp [encodeAtom, classifyLeadingTag, typeTopKind, B_HASH, B_QUOTE, B_LBRACK]
  | @htArr xs elem _ =>
    simp only [lowerSerializeText] at hp
    cases hl : lowerSerializeText elem with
    | error e => simp [hl] at hp
    | ok ep =>
      simp only [hl, Except.ok.injEq] at hp; subst hp
      simp only [execPlan] at he
      cases ha : execArrElems ep xs with
      | none => simp [ha] at he
      | some body =>
        simp only [ha, Option.some.injEq] at he; subst he
        simp [classifyLeadingTag, typeTopKind, B_LBRACK, B_QUOTE]
  | @htStruct nm fvs fts _ =>
    simp only [lowerSerializeText] at hp
    by_cases hnm : isValidIdent nm = true
    · simp only [hnm, Bool.not_true, Bool.false_eq_true, ite_false] at hp
      cases hdup : hasDupName (fts.map Prod.fst) with
      | some d => simp [hdup] at hp
      | none =>
        simp only [hdup] at hp
        cases hf : lowerFields fts with
        | error e => simp [hf] at hp
        | ok fps =>
          simp only [hf, Except.ok.injEq] at hp; subst hp
          simp only [execPlan, beq_self_eq_true, ite_true] at he
          cases hs : execStructFields fps fvs with
          | none => simp [hs] at he
          | some body =>
            simp only [hs, Option.some.injEq] at he; subst he
            cases nm with
            | nil => simp [isValidIdent] at hnm
            | cons c ctl =>
              simp only [isValidIdent, Bool.and_eq_true] at hnm
              have hst := hnm.1
              have hall := hnm.2
              have hneQ : (c == B_QUOTE) = false := by
                cases hm : (c == B_QUOTE)
                · rfl
                · exfalso; rw [beq_iff_eq.mp hm] at hst; exact absurd hst (by decide)
              have hneL : (c == B_LBRACK) = false := by
                cases hm : (c == B_LBRACK)
                · rfl
                · exfalso; rw [beq_iff_eq.mp hm] at hst; exact absurd hst (by decide)
              have hneH : (c == B_HASH) = false := by
                cases hm : (c == B_HASH)
                · rfl
                · exfalso; rw [beq_iff_eq.mp hm] at hst; exact absurd hst (by decide)
              have hneM : (c == B_MINUS) = false := by
                cases hm : (c == B_MINUS)
                · rfl
                · exfalso; rw [beq_iff_eq.mp hm] at hst; exact absurd hst (by decide)
              have hneD : isAsciiDigit c = false := by
                cases hm : isAsciiDigit c
                · rfl
                · exfalso
                  unfold isIdentStart at hst; unfold isAsciiDigit at hm
                  simp only [decide_eq_true_eq] at hst hm
                  omega
              have hdel : isDelimSafe (B_LBRACE :: (body ++ [B_RBRACE])) := by
                change isIdentCont B_LBRACE = false; decide
              simp only [List.cons_append, classifyLeadingTag, typeTopKind, hneQ, hneL, hneH,
                hneM, hneD, Bool.false_or, Bool.false_eq_true, ite_false, hst, ite_true]
              rw [scanIdentCont_append ctl (B_LBRACE :: (body ++ [B_RBRACE])) hall hdel]
              simp
    · have hnmf : isValidIdent nm = false := Bool.eq_false_iff.mpr hnm
      simp [hnmf] at hp

/-! ============================================================================
    PART 7: ZERO POINTER-SNIFFING & HEAP NON-INTERFERENCE (C35 VS LEGACY)
    ============================================================================ -/

/-- Minimal runtime heap model mapping 64-bit addresses to optional raw string payloads. -/
structure RuntimeHeap where
  lookup : UInt64 → Option (List UInt8)

/-- Execution trace recording emitted bytes, pointer-sniffing heap dereference count, and fault flag. -/
structure SerTrace where
  output      : List UInt8
  sniffDerefs : Nat
  faulted     : Bool
  deriving DecidableEq, Repr

/-- Legacy `s1_is_heap_ptr` heuristic range (`0x10000 ≤ w < 0x0001000000000000`). -/
def isLegacyHeapPtrRange (w : UInt64) : Bool :=
  decide (0x10000 ≤ w.toNat ∧ w.toNat < 0x0001000000000000)

/-- Legacy untyped pointer-sniffing serializer (`rt_shim.c` pre-C35):
    guesses whether a 64-bit word is a heap pointer or integer, dereferences unmapped
    heap-range integers (SEGV!), confuses `bool` with `int`, and emits unescaped raw strings. -/
def legacySniffSerialize (h : RuntimeHeap) (w : UInt64) : SerTrace :=
  if isLegacyHeapPtrRange w then
    match h.lookup w with
    | some rawStr => { output := rawStr, sniffDerefs := 1, faulted := false }
    | none        => { output := [], sniffDerefs := 1, faulted := true }
  else
    { output := encodeNat w.toNat, sniffDerefs := 0, faulted := false }

/-- Legacy unescaped array serializer (concatenates raw string bytes with `,` inside `[...]`). -/
def legacyUnescapedArrSerialize (xs : List (List UInt8)) : List UInt8 :=
  let rec joinComma : List (List UInt8) → List UInt8
    | [] => []
    | [x] => x
    | x :: y :: tl => x ++ (B_COMMA :: joinComma (y :: tl))
  B_LBRACK :: joinComma xs ++ [B_RBRACK]

/-- C35 static type-directed execution with an explicit (ignored!) runtime heap:
    zero pointer sniffing (`sniffDerefs = 0`), zero faults on well-typed values. -/
def c35ExecWithHeap (plan : SerPlan) (_h : RuntimeHeap) (v : S1Val) : SerTrace :=
  match execPlan plan v with
  | some out => { output := out, sniffDerefs := 0, faulted := false }
  | none     => { output := [],  sniffDerefs := 0, faulted := true }

/-- **Theorem (Zero Pointer Sniffing & Zero Faults)**:
    On any well-typed serializable value, C35 performs `0` pointer-sniffing dereferences and never faults. -/
theorem c35_zero_pointer_sniffing {v : S1Val} {τ : S1Type} {p : SerPlan}
    (ht : HasType v τ) (hp : lowerSerializeText τ = .ok p) (h : RuntimeHeap) :
    ∃ out, c35ExecWithHeap p h v = { output := out, sniffDerefs := 0, faulted := false } := by
  rcases execPlan_total_on_well_typed ht hp with ⟨out, hout⟩
  exact ⟨out, by simp [c35ExecWithHeap, hout]⟩

/-- **Theorem (Heap-Layout Non-Interference)**:
    C35 output is completely invariant to the runtime heap (`h1` vs `h2`) — proving it never sniffs pointers. -/
theorem c35_heap_noninterference (plan : SerPlan) (h1 h2 : RuntimeHeap) (v : S1Val) :
    c35ExecWithHeap plan h1 v = c35ExecWithHeap plan h2 v := rfl

/-- **Theorem (Bit-Pattern Disambiguation Without Pointer Sniffing)**:
    For identical raw 64-bit bitpatterns (`0` or `1`), `pInt`, `pBool`, and `pF64` emit
    pairwise distinct canonical byte sequences. -/
theorem c35_distinguishes_int_bool_f64_same_bits (b : Bool) :
    let w : UInt64 := if b then 1 else 0
    let z : Int := if b then 1 else 0
    execPlan .pInt (.vInt z) ≠ execPlan .pBool (.vBool b) ∧
    execPlan .pInt (.vInt z) ≠ execPlan .pF64 (.vF64 w) ∧
    execPlan .pBool (.vBool b) ≠ execPlan .pF64 (.vF64 w) := by
  cases b <;> decide

/-! ============================================================================
    PART 8: UNIFIED MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- **Master Theorem (`master_c35_static_serialize_text_soundness`)**:
    Unifies all four Stage 1 C35 static `serializeText` soundness pillars:
    1. Canonical UTF-8 string escaping is control-byte-safe, passes multi-byte UTF-8 (`≥ 0x80`)
       through verbatim, and round-trips prefix-freely with zero delimiter collision.
    2. Compile-time `lowerSerializeText` is sound & complete (`↔ IsSerializableType`), rejecting
       all non-serializable types (`tFn`, `tRawPtr`, `tPort`, `tVoid`, and nested compounds).
    3. Every well-typed serializable value executes totally with `0` pointer-sniffing dereferences,
       zero faults, heap non-interference, exact recursive round-trip, injectivity, and disjoint
       top-level tag preservation (`classifyLeadingTag`). -/
theorem master_c35_static_serialize_text_soundness :
    (∀ bs rest, parseQuoted (quoteEscape bs ++ rest) = some (bs, rest)) ∧
    (∀ bs c, c ∈ escapeBytes bs → 0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F) ∧
    (∀ bs, (∀ b ∈ bs, b.toNat ≥ 0x80) → escapeBytes bs = bs) ∧
    (∀ τ, (∃ p, lowerSerializeText τ = .ok p) ↔ IsSerializableType τ) ∧
    (∀ {v τ p}, HasType v τ → lowerSerializeText τ = .ok p →
      ∃ out,
        execPlan p v = some out ∧
        (∀ rest, isDelimSafe rest → parseWithPlan p (out ++ rest) = some (v, rest)) ∧
        classifyLeadingTag out = typeTopKind τ ∧
        (∀ h, c35ExecWithHeap p h v = { output := out, sniffDerefs := 0, faulted := false })) := by
  refine ⟨parseQuoted_quoteEscape_append, escapeBytes_no_control_bytes, escapeBytes_utf8_passthrough,
    lowerSerializeText_ok_iff_serializable, ?_⟩
  intro v τ p ht hp
  rcases execPlan_total_on_well_typed ht hp with ⟨out, hout⟩
  refine ⟨out, hout, ?_, classifyLeadingTag_execPlan ht hp hout, ?_⟩
  · intro rest hrest
    exact parseWithPlan_execPlan_roundtrip ht hp hout hrest
  · intro h
    simp [c35ExecWithHeap, hout]

/-! ============================================================================
    PART 9: CONCRETE EXECUTABLE `decide` WITNESSES (POSITIVE & NEGATIVE CONTROLS)
    ============================================================================ -/

/-- Helper: empty runtime heap (no mapped addresses). -/
def emptyHeap : RuntimeHeap := { lookup := fun _ => none }

/-- Boolean checker helper for end-to-end C35 compile + serialize + round-trip + tag witness. -/
def checkC35RoundTripBool (ty : S1Type) (val : S1Val) (expectedKind : TopKind) : Bool :=
  match lowerSerializeText ty with
  | .ok plan =>
    match execPlan plan val with
    | some out =>
      decide (parseWithPlan plan out = some (val, [])) &&
      decide (classifyLeadingTag out = some expectedKind) &&
      decide ((c35ExecWithHeap plan emptyHeap val).sniffDerefs = 0) &&
      decide ((c35ExecWithHeap plan emptyHeap val).faulted = false)
    | none => false
  | .error _ => false

/-- **Positive Witness 1 (`pos_utf8_multibyte_and_escapes_roundtrip`)**:
    UTF-8 string containing `"café"` (`0xC3 0xA9`), rocket emoji (`0xF0 0x9F 0x9A 0x80`),
    embedded quote `"`, backslash `\`, newline `\n`, comma `,`, bracket `]`, and NUL `0x00`
    round-trips cleanly even when followed by arbitrary trailing bytes `",next]"`. -/
theorem pos_utf8_multibyte_and_escapes_roundtrip :
    let raw : List UInt8 :=
      [0x63, 0x61, 0x66, 0xC3, 0xA9, 0x20, 0xF0, 0x9F, 0x9A, 0x80,
       B_QUOTE, B_COMMA, B_RBRACK, B_BSLASH, B_LF, 0x00]
    let trail : List UInt8 := [B_COMMA, 0x6E, 0x65, 0x78, 0x74, B_RBRACK]
    parseQuoted (quoteEscape raw ++ trail) = some (raw, trail) ∧
    (escapeBytes raw).all (fun c => decide (0x20 ≤ c.toNat ∧ c.toNat ≠ 0x7F)) = true ∧
    escapeBytes [0xC3, 0xA9, 0xF0, 0x9F, 0x9A, 0x80] = [0xC3, 0xA9, 0xF0, 0x9F, 0x9A, 0x80] := by
  decide

/-- **Positive Witness 2 (`pos_nested_struct_array_scalar_roundtrip_and_tags`)**:
    A nested struct `Rec{id:int, ok:bool, tags:[str], sc:f64, kind:atom}` compiles via
    `lowerSerializeText`, executes with `0` pointer-sniffing derefs, preserves its `.kStruct`
    leading tag, and round-trips through `parseWithPlan` identically. -/
theorem pos_nested_struct_array_scalar_roundtrip_and_tags :
    let nmRec  : List UInt8 := [0x52, 0x65, 0x63]             -- "Rec"
    let fnId   : List UInt8 := [0x69, 0x64]                   -- "id"
    let fnOk   : List UInt8 := [0x6F, 0x6B]                   -- "ok"
    let fnTags : List UInt8 := [0x74, 0x61, 0x67, 0x73]       -- "tags"
    let fnSc   : List UInt8 := [0x73, 0x63]                   -- "sc"
    let fnKind : List UInt8 := [0x6B, 0x69, 0x6E, 0x64]       -- "kind"
    let ty : S1Type := .tStruct nmRec [
      (fnId, .tInt), (fnOk, .tBool), (fnTags, .tArr .tStr), (fnSc, .tF64), (fnKind, .tAtom)
    ]
    let val : S1Val := .vStruct nmRec [
      (fnId, .vInt (-42)),
      (fnOk, .vBool true),
      (fnTags, .vArr [.vStr [0x61, B_COMMA, 0x62], .vStr [0x63, B_RBRACK, B_QUOTE]]),
      (fnSc, .vF64 0x3FF0000000000000),
      (fnKind, .vAtom [0x6F, 0x6B])
    ]
    checkC35RoundTripBool ty val .kStruct = true := by
  decide

/-- **Negative Control 1 (`neg_legacy_sniff_segfaults_on_heap_range_int`)**:
    Legacy `s1_serialize_text` pointer-sniffing faults (`faulted = true`, `sniffDerefs = 1`) on
    plain integer `65536` (`0x10000`) and `4194304` (`0x400000`), whereas C35 succeeds with
    `0` sniff derefs and exact decimal output. -/
theorem neg_legacy_sniff_segfaults_on_heap_range_int :
    (legacySniffSerialize emptyHeap 0x10000).faulted = true ∧
    (legacySniffSerialize emptyHeap 0x10000).sniffDerefs = 1 ∧
    (legacySniffSerialize emptyHeap 0x400000).faulted = true ∧
    (c35ExecWithHeap .pInt emptyHeap (.vInt 65536)).faulted = false ∧
    (c35ExecWithHeap .pInt emptyHeap (.vInt 65536)).sniffDerefs = 0 ∧
    (c35ExecWithHeap .pInt emptyHeap (.vInt 65536)).output = encodeInt 65536 := by
  decide

/-- **Negative Control 2 (`neg_legacy_confuses_bool_and_int`)**:
    Legacy untyped serialization outputs the exact same bytes (`"1"` and `"0"`) for `bool` and
    `int`, whereas C35 produces distinct outputs (`"true"` vs `"1"`, `"false"` vs `"0"`) with
    distinct leading tags (`.kBool` vs `.kInt` vs `.kF64`). -/
theorem neg_legacy_confuses_bool_and_int :
    (legacySniffSerialize emptyHeap 1).output = [0x31] ∧
    (legacySniffSerialize emptyHeap 0).output = [0x30] ∧
    execPlan .pBool (.vBool true) ≠ execPlan .pInt (.vInt 1) ∧
    execPlan .pBool (.vBool false) ≠ execPlan .pInt (.vInt 0) ∧
    classifyLeadingTag (encodeBool true) = some .kBool ∧
    classifyLeadingTag (encodeInt 1) = some .kInt ∧
    classifyLeadingTag (encodeF64 1) = some .kF64 := by
  decide

/-- **Negative Control 3 (`neg_legacy_unescaped_array_ambiguous`)**:
    Legacy unescaped array serialization collides `["a,b", "c"]` and `["a", "b,c"]` to the
    exact same byte string `"[a,b,c]"`, whereas C35 produces distinct quoted outputs that
    round-trip uniquely to their distinct original arrays. -/
theorem neg_legacy_unescaped_array_ambiguous :
    let a1 : List (List UInt8) := [[0x61, B_COMMA, 0x62], [0x63]]
    let a2 : List (List UInt8) := [[0x61], [0x62, B_COMMA, 0x63]]
    let v1 : S1Val := .vArr [.vStr [0x61, B_COMMA, 0x62], .vStr [0x63]]
    let v2 : S1Val := .vArr [.vStr [0x61], .vStr [0x62, B_COMMA, 0x63]]
    legacyUnescapedArrSerialize a1 = legacyUnescapedArrSerialize a2 ∧
    execPlan (.pArr .pStr) v1 ≠ execPlan (.pArr .pStr) v2 ∧
    checkC35RoundTripBool (.tArr .tStr) v1 .kArr = true ∧
    checkC35RoundTripBool (.tArr .tStr) v2 .kArr = true := by
  decide

/-- **Negative Control 4 (`neg_c35_rejects_non_serializable_types`)**:
    C35 rejects closures (`tFn`), raw pointers (`tRawPtr`), ports (`tPort`), `tVoid`,
    arrays of functions, and structs containing a callback/port field at compile time. -/
theorem neg_c35_rejects_non_serializable_types :
    lowerSerializeText (.tFn .tInt .tInt) = .error .nonSerializableFn ∧
    lowerSerializeText (.tRawPtr .tInt) = .error .nonSerializableRawPtr ∧
    lowerSerializeText (.tPort 7) = .error (.nonSerializablePort 7) ∧
    lowerSerializeText .tVoid = .error .nonSerializableVoid ∧
    lowerSerializeText (.tArr (.tFn .tInt .tBool)) = .error (.inArrayElem .nonSerializableFn) ∧
    lowerSerializeText (.tStruct [0x43, 0x74, 0x78]
      [([0x69, 0x64], .tInt), ([0x63, 0x62], .tFn .tInt .tInt)]) =
      .error (.inStructField [0x63, 0x62] .nonSerializableFn) := by
  decide

/-- **Negative Control 5 (`neg_c35_rejects_duplicate_and_invalid_struct_fields`)**:
    C35 rejects structs with duplicate field names or malformed identifiers (e.g. containing `:` or `{`). -/
theorem neg_c35_rejects_duplicate_and_invalid_struct_fields :
    lowerSerializeText (.tStruct [0x50] [([0x78], .tInt), ([0x78], .tBool)]) =
      .error (.duplicateFieldName [0x78]) ∧
    lowerSerializeText (.tStruct [0x50, B_LBRACE] [([0x78], .tInt)]) =
      .error (.invalidStructName [0x50, B_LBRACE]) ∧
    lowerSerializeText (.tStruct [0x50] [([0x78, B_COLON], .tInt)]) =
      .error (.invalidFieldName [0x78, B_COLON]) := by
  decide

/-! ============================================================================
    KERNEL FOUNDATION VERIFICATION (`#print axioms` ON ALL MASTER THEOREMS)
    ============================================================================ -/

#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.decodeHexByte_roundtrip
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.escapeBytes_no_control_bytes
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.escapeBytes_utf8_passthrough
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.parseQuoted_quoteEscape_append
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.quoteEscape_injective
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.quoteEscape_no_prefix_collision
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.parseInt_encodeInt_append
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.parseBool_encodeBool_append
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.parseF64_encodeF64_append
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.parseAtom_encodeAtom_append
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.lowerSerializeText_ok_iff_serializable
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.lowerSerializeText_error_of_not_serializable
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.execPlan_total_on_well_typed
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.parseWithPlan_execPlan_roundtrip
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.execPlan_injective
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.classifyLeadingTag_execPlan
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.c35_zero_pointer_sniffing
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.c35_heap_noninterference
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.c35_distinguishes_int_bool_f64_same_bits
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.master_c35_static_serialize_text_soundness
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.pos_utf8_multibyte_and_escapes_roundtrip
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.pos_nested_struct_array_scalar_roundtrip_and_tags
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.neg_legacy_sniff_segfaults_on_heap_range_int
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.neg_legacy_confuses_bool_and_int
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.neg_legacy_unescaped_array_ambiguous
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.neg_c35_rejects_non_serializable_types
#print axioms ZedVerify.Stage1C35StaticSerializeTextSound.neg_c35_rejects_duplicate_and_invalid_struct_fields

end ZedVerify.Stage1C35StaticSerializeTextSound
