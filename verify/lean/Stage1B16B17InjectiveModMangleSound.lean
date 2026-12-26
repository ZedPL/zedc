/-!
# CLAUDE_AUDIT B16/B17: Injective Module-to-Symbol Name Mangling & Linker Gate Soundness

Formalizes Stage 1 (`zed/selfhost/stage1_driver/`) module-to-symbol name mangling
and workspace linker collision gates (`mod_topo.zed`, `mod_graph.zed`, `check.zed`,
`check_consts.zed`, `cli_targets.zed`):

1. **Exact B17 `sanitize_mod_prefix` Model**: Underscore escaping (`_ -> __`)
   preceding separator folding (`.` and `/` -> `_`), contrasted against the buggy
   pre-B17 naive separator folder.
2. **Constructive Left-Inverse & Global Injectivity on Canonical Dotted Paths**:
   Every canonical dotted module path (`List ValidSeg`, where each segment begins
   with an alphanumeric character, forbidding empty segments and leading underscores)
   has a total structural decoder `decodeDottedPath` satisfying
   `decodeDottedPath (sanitizeModPrefix (renderDottedPath p)) = some p`,
   yielding zero collisions across all dot/underscore combinations.
3. **Decimal Natural Encoding Injectivity**: Structural fuel-bounded base-10
   encoding (`natToDigits` / `digitsToNat`) for overload indices (`__ov<k>`),
   proved injective with zero classical choice or well-founded recursion.
4. **Full Cross-Namespace & Overload Injective Symbol Mangling**:
   Models `entryMain`, `fnSym` (base and indexed overloads), `constSym`,
   `methodSym`, and `sdefSym`, proving a total left-inverse
   `demangleSymbolInjective (mangleSymbolInjective k) = some k` and global
   injectivity across module paths, namespaces, and overload indices.
5. **Stage 1 Linker Gate Operational Semantics (`checkUniqueModPrefixes`,
   `checkUniqueExportSyms`, `linkWorkspace`) & B16 Build-Commit Provenance**:
   Proves soundness (accepted workspaces have `Nodup` prefixes and exports),
   fail-closed completeness (any collision is rejected with `.dupModPrefix` or
   `.dupExportSym`), end-to-end preservation for valid workspaces, and B16
   version/commit banner injectivity.
6. **Executable Counterexamples & Refutations (`decide`)**:
   Refutes naive dot-folding (`a.b_c` vs `a_b.c`), verifies all B17 regression
   vectors, demonstrates exact sharpness of the no-leading-underscore and
   canonical-dot preconditions (`a._b` vs `a_.b`, `a.b` vs `a/b`), refutes
   unframed flat concatenation (`a_b` + `f` vs `a` + `b__f`), and verifies
   7-way cross-namespace/overload separation and B16 empty-commit rejection.

Pure Lean 4 core + `Init` only; standalone zero-trust kernel proof.
-/

namespace ZedVerify.Stage1B16B17InjectiveModMangleSound

-- ============================================================================
-- Section 1: Concrete Character Alphabet & Exact B17 `sanitize_mod_prefix`
-- ============================================================================

/-- Input character of a raw Stage 1 module path (`mod_topo.zed:sanitize_mod_prefix`). -/
inductive ModChar where
  | alnum (c : Nat)
  | us
  | dot
  | slash
  deriving DecidableEq, Repr

/-- Sanitized linker-safe output character (alphanumeric or underscore). -/
inductive OutChar where
  | alnum (c : Nat)
  | us
  deriving DecidableEq, Repr

/-- Exact B17 per-character expansion: `_ -> __`, `.` and `/` -> `_`, alnum unchanged. -/
def sanitizeChar : ModChar → List OutChar
  | .alnum c => [.alnum c]
  | .us      => [.us, .us]
  | .dot     => [.us]
  | .slash   => [.us]

/-- Exact B17 `sanitize_mod_prefix` on a character stream (total structural recursion). -/
def sanitizeModPrefix : List ModChar → List OutChar
  | []      => []
  | c :: cs => sanitizeChar c ++ sanitizeModPrefix cs

/-- Pre-B17 buggy naive separator folding (folds `.`/`/` to `_` without escaping `_`). -/
def naiveFoldChar : ModChar → OutChar
  | .alnum c => .alnum c
  | .us      => .us
  | .dot     => .us
  | .slash   => .us

/-- Pre-B17 buggy `naiveModPrefix`. -/
def naiveModPrefix (cs : List ModChar) : List OutChar :=
  cs.map naiveFoldChar

/-- Theorem 1: `sanitizeModPrefix` is a monoid homomorphism over list concatenation. -/
theorem sanitizeModPrefix_append (xs ys : List ModChar) :
    sanitizeModPrefix (xs ++ ys) = sanitizeModPrefix xs ++ sanitizeModPrefix ys := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    simp [sanitizeModPrefix, ih, List.append_assoc]

-- ============================================================================
-- Section 2: Canonical Dotted Module Paths & Constructive Injectivity (B17)
-- ============================================================================

/-- Character inside a single module identifier segment (no `.` or `/`). -/
inductive SegChar where
  | alnum (c : Nat)
  | us
  deriving DecidableEq, Repr

/-- Canonical module identifier segment: non-empty with a mandatory leading alphanumeric
    character (`head`), forbidding empty segments (`a..b`) and leading underscores (`a._b`). -/
structure ValidSeg where
  head : Nat
  tail : List SegChar
  deriving DecidableEq, Repr

/-- Convert a segment character to a raw `ModChar`. -/
def SegChar.toModChar : SegChar → ModChar
  | .alnum c => .alnum c
  | .us      => .us

/-- Render a `ValidSeg` as raw `ModChar`s. -/
def ValidSeg.toModChars (s : ValidSeg) : List ModChar :=
  .alnum s.head :: s.tail.map SegChar.toModChar

/-- Encode a segment tail (`_` -> `__`, `alnum c` -> `alnum c`). -/
def encodeSegTail : List SegChar → List OutChar
  | []              => []
  | .alnum c :: cs  => .alnum c :: encodeSegTail cs
  | .us :: cs       => .us :: .us :: encodeSegTail cs

/-- Direct sanitized encoding of a `ValidSeg`. -/
def ValidSeg.encode (s : ValidSeg) : List OutChar :=
  .alnum s.head :: encodeSegTail s.tail

/-- Render a canonical dotted module path (`seg_0.seg_1...seg_{k-1}`) as `List ModChar`. -/
def renderDottedPath : List ValidSeg → List ModChar
  | []             => []
  | [s]            => s.toModChars
  | s :: s' :: rs  => s.toModChars ++ [.dot] ++ renderDottedPath (s' :: rs)

/-- Direct sanitized encoding of a canonical dotted module path. -/
def encodeDottedPath : List ValidSeg → List OutChar
  | []             => []
  | [s]            => s.encode
  | s :: s' :: rs  => s.encode ++ [.us] ++ encodeDottedPath (s' :: rs)

/-- Lemma 2: `sanitizeModPrefix` on a segment tail matches `encodeSegTail`. -/
theorem sanitizeModPrefix_segTail (t : List SegChar) :
    sanitizeModPrefix (t.map SegChar.toModChar) = encodeSegTail t := by
  induction t with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | alnum k => simp [SegChar.toModChar, sanitizeModPrefix, sanitizeChar, encodeSegTail, ih]
    | us      => simp [SegChar.toModChar, sanitizeModPrefix, sanitizeChar, encodeSegTail, ih]

/-- Lemma 3: `sanitizeModPrefix` on a `ValidSeg` matches `ValidSeg.encode`. -/
theorem sanitizeModPrefix_validSeg (s : ValidSeg) :
    sanitizeModPrefix s.toModChars = s.encode := by
  simp [ValidSeg.toModChars, ValidSeg.encode, sanitizeModPrefix, sanitizeChar,
        sanitizeModPrefix_segTail]

/-- Theorem 4: `sanitizeModPrefix` on any canonical dotted path equals `encodeDottedPath`. -/
theorem sanitizeModPrefix_renderDottedPath (p : List ValidSeg) :
    sanitizeModPrefix (renderDottedPath p) = encodeDottedPath p := by
  induction p with
  | nil => rfl
  | cons s rest ih =>
    cases rest with
    | nil =>
      simpa [renderDottedPath, encodeDottedPath] using sanitizeModPrefix_validSeg s
    | cons s' rs =>
      simp only [renderDottedPath, encodeDottedPath, sanitizeModPrefix_append]
      rw [sanitizeModPrefix_validSeg s, ih]
      rfl

/-- Total structural greedy decoder for a single escaped segment tail.
    Consumes `alnum c` as `.alnum c` and paired `.us :: .us` as `.us`;
    stops immediately upon reaching a single `.us` separator (followed by `alnum` or EOF). -/
def decodeSegTail : List OutChar → List SegChar × List OutChar
  | []                => ([], [])
  | .alnum c :: rest  =>
    let (t, rem) := decodeSegTail rest
    (.alnum c :: t, rem)
  | .us :: .us :: rest =>
    let (t, rem) := decodeSegTail rest
    (.us :: t, rem)
  | .us :: rest       => ([], .us :: rest)

/-- Lemma 5: `decodeSegTail` is an exact left-inverse of `encodeSegTail` at EOF. -/
theorem decodeSegTail_encode_nil (t : List SegChar) :
    decodeSegTail (encodeSegTail t) = (t, []) := by
  induction t with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | alnum k => simp [encodeSegTail, decodeSegTail, ih]
    | us      => simp [encodeSegTail, decodeSegTail, ih]

/-- Lemma 6: `decodeSegTail` stops cleanly at a single `.us` followed by an alphanumeric
    leading character of the next segment. -/
theorem decodeSegTail_encode_sep (t : List SegChar) (h : Nat) (rest : List OutChar) :
    decodeSegTail (encodeSegTail t ++ (.us :: .alnum h :: rest)) =
      (t, .us :: .alnum h :: rest) := by
  induction t with
  | nil => rfl
  | cons c cs ih =>
    cases c with
    | alnum k => simp [encodeSegTail, decodeSegTail, ih]
    | us      => simp [encodeSegTail, decodeSegTail, ih]

/-- Fuel-bounded total structural decoder for `encodeDottedPath`. -/
def decodeDottedPathFuel : Nat → List OutChar → Option (List ValidSeg)
  | _, [] => some []
  | 0, _ :: _ => none
  | fuel + 1, .alnum h :: rest =>
    let (t, rem) := decodeSegTail rest
    match rem with
    | [] => some [⟨h, t⟩]
    | .us :: .alnum h2 :: rest2 =>
      match decodeDottedPathFuel fuel (.alnum h2 :: rest2) with
      | some segs => some (⟨h, t⟩ :: segs)
      | none      => none
    | _ => none
  | _ + 1, .us :: _ => none

/-- Total decoder for sanitized dotted module prefixes. -/
def decodeDottedPath (out : List OutChar) : Option (List ValidSeg) :=
  decodeDottedPathFuel out.length out

/-- Lemma 7: Every encoded `ValidSeg` contributes at least 1 output character. -/
theorem encodeDottedPath_length_ge (p : List ValidSeg) :
    p.length ≤ (encodeDottedPath p).length := by
  induction p with
  | nil => simp [encodeDottedPath]
  | cons s rest ih =>
    cases rest with
    | nil =>
      simp [encodeDottedPath, ValidSeg.encode]
    | cons s' rs =>
      simp only [encodeDottedPath, ValidSeg.encode, List.length_append, List.length_cons,
                 List.length_nil] at ih ⊢
      omega

/-- Lemma 8: `decodeDottedPathFuel` recovers any `p` whenever `p.length ≤ fuel`. -/
theorem decodeDottedPathFuel_encode (p : List ValidSeg) :
    ∀ fuel, p.length ≤ fuel → decodeDottedPathFuel fuel (encodeDottedPath p) = some p := by
  induction p with
  | nil =>
    intro fuel _
    cases fuel <;> rfl
  | cons s rest ih =>
    intro fuel hle
    cases fuel with
    | zero =>
      simp at hle
    | succ fuel' =>
      cases rest with
      | nil =>
        simp [encodeDottedPath, ValidSeg.encode, decodeDottedPathFuel, decodeSegTail_encode_nil]
      | cons s' rs =>
        have hle' : (s' :: rs).length ≤ fuel' := Nat.le_of_succ_le_succ hle
        have hsub := ih fuel' hle'
        cases rs with
        | nil =>
          simp only [encodeDottedPath, ValidSeg.encode] at hsub ⊢
          simp only [List.cons_append, List.nil_append, List.append_assoc, decodeDottedPathFuel]
          rw [decodeSegTail_encode_sep s.tail s'.head (encodeSegTail s'.tail)]
          simp [hsub]
        | cons s'' rs' =>
          simp only [encodeDottedPath, ValidSeg.encode, List.cons_append, List.nil_append,
                     List.append_assoc] at hsub ⊢
          simp only [decodeDottedPathFuel]
          rw [decodeSegTail_encode_sep s.tail s'.head
                (encodeSegTail s'.tail ++ .us :: encodeDottedPath (s'' :: rs'))]
          simp [hsub]

/-- Theorem 9 (Constructive Left-Inverse): `decodeDottedPath` exactly inverts
    `sanitizeModPrefix ∘ renderDottedPath` on every canonical dotted path. -/
theorem decodeDottedPath_sanitize_left_inverse (p : List ValidSeg) :
    decodeDottedPath (sanitizeModPrefix (renderDottedPath p)) = some p := by
  rw [sanitizeModPrefix_renderDottedPath]
  exact decodeDottedPathFuel_encode p (encodeDottedPath p).length (encodeDottedPath_length_ge p)

/-- Theorem 10 (Main B17 Injectivity): `sanitizeModPrefix` is strictly injective on all
    canonical dotted module paths — zero collisions across arbitrary dots and underscores. -/
theorem sanitizeModPrefix_injective_on_valid_paths (p1 p2 : List ValidSeg)
    (h : sanitizeModPrefix (renderDottedPath p1) = sanitizeModPrefix (renderDottedPath p2)) :
    p1 = p2 := by
  have hdec := congrArg decodeDottedPath h
  rw [decodeDottedPath_sanitize_left_inverse, decodeDottedPath_sanitize_left_inverse] at hdec
  injection hdec

/-- Corollary 11: `encodeDottedPath` is strictly injective. -/
theorem encodeDottedPath_injective (p1 p2 : List ValidSeg)
    (h : encodeDottedPath p1 = encodeDottedPath p2) : p1 = p2 := by
  apply sanitizeModPrefix_injective_on_valid_paths
  rw [sanitizeModPrefix_renderDottedPath, sanitizeModPrefix_renderDottedPath]
  exact h

/-- Corollary 12: Non-empty canonical dotted paths always encode to non-empty symbol names. -/
theorem encodeDottedPath_nonempty (s : ValidSeg) (rest : List ValidSeg) :
    (encodeDottedPath (s :: rest)).isEmpty = false := by
  cases rest with
  | nil => rfl
  | cons s' rs => rfl

-- ============================================================================
-- Section 3: Constructive Base-10 Natural Encoding (Overload Index `__ov<k>`)
-- ============================================================================

/-- Fuel-bounded structural base-10 digit encoder (big-endian, no leading zeros). -/
def natToDigitsAux : Nat → Nat → List Nat → List Nat
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
    if n < 10 then n :: acc
    else natToDigitsAux fuel (n / 10) ((n % 10) :: acc)

/-- Encode a natural number as a non-empty list of decimal digits `0..9`. -/
def natToDigits (n : Nat) : List Nat :=
  natToDigitsAux (n + 1) n []

/-- Accumulator-style decimal digit decoder. -/
def digitsToNatAcc (acc : Nat) : List Nat → Nat
  | []      => acc
  | d :: ds => digitsToNatAcc (acc * 10 + d) ds

/-- Decode a decimal digit list to `Nat`. -/
def digitsToNat (ds : List Nat) : Nat :=
  digitsToNatAcc 0 ds

/-- Lemma 13: `digitsToNatAcc` recovers `n` from `natToDigitsAux fuel n acc` when `n < fuel`. -/
theorem digitsToNatAcc_natToDigitsAux :
    ∀ fuel n acc, n < fuel →
      digitsToNatAcc 0 (natToDigitsAux fuel n acc) = digitsToNatAcc n acc := by
  intro fuel
  induction fuel with
  | zero =>
    intro n _ hlt
    exact False.elim (Nat.not_lt_zero n hlt)
  | succ fuel' ih =>
    intro n acc hlt
    simp only [natToDigitsAux]
    split
    · simp [digitsToNatAcc]
    · rename_i hge
      have hdiv_lt : n / 10 < fuel' := by omega
      rw [ih (n / 10) ((n % 10) :: acc) hdiv_lt]
      simp only [digitsToNatAcc]
      have hrem : n / 10 * 10 + n % 10 = n := by omega
      rw [hrem]

/-- Theorem 14: `digitsToNat` is an exact left-inverse of `natToDigits`. -/
theorem digitsToNat_natToDigits (n : Nat) : digitsToNat (natToDigits n) = n := by
  simpa [digitsToNat, natToDigits, digitsToNatAcc] using
    digitsToNatAcc_natToDigitsAux (n + 1) n [] (Nat.lt_succ_self n)

/-- Theorem 15: `natToDigits` is strictly injective. -/
theorem natToDigits_injective (m n : Nat) (h : natToDigits m = natToDigits n) : m = n := by
  have h' := congrArg digitsToNat h
  rw [digitsToNat_natToDigits, digitsToNat_natToDigits] at h'
  exact h'

/-- Lemma 16: `natToDigitsAux` produces a non-empty list whenever `fuel ≥ 1`. -/
theorem natToDigitsAux_ne_nil :
    ∀ fuel n acc, 0 < fuel → natToDigitsAux fuel n acc ≠ [] := by
  intro fuel
  induction fuel with
  | zero =>
    intro _ _ hlt
    exact False.elim (Nat.lt_irrefl 0 hlt)
  | succ fuel' ih =>
    intro n acc _
    simp only [natToDigitsAux]
    split
    · intro h; cases h
    · cases fuel' with
      | zero =>
        simp [natToDigitsAux]
      | succ fuel'' =>
        exact ih (n / 10) ((n % 10) :: acc) (Nat.succ_pos fuel'')

/-- Encode a `Nat` as a `ValidSeg` of ASCII decimal digits (`48 + d`). -/
def natToValidSeg (n : Nat) : ValidSeg :=
  match natToDigits n with
  | []      => ⟨48, []⟩
  | d :: ds => ⟨48 + d, ds.map (fun k => SegChar.alnum (48 + k))⟩

/-- Decode tail characters of a decimal `ValidSeg`. -/
def validSegToNatTail : List SegChar → Option (List Nat)
  | []              => some []
  | .alnum c :: cs  =>
    if c ≥ 48 then
      match validSegToNatTail cs with
      | some ds => some ((c - 48) :: ds)
      | none    => none
    else none
  | .us :: _        => none

/-- Decode a `ValidSeg` of ASCII decimal digits back to `Option Nat`. -/
def validSegToNat (s : ValidSeg) : Option Nat :=
  if s.head ≥ 48 then
    match validSegToNatTail s.tail with
    | some ds => some (digitsToNat ((s.head - 48) :: ds))
    | none    => none
  else none

/-- Lemma 17: `validSegToNatTail` inverts `List.map (fun k => SegChar.alnum (48 + k))`. -/
theorem validSegToNatTail_map (ds : List Nat) :
    validSegToNatTail (ds.map (fun k => SegChar.alnum (48 + k))) = some ds := by
  induction ds with
  | nil => rfl
  | cons d rest ih =>
    simp only [List.map, validSegToNatTail]
    have hge : 48 + d ≥ 48 := by omega
    simp [hge, ih]

/-- Theorem 18: `validSegToNat` is an exact left-inverse of `natToValidSeg`. -/
theorem validSegToNat_natToValidSeg (n : Nat) :
    validSegToNat (natToValidSeg n) = some n := by
  have hne : natToDigits n ≠ [] := natToDigitsAux_ne_nil (n + 1) n [] (Nat.succ_pos n)
  unfold natToValidSeg
  cases hdg : natToDigits n with
  | nil => exact False.elim (hne hdg)
  | cons d ds =>
    simp only [validSegToNat]
    have hge : 48 + d ≥ 48 := by omega
    simp only [hge, ↓reduceIte, validSegToNatTail_map, Nat.add_sub_cancel_left]
    rw [← hdg, digitsToNat_natToDigits]

/-- Theorem 19: `natToValidSeg` is strictly injective. -/
theorem natToValidSeg_injective (m n : Nat) (h : natToValidSeg m = natToValidSeg n) :
    m = n := by
  have h' := congrArg validSegToNat h
  rw [validSegToNat_natToValidSeg, validSegToNat_natToValidSeg] at h'
  injection h'

-- ============================================================================
-- Section 4: Cross-Namespace & Overload Injective Symbol Mangling
-- ============================================================================

/-- Stage 1 symbol namespaces (`check.zed`, `check_consts.zed`, `overload.zed`). -/
inductive SymNamespace where
  | entryMain
  | fnSym     (fname : ValidSeg) (overloadIdx : Option Nat)
  | constSym  (cname : ValidSeg)
  | methodSym (recv : ValidSeg) (mname : ValidSeg)
  | sdefSym   (sname : ValidSeg) (fname : ValidSeg)
  deriving DecidableEq, Repr

/-- Complete Stage 1 symbol identity: canonical module path + declaration namespace. -/
structure MangledKey where
  modPath : List ValidSeg
  ns      : SymNamespace
  deriving DecidableEq, Repr

/-- Distinct single-letter alphanumeric namespace discriminator segments. -/
def tagEntry  : ValidSeg := ⟨101, []⟩ -- 'e'
def tagFnBase : ValidSeg := ⟨102, []⟩ -- 'f'
def tagFnOv   : ValidSeg := ⟨111, []⟩ -- 'o'
def tagConst  : ValidSeg := ⟨99,  []⟩ -- 'c'
def tagMethod : ValidSeg := ⟨109, []⟩ -- 'm'
def tagSdef   : ValidSeg := ⟨115, []⟩ -- 's'

/-- Encode a `SymNamespace` as a prefix-free tagged `List ValidSeg`. -/
def nsToSegs : SymNamespace → List ValidSeg
  | .entryMain             => [tagEntry]
  | .fnSym fname none      => [tagFnBase, fname]
  | .fnSym fname (some k)  => [tagFnOv, fname, natToValidSeg k]
  | .constSym cname        => [tagConst, cname]
  | .methodSym recv mname  => [tagMethod, recv, mname]
  | .sdefSym sname fname   => [tagSdef, sname, fname]

/-- Decode a tagged `List ValidSeg` back into `SymNamespace`. -/
def segsToNs : List ValidSeg → Option SymNamespace
  | [t] =>
    if t = tagEntry then some .entryMain else none
  | [t, a] =>
    if t = tagFnBase then some (.fnSym a none)
    else if t = tagConst then some (.constSym a)
    else none
  | [t, a, b] =>
    if t = tagFnOv then
      match validSegToNat b with
      | some k => some (.fnSym a (some k))
      | none   => none
    else if t = tagMethod then some (.methodSym a b)
    else if t = tagSdef then some (.sdefSym a b)
    else none
  | _ => none

/-- Lemma 20: `segsToNs` is an exact left-inverse of `nsToSegs`. -/
theorem segsToNs_nsToSegs (ns : SymNamespace) : segsToNs (nsToSegs ns) = some ns := by
  cases ns with
  | entryMain => rfl
  | fnSym fname ov =>
    cases ov with
    | none => rfl
    | some k =>
      simp [nsToSegs, segsToNs, validSegToNat_natToValidSeg]
  | constSym cname =>
    simp [nsToSegs, segsToNs, tagConst, tagFnBase]
  | methodSym recv mname =>
    simp [nsToSegs, segsToNs, tagMethod, tagFnOv]
  | sdefSym sname fname =>
    simp [nsToSegs, segsToNs, tagSdef, tagMethod, tagFnOv]

/-- Framed `List ValidSeg` representation of a `MangledKey`:
    `[len(modPath)] ++ modPath ++ nsToSegs(ns)`. -/
def keyToSegs (k : MangledKey) : List ValidSeg :=
  natToValidSeg k.modPath.length :: (k.modPath ++ nsToSegs k.ns)

/-- Total left-inverse decoder for `keyToSegs`. -/
def segsToKey : List ValidSeg → Option MangledKey
  | [] => none
  | lenSeg :: rest =>
    match validSegToNat lenSeg with
    | none => none
    | some n =>
      if n ≤ rest.length then
        let mp := rest.take n
        let nsSegs := rest.drop n
        match segsToNs nsSegs with
        | some ns => some ⟨mp, ns⟩
        | none    => none
      else none

/-- Lemma 21: `segsToKey` is an exact left-inverse of `keyToSegs`. -/
theorem segsToKey_keyToSegs (k : MangledKey) : segsToKey (keyToSegs k) = some k := by
  cases k with
  | mk mp ns =>
    simp only [keyToSegs, segsToKey, validSegToNat_natToValidSeg]
    have hle : mp.length ≤ (mp ++ nsToSegs ns).length := by
      simp [List.length_append]
    simp only [hle, ↓reduceIte, List.take_left, List.drop_left, segsToNs_nsToSegs]

/-- Framed, globally injective Stage 1 symbol mangler producing purely linker-safe `OutChar`s. -/
def mangleSymbolInjective (k : MangledKey) : List OutChar :=
  encodeDottedPath (keyToSegs k)

/-- Total constructive demangler for `mangleSymbolInjective`. -/
def demangleSymbolInjective (out : List OutChar) : Option MangledKey :=
  match decodeDottedPath out with
  | some segs => segsToKey segs
  | none      => none

/-- Theorem 22: `mangleSymbolInjective` always produces a non-empty symbol name. -/
theorem mangleSymbolInjective_nonempty (k : MangledKey) :
    (mangleSymbolInjective k).isEmpty = false := by
  unfold mangleSymbolInjective keyToSegs
  exact encodeDottedPath_nonempty _ _

/-- Theorem 23 (Constructive Symbol Demangling): `demangleSymbolInjective` exactly inverts
    `mangleSymbolInjective` for every module path, namespace, and overload index. -/
theorem demangleSymbolInjective_left_inverse (k : MangledKey) :
    demangleSymbolInjective (mangleSymbolInjective k) = some k := by
  simp only [demangleSymbolInjective, mangleSymbolInjective]
  have hdec : decodeDottedPath (encodeDottedPath (keyToSegs k)) = some (keyToSegs k) := by
    rw [← sanitizeModPrefix_renderDottedPath]
    exact decodeDottedPath_sanitize_left_inverse (keyToSegs k)
  rw [hdec]
  exact segsToKey_keyToSegs k

/-- Theorem 24 (Global Cross-Namespace & Overload Injectivity):
    If two `MangledKey`s produce the same mangled symbol, they have identical module paths,
    identical namespaces, identical identifiers, and identical overload indices. -/
theorem mangleSymbolInjective_injective (k1 k2 : MangledKey)
    (h : mangleSymbolInjective k1 = mangleSymbolInjective k2) : k1 = k2 := by
  have h' := congrArg demangleSymbolInjective h
  rw [demangleSymbolInjective_left_inverse, demangleSymbolInjective_left_inverse] at h'
  injection h'

/-- Corollary 25: Distinct valid module paths never collide, even with identical symbols. -/
theorem mangleSymbolInjective_sep_modules (p1 p2 : List ValidSeg) (ns1 ns2 : SymNamespace)
    (hne : p1 ≠ p2) :
    mangleSymbolInjective ⟨p1, ns1⟩ ≠ mangleSymbolInjective ⟨p2, ns2⟩ := by
  intro heq
  have hk := mangleSymbolInjective_injective ⟨p1, ns1⟩ ⟨p2, ns2⟩ heq
  exact hne (congrArg MangledKey.modPath hk)

/-- Corollary 26: Distinct namespaces never collide, even inside the same module. -/
theorem mangleSymbolInjective_sep_namespaces (p : List ValidSeg) (ns1 ns2 : SymNamespace)
    (hne : ns1 ≠ ns2) :
    mangleSymbolInjective ⟨p, ns1⟩ ≠ mangleSymbolInjective ⟨p, ns2⟩ := by
  intro heq
  have hk := mangleSymbolInjective_injective ⟨p, ns1⟩ ⟨p, ns2⟩ heq
  exact hne (congrArg MangledKey.ns hk)

/-- Corollary 27: Distinct overload indices never collide for the same module and function. -/
theorem mangleSymbolInjective_sep_overloads (p : List ValidSeg) (fname : ValidSeg)
    (ov1 ov2 : Option Nat) (hne : ov1 ≠ ov2) :
    mangleSymbolInjective ⟨p, .fnSym fname ov1⟩ ≠
      mangleSymbolInjective ⟨p, .fnSym fname ov2⟩ := by
  intro heq
  have hk := mangleSymbolInjective_injective _ _ heq
  have hns : SymNamespace.fnSym fname ov1 = SymNamespace.fnSym fname ov2 :=
    congrArg MangledKey.ns hk
  injection hns with _ hov
  exact hne hov

/-- Unframed flat concatenation (`prefix ++ "__" ++ fname`) used in Stage 1 before linker
    gate verification — included to prove both why B17's `check_unique_export_syms` gate
    is mandatory and how `mangleSymbolInjective` eliminates flat-boundary collisions. -/
def mangleStage1FlatFn (p : List ValidSeg) (fname : List OutChar) : List OutChar :=
  encodeDottedPath p ++ [.us, .us] ++ fname

-- ============================================================================
-- Section 5: Stage 1 Workspace Linker Gates (B17) & Build-Commit Stamp (B16)
-- ============================================================================

/-- B16 release version and embedded build-commit stamp (`cli_targets.zed`). -/
structure VersionStamp where
  releaseVer  : List OutChar
  buildCommit : List OutChar
  deriving DecidableEq, Repr

/-- B16 validated version stamp with canonical non-empty `ValidSeg` release & commit fields. -/
structure ValidVersionStamp where
  releaseVer  : ValidSeg
  buildCommit : ValidSeg
  deriving DecidableEq, Repr

/-- Render a B16 `ValidVersionStamp` as an injective linker-safe banner token. -/
def encodeVersionStamp (v : ValidVersionStamp) : List OutChar :=
  encodeDottedPath [v.releaseVer, v.buildCommit]

/-- Theorem 28 (B16 Version/Commit Stamp Injectivity): Distinct `(releaseVer, buildCommit)`
    stamps never produce the same encoded banner token. -/
theorem encodeVersionStamp_injective (v1 v2 : ValidVersionStamp)
    (h : encodeVersionStamp v1 = encodeVersionStamp v2) : v1 = v2 := by
  have hp := encodeDottedPath_injective [v1.releaseVer, v1.buildCommit]
               [v2.releaseVer, v2.buildCommit] h
  injection hp with hrel hrest
  injection hrest with hcom _
  cases v1; cases v2
  simp only at hrel hcom
  rw [hrel, hcom]

/-- One function signature entry submitted to Stage 1's `check_unique_export_syms` gate. -/
structure FnSigEntry where
  exportName : List OutChar
  isForeign  : Bool
  deriving DecidableEq, Repr

/-- Stage 1 B16/B17 linker and version-stamp error variants (`mod_graph.zed`). -/
inductive LinkErr where
  | dupModPrefix (pfx : List OutChar)
  | dupExportSym (sym : List OutChar)
  | emptyBuildCommit
  deriving DecidableEq, Repr

/-- Decidable result type for Stage 1 B16/B17 linker gates. -/
inductive LinkRes (α : Type) where
  | ok  (val : α)
  | err (e : LinkErr)
  deriving DecidableEq, Repr

/-- Lookup a sanitized prefix in the B17 seen-prefix association list. -/
def lookupPfx (pfx : List OutChar) : List (List OutChar × List ModChar) → Option (List ModChar)
  | [] => none
  | (p, nm) :: rest => if p = pfx then some nm else lookupPfx pfx rest

/-- Exact structural model of `mod_graph.zed:check_unique_mod_prefixes` (B17). -/
def checkUniqueModPrefixesAux
    (seen : List (List OutChar × List ModChar)) :
    List (List ModChar) → LinkRes (List (List OutChar))
  | [] => .ok (seen.map Prod.fst)
  | nm :: rest =>
    let pfx := sanitizeModPrefix nm
    match lookupPfx pfx seen with
    | none => checkUniqueModPrefixesAux ((pfx, nm) :: seen) rest
    | some prev =>
      if prev = nm then checkUniqueModPrefixesAux seen rest
      else .err (.dupModPrefix pfx)

/-- Entrypoint for Stage 1 B17 `check_unique_mod_prefixes`. -/
def checkUniqueModPrefixes (names : List (List ModChar)) : LinkRes (List (List OutChar)) :=
  checkUniqueModPrefixesAux [] names

/-- Exact structural model of `mod_graph.zed:check_unique_export_syms` (B17). -/
def checkUniqueExportSymsAux
    (seen : List (List OutChar)) :
    List FnSigEntry → LinkRes (List (List OutChar))
  | [] => .ok seen
  | f :: rest =>
    if !f.isForeign && !f.exportName.isEmpty then
      if seen.contains f.exportName then .err (.dupExportSym f.exportName)
      else checkUniqueExportSymsAux (f.exportName :: seen) rest
    else
      checkUniqueExportSymsAux seen rest

/-- Entrypoint for Stage 1 B17 `check_unique_export_syms`. -/
def checkUniqueExportSyms (fns : List FnSigEntry) : LinkRes (List (List OutChar)) :=
  checkUniqueExportSymsAux [] fns

/-- Linked workspace state produced by the end-to-end B16/B17 linker pipeline. -/
structure LinkedWorkspace where
  version  : VersionStamp
  prefixes : List (List OutChar)
  exports  : List (List OutChar)
  symTable : List (List OutChar × MangledKey)
  deriving DecidableEq, Repr

/-- Lookup a mangled symbol in a linked workspace symbol table. -/
def lookupLinkedSym (sym : List OutChar) : List (List OutChar × MangledKey) → Option MangledKey
  | [] => none
  | (s, k) :: rest => if s = sym then some k else lookupLinkedSym sym rest

/-- End-to-end Stage 1 B16/B17 workspace linking operational semantics:
    1. Rejects empty B16 `buildCommit` (`cli_targets.zed`).
    2. Runs B17 `checkUniqueModPrefixes` over rendered module paths.
    3. Mangles every declared key via `mangleSymbolInjective`.
    4. Runs B17 `checkUniqueExportSyms` over all non-foreign exports.
    5. Returns the verified `LinkedWorkspace`. -/
def linkWorkspace
    (ver : VersionStamp)
    (modPaths : List (List ValidSeg))
    (keys : List MangledKey) : LinkRes LinkedWorkspace :=
  if ver.buildCommit.isEmpty then
    .err .emptyBuildCommit
  else
    match checkUniqueModPrefixes (modPaths.map renderDottedPath) with
    | .err e => .err e
    | .ok pfxs =>
      let fns := keys.map (fun k => ({ exportName := mangleSymbolInjective k, isForeign := false } : FnSigEntry))
      match checkUniqueExportSyms fns with
      | .err e => .err e
      | .ok exps =>
        let tbl := keys.map (fun k => (mangleSymbolInjective k, k))
        .ok { version := ver, prefixes := pfxs, exports := exps, symTable := tbl }

/-- Lemma 29: `lookupPfx pfx seen = none` iff `pfx ∉ seen.map Prod.fst`. -/
theorem lookupPfx_eq_none_iff (pfx : List OutChar)
    (seen : List (List OutChar × List ModChar)) :
    lookupPfx pfx seen = none ↔ pfx ∉ seen.map Prod.fst := by
  induction seen with
  | nil => simp [lookupPfx]
  | cons hd tl ih =>
    cases hd with
    | mk p nm =>
      simp only [lookupPfx, List.map, List.mem_cons, not_or]
      by_cases h : p = pfx
      · subst h; simp
      · simp [h, Ne.symm h, ih]

/-- Lemma 30: `checkUniqueModPrefixesAux` preserves `List.Nodup (seen.map Prod.fst)`. -/
theorem checkUniqueModPrefixesAux_nodup
    (seen : List (List OutChar × List ModChar)) (names : List (List ModChar))
    (pfxs : List (List OutChar))
    (hnd : (seen.map Prod.fst).Nodup)
    (hok : checkUniqueModPrefixesAux seen names = .ok pfxs) :
    pfxs.Nodup := by
  induction names generalizing seen with
  | nil =>
    simp only [checkUniqueModPrefixesAux, LinkRes.ok.injEq] at hok
    rw [← hok]
    exact hnd
  | cons nm rest ih =>
    simp only [checkUniqueModPrefixesAux] at hok
    cases hlk : lookupPfx (sanitizeModPrefix nm) seen with
    | none =>
      rw [hlk] at hok
      have hnotin : sanitizeModPrefix nm ∉ seen.map Prod.fst :=
        (lookupPfx_eq_none_iff _ _).mp hlk
      exact ih ((sanitizeModPrefix nm, nm) :: seen) (List.nodup_cons.mpr ⟨hnotin, hnd⟩) hok
    | some prev =>
      rw [hlk] at hok
      by_cases hpeq : prev = nm
      · simp only [hpeq, ↓reduceIte] at hok
        exact ih seen hnd hok
      · simp only [hpeq, ↓reduceIte] at hok
        cases hok

/-- Theorem 31 (B17 Prefix Gate Soundness): Any workspace accepted by
    `checkUniqueModPrefixes` has pairwise-distinct sanitized module prefixes (`Nodup`). -/
theorem checkUniqueModPrefixes_sound (names : List (List ModChar))
    (pfxs : List (List OutChar))
    (hok : checkUniqueModPrefixes names = .ok pfxs) :
    pfxs.Nodup :=
  checkUniqueModPrefixesAux_nodup [] names pfxs List.nodup_nil hok

/-- Theorem 32 (B17 Prefix Gate Fail-Closed Completeness): If `seen` already maps
    `sanitizeModPrefix nm` to a different module name `prev ≠ nm` and `nm ∈ names`,
    `checkUniqueModPrefixesAux` is guaranteed to reject with `.err (.dupModPrefix _)`. -/
theorem checkUniqueModPrefixesAux_rejects_collision
    (seen : List (List OutChar × List ModChar)) (names : List (List ModChar))
    (nm prev : List ModChar)
    (hmem : nm ∈ names)
    (hlk : lookupPfx (sanitizeModPrefix nm) seen = some prev)
    (hne : prev ≠ nm) :
    ∃ pfx, checkUniqueModPrefixesAux seen names = .err (.dupModPrefix pfx) := by
  induction names generalizing seen with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [checkUniqueModPrefixesAux]
    cases hlkHd : lookupPfx (sanitizeModPrefix hd) seen with
    | none =>
      cases hmem with
      | head =>
        rw [hlk] at hlkHd
        cases hlkHd
      | tail _ hmem' =>
        have hnePfx : sanitizeModPrefix hd ≠ sanitizeModPrefix nm := by
          intro heq
          rw [heq, hlk] at hlkHd
          cases hlkHd
        have hlk' : lookupPfx (sanitizeModPrefix nm) ((sanitizeModPrefix hd, hd) :: seen) = some prev := by
          simp [lookupPfx, hnePfx, hlk]
        exact ih ((sanitizeModPrefix hd, hd) :: seen) hmem' hlk'
    | some prevHd =>
      by_cases hpeq : prevHd = hd
      · simp only [hpeq, ↓reduceIte]
        cases hmem with
        | head =>
          rw [hlk] at hlkHd
          injection hlkHd with hpp
          exact False.elim (hne (hpp.trans hpeq))
        | tail _ hmem' =>
          exact ih seen hmem' hlk
      · simp only [hpeq, ↓reduceIte]
        exact ⟨sanitizeModPrefix hd, rfl⟩

/-- Lemma 33: `checkUniqueExportSymsAux` preserves `List.Nodup seen`. -/
theorem checkUniqueExportSymsAux_nodup
    (seen : List (List OutChar)) (fns : List FnSigEntry) (syms : List (List OutChar))
    (hnd : seen.Nodup)
    (hok : checkUniqueExportSymsAux seen fns = .ok syms) :
    syms.Nodup := by
  induction fns generalizing seen with
  | nil =>
    simp only [checkUniqueExportSymsAux, LinkRes.ok.injEq] at hok
    rw [← hok]
    exact hnd
  | cons f rest ih =>
    simp only [checkUniqueExportSymsAux] at hok
    split at hok
    · split at hok
      · cases hok
      · rename_i hnot
        have hnotin : f.exportName ∉ seen := by
          intro hm
          exact hnot (List.contains_iff_mem.mpr hm)
        exact ih (f.exportName :: seen) (List.nodup_cons.mpr ⟨hnotin, hnd⟩) hok
    · exact ih seen hnd hok

/-- Theorem 34 (B17 Export Gate Soundness): Any function table accepted by
    `checkUniqueExportSyms` has pairwise-distinct exported symbols (`Nodup`). -/
theorem checkUniqueExportSyms_sound (fns : List FnSigEntry) (syms : List (List OutChar))
    (hok : checkUniqueExportSyms fns = .ok syms) :
    syms.Nodup :=
  checkUniqueExportSymsAux_nodup [] fns syms List.nodup_nil hok

/-- Theorem 35 (B17 Export Gate Fail-Closed Completeness): If a non-foreign non-empty
    export symbol is already in `seen` and recurs in `fns`, `checkUniqueExportSymsAux`
    always rejects with `.err (.dupExportSym _)`. -/
theorem checkUniqueExportSymsAux_rejects_dup
    (seen : List (List OutChar)) (fns : List FnSigEntry) (f : FnSigEntry)
    (hmem : f ∈ fns)
    (hchk : (!f.isForeign && !f.exportName.isEmpty) = true)
    (hin : f.exportName ∈ seen) :
    ∃ sym, checkUniqueExportSymsAux seen fns = .err (.dupExportSym sym) := by
  induction fns generalizing seen with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [checkUniqueExportSymsAux]
    cases hmem with
    | head =>
      have hcont : seen.contains f.exportName = true := List.contains_iff_mem.mpr hin
      simp only [hchk, ↓reduceIte, hcont]
      exact ⟨f.exportName, rfl⟩
    | tail _ hmem' =>
      split
      · split
        · exact ⟨hd.exportName, rfl⟩
        · exact ih (hd.exportName :: seen) hmem' (List.Mem.tail hd.exportName hin)
      · exact ih seen hmem' hin

/-- Lemma 36: `checkUniqueModPrefixesAux` succeeds on canonical dotted paths whose sanitized
    prefixes are pairwise distinct and disjoint from `seen`. -/
theorem checkUniqueModPrefixesAux_ok_of_valid_nodup
    (seen : List (List OutChar × List ModChar)) (paths : List (List ValidSeg))
    (hnd : paths.Nodup)
    (hdisj : ∀ p, p ∈ paths → encodeDottedPath p ∉ seen.map Prod.fst) :
    ∃ pfxs, checkUniqueModPrefixesAux seen (paths.map renderDottedPath) = .ok pfxs := by
  induction paths generalizing seen with
  | nil =>
    exact ⟨seen.map Prod.fst, rfl⟩
  | cons p rest ih =>
    have ⟨hpNotIn, hrestNd⟩ := List.nodup_cons.mp hnd
    have hpDisj : encodeDottedPath p ∉ seen.map Prod.fst := hdisj p (List.Mem.head rest)
    have hlk : lookupPfx (sanitizeModPrefix (renderDottedPath p)) seen = none := by
      rw [sanitizeModPrefix_renderDottedPath, lookupPfx_eq_none_iff]
      exact hpDisj
    simp only [List.map, checkUniqueModPrefixesAux, hlk]
    apply ih ((sanitizeModPrefix (renderDottedPath p), renderDottedPath p) :: seen) hrestNd
    intro q hq hmem
    simp only [List.map, List.mem_cons] at hmem
    cases hmem with
    | inl heq =>
      rw [sanitizeModPrefix_renderDottedPath] at heq
      have hqp : q = p := encodeDottedPath_injective q p heq
      subst hqp
      exact hpNotIn hq
    | inr htail =>
      exact hdisj q (List.Mem.tail p hq) htail

/-- Lemma 37: `checkUniqueExportSymsAux` succeeds on injectively mangled `Nodup` keys
    disjoint from `seen`. -/
theorem checkUniqueExportSymsAux_ok_of_nodup_keys
    (seen : List (List OutChar)) (keys : List MangledKey)
    (hnd : keys.Nodup)
    (hdisj : ∀ k, k ∈ keys → mangleSymbolInjective k ∉ seen) :
    ∃ syms,
      checkUniqueExportSymsAux seen
        (keys.map (fun k => ({ exportName := mangleSymbolInjective k, isForeign := false } : FnSigEntry)))
      = .ok syms := by
  induction keys generalizing seen with
  | nil =>
    exact ⟨seen, rfl⟩
  | cons k rest ih =>
    have ⟨hkNotIn, hrestNd⟩ := List.nodup_cons.mp hnd
    have hkDisj : mangleSymbolInjective k ∉ seen := hdisj k (List.Mem.head rest)
    have hnotCont : seen.contains (mangleSymbolInjective k) = false := by
      cases hc : seen.contains (mangleSymbolInjective k) with
      | false => rfl
      | true => exact False.elim (hkDisj (List.contains_iff_mem.mp hc))
    simp only [List.map, checkUniqueExportSymsAux, Bool.not_false,
               mangleSymbolInjective_nonempty, Bool.and_self, ↓reduceIte, hnotCont]
    apply ih (mangleSymbolInjective k :: seen) hrestNd
    intro k' hk' hmem
    simp only [List.mem_cons] at hmem
    cases hmem with
    | inl heq =>
      have hkk' : k' = k := mangleSymbolInjective_injective k' k heq
      subst hkk'
      exact hkNotIn hk'
    | inr htail =>
      exact hdisj k' (List.Mem.tail k hk') htail

/-- Lemma 38: Exact symbol lookup in an injectively mangled `symTable`. -/
theorem lookupLinkedSym_mangled_table (keys : List MangledKey) (k : MangledKey)
    (hmem : k ∈ keys) :
    lookupLinkedSym (mangleSymbolInjective k) (keys.map (fun x => (mangleSymbolInjective x, x))) = some k := by
  induction keys with
  | nil => cases hmem
  | cons hd tl ih =>
    simp only [List.map, lookupLinkedSym]
    by_cases heq : mangleSymbolInjective hd = mangleSymbolInjective k
    · have hdk : hd = k := mangleSymbolInjective_injective hd k heq
      subst hdk
      simp
    · simp only [heq, ↓reduceIte]
      cases hmem with
      | head => exact False.elim (heq rfl)
      | tail _ hmem' => exact ih hmem'

/-- Theorem 39 (End-to-End B16/B17 Workspace Linking Preservation & Lookup Soundness):
    For any workspace with a non-empty B16 build commit, pairwise-distinct canonical module
    paths, and pairwise-distinct `MangledKey` declarations, `linkWorkspace` ALWAYS succeeds,
    produces `Nodup` prefixes and `Nodup` exports, and preserves exact symbol-to-key lookup. -/
theorem linkWorkspace_end_to_end_sound
    (ver : VersionStamp) (modPaths : List (List ValidSeg)) (keys : List MangledKey)
    (hcom : ver.buildCommit.isEmpty = false)
    (hmpNd : modPaths.Nodup)
    (hkeyNd : keys.Nodup) :
    ∃ ws, linkWorkspace ver modPaths keys = .ok ws ∧
      ws.prefixes.Nodup ∧
      ws.exports.Nodup ∧
      (∀ k, k ∈ keys → lookupLinkedSym (mangleSymbolInjective k) ws.symTable = some k) := by
  have ⟨pfxs, hpfxs⟩ := checkUniqueModPrefixesAux_ok_of_valid_nodup [] modPaths hmpNd
    (fun _ _ h => List.not_mem_nil h)
  have ⟨exps, hexps⟩ := checkUniqueExportSymsAux_ok_of_nodup_keys [] keys hkeyNd
    (fun _ _ h => List.not_mem_nil h)
  refine ⟨{ version := ver
            prefixes := pfxs
            exports := exps
            symTable := keys.map (fun k => (mangleSymbolInjective k, k)) }, ?_, ?_, ?_, ?_⟩
  · unfold linkWorkspace checkUniqueModPrefixes checkUniqueExportSyms
    simp [hcom, hpfxs, hexps]
  · exact checkUniqueModPrefixes_sound (modPaths.map renderDottedPath) pfxs hpfxs
  · exact checkUniqueExportSyms_sound _ exps hexps
  · intro k hk
    exact lookupLinkedSym_mangled_table keys k hk

-- ============================================================================
-- Section 6: Executable Counterexamples & Refutations (`decide`)
-- ============================================================================

-- Concrete ASCII character helpers ('a'=97, 'b'=98, 'c'=99, 'f'=102, 'r'=114, 'v'=118, '1'=49)
private def chA : Nat := 97
private def chB : Nat := 98
private def chC : Nat := 99
private def chF : Nat := 102
private def chR : Nat := 114
private def chV : Nat := 118
private def ch1 : Nat := 49

private def raw_a_dot_b_us_c : List ModChar :=
  [.alnum chA, .dot, .alnum chB, .us, .alnum chC] -- "a.b_c"
private def raw_a_us_b_dot_c : List ModChar :=
  [.alnum chA, .us, .alnum chB, .dot, .alnum chC] -- "a_b.c"
private def raw_a_slash_b_us_c : List ModChar :=
  [.alnum chA, .slash, .alnum chB, .us, .alnum chC] -- "a/b_c"
private def raw_a_us_b_slash_c : List ModChar :=
  [.alnum chA, .us, .alnum chB, .slash, .alnum chC] -- "a_b/c"
private def raw_a_usus_b_slash_c : List ModChar :=
  [.alnum chA, .us, .us, .alnum chB, .slash, .alnum chC] -- "a__b/c"
private def raw_a_dot_b_slash_c : List ModChar :=
  [.alnum chA, .dot, .alnum chB, .slash, .alnum chC] -- "a.b/c"
private def raw_a_dot_us_b : List ModChar :=
  [.alnum chA, .dot, .us, .alnum chB] -- "a._b" (non-canonical: leading underscore)
private def raw_a_us_dot_b : List ModChar :=
  [.alnum chA, .us, .dot, .alnum chB] -- "a_.b"
private def raw_a_dot_b : List ModChar :=
  [.alnum chA, .dot, .alnum chB] -- "a.b"
private def raw_a_slash_b : List ModChar :=
  [.alnum chA, .slash, .alnum chB] -- "a/b"

/-- Theorem 40 (Refutation of Pre-B17 Naive Folder): Naive separator folding COLLIDES on
    `"a.b_c"` vs `"a_b.c"` (both yield `"a_b_c"`), whereas B17 `sanitizeModPrefix`
    separates them cleanly (`"a_b__c"` vs `"a__b_c"`). -/
theorem counterexample_naive_mangle_collides_dot_vs_underscore :
    naiveModPrefix raw_a_dot_b_us_c = naiveModPrefix raw_a_us_b_dot_c ∧
    sanitizeModPrefix raw_a_dot_b_us_c ≠ sanitizeModPrefix raw_a_us_b_dot_c := by
  decide

/-- Theorem 41 (Exact B17 Regression Vector Verification): Mirrors
    `audit_claude_b16_b17_b19_s60b_rtg_tests.zed:test_b17_sanitize_mod_prefix_collision_free`
    across `"a/b_c"`, `"a_b/c"`, `"a.b_c"`, `"a_b.c"`, `"a__b/c"`, and `"a.b/c"`. -/
theorem test_b17_sanitize_mod_prefix_collision_free_decide :
    sanitizeModPrefix raw_a_slash_b_us_c = [.alnum chA, .us, .alnum chB, .us, .us, .alnum chC] ∧
    sanitizeModPrefix raw_a_us_b_slash_c = [.alnum chA, .us, .us, .alnum chB, .us, .alnum chC] ∧
    sanitizeModPrefix raw_a_dot_b_us_c = [.alnum chA, .us, .alnum chB, .us, .us, .alnum chC] ∧
    sanitizeModPrefix raw_a_us_b_dot_c = [.alnum chA, .us, .us, .alnum chB, .us, .alnum chC] ∧
    sanitizeModPrefix raw_a_usus_b_slash_c =
      [.alnum chA, .us, .us, .us, .us, .alnum chB, .us, .alnum chC] ∧
    sanitizeModPrefix raw_a_dot_b_slash_c = [.alnum chA, .us, .alnum chB, .us, .alnum chC] ∧
    sanitizeModPrefix raw_a_usus_b_slash_c ≠ sanitizeModPrefix raw_a_us_b_slash_c := by
  decide

/-- Theorem 42 (Counterexample & Precondition Sharpness — Leading Underscore):
    Non-canonical `"a._b"` collides with `"a_.b"` (both sanitize to `"a___b"`), proving
    the no-leading-underscore precondition in `ValidSeg` is mathematically sharp, and
    confirming B17's `checkUniqueModPrefixes` rejects `[a._b, a_.b]` while accepting
    `[a.b_c, a_b.c]`. -/
theorem counterexample_leading_underscore_collides_and_gate_rejects :
    sanitizeModPrefix raw_a_dot_us_b = sanitizeModPrefix raw_a_us_dot_b ∧
    checkUniqueModPrefixes [raw_a_dot_us_b, raw_a_us_dot_b] =
      .err (.dupModPrefix [.alnum chA, .us, .us, .us, .alnum chB]) ∧
    (match checkUniqueModPrefixes [raw_a_dot_b_us_c, raw_a_us_b_dot_c] with
     | .ok _ => true
     | .err _ => false) = true := by
  decide

/-- Theorem 43 (Counterexample & Precondition Sharpness — Mixed Dot/Slash):
    `"a.b"` and `"a/b"` collide under `sanitizeModPrefix` (both yield `"a_b"`), and B17's
    `checkUniqueModPrefixes` catches and rejects the collision. -/
theorem counterexample_mixed_dot_slash_collides_and_gate_rejects :
    sanitizeModPrefix raw_a_dot_b = sanitizeModPrefix raw_a_slash_b ∧
    checkUniqueModPrefixes [raw_a_dot_b, raw_a_slash_b] =
      .err (.dupModPrefix [.alnum chA, .us, .alnum chB]) := by
  decide

/-- Theorem 44 (Counterexample — Unframed Flat Concatenation vs Framed Injective Mangler):
    Unframed `prefix ++ "__" ++ fname` COLLIDES on `(mod = a_b, fn = f)` vs
    `(mod = a, fn = b__f)` (both yield `a__b__f`); B17's `checkUniqueExportSyms` catches
    and rejects the flat collision, while `mangleSymbolInjective` assigns distinct symbols
    that both round-trip via `demangleSymbolInjective`. -/
theorem counterexample_unframed_flat_collides_injective_separates :
    let modAB : List ValidSeg := [⟨chA, [.us, .alnum chB]⟩]
    let modA  : List ValidSeg := [⟨chA, []⟩]
    let fnF   : ValidSeg := ⟨chF, []⟩
    let fnBF  : ValidSeg := ⟨chB, [.us, .us, .alnum chF]⟩
    let flat1 := mangleStage1FlatFn modAB [.alnum chF]
    let flat2 := mangleStage1FlatFn modA [.alnum chB, .us, .us, .alnum chF]
    let k1 : MangledKey := ⟨modAB, .fnSym fnF none⟩
    let k2 : MangledKey := ⟨modA, .fnSym fnBF none⟩
    flat1 = flat2 ∧
    checkUniqueExportSyms [⟨flat1, false⟩, ⟨flat2, false⟩] = .err (.dupExportSym flat1) ∧
    mangleSymbolInjective k1 ≠ mangleSymbolInjective k2 ∧
    demangleSymbolInjective (mangleSymbolInjective k1) = some k1 ∧
    demangleSymbolInjective (mangleSymbolInjective k2) = some k2 := by
  decide

/-- Theorem 45 (7-Way Cross-Namespace & Overload Separation):
    Inside the same module `a.b_c`, `entryMain`, base `fn f`, overloads `fn f #1` and `#2`,
    `const f`, `method r f`, and `sdef r f` all map to 7 pairwise-distinct symbols and
    round-trip cleanly via `demangleSymbolInjective`. -/
theorem counterexample_seven_way_namespace_and_overload_separation :
    let mp : List ValidSeg := [⟨chA, []⟩, ⟨chB, [.us, .alnum chC]⟩]
    let fnF : ValidSeg := ⟨chF, []⟩
    let recR : ValidSeg := ⟨chR, []⟩
    let ks : List MangledKey :=
      [ ⟨mp, .entryMain⟩
      , ⟨mp, .fnSym fnF none⟩
      , ⟨mp, .fnSym fnF (some 1)⟩
      , ⟨mp, .fnSym fnF (some 2)⟩
      , ⟨mp, .constSym fnF⟩
      , ⟨mp, .methodSym recR fnF⟩
      , ⟨mp, .sdefSym recR fnF⟩
      ]
    let syms := ks.map mangleSymbolInjective
    (match checkUniqueExportSyms (syms.map (fun s => ⟨s, false⟩)) with
     | .ok _ => true
     | .err _ => false) = true ∧
    ks.all (fun k => demangleSymbolInjective (mangleSymbolInjective k) == some k) = true := by
  decide

/-- Theorem 46 (B16 Empty Build-Commit Rejection & Valid Stamp Acceptance):
    `linkWorkspace` fails closed with `.emptyBuildCommit` when B16 `buildCommit` is empty,
    and succeeds with intact lookup when given a valid commit stamp. -/
theorem counterexample_b16_empty_commit_rejected_and_valid_accepted :
    let mp : List ValidSeg := [⟨chA, []⟩, ⟨chB, [.us, .alnum chC]⟩]
    let k1 : MangledKey := ⟨mp, .fnSym ⟨chF, []⟩ none⟩
    let badVer : VersionStamp := ⟨[.alnum chV, .alnum ch1], []⟩
    let okVer  : VersionStamp := ⟨[.alnum chV, .alnum ch1], [.alnum chA, .alnum ch1]⟩
    linkWorkspace badVer [mp] [k1] = .err .emptyBuildCommit ∧
    (match linkWorkspace okVer [mp] [k1] with
     | .ok ws => lookupLinkedSym (mangleSymbolInjective k1) ws.symTable == some k1
     | .err _ => false) = true := by
  decide

end ZedVerify.Stage1B16B17InjectiveModMangleSound
