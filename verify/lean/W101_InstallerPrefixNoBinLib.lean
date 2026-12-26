/-
  Zero-Trust Lean 4 Formal Verification (`w101_28_lean_prefix_no_bin_lib`)
  Repository: ZedPL/zedc
  Module: verify/lean/W101_InstallerPrefixNoBinLib.lean

  Formalizes POSIX (`packaging/install.sh`) and Windows (`packaging/install.ps1`)
  `ZED_INSTALL_DIR` path normalization:
    `normalize_sep` -> `strip_trailing_slashes` -> `strip_trailing_bin` -> `join "lib/zed/backends"`

  Proven guarantees:
    1. Trailing-slash invariance & idempotence across arbitrary `n : Nat` trailing slashes.
    2. POSIX `/bin`, `/bin/`, `/bin///`, and `/bin` + `n` slashes (root, relative, and
       arbitrary clean prefix `p`) NEVER contain `"/bin/lib"` in the resolved libdir.
    3. Windows `\bin`, `\bin\`, `\bin\\\`, mixed `/` & `\`, and case-insensitive
       `bin`/`BIN`/`Bin` NEVER contain `"\bin\lib"` in the resolved Windows libdir.
    4. Non-`bin` prefixes (`"/opt/zedpl/"`, `"/opt/cabin///"`) are preserved verbatim.
    5. Necessity of `strip_trailing_slashes` before `strip_trailing_bin`.

  Pure Lean 4 core + `Init` (zero Mathlib, zero `sorry`, zero `admit`, zero `axiom`).
  Verify: `lean --trust=0 -DwarningAsError=true verify/lean/W101_InstallerPrefixNoBinLib.lean`
-/

namespace ZedVerify.InstallerPrefixNoBinLib

/-! ## Part 1: Character Utilities, Sublists & Predicates -/

def toPosixChar (c : Char) : Char := if c == '\\' then '/' else c
def toWinChar (c : Char) : Char := if c == '/' then '\\' else c
def toLowerAscii (c : Char) : Char :=
  if 'A' ≤ c && c ≤ 'Z' then Char.ofNat (c.toNat + 32) else c

def normalizeSep (cs : List Char) : List Char := cs.map toPosixChar
def toWinSep (cs : List Char) : List Char := cs.map toWinChar
def slashes (n : Nat) : List Char := List.replicate n '/'
def backslashes (n : Nat) : List Char := List.replicate n '\\'

def containsSublist (needle haystack : List Char) : Prop :=
  ∃ pre suf : List Char, haystack = pre ++ needle ++ suf
def endsWith (suf xs : List Char) : Prop :=
  ∃ pre : List Char, xs = pre ++ suf

def isPrefixBool : List Char → List Char → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x == y) && isPrefixBool xs ys

def hasSublistBool (needle : List Char) : List Char → Bool
  | [] => needle.isEmpty
  | c :: cs => isPrefixBool needle (c :: cs) || hasSublistBool needle cs

theorem isPrefixBool_append (xs ys : List Char) :
    isPrefixBool xs (xs ++ ys) = true := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [isPrefixBool, ih]

theorem hasSublistBool_of_contains {needle haystack : List Char}
    (h : containsSublist needle haystack) : hasSublistBool needle haystack = true := by
  rcases h with ⟨pre, suf, rfl⟩
  induction pre with
  | nil =>
    cases needle with
    | nil => cases suf <;> simp [hasSublistBool, isPrefixBool]
    | cons a as =>
      have hp : isPrefixBool (a :: as) (a :: (as ++ suf)) = true := by
        simpa [List.cons_append] using isPrefixBool_append (a :: as) suf
      simp [hasSublistBool, hp]
  | cons c cs ih =>
    simp only [List.cons_append, hasSublistBool]
    simp only [List.append_assoc] at ih ⊢
    simp [ih]

theorem not_contains_of_hasSublistBool_false {needle haystack : List Char}
    (h : hasSublistBool needle haystack = false) : ¬ containsSublist needle haystack := by
  intro hc; have ht := hasSublistBool_of_contains hc; rw [h] at ht; cases ht

def binLibPosix : List Char := "/bin/lib".toList
def binLibWin : List Char := "\\bin\\lib".toList
def libBackendsRel : List Char := "/lib/zed/backends".toList
def slashBin : List Char := "/bin".toList

/-! ## Part 2: POSIX & Windows Installer Path Normalization -/

def dropLeadingSlashes : List Char → List Char
  | '/' :: rest => dropLeadingSlashes rest
  | cs => cs

/-- Models the POSIX trailing-slash loop in `packaging/install.sh` (lines 153-157). -/
def stripTrailingSlashes (cs : List Char) : List Char :=
  match dropLeadingSlashes cs.reverse with
  | [] => ['/']
  | rev => rev.reverse

/-- Models POSIX `basename`/`dirname` `/bin` stripping in `packaging/install.sh` (lines 159-162). -/
def stripTrailingBinPosix (cs : List Char) : List Char :=
  match cs.reverse with
  | 'n' :: 'i' :: 'b' :: '/' :: rest =>
      match dropLeadingSlashes rest with
      | [] => ['/']
      | rev => rev.reverse
  | ['n', 'i', 'b'] => ['.']
  | _ => cs

def isBinSegmentCI (cb ci cn : Char) : Bool :=
  toLowerAscii cb == 'b' && toLowerAscii ci == 'i' && toLowerAscii cn == 'n'

/-- Models Windows `OrdinalIgnoreCase` `bin` stripping in `packaging/install.ps1` (lines 132-135). -/
def stripTrailingBinWin (cs : List Char) : List Char :=
  match cs.reverse with
  | cn :: ci :: cb :: '/' :: rest =>
      if isBinSegmentCI cb ci cn then
        match dropLeadingSlashes rest with
        | [] => ['/']
        | rev => rev.reverse
      else cs
  | [cn, ci, cb] => if isBinSegmentCI cb ci cn then ['.'] else cs
  | _ => cs

/-- Models `PREFIX_DIR` -> `DEFAULT_BACKENDS_DIR` join in `packaging/install.sh` (lines 163-174). -/
def joinLibBackends (prefixDir : List Char) : List Char :=
  match prefixDir with
  | ['/'] => libBackendsRel
  | _ => prefixDir ++ libBackendsRel

def resolveBackendsPosix (installDir : List Char) : List Char :=
  joinLibBackends (stripTrailingBinPosix (stripTrailingSlashes installDir))
def resolveBackendsWinNormalized (installDir : List Char) : List Char :=
  joinLibBackends (stripTrailingBinWin (stripTrailingSlashes (normalizeSep installDir)))
def resolveBackendsWin (installDir : List Char) : List Char :=
  toWinSep (resolveBackendsWinNormalized installDir)

/-! ## Part 3: Core Lemmas on `dropLeadingSlashes` & `stripTrailingSlashes` -/
theorem dropLeadingSlashes_replicate (n : Nat) (cs : List Char) :
    dropLeadingSlashes (List.replicate n '/' ++ cs) = dropLeadingSlashes cs := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih
theorem dropLeadingSlashes_of_head_ne {c : Char} (hc : c ≠ '/') (cs : List Char) :
    dropLeadingSlashes (c :: cs) = c :: cs := by
  unfold dropLeadingSlashes
  split
  · next h => cases h; exact False.elim (hc rfl)
  · rfl
theorem dropLeadingSlashes_length_le (cs : List Char) :
    (dropLeadingSlashes cs).length ≤ cs.length := by
  induction cs with
  | nil => simp [dropLeadingSlashes]
  | cons c cs ih =>
    by_cases h : c = '/'
    · subst h; exact Nat.le_trans ih (Nat.le_succ _)
    · rw [dropLeadingSlashes_of_head_ne h]; exact Nat.le_refl _
theorem dropLeadingSlashes_idempotent (cs : List Char) :
    dropLeadingSlashes (dropLeadingSlashes cs) = dropLeadingSlashes cs := by
  induction cs with
  | nil => rfl
  | cons c cs ih =>
    by_cases h : c = '/'
    · subst h; exact ih
    · rw [dropLeadingSlashes_of_head_ne h, dropLeadingSlashes_of_head_ne h]

theorem stripTrailingSlashes_append_slashes (cs : List Char) (n : Nat) :
    stripTrailingSlashes (cs ++ slashes n) = stripTrailingSlashes cs := by
  unfold stripTrailingSlashes slashes
  rw [List.reverse_append, List.reverse_replicate, dropLeadingSlashes_replicate]
theorem stripTrailingSlashes_idempotent (cs : List Char) :
    stripTrailingSlashes (stripTrailingSlashes cs) = stripTrailingSlashes cs := by
  unfold stripTrailingSlashes
  cases h : dropLeadingSlashes cs.reverse with
  | nil => rfl
  | cons c rest =>
    have hne : c ≠ '/' := by
      have hidem := dropLeadingSlashes_idempotent cs.reverse
      rw [h] at hidem; intro heq; subst heq
      have hlen := dropLeadingSlashes_length_le rest
      have hlenEq : (dropLeadingSlashes rest).length = rest.length + 1 := by
        simpa [dropLeadingSlashes] using congrArg List.length hidem
      omega
    rw [List.reverse_reverse, dropLeadingSlashes_of_head_ne hne]

/-- Predicate: a non-empty prefix does not end with `'/'`. -/
def noTrailingSlash (p : List Char) : Prop :=
  ∃ init : List Char, ∃ last : Char, last ≠ '/' ∧ p = init ++ [last]
theorem dropLeadingSlashes_reverse_of_noTrailingSlash {p : List Char} (hp : noTrailingSlash p) :
    dropLeadingSlashes p.reverse = p.reverse := by
  rcases hp with ⟨init, last, hne, rfl⟩
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]
  exact dropLeadingSlashes_of_head_ne hne init.reverse

theorem stripTrailingSlashes_of_noTrailingSlash {p : List Char} (hp : noTrailingSlash p) :
    stripTrailingSlashes p = p := by
  unfold stripTrailingSlashes
  rw [dropLeadingSlashes_reverse_of_noTrailingSlash hp]
  rcases hp with ⟨init, last, _, rfl⟩
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]; simp

theorem joinLibBackends_of_noTrailingSlash {p : List Char} (hp : noTrailingSlash p) :
    joinLibBackends p = p ++ libBackendsRel := by
  rcases hp with ⟨init, last, hne, rfl⟩
  unfold joinLibBackends
  cases init with
  | nil =>
    simp only [List.nil_append]
    split
    · next h => cases h; exact False.elim (hne rfl)
    · rfl
  | cons a as => cases as <;> simp [List.cons_append]

theorem stripTrailingSlashes_append_bin_slashes (p : List Char) (n : Nat) :
    stripTrailingSlashes (p ++ slashBin ++ slashes n) = p ++ slashBin := by
  rw [stripTrailingSlashes_append_slashes]
  apply stripTrailingSlashes_of_noTrailingSlash
  exact ⟨p ++ ['/', 'b', 'i'], 'n', by decide, by simp [slashBin, List.append_assoc]⟩

/-! ## Part 4: Boundary Overlap Elimination (`not_contains_bin_lib_append_suffix`) -/

theorem libBackendsRel_no_bin_lib : ¬ containsSublist binLibPosix libBackendsRel :=
  not_contains_of_hasSublistBool_false (by decide)

/-- Straddle lemma: `p ++ "/lib/zed/backends"` contains `"/bin/lib"` ONLY IF
    `p` already contains `"/bin/lib"` OR `p` ends with `"/bin"`. -/
theorem not_contains_bin_lib_append_suffix (p : List Char)
    (hNoBinLib : ¬ containsSublist binLibPosix p)
    (hNotEndsBin : ¬ endsWith slashBin p) :
    ¬ containsSublist binLibPosix (p ++ libBackendsRel) := by
  intro ⟨pre, suf, heq⟩
  have h1 : p ++ libBackendsRel = pre ++ (binLibPosix ++ suf) := by
    simpa [List.append_assoc] using heq
  rcases List.append_eq_append_iff.mp h1 with ⟨t, _, hst⟩ | ⟨t, hpt, hts⟩
  · exact libBackendsRel_no_bin_lib ⟨t, suf, by simpa [List.append_assoc] using hst⟩
  · rcases List.append_eq_append_iff.mp hts with ⟨u, htu, _⟩ | ⟨u, hnu, hsu⟩
    · exact hNoBinLib ⟨pre, u, by rw [hpt, htu, List.append_assoc]⟩
    · have hbin : binLibPosix = ['/', 'b', 'i', 'n', '/', 'l', 'i', 'b'] := rfl
      have hlib : libBackendsRel = '/' :: 'l' :: 'i' :: 'b' :: '/' :: 'z' :: 'e' :: 'd' ::
          '/' :: 'b' :: 'a' :: 'c' :: 'k' :: 'e' :: 'n' :: 'd' :: 's' :: [] := rfl
      rw [hbin] at hnu; rw [hlib] at hsu
      rcases t with _ | ⟨c0, t1⟩
      · simp at hnu; subst hnu; simp at hsu
      · rcases t1 with _ | ⟨c1, t2⟩
        · simp at hnu; rcases hnu with ⟨_, rfl⟩; simp at hsu
        · rcases t2 with _ | ⟨c2, t3⟩
          · simp at hnu; rcases hnu with ⟨_, _, rfl⟩; simp at hsu
          · rcases t3 with _ | ⟨c3, t4⟩
            · simp at hnu; rcases hnu with ⟨_, _, _, rfl⟩; simp at hsu
            · rcases t4 with _ | ⟨c4, t5⟩
              · simp at hnu; rcases hnu with ⟨rfl, rfl, rfl, rfl, _⟩; exact hNotEndsBin ⟨pre, hpt⟩
              · rcases t5 with _ | ⟨c5, t6⟩
                · simp at hnu; rcases hnu with ⟨_, _, _, _, _, rfl⟩; simp at hsu
                · rcases t6 with _ | ⟨c6, t7⟩
                  · simp at hnu; rcases hnu with ⟨_, _, _, _, _, _, rfl⟩; simp at hsu
                  · rcases t7 with _ | ⟨c7, t8⟩
                    · simp at hnu; rcases hnu with ⟨_, _, _, _, _, _, _, rfl⟩; simp at hsu
                    · rcases t8 with _ | ⟨c8, t9⟩
                      · simp at hnu; rcases hnu with ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                        exact hNoBinLib ⟨pre, [], by simpa [binLibPosix] using hpt⟩
                      · simp at hnu

/-! ## Part 5: Main POSIX `ZED_INSTALL_DIR` Normalization Theorems -/

theorem resolveBackendsPosix_append_slashes (cs : List Char) (n : Nat) :
    resolveBackendsPosix (cs ++ slashes n) = resolveBackendsPosix cs := by
  unfold resolveBackendsPosix; rw [stripTrailingSlashes_append_slashes]
theorem resolve_posix_root_bin_eq (n : Nat) :
    resolveBackendsPosix (slashBin ++ slashes n) = libBackendsRel := by
  rw [resolveBackendsPosix_append_slashes]; rfl
theorem resolve_posix_root_bin_no_bin_lib (n : Nat) :
    ¬ containsSublist binLibPosix (resolveBackendsPosix (slashBin ++ slashes n)) := by
  rw [resolve_posix_root_bin_eq]; exact libBackendsRel_no_bin_lib
theorem resolve_posix_rel_bin_eq (n : Nat) :
    resolveBackendsPosix ("bin".toList ++ slashes n) = "./lib/zed/backends".toList := by
  rw [resolveBackendsPosix_append_slashes]; rfl
theorem resolve_posix_rel_bin_no_bin_lib (n : Nat) :
    ¬ containsSublist binLibPosix (resolveBackendsPosix ("bin".toList ++ slashes n)) := by
  rw [resolve_posix_rel_bin_eq]; exact not_contains_of_hasSublistBool_false (by decide)

theorem stripTrailingBinPosix_append_bin {p : List Char} (hp : noTrailingSlash p) :
    stripTrailingBinPosix (p ++ slashBin) = p := by
  have hrev : (p ++ slashBin).reverse = 'n' :: 'i' :: 'b' :: '/' :: p.reverse := by
    rw [List.reverse_append]; rfl
  simp only [stripTrailingBinPosix, hrev]
  rw [dropLeadingSlashes_reverse_of_noTrailingSlash hp]
  rcases hp with ⟨init, last, _, rfl⟩
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]; simp
theorem resolve_posix_prefix_bin_eq {p : List Char} (hp : noTrailingSlash p) (n : Nat) :
    resolveBackendsPosix (p ++ slashBin ++ slashes n) = p ++ libBackendsRel := by
  unfold resolveBackendsPosix
  rw [stripTrailingSlashes_append_bin_slashes, stripTrailingBinPosix_append_bin hp]
  exact joinLibBackends_of_noTrailingSlash hp

/-- MAIN POSIX THEOREM (arbitrary `n` trailing slashes):
    For every prefix `p` (no trailing slash, no `"/bin/lib"`, not ending in `"/bin"`),
    `resolveBackendsPosix (p ++ "/bin" ++ slashes n)` NEVER contains `"/bin/lib"`. -/
theorem resolve_posix_prefix_bin_any_slashes_no_bin_lib
    {p : List Char} (hp : noTrailingSlash p)
    (hNoBinLib : ¬ containsSublist binLibPosix p)
    (hNotEndsBin : ¬ endsWith slashBin p) (n : Nat) :
    ¬ containsSublist binLibPosix (resolveBackendsPosix (p ++ slashBin ++ slashes n)) := by
  rw [resolve_posix_prefix_bin_eq hp n]
  exact not_contains_bin_lib_append_suffix p hNoBinLib hNotEndsBin
theorem resolve_posix_ends_bin_no_bin_lib
    {p : List Char} (hp : noTrailingSlash p)
    (hNoBinLib : ¬ containsSublist binLibPosix p) (hNotEndsBin : ¬ endsWith slashBin p) :
    ¬ containsSublist binLibPosix (resolveBackendsPosix (p ++ "/bin".toList)) := by
  simpa [slashBin, slashes] using
    resolve_posix_prefix_bin_any_slashes_no_bin_lib hp hNoBinLib hNotEndsBin 0
theorem resolve_posix_ends_bin_slash_no_bin_lib
    {p : List Char} (hp : noTrailingSlash p)
    (hNoBinLib : ¬ containsSublist binLibPosix p) (hNotEndsBin : ¬ endsWith slashBin p) :
    ¬ containsSublist binLibPosix (resolveBackendsPosix (p ++ "/bin/".toList)) := by
  have h : p ++ "/bin/".toList = p ++ slashBin ++ slashes 1 := by
    simp [slashBin, slashes, List.append_assoc]
  rw [h]; exact resolve_posix_prefix_bin_any_slashes_no_bin_lib hp hNoBinLib hNotEndsBin 1
theorem resolve_posix_ends_bin_triple_slash_no_bin_lib
    {p : List Char} (hp : noTrailingSlash p)
    (hNoBinLib : ¬ containsSublist binLibPosix p) (hNotEndsBin : ¬ endsWith slashBin p) :
    ¬ containsSublist binLibPosix (resolveBackendsPosix (p ++ "/bin///".toList)) := by
  have h : p ++ "/bin///".toList = p ++ slashBin ++ slashes 3 := by
    simp [slashBin, slashes, List.append_assoc]
  rw [h]; exact resolve_posix_prefix_bin_any_slashes_no_bin_lib hp hNoBinLib hNotEndsBin 3

/-- Canonical equivalence: `/bin`, `/bin/`, and `/bin///` all produce the exact same libdir. -/
theorem resolve_posix_bin_slash_variants_eq (p : List Char) :
    resolveBackendsPosix (p ++ "/bin".toList) = resolveBackendsPosix (p ++ "/bin/".toList) ∧
    resolveBackendsPosix (p ++ "/bin/".toList) = resolveBackendsPosix (p ++ "/bin///".toList) := by
  have h1 : p ++ "/bin/".toList = (p ++ "/bin".toList) ++ slashes 1 := by
    simp [slashes, List.append_assoc]
  have h3 : p ++ "/bin///".toList = (p ++ "/bin".toList) ++ slashes 3 := by
    simp [slashes, List.append_assoc]
  rw [h1, h3, resolveBackendsPosix_append_slashes, resolveBackendsPosix_append_slashes]
  exact ⟨rfl, rfl⟩

/-! ## Part 6: Windows `\bin`, `\bin\`, `\bin\\\`, Mixed Slashes & Case-Insensitivity -/

theorem normalizeSep_append (xs ys : List Char) :
    normalizeSep (xs ++ ys) = normalizeSep xs ++ normalizeSep ys := List.map_append

theorem toPosixChar_of_ne_bs {c : Char} (h : c ≠ '\\') : toPosixChar c = c := by
  unfold toPosixChar
  split
  · next heq => exact False.elim (h (by simpa using heq))
  · rfl
theorem toPosixChar_toWinChar (c : Char) (hno : c ≠ '\\') :
    toPosixChar (toWinChar c) = c := by
  unfold toWinChar
  split
  · next h => simp at h; subst h; rfl
  · exact toPosixChar_of_ne_bs hno
theorem contains_win_implies_posix {xs : List Char} (h : containsSublist binLibWin xs) :
    containsSublist binLibPosix (normalizeSep xs) := by
  rcases h with ⟨pre, suf, rfl⟩
  refine ⟨normalizeSep pre, normalizeSep suf, ?_⟩
  simp only [normalizeSep, List.map_append]; rfl
theorem normalizeSep_toWinSep {xs : List Char} (hno : ∀ c ∈ xs, c ≠ '\\') :
    normalizeSep (toWinSep xs) = xs := by
  induction xs with
  | nil => rfl
  | cons c cs ih =>
    show toPosixChar (toWinChar c) :: normalizeSep (toWinSep cs) = c :: cs
    rw [toPosixChar_toWinChar c (hno c (by simp)), ih (fun x hx => hno x (by simp [hx]))]
def allSlashes (ts : List Char) : Prop := ∀ c ∈ ts, c = '/' ∨ c = '\\'
theorem normalizeSep_of_allSlashes {ts : List Char} (h : allSlashes ts) :
    normalizeSep ts = slashes ts.length := by
  induction ts with
  | nil => rfl
  | cons c cs ih =>
    have hc : toPosixChar c = '/' := by rcases h c (by simp) with rfl | rfl <;> rfl
    show toPosixChar c :: normalizeSep cs = '/' :: slashes cs.length
    rw [hc, ih (fun x hx => h x (by simp [hx]))]

theorem stripTrailingBinWin_append_bin_ci
    {p : List Char} (hp : noTrailingSlash p)
    {cb ci cn : Char} (hbin : isBinSegmentCI cb ci cn = true) :
    stripTrailingBinWin (p ++ ['/', cb, ci, cn]) = p := by
  have hrev : (p ++ ['/', cb, ci, cn]).reverse = cn :: ci :: cb :: '/' :: p.reverse := by
    rw [List.reverse_append]; rfl
  simp only [stripTrailingBinWin, hrev, hbin, ↓reduceIte]
  rw [dropLeadingSlashes_reverse_of_noTrailingSlash hp]
  rcases hp with ⟨init, last, _, rfl⟩
  rw [List.reverse_append, List.reverse_singleton, List.singleton_append]; simp

/-- MAIN WINDOWS THEOREM:
    For any Windows prefix `rawPrefix` whose separator-normalized form has no trailing slash,
    no `"/bin/lib"`, and does not end in `"/bin"`, appending `'/'` or `'\\'`, any ASCII case
    variant of `bin`, and any trailing sequence `ts` of `'/'` and/or `'\\'` NEVER contains
    `"\bin\lib"` in the resolved Windows backend directory. -/
theorem resolve_win_bin_any_slashes_no_bin_lib
    {rawPrefix ts : List Char} {sep cb ci cn : Char}
    (hsep : sep = '/' ∨ sep = '\\') (hbin : isBinSegmentCI cb ci cn = true)
    (hts : allSlashes ts) (hp : noTrailingSlash (normalizeSep rawPrefix))
    (hNoBinLib : ¬ containsSublist binLibPosix (normalizeSep rawPrefix))
    (hNotEndsBin : ¬ endsWith slashBin (normalizeSep rawPrefix)) :
    ¬ containsSublist binLibWin
      (resolveBackendsWin (rawPrefix ++ [sep, cb, ci, cn] ++ ts)) := by
  have hsepNorm : toPosixChar sep = '/' := by rcases hsep with rfl | rfl <;> rfl
  have hcb : toPosixChar cb = cb := toPosixChar_of_ne_bs (by
    intro heq; subst heq; simp [isBinSegmentCI, toLowerAscii] at hbin)
  have hci : toPosixChar ci = ci := toPosixChar_of_ne_bs (by
    intro heq; subst heq; simp [isBinSegmentCI, toLowerAscii] at hbin)
  have hcn : toPosixChar cn = cn := toPosixChar_of_ne_bs (by
    intro heq; subst heq; simp [isBinSegmentCI, toLowerAscii] at hbin)
  have hnorm : normalizeSep (rawPrefix ++ [sep, cb, ci, cn] ++ ts) =
      normalizeSep rawPrefix ++ ['/', cb, ci, cn] ++ slashes ts.length := by
    rw [normalizeSep_append, normalizeSep_append, normalizeSep_of_allSlashes hts]
    simp [normalizeSep, hsepNorm, hcb, hci, hcn]
  have hcnNe : cn ≠ '/' := by
    intro heq; subst heq; simp [isBinSegmentCI, toLowerAscii] at hbin
  have hstrip :
      stripTrailingSlashes (normalizeSep rawPrefix ++ ['/', cb, ci, cn] ++ slashes ts.length) =
      normalizeSep rawPrefix ++ ['/', cb, ci, cn] := by
    rw [stripTrailingSlashes_append_slashes]
    apply stripTrailingSlashes_of_noTrailingSlash
    exact ⟨normalizeSep rawPrefix ++ ['/', cb, ci], cn, hcnNe, by simp [List.append_assoc]⟩
  have hwinNorm :
      resolveBackendsWinNormalized (rawPrefix ++ [sep, cb, ci, cn] ++ ts) =
      normalizeSep rawPrefix ++ libBackendsRel := by
    unfold resolveBackendsWinNormalized
    rw [hnorm, hstrip, stripTrailingBinWin_append_bin_ci hp hbin]
    exact joinLibBackends_of_noTrailingSlash hp
  have hnoBs : ∀ c ∈ normalizeSep rawPrefix ++ libBackendsRel, c ≠ '\\' := by
    intro c hc
    rcases List.mem_append.mp hc with h1 | h2
    · rcases List.mem_map.mp h1 with ⟨x, _, rfl⟩
      unfold toPosixChar
      split
      · decide
      · next h => intro heq; subst heq; simp at h
    · exact (show ∀ x ∈ libBackendsRel, x ≠ '\\' by decide) c h2
  intro hwin
  have hpos := contains_win_implies_posix hwin
  unfold resolveBackendsWin at hpos
  rw [hwinNorm, normalizeSep_toWinSep hnoBs] at hpos
  exact not_contains_bin_lib_append_suffix (normalizeSep rawPrefix) hNoBinLib hNotEndsBin hpos

/-! ## Part 7: Necessity of `strip_trailing_slashes` & Regression Suite -/

theorem naive_without_strip_slashes_retains_bin :
    stripTrailingBinPosix "/usr/local/bin/".toList = "/usr/local/bin/".toList := rfl
theorem non_bin_prefixes_preserved :
    resolveBackendsPosix "/opt/zedpl/".toList = "/opt/zedpl/lib/zed/backends".toList ∧
    resolveBackendsPosix "/opt/cabin///".toList = "/opt/cabin/lib/zed/backends".toList :=
  ⟨rfl, rfl⟩
theorem regression_suite :
    resolveBackendsPosix "/usr/local/bin".toList = "/usr/local/lib/zed/backends".toList ∧
    resolveBackendsPosix "/usr/local/bin/".toList = "/usr/local/lib/zed/backends".toList ∧
    resolveBackendsPosix "/usr/local/bin///".toList = "/usr/local/lib/zed/backends".toList ∧
    resolveBackendsPosix "/home/user/.local/bin///".toList = "/home/user/.local/lib/zed/backends".toList ∧
    resolveBackendsPosix "/bin".toList = "/lib/zed/backends".toList ∧
    resolveBackendsPosix "/bin/".toList = "/lib/zed/backends".toList ∧
    resolveBackendsPosix "/bin///".toList = "/lib/zed/backends".toList ∧
    resolveBackendsWin "C:\\Users\\zed\\Programs\\zedpl\\bin".toList =
      "C:\\Users\\zed\\Programs\\zedpl\\lib\\zed\\backends".toList ∧
    resolveBackendsWin "C:\\Users\\zed\\Programs\\zedpl\\bin\\".toList =
      "C:\\Users\\zed\\Programs\\zedpl\\lib\\zed\\backends".toList ∧
    resolveBackendsWin "C:\\Users\\zed\\Programs\\zedpl\\BIN\\\\\\".toList =
      "C:\\Users\\zed\\Programs\\zedpl\\lib\\zed\\backends".toList :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

end ZedVerify.InstallerPrefixNoBinLib
