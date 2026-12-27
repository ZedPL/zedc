/-
  Wave 95 — Zero-Trust Lean 4.36 Mechanization (`w95_lean_10_issue18_barepath`):
  Issue #18 Bare-Path Runtime Shim Resolver & Fail-Closed Diagnostic Soundness
  (formalizing `zed/selfhost/zedc_full/rt_shim_path_resolve.zed`).

  Covers:
  - Section 1: Pure `List Char` path model (`PathStr`), zero-axiom `List Char` literals,
               path separator/drive/normalization/join/`PATH`-split
               primitives, and `IsInfix` character-level substring logic.
  - Section 2: Executable directory resolution (`resolveExeDir`) with strict
               three-tier precedence:
                 1. `/proc/self/exe` (rejecting unresolved literal `"/proc/self/exe"`),
                 2. Explicit-path `argv[0]` (containing `/` or `\`),
                 3. `PATH` fallback search for bare `argv[0]` (POSIX `:` and Windows
                    `;` with `.exe` fallback and no double-`.exe` probing),
               plus determinism, earliest-`PATH`-entry optimality, and fail-closed
               empty-input behavior.
  - Section 3: Deduplicated, append-only candidate collection
               (`collectRtShimCandidates`) with bounded ancestor walk
               (`RES_MAX_ANCESTORS = 8`), strict `.o`-before-`.c` ordering
               (`lib/zed/rt_shim.o` before `share/zed/rt_shim.c`), and tier
               precedence (`ZED_RT_SHIM_OBJ` > `ZED_RT_SHIM_C` > `exe_dir` >
               `parent(in_path)` > `cwd`).
  - Section 4: Deterministic earliest-match selection (`findFirstRtShim`),
               soundness, minimal-index optimality, prefix-override theorems,
               and prebuilt `.o` over `.c` preference theorems.
  - Section 5: Complete character-level diagnostic reporting
               (`formatMissingRtShimError`): proves that for EVERY searched path
               list, the diagnostic mentions `lib/zed/rt_shim.o`,
               `share/zed/rt_shim.c`, `ZED_RT_SHIM_OBJ`, `ZED_RT_SHIM_C`,
               names `/proc/self/exe`, `argv[0]`, and `PATH` when empty, and
               verbatim includes EVERY searched path in exact search order.
  - Section 6: End-to-end `resolveRtShimWithDiagnostics` soundness, determinism,
               earliest-match precedence, fail-closed completeness, and zero
               silent-failure guarantee.
  - Section 7: Executable concrete witnesses (tarball `.o` preference, `.c`
               fallback, literal `"/proc/self/exe"` rejection with `PATH`
               fallback, Windows `PATH` `.exe` lookup, `ZED_RT_SHIM_OBJ`
               override, and stripped-tarball complete diagnostic) proved by
               `rfl` / `decide`.

  Standalone zero-trust Lean 4.36 proof:
  - Zero external imports (pure Lean 4 core + Init)
  - Zero `sorry`, `admit`, `axiom`, `unsafe`, `implemented_by`, `extern`, `opaque`,
    `native_decide`, `partial`, or `Classical.choice`.
-/

namespace ZedVerify.Issue18BarePathResolverSound

/-! ============================================================================
    SECTION 1: PATH PRIMITIVES, ZERO-AXIOM LITERALS & CHARACTER-LEVEL INFIXES
    ============================================================================ -/

/-- Character-level path / diagnostic string (transparent `List Char`, zero axioms). -/
abbrev PathStr := List Char

/-- Character-level contiguous substring relation (`needle` occurs verbatim in `haystack`). -/
def IsInfix {α : Type} (needle haystack : List α) : Prop :=
  ∃ pre suf : List α, haystack = pre ++ needle ++ suf

theorem isInfix_self {α : Type} (xs : List α) : IsInfix xs xs :=
  ⟨[], [], by simp⟩

theorem isInfix_append_left {α : Type} {a b : List α} (c : List α)
    (h : IsInfix a b) : IsInfix a (b ++ c) := by
  rcases h with ⟨pre, suf, rfl⟩
  exact ⟨pre, suf ++ c, by simp [List.append_assoc]⟩

theorem isInfix_append_right {α : Type} (c : List α) {a b : List α}
    (h : IsInfix a b) : IsInfix a (c ++ b) := by
  rcases h with ⟨pre, suf, rfl⟩
  exact ⟨c ++ pre, suf, by simp [List.append_assoc]⟩

theorem isInfix_middle {α : Type} (pre mid suf : List α) :
    IsInfix mid (pre ++ mid ++ suf) :=
  ⟨pre, suf, rfl⟩

theorem isInfix_trans {α : Type} {a b c : List α}
    (hab : IsInfix a b) (hbc : IsInfix b c) : IsInfix a c := by
  rcases hab with ⟨p1, s1, rfl⟩
  rcases hbc with ⟨p2, s2, rfl⟩
  exact ⟨p2 ++ p1, s1 ++ s2, by simp [List.append_assoc]⟩

/-- Maximum ancestor directory climb bound (`RES_MAX_ANCESTORS = 8`). -/
def resMaxAncestors : Nat := 8

/-- Returns `true` iff `c` is a POSIX `/` or Windows `\` path separator. -/
def isSepChar (c : Char) : Bool :=
  c == '/' || c == '\\'

/-- Returns `true` iff `c` is an ASCII alphabetic letter (`A`..`Z` or `a`..`z`). -/
def isAsciiAlpha (c : Char) : Bool :=
  ('A' ≤ c && c ≤ 'Z') || ('a' ≤ c && c ≤ 'z')

/-- Returns `true` iff `path` contains at least one `/` or `\` separator. -/
def pathHasSep (path : PathStr) : Bool :=
  path.any isSepChar

/-- Returns `true` iff `s` begins with a Windows drive prefix (`C:\` or `C:/`). -/
def isWinDrivePrefix : PathStr → Bool
  | d :: ':' :: sep :: _ => isAsciiAlpha d && isSepChar sep
  | _ => false

/-- Returns `true` iff `s` ends with exact suffix `sfx`. -/
def strEndsWith (s sfx : PathStr) : Bool :=
  s.length ≥ sfx.length && s.drop (s.length - sfx.length) == sfx

/-- Drops trailing separator characters from a reversed list while keeping at least 1 char. -/
def dropTrailingSepsRev : List Char → List Char
  | [] => []
  | [c] => [c]
  | c :: rest => if isSepChar c then dropTrailingSepsRev rest else c :: rest

/-- Strips redundant trailing path separators while preserving root `"/"` and drive roots. -/
def stripTrailingSeps (path : PathStr) : PathStr :=
  if path.length ≤ 1 then
    path
  else
    let stripped := (dropTrailingSepsRev path.reverse).reverse
    match stripped, path with
    | [d, ':'], d' :: ':' :: sep :: _ =>
      if isAsciiAlpha d && d == d' then [d', ':', sep] else stripped
    | _, _ => stripped

/-- Finds the index of the last path separator in `s`, if any. -/
def lastSepIdxAux (idx : Nat) (acc : Option Nat) : PathStr → Option Nat
  | [] => acc
  | c :: cs => lastSepIdxAux (idx + 1) (if isSepChar c then some idx else acc) cs

/-- Returns the parent directory of `path`, or `[]` when `path` has no directory component. -/
def parentDirOfPath (path : PathStr) : PathStr :=
  if path.isEmpty then
    []
  else
    let base := (dropTrailingSepsRev path.reverse).reverse
    match lastSepIdxAux 0 none base with
    | none => []
    | some 0 => ['/']
    | some pos => base.take pos

/-- Joins directory `dir` and relative path `rel` with a single `/` separator. -/
def joinCleanPath (dir rel : PathStr) : PathStr :=
  if dir == [] || dir == ['.'] then
    rel
  else if rel == [] then
    dir
  else if dir == ['/'] then
    '/' :: rel
  else if (dir.getLast?.map isSepChar).getD false then
    dir ++ rel
  else
    dir ++ ('/' :: rel)

/-- Splits `xs` on delimiter `sep`, stripping trailing separators and dropping empty entries. -/
def splitOnSepAux (sep : Char) (curRev : List Char) : PathStr → List PathStr
  | [] =>
    let seg := stripTrailingSeps curRev.reverse
    if seg.isEmpty then [] else [seg]
  | c :: cs =>
    if c == sep then
      let seg := stripTrailingSeps curRev.reverse
      let tail := splitOnSepAux sep [] cs
      if seg.isEmpty then tail else seg :: tail
    else
      splitOnSepAux sep (c :: curRev) cs

/-- Splits a `PATH` environment string into non-empty normalized directory entries
    (auto-detecting `;` for Windows `PATH` strings and `:` for POSIX `PATH` strings). -/
def splitPathEnvDirs (pathEnv : PathStr) : List PathStr :=
  if pathEnv.isEmpty then
    []
  else
    let sep : Char := if pathEnv.any (· == ';') || isWinDrivePrefix pathEnv then ';' else ':'
    splitOnSepAux sep [] pathEnv

theorem splitOnSepAux_all_nonempty (sep : Char) (curRev : List Char) (xs : PathStr) :
    ∀ d ∈ splitOnSepAux sep curRev xs, d ≠ [] := by
  induction xs generalizing curRev with
  | nil =>
    intro d hd
    simp only [splitOnSepAux] at hd
    split at hd
    · cases hd
    · simp only [List.mem_singleton] at hd
      subst hd
      intro hempty
      rename_i hne
      simp [hempty] at hne
  | cons c cs ih =>
    intro d hd
    simp only [splitOnSepAux] at hd
    split at hd
    · split at hd
      · exact ih [] d hd
      · simp only [List.mem_cons] at hd
        rcases hd with rfl | htail
        · intro hempty
          rename_i hne
          simp [hempty] at hne
        · exact ih [] d htail
    · exact ih (c :: curRev) d hd

theorem splitPathEnvDirs_all_nonempty (pathEnv : PathStr) :
    ∀ d ∈ splitPathEnvDirs pathEnv, d ≠ [] := by
  unfold splitPathEnvDirs
  split
  · intro d hd; cases hd
  · exact splitOnSepAux_all_nonempty _ [] pathEnv

/-! ============================================================================
    SECTION 2: EXECUTABLE DIRECTORY RESOLUTION PRECEDENCE
               (`/proc/self/exe` > EXPLICIT `argv[0]` > `PATH` FALLBACK)
    ============================================================================ -/

/-- Resolution provenance tag for the executable directory. -/
inductive ExeDirSource where
  | fromProcSelfExe
  | fromArgv0Explicit
  | fromPathEnv
  | unresolved
  deriving DecidableEq, Repr

/-- Predicate determining whether `argv0` already carries a `.exe` or `.EXE` suffix. -/
def hasExeSuffix (argv0 : PathStr) : Bool :=
  strEndsWith argv0 (['.', 'e', 'x', 'e']) || strEndsWith argv0 (['.', 'E', 'X', 'E'])

/-- Predicate determining whether directory `dir` contains bare executable `argv0`
    (checking `dir/argv0` first, then `dir/argv0.exe` when `argv0` lacks `.exe`/`.EXE`). -/
def dirMatchesBareExe (argv0 : PathStr) (existsFn : PathStr → Bool) (dir : PathStr) : Bool :=
  if existsFn (joinCleanPath dir argv0) then
    true
  else if !hasExeSuffix argv0 && existsFn (joinCleanPath dir (argv0 ++ ['.', 'e', 'x', 'e'])) then
    true
  else
    false

/-- Walks `dirs` in `PATH` order, returning the first matching directory or `[]`. -/
def searchExeDirInDirs (argv0 : PathStr) (existsFn : PathStr → Bool) : List PathStr → PathStr
  | [] => []
  | dir :: rest =>
    if dirMatchesBareExe argv0 existsFn dir then
      dir
    else
      searchExeDirInDirs argv0 existsFn rest

/-- Searches `pathEnv` directories for bare executable name `argv0` (including `.exe` fallback). -/
def searchExeDirInPath (argv0 pathEnv : PathStr) (existsFn : PathStr → Bool) : PathStr :=
  searchExeDirInDirs argv0 existsFn (splitPathEnvDirs pathEnv)

/-- Returns `true` iff `procSelfExe` is a valid resolved executable path
    (non-empty, not the unresolved literal `"/proc/self/exe"`, and containing a separator). -/
def isValidProcSelfExe (procSelfExe : PathStr) : Bool :=
  !procSelfExe.isEmpty && procSelfExe != ['/', 'p', 'r', 'o', 'c', '/', 's', 'e', 'l', 'f', '/', 'e', 'x', 'e'] && pathHasSep procSelfExe

/-- Resolves the directory containing the running executable:
    1. `procSelfExe` (highest priority, e.g. `readlink("/proc/self/exe")`),
    2. explicit-path `argv0` (when `pathHasSep argv0 = true`),
    3. `PATH` lookup of bare `argv0` via `existsFn`.
    Returns `[]` fail-closed when none resolves. -/
def resolveExeDir (argv0 procSelfExe pathEnv : PathStr) (existsFn : PathStr → Bool) : PathStr :=
  let fromProc :=
    if isValidProcSelfExe procSelfExe then parentDirOfPath procSelfExe else []
  if !fromProc.isEmpty then
    fromProc
  else if argv0.isEmpty then
    []
  else if pathHasSep argv0 then
    parentDirOfPath argv0
  else
    searchExeDirInPath argv0 pathEnv existsFn

/-- Provenance-tagged variant of `resolveExeDir`. -/
def resolveExeDirWithSource (argv0 procSelfExe pathEnv : PathStr)
    (existsFn : PathStr → Bool) : ExeDirSource × PathStr :=
  let fromProc :=
    if isValidProcSelfExe procSelfExe then parentDirOfPath procSelfExe else []
  if !fromProc.isEmpty then
    (.fromProcSelfExe, fromProc)
  else if argv0.isEmpty then
    (.unresolved, [])
  else if pathHasSep argv0 then
    let p := parentDirOfPath argv0
    if p.isEmpty then (.unresolved, []) else (.fromArgv0Explicit, p)
  else
    let hit := searchExeDirInPath argv0 pathEnv existsFn
    if hit.isEmpty then (.unresolved, []) else (.fromPathEnv, hit)

theorem resolveExeDirWithSource_snd (argv0 procSelfExe pathEnv : PathStr)
    (existsFn : PathStr → Bool) :
    (resolveExeDirWithSource argv0 procSelfExe pathEnv existsFn).2 =
      resolveExeDir argv0 procSelfExe pathEnv existsFn := by
  unfold resolveExeDirWithSource resolveExeDir
  generalize (if isValidProcSelfExe procSelfExe then parentDirOfPath procSelfExe else []) = fromProc
  by_cases h1 : (!fromProc.isEmpty) = true
  · simp [h1]
  · by_cases h2 : argv0.isEmpty = true
    · simp [h1, h2]
    · by_cases h3 : pathHasSep argv0 = true
      · simp only [h1, h2, h3, ↓reduceIte]
        cases hp : (parentDirOfPath argv0).isEmpty with
        | true =>
          simp only [↓reduceIte]
          exact (List.isEmpty_iff.mp hp).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]
      · simp only [h1, h2, h3]
        cases hh : (searchExeDirInPath argv0 pathEnv existsFn).isEmpty with
        | true =>
          simp only [↓reduceIte]
          exact (List.isEmpty_iff.mp hh).symm
        | false =>
          simp only [Bool.false_eq_true, ↓reduceIte]

/-- Determinism of `dirMatchesBareExe` under extensionally equal filesystem predicates. -/
theorem dirMatchesBareExe_ext (argv0 : PathStr) {f g : PathStr → Bool}
    (hfg : ∀ p, f p = g p) (dir : PathStr) :
    dirMatchesBareExe argv0 f dir = dirMatchesBareExe argv0 g dir := by
  unfold dirMatchesBareExe
  rw [hfg, hfg]

/-- Determinism of `searchExeDirInDirs` under extensionally equal filesystem predicates. -/
theorem searchExeDirInDirs_ext (argv0 : PathStr) {f g : PathStr → Bool}
    (hfg : ∀ p, f p = g p) (dirs : List PathStr) :
    searchExeDirInDirs argv0 f dirs = searchExeDirInDirs argv0 g dirs := by
  induction dirs with
  | nil => rfl
  | cons d ds ih =>
    simp only [searchExeDirInDirs, dirMatchesBareExe_ext argv0 hfg d, ih]

/-- Determinism of `resolveExeDir`: identical inputs and extensionally equal `existsFn`
    always yield the exact same executable directory. -/
theorem resolveExeDir_deterministic (argv0 procSelfExe pathEnv : PathStr)
    {f g : PathStr → Bool} (hfg : ∀ p, f p = g p) :
    resolveExeDir argv0 procSelfExe pathEnv f =
      resolveExeDir argv0 procSelfExe pathEnv g := by
  unfold resolveExeDir searchExeDirInPath
  simp only [searchExeDirInDirs_ext argv0 hfg]

/-- Precedence Tier 1: a valid `procSelfExe` with non-empty parent directory strictly
    overrides both `argv0` and `PATH`, regardless of `existsFn`. -/
theorem resolveExeDir_procSelfExe_highest_priority
    (argv0 procSelfExe pathEnv : PathStr) (existsFn : PathStr → Bool)
    (hvalid : isValidProcSelfExe procSelfExe = true)
    (hpar : (parentDirOfPath procSelfExe).isEmpty = false) :
    resolveExeDir argv0 procSelfExe pathEnv existsFn = parentDirOfPath procSelfExe := by
  unfold resolveExeDir
  simp [hvalid, hpar]

/-- Safety guard: the unresolved literal `"/proc/self/exe"` is NEVER accepted as a valid
    executable path (preventing bogus resolution to `"/proc/self"`). -/
theorem isValidProcSelfExe_rejects_literal :
    isValidProcSelfExe (['/', 'p', 'r', 'o', 'c', '/', 's', 'e', 'l', 'f', '/', 'e', 'x', 'e']) = false := rfl

theorem resolveExeDir_rejects_literal_proc_self_exe
    (argv0 pathEnv : PathStr) (existsFn : PathStr → Bool) :
    resolveExeDir argv0 (['/', 'p', 'r', 'o', 'c', '/', 's', 'e', 'l', 'f', '/', 'e', 'x', 'e']) pathEnv existsFn =
      resolveExeDir argv0 [] pathEnv existsFn := by
  unfold resolveExeDir
  simp [isValidProcSelfExe]

/-- Precedence Tier 2: when `procSelfExe` is unavailable/invalid and `argv0` contains a
    separator, `resolveExeDir` returns `parentDirOfPath argv0` without consulting `PATH`. -/
theorem resolveExeDir_explicit_argv0_over_path
    (argv0 procSelfExe pathEnv : PathStr) (existsFn : PathStr → Bool)
    (hproc : isValidProcSelfExe procSelfExe = false)
    (hne : argv0.isEmpty = false)
    (hsep : pathHasSep argv0 = true) :
    resolveExeDir argv0 procSelfExe pathEnv existsFn = parentDirOfPath argv0 := by
  unfold resolveExeDir
  simp [hproc, hne, hsep]

/-- Precedence Tier 3: when `procSelfExe` is unavailable/invalid and `argv0` is a bare
    command name (no separator), `resolveExeDir` delegates to `searchExeDirInPath`. -/
theorem resolveExeDir_bare_argv0_uses_path
    (argv0 procSelfExe pathEnv : PathStr) (existsFn : PathStr → Bool)
    (hproc : isValidProcSelfExe procSelfExe = false)
    (hne : argv0.isEmpty = false)
    (hbare : pathHasSep argv0 = false) :
    resolveExeDir argv0 procSelfExe pathEnv existsFn =
      searchExeDirInPath argv0 pathEnv existsFn := by
  unfold resolveExeDir
  simp [hproc, hne, hbare]

/-- Fail-closed: when both `procSelfExe` is invalid and `argv0` is empty, `resolveExeDir`
    returns `[]`. -/
theorem resolveExeDir_empty_fail_closed
    (procSelfExe pathEnv : PathStr) (existsFn : PathStr → Bool)
    (hproc : isValidProcSelfExe procSelfExe = false) :
    resolveExeDir [] procSelfExe pathEnv existsFn = [] := by
  unfold resolveExeDir
  simp [hproc]

/-- Earliest-match optimality of `searchExeDirInDirs`: if all entries in `dirs` are non-empty
    and `searchExeDirInDirs` returns a non-empty hit `d`, then `d = dirs[i]` for some index `i`
    that matches `argv0`, and every strictly earlier directory `j < i` failed to match. -/
theorem searchExeDirInDirs_earliest_match (argv0 : PathStr) (existsFn : PathStr → Bool)
    (dirs : List PathStr) (hne : ∀ x ∈ dirs, x ≠ [])
    {d : PathStr} (hres : searchExeDirInDirs argv0 existsFn dirs = d) (hd : d ≠ []) :
    ∃ (i : Nat) (hi : i < dirs.length),
      dirs[i]'hi = d ∧
      dirMatchesBareExe argv0 existsFn d = true ∧
      ∀ (j : Nat) (hj : j < i),
        dirMatchesBareExe argv0 existsFn (dirs[j]'(Nat.lt_trans hj hi)) = false := by
  induction dirs with
  | nil =>
    simp [searchExeDirInDirs] at hres
    exact absurd hres hd
  | cons x xs ih =>
    simp only [searchExeDirInDirs] at hres
    cases hmatch : dirMatchesBareExe argv0 existsFn x with
    | true =>
      rw [hmatch] at hres
      simp only [↓reduceIte] at hres
      subst hres
      refine ⟨0, Nat.zero_lt_succ _, rfl, hmatch, ?_⟩
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    | false =>
      rw [hmatch] at hres
      simp only [Bool.false_eq_true, ↓reduceIte] at hres
      have hne_xs : ∀ y ∈ xs, y ≠ [] := fun y hy => hne y (List.mem_cons_of_mem x hy)
      rcases ih hne_xs hres with ⟨i, hi, hget, hdm, hprev⟩
      refine ⟨i + 1, Nat.succ_lt_succ hi, hget, hdm, ?_⟩
      intro j hj
      cases j with
      | zero => exact hmatch
      | succ k => exact hprev k (Nat.lt_of_succ_lt_succ hj)

/-- Completeness of `searchExeDirInDirs` failure: returns `[]` iff no non-empty directory
    in `dirs` matches `argv0`. -/
theorem searchExeDirInDirs_empty_iff_none_match (argv0 : PathStr) (existsFn : PathStr → Bool)
    (dirs : List PathStr) (hne : ∀ x ∈ dirs, x ≠ []) :
    searchExeDirInDirs argv0 existsFn dirs = [] ↔
      ∀ d ∈ dirs, dirMatchesBareExe argv0 existsFn d = false := by
  induction dirs with
  | nil => simp [searchExeDirInDirs]
  | cons x xs ih =>
    have hx_ne : x ≠ [] := hne x (List.mem_cons_self ..)
    have hxs_ne : ∀ y ∈ xs, y ≠ [] := fun y hy => hne y (List.mem_cons_of_mem x hy)
    constructor
    · intro h d hd
      simp only [searchExeDirInDirs] at h
      cases hmx : dirMatchesBareExe argv0 existsFn x with
      | true =>
        rw [hmx] at h
        simp only [↓reduceIte] at h
        exact absurd h hx_ne
      | false =>
        rw [hmx] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        simp only [List.mem_cons] at hd
        rcases hd with rfl | hmem
        · exact hmx
        · exact (ih hxs_ne).mp h d hmem
    · intro hall
      have hmx : dirMatchesBareExe argv0 existsFn x = false := hall x (List.mem_cons_self ..)
      simp only [searchExeDirInDirs, hmx, Bool.false_eq_true, ↓reduceIte]
      exact (ih hxs_ne).mpr (fun d hd => hall d (List.mem_cons_of_mem x hd))

/-- Windows `.exe` fallback: when `argv0` lacks `.exe`/`.EXE`, `dir/argv0` is absent, and
    `dir/argv0.exe` exists, `dirMatchesBareExe` succeeds. -/
theorem dirMatchesBareExe_exe_fallback (argv0 dir : PathStr) (existsFn : PathStr → Bool)
    (hnoexe : hasExeSuffix argv0 = false)
    (hplain : existsFn (joinCleanPath dir argv0) = false)
    (hexe : existsFn (joinCleanPath dir (argv0 ++ ['.', 'e', 'x', 'e'])) = true) :
    dirMatchesBareExe argv0 existsFn dir = true := by
  simp [dirMatchesBareExe, hnoexe, hplain, hexe]

/-- No double-`.exe` probing: when `argv0` already ends with `.exe`/`.EXE`, `dirMatchesBareExe`
    depends strictly on `existsFn (joinCleanPath dir argv0)`. -/
theorem dirMatchesBareExe_no_double_exe (argv0 dir : PathStr) (existsFn : PathStr → Bool)
    (hhasexe : hasExeSuffix argv0 = true) :
    dirMatchesBareExe argv0 existsFn dir = existsFn (joinCleanPath dir argv0) := by
  unfold dirMatchesBareExe
  cases existsFn (joinCleanPath dir argv0) <;> simp [hhasexe]

/-! ============================================================================
    SECTION 3: DEDUPLICATED CANDIDATE CONSTRUCTION & ANCESTOR WALK
    ============================================================================ -/

/-- Resolved runtime shim artifact for native executable linking:
    prebuilt object `rt_shim.o` or C source `rt_shim.c`. -/
inductive ResolvedRtShim where
  | rtShimObj (path : PathStr)
  | rtShimSourceC (path : PathStr)
  deriving DecidableEq, Repr

/-- Extracts the filesystem path carried by `cand`. -/
def ResolvedRtShim.path : ResolvedRtShim → PathStr
  | .rtShimObj p => p
  | .rtShimSourceC p => p

/-- Returns `true` iff `cand` is a precompiled `.o` runtime shim. -/
def ResolvedRtShim.isObj : ResolvedRtShim → Bool
  | .rtShimObj _ => true
  | .rtShimSourceC _ => false

/-- Returns `true` iff `cands` already contains an entry with exact path `p`. -/
def candsContainsPath (cands : List ResolvedRtShim) (p : PathStr) : Bool :=
  cands.any (fun c => c.path == p)

theorem candsContainsPath_eq_true_iff (cands : List ResolvedRtShim) (p : PathStr) :
    candsContainsPath cands p = true ↔ p ∈ cands.map ResolvedRtShim.path := by
  unfold candsContainsPath
  simp only [List.any_eq_true, List.mem_map, beq_iff_eq]

/-- Appends `cand` to `cands` iff its path is non-empty and not already present. -/
def pushUniqueCand (cands : List ResolvedRtShim) (cand : ResolvedRtShim) : List ResolvedRtShim :=
  if cand.path.isEmpty || candsContainsPath cands cand.path then
    cands
  else
    cands ++ [cand]

/-- Appends a list of candidates in order via `pushUniqueCand`. -/
def pushUniqueCands (acc : List ResolvedRtShim) (items : List ResolvedRtShim) :
    List ResolvedRtShim :=
  items.foldl pushUniqueCand acc

/-- Ordered per-directory runtime shim candidates (exact match to `push_ancestor_rt_cands`):
    slots 0..2 are precompiled `.o` (`rt_shim.o`, `lib/zed/rt_shim.o`, `lib/rt_shim.o`),
    slots 3..7 are `.c` fallbacks (`share/zed/rt_shim.c` and source-tree locations). -/
def dirRtCands (cur : PathStr) : List ResolvedRtShim :=
  [ .rtShimObj (joinCleanPath cur (['r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])),
    .rtShimObj (joinCleanPath cur (['l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])),
    .rtShimObj (joinCleanPath cur (['l', 'i', 'b', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])),
    .rtShimSourceC (joinCleanPath cur (['s', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c'])),
    .rtShimSourceC (joinCleanPath cur (['z', 'e', 'd', '/', 's', 'e', 'l', 'f', 'h', 'o', 's', 't', '/', 's', 't', 'a', 'g', 'e', '1', '_', 'd', 'r', 'i', 'v', 'e', 'r', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c'])),
    .rtShimSourceC (joinCleanPath cur (['s', 'e', 'l', 'f', 'h', 'o', 's', 't', '/', 's', 't', 'a', 'g', 'e', '1', '_', 'd', 'r', 'i', 'v', 'e', 'r', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c'])),
    .rtShimSourceC (joinCleanPath cur (['s', 't', 'a', 'g', 'e', '1', '_', 'd', 'r', 'i', 'v', 'e', 'r', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c'])),
    .rtShimSourceC (joinCleanPath cur (['r', 't', '_', 's', 'h', 'i', 'm', '.', 'c'])) ]

/-- Bounded ancestor directory walk (at most `fuel` directories, stopping when `parent`
    is empty or reaches a filesystem root fixed point `par = cur`). -/
def ancestorDirs : Nat → PathStr → List PathStr
  | 0, _ => []
  | fuel + 1, cur =>
    let par := parentDirOfPath cur
    if par.isEmpty || par == cur then
      [cur]
    else
      cur :: ancestorDirs fuel par

/-- Appends ordered runtime shim candidates at `startDir` and up to `resMaxAncestors`
    parent directories. -/
def pushAncestorRtCands (acc0 : List ResolvedRtShim) (startDir : PathStr) :
    List ResolvedRtShim :=
  if startDir.isEmpty then
    acc0
  else
    (ancestorDirs resMaxAncestors (stripTrailingSeps startDir)).foldl
      (fun acc cur => pushUniqueCands acc (dirRtCands cur)) acc0

/-- Collects deduplicated, ordered runtime shim candidates starting from explicit overrides
    (`ZED_RT_SHIM_OBJ`, `ZED_RT_SHIM_C`), resolved executable directory (`/proc/self/exe`,
    `argv[0]`, `PATH`), input file parent directory, and working directory. -/
def collectRtShimCandidates
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    (exeExistsFn : PathStr → Bool) : List ResolvedRtShim :=
  let c0 : List ResolvedRtShim := []
  let c1 := if !envRtObj.isEmpty then pushUniqueCand c0 (.rtShimObj envRtObj) else c0
  let c2 := if !envRtC.isEmpty then pushUniqueCand c1 (.rtShimSourceC envRtC) else c1
  let exeDir := resolveExeDir argv0 procSelfExe pathEnv exeExistsFn
  let c3 := pushAncestorRtCands c2 exeDir
  let c4 := pushAncestorRtCands c3 (parentDirOfPath inPath)
  pushAncestorRtCands c4 (if !cwd.isEmpty then cwd else ['.'])

/-- Extracts ordered path strings from `cands` for diagnostic reporting. -/
def rtShimCandidatePaths (cands : List ResolvedRtShim) : List PathStr :=
  cands.map ResolvedRtShim.path

/-! --- Candidate Invariants: Prefix Monotonicity, Deduplication, Non-Emptiness, Ordering --- -/

/-- `pushUniqueCand` is strictly append-only (`cands` is always a prefix of the result). -/
theorem pushUniqueCand_prefix (cands : List ResolvedRtShim) (cand : ResolvedRtShim) :
    ∃ suf, pushUniqueCand cands cand = cands ++ suf := by
  unfold pushUniqueCand
  split
  · exact ⟨[], by simp⟩
  · exact ⟨[cand], rfl⟩

theorem pushUniqueCands_prefix (acc items : List ResolvedRtShim) :
    ∃ suf, pushUniqueCands acc items = acc ++ suf := by
  induction items generalizing acc with
  | nil => exact ⟨[], by simp [pushUniqueCands]⟩
  | cons x xs ih =>
    simp only [pushUniqueCands, List.foldl_cons]
    rcases pushUniqueCand_prefix acc x with ⟨s1, hs1⟩
    rw [hs1]
    rcases ih (acc ++ s1) with ⟨s2, hs2⟩
    unfold pushUniqueCands at hs2
    exact ⟨s1 ++ s2, by rw [hs2, List.append_assoc]⟩

theorem foldl_dirRtCands_prefix (acc : List ResolvedRtShim) (dirs : List PathStr) :
    ∃ suf, dirs.foldl (fun a cur => pushUniqueCands a (dirRtCands cur)) acc = acc ++ suf := by
  induction dirs generalizing acc with
  | nil => exact ⟨[], by simp⟩
  | cons d ds ih =>
    simp only [List.foldl_cons]
    rcases pushUniqueCands_prefix acc (dirRtCands d) with ⟨s1, hs1⟩
    rw [hs1]
    rcases ih (acc ++ s1) with ⟨s2, hs2⟩
    exact ⟨s1 ++ s2, by rw [hs2, List.append_assoc]⟩

/-- `pushAncestorRtCands` is strictly append-only: it never removes or reorders existing
    higher-precedence candidates in `acc0`. -/
theorem pushAncestorRtCands_append_only (acc0 : List ResolvedRtShim) (startDir : PathStr) :
    ∃ suf, pushAncestorRtCands acc0 startDir = acc0 ++ suf := by
  unfold pushAncestorRtCands
  split
  · exact ⟨[], by simp⟩
  · exact foldl_dirRtCands_prefix acc0 _

/-- Helper: `List.Nodup (xs ++ [a])` when `xs.Nodup` and `a ∉ xs`. -/
theorem nodup_append_singleton {α : Type} {xs : List α} {a : α}
    (hnd : xs.Nodup) (hnot : a ∉ xs) : (xs ++ [a]).Nodup := by
  induction xs with
  | nil => simp
  | cons x rest ih =>
    simp only [List.cons_append, List.nodup_cons] at hnd ⊢
    rcases hnd with ⟨hx_rest, hrest_nd⟩
    have hx_ne : x ≠ a := fun h => hnot (by simp [h])
    have ha_rest : a ∉ rest := fun h => hnot (List.mem_cons_of_mem x h)
    refine ⟨?_, ih hrest_nd ha_rest⟩
    intro hmem
    simp only [List.mem_append, List.mem_singleton] at hmem
    rcases hmem with hr | rfl
    · exact hx_rest hr
    · exact hx_ne rfl

/-- `pushUniqueCand` preserves strict path deduplication (`List.Nodup`). -/
theorem pushUniqueCand_preserves_nodup (cands : List ResolvedRtShim) (cand : ResolvedRtShim)
    (hnd : (rtShimCandidatePaths cands).Nodup) :
    (rtShimCandidatePaths (pushUniqueCand cands cand)).Nodup := by
  unfold pushUniqueCand
  split
  · exact hnd
  · rename_i hcond
    have hnot : cand.path ∉ cands.map ResolvedRtShim.path := by
      intro hmem
      have hc : candsContainsPath cands cand.path = true :=
        (candsContainsPath_eq_true_iff cands cand.path).mpr hmem
      simp [hc] at hcond
    unfold rtShimCandidatePaths at hnd ⊢
    rw [List.map_append, List.map_singleton]
    exact nodup_append_singleton hnd hnot

/-- `pushUniqueCand` preserves the non-empty path invariant. -/
theorem pushUniqueCand_preserves_nonempty (cands : List ResolvedRtShim) (cand : ResolvedRtShim)
    (hall : ∀ c ∈ cands, c.path ≠ []) :
    ∀ c ∈ pushUniqueCand cands cand, c.path ≠ [] := by
  unfold pushUniqueCand
  split
  · exact hall
  · rename_i hcond
    intro c hc
    simp only [List.mem_append, List.mem_singleton] at hc
    rcases hc with hmem | rfl
    · exact hall c hmem
    · intro hempty
      simp [hempty] at hcond

theorem pushUniqueCands_preserves_nodup (acc items : List ResolvedRtShim)
    (hnd : (rtShimCandidatePaths acc).Nodup) :
    (rtShimCandidatePaths (pushUniqueCands acc items)).Nodup := by
  induction items generalizing acc with
  | nil => exact hnd
  | cons x xs ih =>
    simp only [pushUniqueCands, List.foldl_cons]
    exact ih (pushUniqueCand acc x) (pushUniqueCand_preserves_nodup acc x hnd)

theorem pushUniqueCands_preserves_nonempty (acc items : List ResolvedRtShim)
    (hall : ∀ c ∈ acc, c.path ≠ []) :
    ∀ c ∈ pushUniqueCands acc items, c.path ≠ [] := by
  induction items generalizing acc with
  | nil => exact hall
  | cons x xs ih =>
    simp only [pushUniqueCands, List.foldl_cons]
    exact ih (pushUniqueCand acc x) (pushUniqueCand_preserves_nonempty acc x hall)

theorem foldl_dirRtCands_preserves_nodup (acc : List ResolvedRtShim) (dirs : List PathStr)
    (hnd : (rtShimCandidatePaths acc).Nodup) :
    (rtShimCandidatePaths
      (dirs.foldl (fun a cur => pushUniqueCands a (dirRtCands cur)) acc)).Nodup := by
  induction dirs generalizing acc with
  | nil => exact hnd
  | cons d ds ih =>
    simp only [List.foldl_cons]
    exact ih _ (pushUniqueCands_preserves_nodup acc (dirRtCands d) hnd)

theorem foldl_dirRtCands_preserves_nonempty (acc : List ResolvedRtShim) (dirs : List PathStr)
    (hall : ∀ c ∈ acc, c.path ≠ []) :
    ∀ c ∈ dirs.foldl (fun a cur => pushUniqueCands a (dirRtCands cur)) acc, c.path ≠ [] := by
  induction dirs generalizing acc with
  | nil => exact hall
  | cons d ds ih =>
    simp only [List.foldl_cons]
    exact ih _ (pushUniqueCands_preserves_nonempty acc (dirRtCands d) hall)

theorem pushAncestorRtCands_preserves_nodup (acc0 : List ResolvedRtShim) (startDir : PathStr)
    (hnd : (rtShimCandidatePaths acc0).Nodup) :
    (rtShimCandidatePaths (pushAncestorRtCands acc0 startDir)).Nodup := by
  unfold pushAncestorRtCands
  split
  · exact hnd
  · exact foldl_dirRtCands_preserves_nodup acc0 _ hnd

theorem pushAncestorRtCands_preserves_nonempty (acc0 : List ResolvedRtShim) (startDir : PathStr)
    (hall : ∀ c ∈ acc0, c.path ≠ []) :
    ∀ c ∈ pushAncestorRtCands acc0 startDir, c.path ≠ [] := by
  unfold pushAncestorRtCands
  split
  · exact hall
  · exact foldl_dirRtCands_preserves_nonempty acc0 _ hall

/-- Every collected candidate list has strictly deduplicated paths (no duplicate probes). -/
theorem collectRtShimCandidates_nodup
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    (exeExistsFn : PathStr → Bool) :
    (rtShimCandidatePaths
      (collectRtShimCandidates inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC exeExistsFn)).Nodup := by
  unfold collectRtShimCandidates
  dsimp only
  have h0 : (rtShimCandidatePaths []).Nodup := by simp [rtShimCandidatePaths]
  have h1 : (rtShimCandidatePaths
      (if !envRtObj.isEmpty then pushUniqueCand [] (.rtShimObj envRtObj) else [])).Nodup := by
    split
    · exact pushUniqueCand_preserves_nodup [] _ h0
    · exact h0
  have h2 : (rtShimCandidatePaths
      (if !envRtC.isEmpty then
        pushUniqueCand
          (if !envRtObj.isEmpty then pushUniqueCand [] (.rtShimObj envRtObj) else [])
          (.rtShimSourceC envRtC)
      else
        if !envRtObj.isEmpty then pushUniqueCand [] (.rtShimObj envRtObj) else [])).Nodup := by
    split
    · exact pushUniqueCand_preserves_nodup _ _ h1
    · exact h1
  exact pushAncestorRtCands_preserves_nodup _ _
    (pushAncestorRtCands_preserves_nodup _ _
      (pushAncestorRtCands_preserves_nodup _ _ h2))

/-- Every collected candidate has a non-empty path. -/
theorem collectRtShimCandidates_nonempty_paths
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    (exeExistsFn : PathStr → Bool) :
    ∀ c ∈ collectRtShimCandidates inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC exeExistsFn,
      c.path ≠ [] := by
  unfold collectRtShimCandidates
  dsimp only
  have h0 : ∀ c ∈ ([] : List ResolvedRtShim), c.path ≠ [] := fun _ h => nomatch h
  have h1 : ∀ c ∈ (if !envRtObj.isEmpty then pushUniqueCand [] (.rtShimObj envRtObj) else []),
      c.path ≠ [] := by
    split
    · exact pushUniqueCand_preserves_nonempty [] _ h0
    · exact h0
  have h2 : ∀ c ∈ (if !envRtC.isEmpty then
        pushUniqueCand
          (if !envRtObj.isEmpty then pushUniqueCand [] (.rtShimObj envRtObj) else [])
          (.rtShimSourceC envRtC)
      else
        if !envRtObj.isEmpty then pushUniqueCand [] (.rtShimObj envRtObj) else []),
      c.path ≠ [] := by
    split
    · exact pushUniqueCand_preserves_nonempty _ _ h1
    · exact h1
  exact pushAncestorRtCands_preserves_nonempty _ _
    (pushAncestorRtCands_preserves_nonempty _ _
      (pushAncestorRtCands_preserves_nonempty _ _ h2))

/-- Bounded termination of ancestor walk: `ancestorDirs` visits at most `fuel` directories. -/
theorem ancestorDirs_length_le_fuel (fuel : Nat) (cur : PathStr) :
    (ancestorDirs fuel cur).length ≤ fuel := by
  induction fuel generalizing cur with
  | zero => simp [ancestorDirs]
  | succ k ih =>
    unfold ancestorDirs
    dsimp only
    split
    · simp
    · simp only [List.length_cons]
      exact Nat.succ_le_succ (ih (parentDirOfPath cur))

/-- Determinism of `collectRtShimCandidates`. -/
theorem collectRtShimCandidates_deterministic
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    {f g : PathStr → Bool} (hfg : ∀ p, f p = g p) :
    collectRtShimCandidates inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC f =
      collectRtShimCandidates inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC g := by
  unfold collectRtShimCandidates
  rw [resolveExeDir_deterministic argv0 procSelfExe pathEnv hfg]

/-- Within any directory `cur`, `dirRtCands cur` has exact length 8, places all three
    precompiled `.o` candidates at indices 0..2, and all five `.c` fallbacks at indices 3..7. -/
theorem dirRtCands_obj_before_c (cur : PathStr) :
    (dirRtCands cur).length = 8 ∧
    (∀ (i : Nat) (hi : i < 3), ((dirRtCands cur)[i]'(by simp [dirRtCands]; omega)).isObj = true) ∧
    (∀ (j : Nat) (_hj : 3 ≤ j) (hj8 : j < 8),
      ((dirRtCands cur)[j]'(by simp [dirRtCands]; omega)).isObj = false) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro i hi
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
    | 2, _ => rfl
  · intro j hj hj8
    match j, hj, hj8 with
    | 3, _, _ => rfl
    | 4, _, _ => rfl
    | 5, _, _ => rfl
    | 6, _, _ => rfl
    | 7, _, _ => rfl

/-- Specifically, `lib/zed/rt_shim.o` is at index 1 and `share/zed/rt_shim.c` is at index 3
    (strictly later) in every directory's candidate list. -/
theorem dirRtCands_lib_zed_obj_before_share_zed_c (cur : PathStr) :
    (dirRtCands cur)[1]'(by simp [dirRtCands]) =
      .rtShimObj (joinCleanPath cur (['l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) ∧
    (dirRtCands cur)[3]'(by simp [dirRtCands]) =
      .rtShimSourceC (joinCleanPath cur (['s', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c'])) :=
  ⟨rfl, rfl⟩

/-- Explicit override precedence: when `envRtObj` is non-empty, `.rtShimObj envRtObj` is
    guaranteed to be the very first candidate in `collectRtShimCandidates`. -/
theorem collectRtShimCandidates_envRtObj_first
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    (exeExistsFn : PathStr → Bool)
    (hne : envRtObj.isEmpty = false) :
    ∃ rest,
      collectRtShimCandidates inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC exeExistsFn =
        .rtShimObj envRtObj :: rest := by
  unfold collectRtShimCandidates
  dsimp only
  have hc1 : (if !envRtObj.isEmpty then pushUniqueCand [] (.rtShimObj envRtObj) else []) =
      [.rtShimObj envRtObj] := by
    simp [hne, pushUniqueCand, candsContainsPath, ResolvedRtShim.path]
  rw [hc1]
  have ⟨s2, hs2⟩ : ∃ s2,
      (if !envRtC.isEmpty then pushUniqueCand [.rtShimObj envRtObj] (.rtShimSourceC envRtC)
       else [.rtShimObj envRtObj]) = [.rtShimObj envRtObj] ++ s2 := by
    split
    · exact pushUniqueCand_prefix [.rtShimObj envRtObj] (.rtShimSourceC envRtC)
    · exact ⟨[], by simp⟩
  rw [hs2]
  rcases pushAncestorRtCands_append_only ([.rtShimObj envRtObj] ++ s2)
    (resolveExeDir argv0 procSelfExe pathEnv exeExistsFn) with ⟨s3, hs3⟩
  rw [hs3]
  rcases pushAncestorRtCands_append_only (([.rtShimObj envRtObj] ++ s2) ++ s3)
    (parentDirOfPath inPath) with ⟨s4, hs4⟩
  rw [hs4]
  rcases pushAncestorRtCands_append_only ((([.rtShimObj envRtObj] ++ s2) ++ s3) ++ s4)
    (if !cwd.isEmpty then cwd else ['.']) with ⟨s5, hs5⟩
  rw [hs5]
  exact ⟨s2 ++ s3 ++ s4 ++ s5, by simp [List.append_assoc]⟩

/-- Tier precedence: all candidates collected from `envRtObj`, `envRtC`, and `exeDir`
    form an exact prefix of `collectRtShimCandidates` ahead of `inPath` and `cwd`. -/
theorem collectRtShimCandidates_exeDir_prefix
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    (exeExistsFn : PathStr → Bool) :
    let c0 : List ResolvedRtShim := []
    let c1 := if !envRtObj.isEmpty then pushUniqueCand c0 (.rtShimObj envRtObj) else c0
    let c2 := if !envRtC.isEmpty then pushUniqueCand c1 (.rtShimSourceC envRtC) else c1
    let exeDir := resolveExeDir argv0 procSelfExe pathEnv exeExistsFn
    let c3 := pushAncestorRtCands c2 exeDir
    ∃ suf,
      collectRtShimCandidates inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC exeExistsFn =
        c3 ++ suf := by
  unfold collectRtShimCandidates
  dsimp only
  generalize pushAncestorRtCands
    (if !envRtC.isEmpty then
      pushUniqueCand (if !envRtObj.isEmpty then pushUniqueCand [] (.rtShimObj envRtObj) else [])
        (.rtShimSourceC envRtC)
    else
      if !envRtObj.isEmpty then pushUniqueCand [] (.rtShimObj envRtObj) else [])
    (resolveExeDir argv0 procSelfExe pathEnv exeExistsFn) = c3
  rcases pushAncestorRtCands_append_only c3 (parentDirOfPath inPath) with ⟨s4, hs4⟩
  rw [hs4]
  rcases pushAncestorRtCands_append_only (c3 ++ s4)
    (if !cwd.isEmpty then cwd else ['.']) with ⟨s5, hs5⟩
  rw [hs5]
  exact ⟨s4 ++ s5, by simp [List.append_assoc]⟩

/-! ============================================================================
    SECTION 4: DETERMINISTIC FIRST-MATCH SEARCH (`findFirstRtShim`)
    ============================================================================ -/

/-- Selects the first existing runtime shim candidate from `cands` via `existsFn`. -/
def findFirstRtShim (cands : List ResolvedRtShim) (existsFn : PathStr → Bool) :
    Option ResolvedRtShim :=
  match cands with
  | [] => none
  | c :: cs => if existsFn c.path then some c else findFirstRtShim cs existsFn

/-- Determinism of `findFirstRtShim`. -/
theorem findFirstRtShim_deterministic (cands : List ResolvedRtShim)
    {f g : PathStr → Bool} (hfg : ∀ p, f p = g p) :
    findFirstRtShim cands f = findFirstRtShim cands g := by
  induction cands with
  | nil => rfl
  | cons c cs ih =>
    simp only [findFirstRtShim, hfg c.path, ih]

/-- Soundness: any candidate returned by `findFirstRtShim` belongs to `cands` and exists. -/
theorem findFirstRtShim_sound (cands : List ResolvedRtShim) (existsFn : PathStr → Bool)
    {hit : ResolvedRtShim} (h : findFirstRtShim cands existsFn = some hit) :
    hit ∈ cands ∧ existsFn hit.path = true := by
  induction cands with
  | nil => cases h
  | cons c cs ih =>
    simp only [findFirstRtShim] at h
    cases hc : existsFn c.path with
    | true =>
      rw [hc] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      exact ⟨List.mem_cons_self .., hc⟩
    | false =>
      rw [hc] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨hmem, hex⟩
      exact ⟨List.mem_cons_of_mem c hmem, hex⟩

/-- Minimal-index optimality: `findFirstRtShim` returns the strictly earliest existing
    candidate in `cands`; every candidate at a smaller index does NOT exist. -/
theorem findFirstRtShim_minimal_index (cands : List ResolvedRtShim) (existsFn : PathStr → Bool)
    {hit : ResolvedRtShim} (h : findFirstRtShim cands existsFn = some hit) :
    ∃ (i : Nat) (hi : i < cands.length),
      cands[i]'hi = hit ∧
      existsFn hit.path = true ∧
      ∀ (j : Nat) (hj : j < i), existsFn (cands[j]'(Nat.lt_trans hj hi)).path = false := by
  induction cands with
  | nil => cases h
  | cons c cs ih =>
    simp only [findFirstRtShim] at h
    cases hc : existsFn c.path with
    | true =>
      rw [hc] at h
      simp only [↓reduceIte, Option.some.injEq] at h
      subst h
      refine ⟨0, Nat.zero_lt_succ _, rfl, hc, ?_⟩
      intro j hj
      exact absurd hj (Nat.not_lt_zero j)
    | false =>
      rw [hc] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h
      rcases ih h with ⟨i, hi, hget, hex, hprev⟩
      refine ⟨i + 1, Nat.succ_lt_succ hi, hget, hex, ?_⟩
      intro j hj
      cases j with
      | zero => exact hc
      | succ k => exact hprev k (Nat.lt_of_succ_lt_succ hj)

/-- Completeness of `none`: `findFirstRtShim` returns `none` iff NO candidate in `cands`
    exists in the filesystem (zero false negatives). -/
theorem findFirstRtShim_none_iff_all_false (cands : List ResolvedRtShim)
    (existsFn : PathStr → Bool) :
    findFirstRtShim cands existsFn = none ↔ ∀ c ∈ cands, existsFn c.path = false := by
  induction cands with
  | nil => simp [findFirstRtShim]
  | cons c cs ih =>
    constructor
    · intro h x hx
      simp only [findFirstRtShim] at h
      cases hc : existsFn c.path with
      | true => rw [hc] at h; simp at h
      | false =>
        rw [hc] at h
        simp only [Bool.false_eq_true, ↓reduceIte] at h
        simp only [List.mem_cons] at hx
        rcases hx with rfl | hmem
        · exact hc
        · exact ih.mp h x hmem
    · intro hall
      have hc : existsFn c.path = false := hall c (List.mem_cons_self ..)
      simp only [findFirstRtShim, hc, Bool.false_eq_true, ↓reduceIte]
      exact ih.mpr (fun x hx => hall x (List.mem_cons_of_mem c hx))

/-- Prefix-override theorem: if a higher-precedence prefix `xs` contains an existing
    candidate, appending lower-precedence candidates `ys` never alters the result. -/
theorem findFirstRtShim_append_of_some (xs ys : List ResolvedRtShim) (existsFn : PathStr → Bool)
    {hit : ResolvedRtShim} (h : findFirstRtShim xs existsFn = some hit) :
    findFirstRtShim (xs ++ ys) existsFn = some hit := by
  induction xs with
  | nil => cases h
  | cons x rest ih =>
    simp only [findFirstRtShim, List.cons_append] at h ⊢
    cases hx : existsFn x.path with
    | true => rw [hx] at h; simpa using h
    | false =>
      rw [hx] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h

/-- Fallback-delegation theorem: if every candidate in prefix `xs` is absent,
    `findFirstRtShim (xs ++ ys)` equals `findFirstRtShim ys`. -/
theorem findFirstRtShim_append_of_none (xs ys : List ResolvedRtShim) (existsFn : PathStr → Bool)
    (h : findFirstRtShim xs existsFn = none) :
    findFirstRtShim (xs ++ ys) existsFn = findFirstRtShim ys existsFn := by
  induction xs with
  | nil => rfl
  | cons x rest ih =>
    simp only [findFirstRtShim, List.cons_append] at h ⊢
    cases hx : existsFn x.path with
    | true => rw [hx] at h; simp at h
    | false =>
      rw [hx] at h
      simp only [Bool.false_eq_true, ↓reduceIte] at h ⊢
      exact ih h

/-- Within a directory `cur`, when `rt_shim.o` is absent and `lib/zed/rt_shim.o` exists,
    `lib/zed/rt_shim.o` is selected ahead of `share/zed/rt_shim.c` even when both exist. -/
theorem findFirstRtShim_lib_zed_obj_beats_share_zed_c (cur : PathStr)
    (existsFn : PathStr → Bool)
    (h0 : existsFn (joinCleanPath cur (['r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) = false)
    (h1 : existsFn (joinCleanPath cur (['l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) = true) :
    findFirstRtShim (dirRtCands cur) existsFn =
      some (.rtShimObj (joinCleanPath cur (['l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']))) := by
  simp [dirRtCands, findFirstRtShim, ResolvedRtShim.path, h0, h1]

/-- Within a directory `cur`, when all three `.o` slots are absent and `share/zed/rt_shim.c`
    exists, `findFirstRtShim` cleanly falls back to `.rtShimSourceC (cur/share/zed/rt_shim.c)`. -/
theorem findFirstRtShim_share_zed_c_fallback (cur : PathStr)
    (existsFn : PathStr → Bool)
    (h0 : existsFn (joinCleanPath cur (['r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) = false)
    (h1 : existsFn (joinCleanPath cur (['l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) = false)
    (h2 : existsFn (joinCleanPath cur (['l', 'i', 'b', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) = false)
    (h3 : existsFn (joinCleanPath cur (['s', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c'])) = true) :
    findFirstRtShim (dirRtCands cur) existsFn =
      some (.rtShimSourceC (joinCleanPath cur (['s', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c']))) := by
  simp [dirRtCands, findFirstRtShim, ResolvedRtShim.path, h0, h1, h2, h3]

/-! ============================================================================
    SECTION 5: COMPLETE FAIL-CLOSED DIAGNOSTIC REPORTING
               (`formatMissingRtShimError`)
    ============================================================================ -/

/-- Exact Issue #18 diagnostic header prefix. -/
def diagHeaderPrefix : PathStr :=
  ['e', 'r', 'r', 'o', 'r', ':', ' ', 'm', 'i', 's', 's', 'i', 'n', 'g', ' ', 'Z', 'e', 'd', ' ', 'r', 'u', 'n', 't', 'i', 'm', 'e', ' ', 's', 'h', 'i', 'm', ' ', '(', '`', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o', '`', ' ', 'o', 'r', ' ', '`', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c', '`', ')', ';', ' ']

/-- Exact Issue #18 empty-search notice. -/
def diagEmptySearchedBody : PathStr :=
  ['s', 'e', 'a', 'r', 'c', 'h', 'e', 'd', ':', ' ', '(', 'n', 'o', 'n', 'e', ' ', '—', ' ', 'e', 'x', 'e', 'c', 'u', 't', 'a', 'b', 'l', 'e', ' ', 'd', 'i', 'r', 'e', 'c', 't', 'o', 'r', 'y', ' ', 'c', 'o', 'u', 'l', 'd', ' ', 'n', 'o', 't', ' ', 'b', 'e', ' ', 'r', 'e', 's', 'o', 'l', 'v', 'e', 'd', ' ', 'f', 'r', 'o', 'm', ' ', '`', '/', 'p', 'r', 'o', 'c', '/', 's', 'e', 'l', 'f', '/', 'e', 'x', 'e', '`', ',', ' ', '`', 'a', 'r', 'g', 'v', '[', '0', ']', '`', ',', ' ', 'o', 'r', ' ', '`', 'P', 'A', 'T', 'H', '`', ')', '\n']

/-- Exact Issue #18 non-empty search header. -/
def diagNonEmptySearchedHeader : PathStr :=
  ['s', 'e', 'a', 'r', 'c', 'h', 'e', 'd', ':', '\n']

/-- Exact Issue #18 remediation hint footer. -/
def diagHintFooter : PathStr :=
  ['h', 'i', 'n', 't', ':', ' ', 'r', 'e', 'i', 'n', 's', 't', 'a', 'l', 'l', ' ', 't', 'h', 'e', ' ', 'f', 'u', 'l', 'l', ' ', 'Z', 'e', 'd', ' ', 'r', 'e', 'l', 'e', 'a', 's', 'e', ' ', 'a', 'r', 'c', 'h', 'i', 'v', 'e', ' ', '(', 'k', 'e', 'e', 'p', 'i', 'n', 'g', ' ', '`', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c', '`', ',', ' ', '`', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o', '`', ',', ' ', 'a', 'n', 'd', ' ', '`', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c', '`', ' ', 't', 'o', 'g', 'e', 't', 'h', 'e', 'r', ')', ' ', 'o', 'r', ' ', 's', 'e', 't', ' ', '`', 'Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'O', 'B', 'J', '`', ' ', '/', ' ', '`', 'Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'C', '`']

/-- Renders a single searched-path bullet line (`"  - " ++ p ++ "\n"`). -/
def renderSearchedBullet (p : PathStr) : PathStr :=
  [' ', ' ', '-', ' '] ++ p ++ ['\n']

/-- Renders all searched-path bullet lines in exact search order. -/
def renderSearchedBullets : List PathStr → PathStr
  | [] => []
  | p :: ps => renderSearchedBullet p ++ renderSearchedBullets ps

/-- Formats the Issue #18 missing-runtime diagnostic (exact match to
    `format_missing_rt_shim_error` in `rt_shim_path_resolve.zed`). -/
def formatMissingRtShimError (searched : List PathStr) : PathStr :=
  if searched.isEmpty then
    diagHeaderPrefix ++ diagEmptySearchedBody ++ diagHintFooter
  else
    diagHeaderPrefix ++ diagNonEmptySearchedHeader ++ renderSearchedBullets searched ++ diagHintFooter

/-- Helper: `lib/zed/rt_shim.o` is a verbatim infix of `diagHeaderPrefix`. -/
theorem diagHeaderPrefix_has_lib_zed_obj :
    IsInfix (['l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']) diagHeaderPrefix :=
  ⟨['e', 'r', 'r', 'o', 'r', ':', ' ', 'm', 'i', 's', 's', 'i', 'n', 'g', ' ', 'Z', 'e', 'd', ' ', 'r', 'u', 'n', 't', 'i', 'm', 'e', ' ', 's', 'h', 'i', 'm', ' ', '(', '`'],
   ['`', ' ', 'o', 'r', ' ', '`', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c', '`', ')', ';', ' '],
   rfl⟩

/-- Helper: `share/zed/rt_shim.c` is a verbatim infix of `diagHeaderPrefix`. -/
theorem diagHeaderPrefix_has_share_zed_c :
    IsInfix (['s', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c']) diagHeaderPrefix :=
  ⟨['e', 'r', 'r', 'o', 'r', ':', ' ', 'm', 'i', 's', 's', 'i', 'n', 'g', ' ', 'Z', 'e', 'd', ' ', 'r', 'u', 'n', 't', 'i', 'm', 'e', ' ', 's', 'h', 'i', 'm', ' ', '(', '`', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o', '`', ' ', 'o', 'r', ' ', '`'],
   ['`', ')', ';', ' '],
   rfl⟩

/-- Helper: `ZED_RT_SHIM_OBJ` is a verbatim infix of `diagHintFooter`. -/
theorem diagHintFooter_has_env_obj :
    IsInfix (['Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'O', 'B', 'J']) diagHintFooter :=
  ⟨['h', 'i', 'n', 't', ':', ' ', 'r', 'e', 'i', 'n', 's', 't', 'a', 'l', 'l', ' ', 't', 'h', 'e', ' ', 'f', 'u', 'l', 'l', ' ', 'Z', 'e', 'd', ' ', 'r', 'e', 'l', 'e', 'a', 's', 'e', ' ', 'a', 'r', 'c', 'h', 'i', 'v', 'e', ' ', '(', 'k', 'e', 'e', 'p', 'i', 'n', 'g', ' ', '`', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c', '`', ',', ' ', '`', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o', '`', ',', ' ', 'a', 'n', 'd', ' ', '`', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c', '`', ' ', 't', 'o', 'g', 'e', 't', 'h', 'e', 'r', ')', ' ', 'o', 'r', ' ', 's', 'e', 't', ' ', '`'],
   ['`', ' ', '/', ' ', '`', 'Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'C', '`'],
   rfl⟩

/-- Helper: `ZED_RT_SHIM_C` is a verbatim infix of `diagHintFooter`. -/
theorem diagHintFooter_has_env_c :
    IsInfix (['Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'C']) diagHintFooter :=
  ⟨['h', 'i', 'n', 't', ':', ' ', 'r', 'e', 'i', 'n', 's', 't', 'a', 'l', 'l', ' ', 't', 'h', 'e', ' ', 'f', 'u', 'l', 'l', ' ', 'Z', 'e', 'd', ' ', 'r', 'e', 'l', 'e', 'a', 's', 'e', ' ', 'a', 'r', 'c', 'h', 'i', 'v', 'e', ' ', '(', 'k', 'e', 'e', 'p', 'i', 'n', 'g', ' ', '`', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c', '`', ',', ' ', '`', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o', '`', ',', ' ', 'a', 'n', 'd', ' ', '`', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c', '`', ' ', 't', 'o', 'g', 'e', 't', 'h', 'e', 'r', ')', ' ', 'o', 'r', ' ', 's', 'e', 't', ' ', '`', 'Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'O', 'B', 'J', '`', ' ', '/', ' ', '`'],
   ['`'],
   rfl⟩

/-- Every diagnostic explicitly names `lib/zed/rt_shim.o` regardless of `searched`. -/
theorem diag_always_names_lib_zed_obj (searched : List PathStr) :
    IsInfix (['l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']) (formatMissingRtShimError searched) := by
  unfold formatMissingRtShimError
  split
  · rw [List.append_assoc]
    exact isInfix_append_left _ diagHeaderPrefix_has_lib_zed_obj
  · rw [List.append_assoc, List.append_assoc]
    exact isInfix_append_left _ diagHeaderPrefix_has_lib_zed_obj

/-- Every diagnostic explicitly names `share/zed/rt_shim.c` regardless of `searched`. -/
theorem diag_always_names_share_zed_c (searched : List PathStr) :
    IsInfix (['s', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c']) (formatMissingRtShimError searched) := by
  unfold formatMissingRtShimError
  split
  · rw [List.append_assoc]
    exact isInfix_append_left _ diagHeaderPrefix_has_share_zed_c
  · rw [List.append_assoc, List.append_assoc]
    exact isInfix_append_left _ diagHeaderPrefix_has_share_zed_c

/-- Every diagnostic explicitly names both `ZED_RT_SHIM_OBJ` and `ZED_RT_SHIM_C`. -/
theorem diag_always_names_env_overrides (searched : List PathStr) :
    IsInfix (['Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'O', 'B', 'J']) (formatMissingRtShimError searched) ∧
    IsInfix (['Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'C']) (formatMissingRtShimError searched) := by
  unfold formatMissingRtShimError
  split
  · exact ⟨isInfix_append_right _ diagHintFooter_has_env_obj,
           isInfix_append_right _ diagHintFooter_has_env_c⟩
  · exact ⟨isInfix_append_right _ diagHintFooter_has_env_obj,
           isInfix_append_right _ diagHintFooter_has_env_c⟩

/-- When `searched = []`, the diagnostic explicitly names `/proc/self/exe`, `argv[0]`, and `PATH`. -/
theorem diag_empty_names_proc_argv0_path :
    IsInfix (['/', 'p', 'r', 'o', 'c', '/', 's', 'e', 'l', 'f', '/', 'e', 'x', 'e']) (formatMissingRtShimError []) ∧
    IsInfix (['a', 'r', 'g', 'v', '[', '0', ']']) (formatMissingRtShimError []) ∧
    IsInfix (['P', 'A', 'T', 'H']) (formatMissingRtShimError []) := by
  have hproc : IsInfix (['/', 'p', 'r', 'o', 'c', '/', 's', 'e', 'l', 'f', '/', 'e', 'x', 'e']) diagEmptySearchedBody :=
    ⟨['s', 'e', 'a', 'r', 'c', 'h', 'e', 'd', ':', ' ', '(', 'n', 'o', 'n', 'e', ' ', '—', ' ', 'e', 'x', 'e', 'c', 'u', 't', 'a', 'b', 'l', 'e', ' ', 'd', 'i', 'r', 'e', 'c', 't', 'o', 'r', 'y', ' ', 'c', 'o', 'u', 'l', 'd', ' ', 'n', 'o', 't', ' ', 'b', 'e', ' ', 'r', 'e', 's', 'o', 'l', 'v', 'e', 'd', ' ', 'f', 'r', 'o', 'm', ' ', '`'],
     ['`', ',', ' ', '`', 'a', 'r', 'g', 'v', '[', '0', ']', '`', ',', ' ', 'o', 'r', ' ', '`', 'P', 'A', 'T', 'H', '`', ')', '\n'],
     rfl⟩
  have hargv : IsInfix (['a', 'r', 'g', 'v', '[', '0', ']']) diagEmptySearchedBody :=
    ⟨['s', 'e', 'a', 'r', 'c', 'h', 'e', 'd', ':', ' ', '(', 'n', 'o', 'n', 'e', ' ', '—', ' ', 'e', 'x', 'e', 'c', 'u', 't', 'a', 'b', 'l', 'e', ' ', 'd', 'i', 'r', 'e', 'c', 't', 'o', 'r', 'y', ' ', 'c', 'o', 'u', 'l', 'd', ' ', 'n', 'o', 't', ' ', 'b', 'e', ' ', 'r', 'e', 's', 'o', 'l', 'v', 'e', 'd', ' ', 'f', 'r', 'o', 'm', ' ', '`', '/', 'p', 'r', 'o', 'c', '/', 's', 'e', 'l', 'f', '/', 'e', 'x', 'e', '`', ',', ' ', '`'],
     ['`', ',', ' ', 'o', 'r', ' ', '`', 'P', 'A', 'T', 'H', '`', ')', '\n'],
     rfl⟩
  have hpath : IsInfix (['P', 'A', 'T', 'H']) diagEmptySearchedBody :=
    ⟨['s', 'e', 'a', 'r', 'c', 'h', 'e', 'd', ':', ' ', '(', 'n', 'o', 'n', 'e', ' ', '—', ' ', 'e', 'x', 'e', 'c', 'u', 't', 'a', 'b', 'l', 'e', ' ', 'd', 'i', 'r', 'e', 'c', 't', 'o', 'r', 'y', ' ', 'c', 'o', 'u', 'l', 'd', ' ', 'n', 'o', 't', ' ', 'b', 'e', ' ', 'r', 'e', 's', 'o', 'l', 'v', 'e', 'd', ' ', 'f', 'r', 'o', 'm', ' ', '`', '/', 'p', 'r', 'o', 'c', '/', 's', 'e', 'l', 'f', '/', 'e', 'x', 'e', '`', ',', ' ', '`', 'a', 'r', 'g', 'v', '[', '0', ']', '`', ',', ' ', 'o', 'r', ' ', '`'],
     ['`', ')', '\n'],
     rfl⟩
  unfold formatMissingRtShimError
  simp only [List.isEmpty_nil, ↓reduceIte]
  exact ⟨isInfix_append_left _ (isInfix_append_right _ hproc),
         isInfix_append_left _ (isInfix_append_right _ hargv),
         isInfix_append_left _ (isInfix_append_right _ hpath)⟩

/-- Bullet list completeness: every path `p ∈ searched` appears as its exact bullet line
    `"  - " ++ p ++ "\n"` in `renderSearchedBullets searched`. -/
theorem renderSearchedBullets_contains_every_bullet (searched : List PathStr) :
    ∀ p ∈ searched, IsInfix (renderSearchedBullet p) (renderSearchedBullets searched) := by
  induction searched with
  | nil => intro _ hp; cases hp
  | cons x xs ih =>
    intro p hp
    simp only [List.mem_cons] at hp
    simp only [renderSearchedBullets]
    rcases hp with rfl | htail
    · exact isInfix_append_left _ (isInfix_self _)
    · exact isInfix_append_right _ (ih p htail)

/-- Complete diagnostic reporting: for EVERY searched path `p ∈ searched`, both its bullet
    line `"  - " ++ p ++ "\n"` AND the raw path `p` appear verbatim in
    `formatMissingRtShimError searched`. -/
theorem diag_complete_every_searched_path (searched : List PathStr) :
    ∀ p ∈ searched,
      IsInfix (renderSearchedBullet p) (formatMissingRtShimError searched) ∧
      IsInfix p (formatMissingRtShimError searched) := by
  intro p hp
  have hne : searched.isEmpty = false := by
    cases searched with
    | nil => cases hp
    | cons _ _ => rfl
  have hbullet : IsInfix (renderSearchedBullet p) (renderSearchedBullets searched) :=
    renderSearchedBullets_contains_every_bullet searched p hp
  have hfull : IsInfix (renderSearchedBullet p) (formatMissingRtShimError searched) := by
    unfold formatMissingRtShimError
    simp only [hne, Bool.false_eq_true, ↓reduceIte]
    exact isInfix_append_left _ (isInfix_append_right _ hbullet)
  have hp_in_bullet : IsInfix p (renderSearchedBullet p) :=
    isInfix_middle ([' ', ' ', '-', ' ']) p (['\n'])
  exact ⟨hfull, isInfix_trans hp_in_bullet hfull⟩

/-- Exact order preservation: `renderSearchedBullets` decomposes along any index split
    `searched = pre ++ [p] ++ suf`, proving every searched path appears in exact search order. -/
theorem renderSearchedBullets_append (xs ys : List PathStr) :
    renderSearchedBullets (xs ++ ys) =
      renderSearchedBullets xs ++ renderSearchedBullets ys := by
  induction xs with
  | nil => simp [renderSearchedBullets]
  | cons x rest ih =>
    simp [renderSearchedBullets, ih, List.append_assoc]

theorem diag_preserves_exact_search_order (pre suf : List PathStr) (p : PathStr) :
    formatMissingRtShimError (pre ++ p :: suf) =
      (diagHeaderPrefix ++ diagNonEmptySearchedHeader ++ renderSearchedBullets pre) ++
        renderSearchedBullet p ++
      (renderSearchedBullets suf ++ diagHintFooter) := by
  have hne : (pre ++ p :: suf).isEmpty = false := by
    cases pre <;> rfl
  unfold formatMissingRtShimError
  simp only [hne, Bool.false_eq_true, ↓reduceIte, renderSearchedBullets_append,
             renderSearchedBullets, List.append_assoc]

/-! ============================================================================
    SECTION 6: END-TO-END RESOLVER WITH DIAGNOSTICS & MASTER THEOREMS
    ============================================================================ -/

/-- Outcome of `resolveRtShimWithDiagnostics`. -/
inductive ResolveOutcome where
  | ok (shim : ResolvedRtShim)
  | err (diagnostic : PathStr)
  deriving DecidableEq, Repr

/-- End-to-end runtime shim resolution with fail-closed diagnostics (exact match to
    `resolve_rt_shim_with_diagnostics` in `rt_shim_path_resolve.zed`). -/
def resolveRtShimWithDiagnostics
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    (existsFn : PathStr → Bool) : ResolveOutcome :=
  let cands := collectRtShimCandidates
    inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn
  match findFirstRtShim cands existsFn with
  | some hit => .ok hit
  | none => .err (formatMissingRtShimError (rtShimCandidatePaths cands))

/-- Master Theorem 1 (End-to-End Determinism): identical inputs and extensionally equal
    filesystem predicates produce the exact same `ResolveOutcome`. -/
theorem resolveRtShim_deterministic
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    {f g : PathStr → Bool} (hfg : ∀ p, f p = g p) :
    resolveRtShimWithDiagnostics inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC f =
      resolveRtShimWithDiagnostics inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC g := by
  unfold resolveRtShimWithDiagnostics
  dsimp only
  rw [collectRtShimCandidates_deterministic inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC hfg]
  rw [findFirstRtShim_deterministic _ hfg]

/-- Master Theorem 2 (Success Soundness & Strict Earliest-Match Precedence):
    whenever `resolveRtShimWithDiagnostics` returns `.ok hit`, `hit` exists in the
    filesystem, appears at a unique index `i` in the deduplicated candidate list, and
    every higher-precedence candidate at index `j < i` does not exist. -/
theorem resolveRtShim_ok_sound_and_minimal
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    (existsFn : PathStr → Bool) {hit : ResolvedRtShim}
    (hok : resolveRtShimWithDiagnostics
      inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn = .ok hit) :
    let cands := collectRtShimCandidates
      inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn
    (rtShimCandidatePaths cands).Nodup ∧
    ∃ (i : Nat) (hi : i < cands.length),
      cands[i]'hi = hit ∧
      existsFn hit.path = true ∧
      ∀ (j : Nat) (hj : j < i), existsFn (cands[j]'(Nat.lt_trans hj hi)).path = false := by
  unfold resolveRtShimWithDiagnostics at hok
  dsimp only at hok
  have hnd := collectRtShimCandidates_nodup
    inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn
  generalize collectRtShimCandidates
    inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn = cands at hok hnd ⊢
  cases hf : findFirstRtShim cands existsFn with
  | none => rw [hf] at hok; cases hok
  | some h =>
    rw [hf] at hok
    cases hok
    exact ⟨hnd, findFirstRtShim_minimal_index cands existsFn hf⟩

/-- Master Theorem 3 (Fail-Closed Completeness & Complete Diagnostic Reporting):
    whenever `resolveRtShimWithDiagnostics` returns `.err diag`:
    1. Every candidate in `collectRtShimCandidates` does NOT exist (zero false negatives),
    2. `diag` names `lib/zed/rt_shim.o`, `share/zed/rt_shim.c`, `ZED_RT_SHIM_OBJ`,
       and `ZED_RT_SHIM_C`,
    3. Every single searched candidate path appears verbatim as a bullet line in `diag`. -/
theorem resolveRtShim_err_fail_closed_and_complete
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    (existsFn : PathStr → Bool) {diag : PathStr}
    (herr : resolveRtShimWithDiagnostics
      inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn = .err diag) :
    let cands := collectRtShimCandidates
      inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn
    (∀ c ∈ cands, existsFn c.path = false) ∧
    IsInfix (['l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']) diag ∧
    IsInfix (['s', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c']) diag ∧
    IsInfix (['Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'O', 'B', 'J']) diag ∧
    IsInfix (['Z', 'E', 'D', '_', 'R', 'T', '_', 'S', 'H', 'I', 'M', '_', 'C']) diag ∧
    (∀ c ∈ cands, IsInfix (renderSearchedBullet c.path) diag ∧ IsInfix c.path diag) := by
  unfold resolveRtShimWithDiagnostics at herr
  dsimp only at herr
  generalize collectRtShimCandidates
    inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn = cands at herr ⊢
  cases hf : findFirstRtShim cands existsFn with
  | some h => rw [hf] at herr; cases herr
  | none =>
    rw [hf] at herr
    cases herr
    refine ⟨(findFirstRtShim_none_iff_all_false cands existsFn).mp hf,
            diag_always_names_lib_zed_obj _,
            diag_always_names_share_zed_c _,
            (diag_always_names_env_overrides _).1,
            (diag_always_names_env_overrides _).2,
            ?_⟩
    intro c hc
    exact diag_complete_every_searched_path (rtShimCandidatePaths cands) c.path
      (List.mem_map.mpr ⟨c, hc, rfl⟩)

/-- Master Theorem 4 (No Silent Failure): every invocation either resolves an existing
    runtime shim at minimal precedence index, OR returns a complete fail-closed diagnostic. -/
theorem resolveRtShim_total_trichotomy
    (inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC : PathStr)
    (existsFn : PathStr → Bool) :
    (∃ hit,
      resolveRtShimWithDiagnostics
        inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn = .ok hit ∧
      existsFn hit.path = true) ∨
    (∃ diag,
      resolveRtShimWithDiagnostics
        inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn = .err diag ∧
      IsInfix (['l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']) diag ∧
      IsInfix (['s', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c']) diag ∧
      ∀ c ∈ collectRtShimCandidates
          inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn,
        existsFn c.path = false ∧ IsInfix c.path diag) := by
  cases hout : resolveRtShimWithDiagnostics
      inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC existsFn with
  | ok hit =>
    left
    have ⟨_, _, _, _, hex, _⟩ :=
      resolveRtShim_ok_sound_and_minimal inPath cwd argv0 procSelfExe pathEnv envRtObj envRtC
        existsFn hout
    exact ⟨hit, rfl, hex⟩
  | err diag =>
    right
    have ⟨hall, hobj, hc, _, _, hdiag⟩ :=
      resolveRtShim_err_fail_closed_and_complete inPath cwd argv0 procSelfExe pathEnv envRtObj
        envRtC existsFn hout
    exact ⟨diag, rfl, hobj, hc, fun c hmem => ⟨hall c hmem, (hdiag c hmem).2⟩⟩

/-! ============================================================================
    SECTION 7: EXECUTABLE CONCRETE WITNESSES (ISSUE #18 REGRESSION SUITE)
    ============================================================================ -/

section ConcreteWitnesses

set_option maxRecDepth 8192

/-- Witness 1: Bare `argv0 = "zedc"` with `/proc/self/exe = "/opt/zedpl/bin/zedc"` prefers
    prebuilt `/opt/zedpl/lib/zed/rt_shim.o` over `/opt/zedpl/share/zed/rt_shim.c`. -/
theorem witness_tarball_proc_self_exe_prefers_obj :
    resolveRtShimWithDiagnostics
      (['o', 'n', 'e', '.', 'z', 'e', 'd'])
      (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k'])
      (['z', 'e', 'd', 'c'])
      (['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c'])
      (['/', 'u', 's', 'r', '/', 'b', 'i', 'n'])
      []
      []
      (fun p => p == ['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'] ||
                p == ['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c']) =
    .ok (.rtShimObj (['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) := rfl

/-- Witness 2: Same tarball layout when `lib/zed/rt_shim.o` is absent cleanly falls back to
    `/opt/zedpl/share/zed/rt_shim.c`. -/
theorem witness_tarball_proc_self_exe_c_fallback :
    resolveRtShimWithDiagnostics
      (['o', 'n', 'e', '.', 'z', 'e', 'd'])
      (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k'])
      (['z', 'e', 'd', 'c'])
      (['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c'])
      (['/', 'u', 's', 'r', '/', 'b', 'i', 'n'])
      []
      []
      (fun p => p == ['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c']) =
    .ok (.rtShimSourceC (['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c'])) := rfl

/-- Witness 3: Unresolved literal `"/proc/self/exe"` is rejected and falls back to `PATH`,
    resolving `/opt/clean_tarball/lib/zed/rt_shim.o`. -/
theorem witness_literal_proc_self_exe_falls_back_to_path :
    resolveRtShimWithDiagnostics
      (['o', 'n', 'e', '.', 'z', 'e', 'd'])
      (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k'])
      (['z', 'e', 'd', 'c'])
      (['/', 'p', 'r', 'o', 'c', '/', 's', 'e', 'l', 'f', '/', 'e', 'x', 'e'])
      (['/', 'u', 's', 'r', '/', 'l', 'o', 'c', 'a', 'l', '/', 'b', 'i', 'n', ':', '/', 'o', 'p', 't', '/', 'c', 'l', 'e', 'a', 'n', '_', 't', 'a', 'r', 'b', 'a', 'l', 'l', '/', 'b', 'i', 'n', ':', '/', 'u', 's', 'r', '/', 'b', 'i', 'n'])
      []
      []
      (fun p => p == ['/', 'o', 'p', 't', '/', 'c', 'l', 'e', 'a', 'n', '_', 't', 'a', 'r', 'b', 'a', 'l', 'l', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c'] ||
                p == ['/', 'o', 'p', 't', '/', 'c', 'l', 'e', 'a', 'n', '_', 't', 'a', 'r', 'b', 'a', 'l', 'l', '/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']) =
    .ok (.rtShimObj (['/', 'o', 'p', 't', '/', 'c', 'l', 'e', 'a', 'n', '_', 't', 'a', 'r', 'b', 'a', 'l', 'l', '/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) := rfl

/-- Witness 4: Windows `PATH` (`;`-delimited) with bare `zedc` finds `C:\zedpl\bin/zedc.exe`
    and resolves `C:\zedpl/lib/zed/rt_shim.o`. -/
theorem witness_windows_path_exe_fallback :
    resolveRtShimWithDiagnostics
      (['o', 'n', 'e', '.', 'z', 'e', 'd'])
      (['C', ':', '\\', 'w', 'o', 'r', 'k'])
      (['z', 'e', 'd', 'c'])
      []
      (['C', ':', '\\', 'W', 'i', 'n', 'd', 'o', 'w', 's', '\\', 'S', 'y', 's', 't', 'e', 'm', '3', '2', ';', 'C', ':', '\\', 'z', 'e', 'd', 'p', 'l', '\\', 'b', 'i', 'n'])
      []
      []
      (fun p => p == ['C', ':', '\\', 'z', 'e', 'd', 'p', 'l', '\\', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c', '.', 'e', 'x', 'e'] ||
                p == ['C', ':', '\\', 'z', 'e', 'd', 'p', 'l', '/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']) =
    .ok (.rtShimObj (['C', ':', '\\', 'z', 'e', 'd', 'p', 'l', '/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) := rfl

/-- Witness 5: Explicit `ZED_RT_SHIM_OBJ` override takes precedence over `/proc/self/exe`
    and `PATH` candidates. -/
theorem witness_env_override_beats_exe_dir :
    resolveRtShimWithDiagnostics
      (['o', 'n', 'e', '.', 'z', 'e', 'd'])
      (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k'])
      (['z', 'e', 'd', 'c'])
      (['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c'])
      (['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 'b', 'i', 'n'])
      (['/', 'c', 'u', 's', 't', 'o', 'm', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])
      []
      (fun p => p == ['/', 'c', 'u', 's', 't', 'o', 'm', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'] ||
                p == ['/', 'o', 'p', 't', '/', 'z', 'e', 'd', 'p', 'l', '/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']) =
    .ok (.rtShimObj (['/', 'c', 'u', 's', 't', 'o', 'm', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o'])) := rfl

/-- Witness 6: Stripped tarball missing both `lib/zed/rt_shim.o` and `share/zed/rt_shim.c`
    fails closed and includes BOTH `/tmp/broken/lib/zed/rt_shim.o` and
    `/tmp/broken/share/zed/rt_shim.c` in the diagnostic output. -/
theorem witness_stripped_tarball_fail_closed_complete :
    ∃ diag,
      resolveRtShimWithDiagnostics
        (['o', 'n', 'e', '.', 'z', 'e', 'd'])
        (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k'])
        (['z', 'e', 'd', 'c'])
        (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c'])
        []
        []
        []
        (fun _ => false) = .err diag ∧
      IsInfix (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']) diag ∧
      IsInfix (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c']) diag := by
  have herr :
      resolveRtShimWithDiagnostics
        (['o', 'n', 'e', '.', 'z', 'e', 'd']) (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k']) (['z', 'e', 'd', 'c'])
        (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c']) [] [] [] (fun _ => false) =
      .err (formatMissingRtShimError
        (rtShimCandidatePaths
          (collectRtShimCandidates
            (['o', 'n', 'e', '.', 'z', 'e', 'd']) (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k']) (['z', 'e', 'd', 'c'])
            (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c']) [] [] [] (fun _ => false)))) := rfl
  have ⟨_, _, _, _, _, hdiag⟩ :=
    resolveRtShim_err_fail_closed_and_complete
      (['o', 'n', 'e', '.', 'z', 'e', 'd']) (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k']) (['z', 'e', 'd', 'c'])
      (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c']) [] [] [] (fun _ => false) herr
  have hmem_obj :
      .rtShimObj (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'o']) ∈
        collectRtShimCandidates
          (['o', 'n', 'e', '.', 'z', 'e', 'd']) (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k']) (['z', 'e', 'd', 'c'])
          (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c']) [] [] [] (fun _ => false) := by
    decide
  have hmem_c :
      .rtShimSourceC (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 's', 'h', 'a', 'r', 'e', '/', 'z', 'e', 'd', '/', 'r', 't', '_', 's', 'h', 'i', 'm', '.', 'c']) ∈
        collectRtShimCandidates
          (['o', 'n', 'e', '.', 'z', 'e', 'd']) (['/', 't', 'm', 'p', '/', 'w', 'o', 'r', 'k']) (['z', 'e', 'd', 'c'])
          (['/', 't', 'm', 'p', '/', 'b', 'r', 'o', 'k', 'e', 'n', '/', 'b', 'i', 'n', '/', 'z', 'e', 'd', 'c']) [] [] [] (fun _ => false) := by
    decide
  exact ⟨_, herr, (hdiag _ hmem_obj).2, (hdiag _ hmem_c).2⟩

end ConcreteWitnesses

end ZedVerify.Issue18BarePathResolverSound
