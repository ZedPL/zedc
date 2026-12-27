/-
  Wave 87 — Zero-Trust Soundness of Self-Contained Executable-Relative
  `/proc/self/exe` & `PATH` Runtime-Shim Discovery and Fail-Closed Diagnostics
  (Issue #18, `verify/lean/CleanTarballRtShimPathResolveSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof:
  - Pure Lean 4 core (`Init`) only — ZERO Mathlib, ZERO external imports.
  - ZERO `sorry`, ZERO `axiom`, ZERO `admit`, ZERO `unsafe`, ZERO `implemented_by`,
    ZERO `partial`, ZERO `native_decide`.

  Proves:
  1. Canonical POSIX path algebra (`PosixPath`, `PathWf`, `parentDir`, `joinPath`,
     `resolveRelative`, bounded `ancestorDirs` with `AUX_MAX_ANCESTORS = 8`):
     strict segment decrease on `parentDir`, root fixed point, well-formedness
     preservation, relative-suffix injectivity, and exact length bounds.
  2. Per-directory 8-slot runtime-shim candidate layout matching
     `zed/selfhost/zedc_full/stage1_build_link_aux.zed`:
     prebuilt `.o` (`rt_shim.o`, `lib/zed/rt_shim.o`, `lib/rt_shim.o`) strictly
     precedes C99 source fallback (`zed/selfhost/stage1_driver/rt_shim.c`,
     `selfhost/stage1_driver/rt_shim.c`, `stage1_driver/rt_shim.c`,
     `share/zed/rt_shim.c`, `rt_shim.c`) within every directory, with a hard
     `O(1)` upper bound of `3 * 8 * AUX_MAX_ANCESTORS = 192` probes.
  3. Hardened self-executable discovery (`resolveSelfExe`):
     - Primary: Linux `/proc/self/exe` symlink target (must be absolute,
       well-formed, non-deleted, and executable), beating wrapper symlink
       directories on `PATH` (e.g., `/usr/local/bin/zedc -> /opt/zed/bin/zedc`).
     - Fallback 1: `argv[0]` containing a directory separator, resolved against
       `cwd` when relative.
     - Fallback 2: bare `argv[0]` searched left-to-right across `PATH`, strictly
       skipping empty (`""`) and relative (`"."`, `"foo"`) `PATH` entries to
       prevent CWD binary hijacking, with left-to-right first-hit minimality.
  4. Full runtime-shim discovery (`resolveRtShimOutcome`) and fail-closed
     linker gate (`stage1LinkGate`):
     - Explicit `ZED_RT_SHIM_OBJ` / `ZED_RT_SHIM_C` overrides take strict
       precedence when valid and existing, and fail closed (`EnvObjMissing` /
       `EnvCMissing`) when pointing to a missing or malformed path.
     - Clean-tarball self-containment: for ANY clean tarball installed at any
       well-formed absolute prefix `P` (`P/bin/zedc` + `P/lib/zed/rt_shim.o` or
       `P/share/zed/rt_shim.c`), invocation from ANY unrelated `cwd` and
       `inPath` — via `/proc/self/exe` OR via bare `argv0 = "zedc"` on `PATH` —
       deterministically resolves the tarball's runtime shim, preferring
       `lib/zed/rt_shim.o` over `share/zed/rt_shim.c`.
     - Soundness & fail-closed guarantees: every `.found` result is well-formed
       and exists in the filesystem oracle; every `.failClosed` result exits
       with non-zero status (`BL_ERR_CODE = 1`), emits actionable diagnostics
       with environment-variable hints, and never invokes the linker.
  5. Five concrete negative-control refutation theorems:
     - Legacy `argv[0]`-only resolver fails on bare `PATH` tarball invocation
       while Issue #18 resolver succeeds.
     - Broken `ZED_RT_SHIM_OBJ` override fails closed (no silent fallback).
     - Deleted `/proc/self/exe` target (`deleted = true`) is rejected and never
       probes the stale prefix.
     - Empty/relative `PATH` entries (`""`, `"."`) cannot hijack executable or
       runtime-shim resolution with a CWD decoy.
     - Symlink wrapper `/usr/local/bin/zedc -> /opt/zed/bin/zedc` resolves via
       `/proc/self/exe`, while total absence of any shim fails closed with
       non-zero exit, env-var hints, and zero linker invocations.

  Aligned with:
  - `zed/selfhost/zedc_full/stage1_build_link_aux.zed`
  - `zed/selfhost/zedc_full/stage1_build_link.zed`
  - `zed/selfhost/zedc_full/main.zed`
  - `scripts/build_pure_zed_release.sh`
-/

namespace CleanTarballRtShimPathResolve

/-! ## 1. Canonical POSIX Path Algebra & Well-Formedness -/

/-- Maximum ancestor directories walked per root, matching former helper AUX_MAX_ANCESTORS (refactored/removed from `zed/selfhost/zedc_full/stage1_build_link_aux.zed`). -/
def AUX_MAX_ANCESTORS : Nat := 8

/-- Non-zero CLI failure exit code (`BL_ERR_CODE = 1`) for fail-closed diagnostics. -/
def BL_ERR_CODE : Nat := 1

/-- Allowed characters inside a single POSIX path segment (no `/`, `\`, or NUL). -/
def charValid (c : Char) : Bool :=
  c != '/' && c != '\\' && c != '\x00'

/-- A single POSIX path segment is valid iff it is non-empty, not `.` or `..`,
    and every character satisfies `charValid`. -/
def segValid (s : String) : Bool :=
  !s.isEmpty &&
  s != "." &&
  s != ".." &&
  s.toList.all charValid

/-- Canonical structured POSIX path: `isAbs = true` denotes `/seg₀/seg₁/...`,
    `isAbs = false` denotes relative `seg₀/seg₁/...`. -/
structure PosixPath where
  isAbs : Bool
  segs  : List String
  deriving DecidableEq, Repr

/-- Root directory `/`. -/
def rootPath : PosixPath := ⟨true, []⟩

/-- Path well-formedness: every segment satisfies `segValid`, and relative paths
    are non-empty. -/
def PathWf (p : PosixPath) : Prop :=
  (∀ s, s ∈ p.segs → segValid s = true) ∧ (p.isAbs = true ∨ p.segs ≠ [])

/-- Decidable Boolean checker for `PathWf`. -/
def pathWfBool (p : PosixPath) : Bool :=
  p.segs.all segValid && (p.isAbs || !p.segs.isEmpty)

theorem pathWfBool_iff (p : PosixPath) :
    pathWfBool p = true ↔ PathWf p := by
  unfold pathWfBool PathWf
  cases p with
  | mk isAbs segs =>
    cases segs with
    | nil =>
      simp
    | cons hd tl =>
      simp [List.all_eq_true]

/-- Drop the last segment of a list. -/
def dropLastSeg : List String → List String
  | [] => []
  | [_] => []
  | x :: xs => x :: dropLastSeg xs

theorem dropLastSeg_length (xs : List String) :
    (dropLastSeg xs).length = xs.length - 1 := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp [dropLastSeg, ih]

theorem dropLastSeg_mem {xs : List String} {s : String}
    (h : s ∈ dropLastSeg xs) : s ∈ xs := by
  induction xs with
  | nil => simp [dropLastSeg] at h
  | cons x xs ih =>
    cases xs with
    | nil => simp [dropLastSeg] at h
    | cons y ys =>
      simp only [dropLastSeg, List.mem_cons] at h
      cases h with
      | inl heq =>
        subst heq
        exact List.mem_cons_self
      | inr htl =>
        exact List.mem_cons_of_mem x (ih htl)

theorem dropLastSeg_append_singleton (xs : List String) (a : String) :
    dropLastSeg (xs ++ [a]) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys =>
      simp only [List.cons_append, dropLastSeg]
      exact congrArg (List.cons x) ih

/-- Parent directory of a POSIX path, mirroring `parent_dir_of` in
    `stage1_build_link_aux.zed`. On root `/` returns `/`. -/
def parentDir (p : PosixPath) : PosixPath :=
  ⟨p.isAbs, dropLastSeg p.segs⟩

theorem parentDir_root : parentDir rootPath = rootPath := rfl

theorem parentDir_abs_strict_shorter (p : PosixPath) (hPos : 0 < p.segs.length) :
    (parentDir p).segs.length < p.segs.length := by
  simp only [parentDir, dropLastSeg_length]
  omega

theorem parentDir_abs_preserves_wf (p : PosixPath)
    (hAbs : p.isAbs = true) (hWf : PathWf p) :
    PathWf (parentDir p) := by
  refine ⟨?_, Or.inl hAbs⟩
  intro s hs
  exact hWf.1 s (dropLastSeg_mem hs)

/-- Join a base directory path with a list of relative segments. -/
def joinPath (dir : PosixPath) (rel : List String) : PosixPath :=
  ⟨dir.isAbs, dir.segs ++ rel⟩

theorem joinPath_preserves_wf (dir : PosixPath) (rel : List String)
    (hDir : PathWf dir) (hRel : ∀ s, s ∈ rel → segValid s = true) :
    PathWf (joinPath dir rel) := by
  refine ⟨?_, ?_⟩
  · intro s hs
    simp only [joinPath, List.mem_append] at hs
    cases hs with
    | inl h1 => exact hDir.1 s h1
    | inr h2 => exact hRel s h2
  · cases hDir.2 with
    | inl hAbs => exact Or.inl hAbs
    | inr hNe =>
      right
      intro hNil
      simp only [joinPath, List.append_eq_nil_iff] at hNil
      exact hNe hNil.1

theorem joinPath_inj_rel (dir : PosixPath) (r1 r2 : List String)
    (h : joinPath dir r1 = joinPath dir r2) : r1 = r2 := by
  have hSegs : dir.segs ++ r1 = dir.segs ++ r2 := congrArg PosixPath.segs h
  exact List.append_cancel_left hSegs

theorem parentDir_join_singleton (dir : PosixPath) (leaf : String) :
    parentDir (joinPath dir [leaf]) = dir := by
  cases dir with
  | mk isAbs segs =>
    simp [parentDir, joinPath, dropLastSeg_append_singleton]

/-- Resolve a possibly-relative path against an absolute `cwd`. -/
def resolveRelative (cwd p : PosixPath) : PosixPath :=
  if p.isAbs then p else ⟨cwd.isAbs, cwd.segs ++ p.segs⟩

theorem resolveRelative_isAbs (cwd p : PosixPath) (hCwd : cwd.isAbs = true) :
    (resolveRelative cwd p).isAbs = true := by
  unfold resolveRelative
  split
  · assumption
  · exact hCwd

theorem resolveRelative_preserves_wf (cwd p : PosixPath)
    (hCwdAbs : cwd.isAbs = true) (hCwdWf : PathWf cwd) (hPWf : PathWf p) :
    PathWf (resolveRelative cwd p) := by
  unfold resolveRelative
  split
  · exact hPWf
  · refine ⟨?_, Or.inl hCwdAbs⟩
    intro s hs
    simp only [List.mem_append] at hs
    cases hs with
    | inl h1 => exact hCwdWf.1 s h1
    | inr h2 => exact hPWf.1 s h2

/-- Bounded ancestor directory walk (`fuel` steps), stopping early at root `/`
    when `parentDir cur = cur`. Mirrors `push_ancestor_rt_cands` loop termination. -/
def ancestorDirs : Nat → PosixPath → List PosixPath
  | 0, _ => []
  | fuel + 1, cur =>
    let par := parentDir cur
    if par == cur then [cur]
    else cur :: ancestorDirs fuel par

theorem ancestorDirs_length_le (fuel : Nat) (cur : PosixPath) :
    (ancestorDirs fuel cur).length ≤ fuel := by
  induction fuel generalizing cur with
  | zero => simp [ancestorDirs]
  | succ n ih =>
    simp only [ancestorDirs]
    split
    · simp
    · simp only [List.length_cons]
      have h := ih (parentDir cur)
      omega

theorem ancestorDirs_mem_self (fuel : Nat) (cur : PosixPath) (hFuel : 0 < fuel) :
    cur ∈ ancestorDirs fuel cur := by
  cases fuel with
  | zero => omega
  | succ n =>
    simp only [ancestorDirs]
    split <;> simp

theorem ancestorDirs_mem_parent (fuel : Nat) (cur : PosixPath)
    (hFuel : 2 ≤ fuel) (hNe : parentDir cur ≠ cur) :
    parentDir cur ∈ ancestorDirs fuel cur := by
  match fuel, hFuel with
  | n + 2, _ =>
    simp only [ancestorDirs]
    have hBeq : (parentDir cur == cur) = false := beq_false_of_ne hNe
    rw [hBeq]
    simp only [Bool.false_eq_true, ↓reduceIte, List.mem_cons]
    right
    exact ancestorDirs_mem_self (n + 1) (parentDir cur) (by omega)

theorem ancestorDirs_two_steps (n : Nat) (cur : PosixPath)
    (hNe : parentDir cur ≠ cur) :
    ∃ tail, ancestorDirs (n + 2) cur = cur :: parentDir cur :: tail := by
  have hBeq : (parentDir cur == cur) = false := beq_false_of_ne hNe
  simp only [ancestorDirs, hBeq, Bool.false_eq_true, ↓reduceIte]
  split
  · exact ⟨[], rfl⟩
  · exact ⟨ancestorDirs n (parentDir (parentDir cur)), rfl⟩

theorem ancestorDirs_abs_preserves_wf (fuel : Nat) (cur : PosixPath)
    (hAbs : cur.isAbs = true) (hWf : PathWf cur) :
    ∀ d, d ∈ ancestorDirs fuel cur → d.isAbs = true ∧ PathWf d := by
  induction fuel generalizing cur with
  | zero =>
    intro d hd
    simp [ancestorDirs] at hd
  | succ n ih =>
    intro d hd
    simp only [ancestorDirs] at hd
    split at hd
    · simp only [List.mem_singleton] at hd
      subst hd
      exact ⟨hAbs, hWf⟩
    · simp only [List.mem_cons] at hd
      cases hd with
      | inl heq =>
        subst heq
        exact ⟨hAbs, hWf⟩
      | inr htl =>
        exact ih (parentDir cur) hAbs (parentDir_abs_preserves_wf cur hAbs hWf) d htl

/-! ## 2. Runtime-Shim Candidate Model & Clean-Tarball Layout -/

/-- Runtime shim artifact kind, matching `type RtShimKind = #rtObj | #rtSourceC`
    in `zed/selfhost/zedc_full/stage1_build_link_aux.zed`. -/
inductive RtShimKind where
  | rtObj     (path : PosixPath)
  | rtSourceC (path : PosixPath)
  deriving DecidableEq, Repr

/-- Extract the underlying path of a runtime shim candidate. -/
def RtShimKind.path : RtShimKind → PosixPath
  | .rtObj p => p
  | .rtSourceC p => p

/-- Predicate distinguishing prebuilt `.o` object shims from C99 source shims. -/
def RtShimKind.isObj : RtShimKind → Bool
  | .rtObj _ => true
  | .rtSourceC _ => false

/-- The 8 canonical per-directory relative candidate slots in exact priority order,
    matching `push_ancestor_rt_cands` in `stage1_build_link_aux.zed`. -/
def dirRtCandidates (d : PosixPath) : List RtShimKind :=
  [ .rtObj     (joinPath d ["rt_shim.o"]),
    .rtObj     (joinPath d ["lib", "zed", "rt_shim.o"]),
    .rtObj     (joinPath d ["lib", "rt_shim.o"]),
    .rtSourceC (joinPath d ["zed", "selfhost", "stage1_driver", "rt_shim.c"]),
    .rtSourceC (joinPath d ["selfhost", "stage1_driver", "rt_shim.c"]),
    .rtSourceC (joinPath d ["stage1_driver", "rt_shim.c"]),
    .rtSourceC (joinPath d ["share", "zed", "rt_shim.c"]),
    .rtSourceC (joinPath d ["rt_shim.c"]) ]

theorem dirRtCandidates_length (d : PosixPath) :
    (dirRtCandidates d).length = 8 := rfl

/-- All 8 relative slot segment lists are well-formed. -/
theorem dirRtCandidates_preserves_wf (d : PosixPath) (hWf : PathWf d) :
    ∀ c, c ∈ dirRtCandidates d → PathWf c.path := by
  intro c hc
  simp only [dirRtCandidates, List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    exact joinPath_preserves_wf d _ hWf (by decide)

/-- Within every directory `d`, all 3 prebuilt `.o` slots (`indices 0, 1, 2`)
    strictly precede all 5 `.c` source slots (`indices 3..7`). -/
theorem dirRtCandidates_obj_strictly_before_source (d : PosixPath)
    (i j : Nat) (hi : i < (dirRtCandidates d).length) (hj : j < (dirRtCandidates d).length)
    (hObj : ((dirRtCandidates d)[i]'hi).isObj = true)
    (hSrc : ((dirRtCandidates d)[j]'hj).isObj = false) :
    i < j := by
  have hi' : i < 8 := hi
  have hj' : j < 8 := hj
  match i, j, hi', hj' with
  | 0, 3, _, _ | 0, 4, _, _ | 0, 5, _, _ | 0, 6, _, _ | 0, 7, _, _
  | 1, 3, _, _ | 1, 4, _, _ | 1, 5, _, _ | 1, 6, _, _ | 1, 7, _, _
  | 2, 3, _, _ | 2, 4, _, _ | 2, 5, _, _ | 2, 6, _, _ | 2, 7, _, _ => omega
  | 0, 0, _, _ | 0, 1, _, _ | 0, 2, _, _
  | 1, 0, _, _ | 1, 1, _, _ | 1, 2, _, _
  | 2, 0, _, _ | 2, 1, _, _ | 2, 2, _, _ => simp [dirRtCandidates, RtShimKind.isObj] at hSrc
  | 3, _, _, _ | 4, _, _, _ | 5, _, _, _ | 6, _, _, _ | 7, _, _, _ =>
    simp [dirRtCandidates, RtShimKind.isObj] at hObj

/-- Flatten per-directory candidates across a list of ancestor directories. -/
def candsForDirs (dirs : List PosixPath) : List RtShimKind :=
  dirs.flatMap dirRtCandidates

theorem candsForDirs_length (dirs : List PosixPath) :
    (candsForDirs dirs).length = dirs.length * 8 := by
  induction dirs with
  | nil => rfl
  | cons d ds ih =>
    simp only [candsForDirs, List.flatMap_cons, List.length_append,
      dirRtCandidates_length, List.length_cons]
    have h : (ds.flatMap dirRtCandidates).length = ds.length * 8 := ih
    omega

theorem candsForDirs_preserves_wf (dirs : List PosixPath)
    (hDirs : ∀ d, d ∈ dirs → PathWf d) :
    ∀ c, c ∈ candsForDirs dirs → PathWf c.path := by
  intro c hc
  simp only [candsForDirs, List.mem_flatMap] at hc
  rcases hc with ⟨d, hd, hcd⟩
  exact dirRtCandidates_preserves_wf d (hDirs d hd) c hcd

/-- Ancestor-walk candidates starting from `startDir`, bounded by `AUX_MAX_ANCESTORS`. -/
def ancestorRtCands (startDir : PosixPath) : List RtShimKind :=
  candsForDirs (ancestorDirs AUX_MAX_ANCESTORS startDir)

theorem ancestorRtCands_length_le (startDir : PosixPath) :
    (ancestorRtCands startDir).length ≤ AUX_MAX_ANCESTORS * 8 := by
  unfold ancestorRtCands
  rw [candsForDirs_length]
  have h := ancestorDirs_length_le AUX_MAX_ANCESTORS startDir
  omega

/-- First-hit linear scan over runtime-shim candidates, matching `find_rt_shim`. -/
def findFirstExisting (existsFn : PosixPath → Bool) : List RtShimKind → Option RtShimKind
  | [] => none
  | c :: cs => if existsFn c.path then some c else findFirstExisting existsFn cs

theorem findFirstExisting_sound (existsFn : PosixPath → Bool)
    (cands : List RtShimKind) (c : RtShimKind)
    (h : findFirstExisting existsFn cands = some c) :
    c ∈ cands ∧ existsFn c.path = true := by
  induction cands with
  | nil => simp [findFirstExisting] at h
  | cons hd tl ih =>
    simp only [findFirstExisting] at h
    split at h
    · rename_i hEx
      injection h with hEq
      subst hEq
      exact ⟨by simp, hEx⟩
    · have ⟨hMem, hEx⟩ := ih h
      exact ⟨List.mem_cons_of_mem hd hMem, hEx⟩

theorem findFirstExisting_none_iff (existsFn : PosixPath → Bool)
    (cands : List RtShimKind) :
    findFirstExisting existsFn cands = none ↔ ∀ c, c ∈ cands → existsFn c.path = false := by
  induction cands with
  | nil => simp [findFirstExisting]
  | cons hd tl ih =>
    simp only [findFirstExisting]
    split
    · rename_i hEx
      constructor
      · intro h; cases h
      · intro hAll
        have := hAll hd (by simp)
        rw [hEx] at this
        cases this
    · rename_i hNotEx
      rw [ih]
      constructor
      · intro hAll c hc
        simp only [List.mem_cons] at hc
        cases hc with
        | inl heq =>
          subst heq
          cases hVal : existsFn c.path
          · rfl
          · exact absurd hVal hNotEx
        | inr htl => exact hAll c htl
      · intro hAll c hc
        exact hAll c (List.mem_cons_of_mem hd hc)

theorem findFirstExisting_append_left (existsFn : PosixPath → Bool)
    (xs ys : List RtShimKind) (c : RtShimKind)
    (h : findFirstExisting existsFn xs = some c) :
    findFirstExisting existsFn (xs ++ ys) = some c := by
  induction xs with
  | nil => simp [findFirstExisting] at h
  | cons hd tl ih =>
    simp only [List.cons_append, findFirstExisting] at h ⊢
    split at h
    · rename_i hEx
      simp [hEx, h]
    · rename_i hNotEx
      simp [hNotEx]
      exact ih h

theorem findFirstExisting_append_right (existsFn : PosixPath → Bool)
    (xs ys : List RtShimKind)
    (hNone : findFirstExisting existsFn xs = none) :
    findFirstExisting existsFn (xs ++ ys) = findFirstExisting existsFn ys := by
  induction xs with
  | nil => rfl
  | cons hd tl ih =>
    simp only [findFirstExisting] at hNone
    split at hNone
    · cases hNone
    · rename_i hNotEx
      simp only [List.cons_append, findFirstExisting, hNotEx]
      exact ih hNone

theorem findFirstExisting_some_of_mem (existsFn : PosixPath → Bool)
    (cands : List RtShimKind) (c : RtShimKind)
    (hMem : c ∈ cands) (hEx : existsFn c.path = true) :
    ∃ r, findFirstExisting existsFn cands = some r := by
  cases hRes : findFirstExisting existsFn cands with
  | some r => exact ⟨r, rfl⟩
  | none =>
    have hAll := (findFirstExisting_none_iff existsFn cands).mp hRes
    have hFalse := hAll c hMem
    rw [hEx] at hFalse
    cases hFalse

/-! ## 3. Self-Executable Discovery: `/proc/self/exe` -> `argv[0]` -> `PATH` -/

/-- Structured representation of `argv[0]` passed by the OS / shell. -/
inductive Argv0Form where
  | empty
  | withSlash (path : PosixPath)
  | bareName  (name : String)
  deriving DecidableEq, Repr

/-- Structured representation of a single `:`-delimited `PATH` environment entry. -/
inductive PathEntry where
  | absDir     (dir : PosixPath)
  | emptyEntry
  | relDir     (segs : List String)
  deriving DecidableEq, Repr

/-- Provenance tag identifying how the running `zedc` executable was located. -/
inductive SelfExeSource where
  | procSelfExe
  | argv0Direct
  | pathSearch
  deriving DecidableEq, Repr

/-- Abstract filesystem oracle for file existence and executable-bit checks. -/
structure FsOracle where
  fileExists : PosixPath → Bool
  isExec     : PosixPath → Bool

/-- Complete OS execution environment for runtime-shim resolution (Issue #18). -/
structure ExecEnv where
  procSelfExe        : Option PosixPath
  procSelfExeDeleted : Bool
  argv0              : Argv0Form
  pathEnv            : List PathEntry
  cwd                : PosixPath
  cwdAbs             : cwd.isAbs = true
  cwdWf              : PathWf cwd
  inPath             : PosixPath
  inPathWf           : PathWf inPath
  envRtObj           : Option PosixPath
  envRtC             : Option PosixPath
  fs                 : FsOracle

/-- Validate `/proc/self/exe` target: must be non-deleted, absolute, well-formed,
    and executable according to the filesystem oracle. -/
def validateProcSelfExe (fs : FsOracle) (deleted : Bool) (opt : Option PosixPath) :
    Option PosixPath :=
  match opt with
  | none => none
  | some p =>
    if !deleted && p.isAbs && pathWfBool p && fs.isExec p then some p else none

/-- Hardened left-to-right `PATH` search for bare executable `name`:
    strictly skips `emptyEntry` (`""`) and `relDir` (`"."`, `"bin"`) to prevent
    CWD binary hijacking, and requires every accepted `absDir` to be absolute and
    well-formed. -/
def findFirstExecInPath (fs : FsOracle) (name : String) : List PathEntry → Option PosixPath
  | [] => none
  | entry :: rest =>
    match entry with
    | .emptyEntry => findFirstExecInPath fs name rest
    | .relDir _   => findFirstExecInPath fs name rest
    | .absDir d   =>
      if d.isAbs && pathWfBool d then
        let cand := joinPath d [name]
        if fs.isExec cand then some cand else findFirstExecInPath fs name rest
      else
        findFirstExecInPath fs name rest

theorem findFirstExecInPath_sound (fs : FsOracle) (name : String)
    (hName : segValid name = true) (entries : List PathEntry) (p : PosixPath)
    (h : findFirstExecInPath fs name entries = some p) :
    p.isAbs = true ∧ PathWf p ∧ fs.isExec p = true ∧
      ∃ d, PathEntry.absDir d ∈ entries ∧ p = joinPath d [name] := by
  induction entries with
  | nil => simp [findFirstExecInPath] at h
  | cons entry rest ih =>
    cases entry with
    | emptyEntry =>
      simp only [findFirstExecInPath] at h
      obtain ⟨hAbs, hWf, hEx, d, hMem, hEq⟩ := ih h
      exact ⟨hAbs, hWf, hEx, d, List.mem_cons_of_mem _ hMem, hEq⟩
    | relDir segs =>
      simp only [findFirstExecInPath] at h
      obtain ⟨hAbs, hWf, hEx, d, hMem, hEq⟩ := ih h
      exact ⟨hAbs, hWf, hEx, d, List.mem_cons_of_mem _ hMem, hEq⟩
    | absDir d =>
      simp only [findFirstExecInPath] at h
      split at h
      · rename_i hDirOk
        simp only [Bool.and_eq_true] at hDirOk
        split at h
        · rename_i hExec
          injection h with hEq
          subst hEq
          have hDWf : PathWf d := (pathWfBool_iff d).mp hDirOk.2
          have hJoinWf : PathWf (joinPath d [name]) :=
            joinPath_preserves_wf d [name] hDWf (by intro s hs; simp at hs; subst hs; exact hName)
          exact ⟨hDirOk.1, hJoinWf, hExec, d, by simp, rfl⟩
        · obtain ⟨hAbs, hWf, hEx, d', hMem, hEq⟩ := ih h
          exact ⟨hAbs, hWf, hEx, d', List.mem_cons_of_mem _ hMem, hEq⟩
      · obtain ⟨hAbs, hWf, hEx, d', hMem, hEq⟩ := ih h
        exact ⟨hAbs, hWf, hEx, d', List.mem_cons_of_mem _ hMem, hEq⟩

/-- Left-to-right first-hit minimality of `PATH` lookup: if `findFirstExecInPath`
    finds nothing in `prefixEntries` and matches `d`, it returns `joinPath d [name]`
    regardless of `suffixEntries`. -/
theorem findFirstExecInPath_minimal (fs : FsOracle) (name : String)
    (prefixEntries : List PathEntry) (d : PosixPath) (suffixEntries : List PathEntry)
    (hPrefixNone : findFirstExecInPath fs name prefixEntries = none)
    (hDAbs : d.isAbs = true) (hDWf : PathWf d)
    (hExec : fs.isExec (joinPath d [name]) = true) :
    findFirstExecInPath fs name (prefixEntries ++ [PathEntry.absDir d] ++ suffixEntries) =
      some (joinPath d [name]) := by
  induction prefixEntries with
  | nil =>
    have hWfB : pathWfBool d = true := (pathWfBool_iff d).mpr hDWf
    simp [findFirstExecInPath, hDAbs, hWfB, hExec]
  | cons entry rest ih =>
    cases entry with
    | emptyEntry =>
      simp only [List.cons_append, findFirstExecInPath] at hPrefixNone ⊢
      exact ih hPrefixNone
    | relDir segs =>
      simp only [List.cons_append, findFirstExecInPath] at hPrefixNone ⊢
      exact ih hPrefixNone
    | absDir d0 =>
      simp only [findFirstExecInPath] at hPrefixNone
      simp only [List.cons_append, findFirstExecInPath]
      split at hPrefixNone
      · rename_i hD0Ok
        simp only [hD0Ok, ↓reduceIte]
        split at hPrefixNone
        · cases hPrefixNone
        · rename_i hNotEx
          simp only [hNotEx]
          exact ih hPrefixNone
      · rename_i hNotD0Ok
        simp only [hNotD0Ok]
        exact ih hPrefixNone

/-- Full 3-tier self-executable discovery:
    1. `/proc/self/exe` (primary, immune to symlinks and bare `argv[0]`),
    2. `argv[0]` with `/` (resolved relative to `cwd` if needed),
    3. bare `argv[0]` searched via hardened `PATH` lookup. -/
def resolveSelfExe (env : ExecEnv) : Option (SelfExeSource × PosixPath) :=
  match validateProcSelfExe env.fs env.procSelfExeDeleted env.procSelfExe with
  | some p => some (.procSelfExe, p)
  | none =>
    match env.argv0 with
    | .empty => none
    | .withSlash p =>
      if pathWfBool p then
        let resolved := resolveRelative env.cwd p
        if env.fs.isExec resolved then some (.argv0Direct, resolved) else none
      else none
    | .bareName name =>
      if segValid name then
        match findFirstExecInPath env.fs name env.pathEnv with
        | some p => some (.pathSearch, p)
        | none   => none
      else none

/-- Every executable path returned by `resolveSelfExe` is guaranteed absolute,
    well-formed, and executable in `env.fs`. -/
theorem resolveSelfExe_sound (env : ExecEnv) (src : SelfExeSource) (p : PosixPath)
    (h : resolveSelfExe env = some (src, p)) :
    p.isAbs = true ∧ PathWf p ∧ env.fs.isExec p = true := by
  unfold resolveSelfExe at h
  cases hProc : validateProcSelfExe env.fs env.procSelfExeDeleted env.procSelfExe with
  | some q =>
    rw [hProc] at h
    dsimp only at h
    injection h with hPair
    have hEq : q = p := congrArg Prod.snd hPair
    subst hEq
    unfold validateProcSelfExe at hProc
    cases hOpt : env.procSelfExe with
    | none => rw [hOpt] at hProc; dsimp only at hProc; cases hProc
    | some r =>
      rw [hOpt] at hProc
      dsimp only at hProc
      split at hProc
      · rename_i hCond
        injection hProc with hRq
        subst hRq
        simp only [Bool.and_eq_true] at hCond
        exact ⟨hCond.1.1.2, (pathWfBool_iff r).mp hCond.1.2, hCond.2⟩
      · cases hProc
  | none =>
    rw [hProc] at h
    dsimp only at h
    cases hArg : env.argv0 with
    | empty => rw [hArg] at h; dsimp only at h; cases h
    | withSlash q =>
      rw [hArg] at h
      dsimp only at h
      split at h
      · rename_i hQWfB
        split at h
        · rename_i hExec
          injection h with hPair
          have hEq : resolveRelative env.cwd q = p := congrArg Prod.snd hPair
          subst hEq
          have hQWf : PathWf q := (pathWfBool_iff q).mp hQWfB
          exact ⟨resolveRelative_isAbs env.cwd q env.cwdAbs,
                 resolveRelative_preserves_wf env.cwd q env.cwdAbs env.cwdWf hQWf,
                 hExec⟩
        · cases h
      · cases h
    | bareName name =>
      rw [hArg] at h
      dsimp only at h
      split at h
      · rename_i hName
        cases hPath : findFirstExecInPath env.fs name env.pathEnv with
        | none => rw [hPath] at h; dsimp only at h; cases h
        | some r =>
          rw [hPath] at h
          dsimp only at h
          injection h with hPair
          have hEq : r = p := congrArg Prod.snd hPair
          subst hEq
          have ⟨hAbs, hWf, hEx, _⟩ := findFirstExecInPath_sound env.fs name hName env.pathEnv r hPath
          exact ⟨hAbs, hWf, hEx⟩
      · cases h

/-- `/proc/self/exe` strictly takes precedence over `argv[0]` and `PATH` whenever
    it is non-deleted, absolute, well-formed, and executable. -/
theorem resolveSelfExe_proc_precedence (env : ExecEnv) (p : PosixPath)
    (hProc : env.procSelfExe = some p)
    (hNotDel : env.procSelfExeDeleted = false)
    (hAbs : p.isAbs = true)
    (hWf : PathWf p)
    (hExec : env.fs.isExec p = true) :
    resolveSelfExe env = some (.procSelfExe, p) := by
  have hWfB : pathWfBool p = true := (pathWfBool_iff p).mpr hWf
  simp [resolveSelfExe, validateProcSelfExe, hProc, hNotDel, hAbs, hWfB, hExec]

/-- When `/proc/self/exe` is unavailable, bare `argv[0]` resolves through `PATH`. -/
theorem resolveSelfExe_bare_argv0_uses_path (env : ExecEnv) (name : String) (p : PosixPath)
    (hNoProc : validateProcSelfExe env.fs env.procSelfExeDeleted env.procSelfExe = none)
    (hArg : env.argv0 = .bareName name)
    (hName : segValid name = true)
    (hPath : findFirstExecInPath env.fs name env.pathEnv = some p) :
    resolveSelfExe env = some (.pathSearch, p) := by
  simp [resolveSelfExe, hNoProc, hArg, hName, hPath]

/-! ## 4. Full Runtime-Shim Discovery & Fail-Closed Diagnostics -/

/-- Provenance of a resolved runtime shim. -/
inductive ShimSource where
  | envRtObj
  | envRtC
  | searchWalk
  deriving DecidableEq, Repr

/-- Structured fail-closed diagnostic codes emitted when shim resolution fails. -/
inductive ShimDiagCode where
  | envObjMissing (path : PosixPath)
  | envCMissing   (path : PosixPath)
  | shimNotFound  (searchedCount : Nat) (hintEnvVars : Bool)
  deriving DecidableEq, Repr

/-- Outcome of runtime-shim discovery: either a verified shim or a fail-closed
    non-zero diagnostic. -/
inductive RtShimResolveOutcome where
  | found      (shim : RtShimKind) (source : ShimSource)
  | failClosed (exitCode : Nat) (diag : ShimDiagCode)
  deriving DecidableEq, Repr

/-- Build the ordered candidate search list from:
    1. Resolved executable parent directory ancestors (`/proc/self/exe` / `argv0` / `PATH`),
    2. Input source file parent directory ancestors (`inPath`),
    3. Current working directory ancestors (`cwd`). -/
def buildSearchCandidates (env : ExecEnv) : List RtShimKind :=
  let exeCands := match resolveSelfExe env with
    | some (_, exePath) => ancestorRtCands (parentDir exePath)
    | none => []
  let inDir := parentDir (resolveRelative env.cwd env.inPath)
  let inCands := ancestorRtCands inDir
  let cwdCands := ancestorRtCands env.cwd
  exeCands ++ inCands ++ cwdCands

/-- Hard `O(1)` upper bound on total runtime-shim candidate probes:
    at most `3 * AUX_MAX_ANCESTORS * 8 = 192` filesystem checks. -/
theorem buildSearchCandidates_length_bound (env : ExecEnv) :
    (buildSearchCandidates env).length ≤ 192 := by
  unfold buildSearchCandidates
  simp only [List.length_append]
  have hIn := ancestorRtCands_length_le (parentDir (resolveRelative env.cwd env.inPath))
  have hCwd := ancestorRtCands_length_le env.cwd
  cases hExe : resolveSelfExe env with
  | none =>
    dsimp only
    simp only [List.length_nil]
    unfold AUX_MAX_ANCESTORS at hIn hCwd
    omega
  | some pair =>
    dsimp only
    have hE := ancestorRtCands_length_le (parentDir pair.2)
    unfold AUX_MAX_ANCESTORS at hE hIn hCwd
    omega

/-- Every candidate path produced by `buildSearchCandidates` is well-formed. -/
theorem buildSearchCandidates_preserves_wf (env : ExecEnv) :
    ∀ c, c ∈ buildSearchCandidates env → PathWf c.path := by
  intro c hc
  unfold buildSearchCandidates at hc
  simp only [List.mem_append] at hc
  rcases hc with (hExe | hIn) | hCwd
  · cases hRes : resolveSelfExe env with
    | none => rw [hRes] at hExe; simp at hExe
    | some pair =>
      rw [hRes] at hExe
      have ⟨hAbs, hWf, _⟩ := resolveSelfExe_sound env pair.1 pair.2 hRes
      have hParWf := parentDir_abs_preserves_wf pair.2 hAbs hWf
      have hDirs := ancestorDirs_abs_preserves_wf AUX_MAX_ANCESTORS (parentDir pair.2) hAbs hParWf
      exact candsForDirs_preserves_wf _ (fun d hd => (hDirs d hd).2) c hExe
  · have hInAbs := resolveRelative_isAbs env.cwd env.inPath env.cwdAbs
    have hInWf := resolveRelative_preserves_wf env.cwd env.inPath env.cwdAbs env.cwdWf env.inPathWf
    have hParWf := parentDir_abs_preserves_wf (resolveRelative env.cwd env.inPath) hInAbs hInWf
    have hDirs := ancestorDirs_abs_preserves_wf AUX_MAX_ANCESTORS
      (parentDir (resolveRelative env.cwd env.inPath)) hInAbs hParWf
    exact candsForDirs_preserves_wf _ (fun d hd => (hDirs d hd).2) c hIn
  · have hDirs := ancestorDirs_abs_preserves_wf AUX_MAX_ANCESTORS env.cwd env.cwdAbs env.cwdWf
    exact candsForDirs_preserves_wf _ (fun d hd => (hDirs d hd).2) c hCwd

/-- Complete Issue #18 runtime-shim resolution with strict env-override
    precedence and fail-closed diagnostics. -/
def resolveRtShimOutcome (env : ExecEnv) : RtShimResolveOutcome :=
  match env.envRtObj with
  | some p =>
    if pathWfBool p && env.fs.fileExists p then
      .found (.rtObj p) .envRtObj
    else
      .failClosed BL_ERR_CODE (.envObjMissing p)
  | none =>
    match env.envRtC with
    | some p =>
      if pathWfBool p && env.fs.fileExists p then
        .found (.rtSourceC p) .envRtC
      else
        .failClosed BL_ERR_CODE (.envCMissing p)
    | none =>
      let cands := buildSearchCandidates env
      match findFirstExisting env.fs.fileExists cands with
      | some shim => .found shim .searchWalk
      | none      => .failClosed BL_ERR_CODE (.shimNotFound cands.length true)

/-- Stage 1 linker invocation gate mirroring `link_stage1_obj_to_exec` in
    `zed/selfhost/zedc_full/stage1_build_link.zed`. -/
structure LinkGateResult where
  linkInvoked : Bool
  exitCode    : Nat
  chosenShim  : Option RtShimKind
  diag        : Option ShimDiagCode
  deriving DecidableEq, Repr

def stage1LinkGate (env : ExecEnv) : LinkGateResult :=
  match resolveRtShimOutcome env with
  | .found shim _ =>
    ⟨true, 0, some shim, none⟩
  | .failClosed code diag =>
    ⟨false, code, none, some diag⟩

/-! ## 5. Core Soundness, Precedence & Tarball Self-Containment Theorems -/

/-- Soundness of positive resolution: any `.found` shim is guaranteed
    well-formed and existing in `env.fs`. -/
theorem found_implies_wf_and_exists (env : ExecEnv) (shim : RtShimKind) (src : ShimSource)
    (h : resolveRtShimOutcome env = .found shim src) :
    PathWf shim.path ∧ env.fs.fileExists shim.path = true := by
  unfold resolveRtShimOutcome at h
  cases hObj : env.envRtObj with
  | some p =>
    rw [hObj] at h
    dsimp only at h
    split at h
    · rename_i hCond
      injection h with hShim _
      subst hShim
      simp only [Bool.and_eq_true] at hCond
      exact ⟨(pathWfBool_iff p).mp hCond.1, hCond.2⟩
    · cases h
  | none =>
    rw [hObj] at h
    dsimp only at h
    cases hC : env.envRtC with
    | some p =>
      rw [hC] at h
      dsimp only at h
      split at h
      · rename_i hCond
        injection h with hShim _
        subst hShim
        simp only [Bool.and_eq_true] at hCond
        exact ⟨(pathWfBool_iff p).mp hCond.1, hCond.2⟩
      · cases h
    | none =>
      rw [hC] at h
      dsimp only at h
      cases hFind : findFirstExisting env.fs.fileExists (buildSearchCandidates env) with
      | none => rw [hFind] at h; dsimp only at h; cases h
      | some s =>
        rw [hFind] at h
        dsimp only at h
        injection h with hShim _
        subst hShim
        have ⟨hMem, hEx⟩ := findFirstExisting_sound env.fs.fileExists _ s hFind
        exact ⟨buildSearchCandidates_preserves_wf env s hMem, hEx⟩

/-- Fail-closed invariant: every `.failClosed` outcome has exit code `1 ≠ 0`
    and guarantees `linkInvoked = false` (no broken binary emitted). -/
theorem fail_closed_nonzero_and_no_link (env : ExecEnv) (code : Nat) (diag : ShimDiagCode)
    (h : resolveRtShimOutcome env = .failClosed code diag) :
    code = BL_ERR_CODE ∧ code ≠ 0 ∧ (stage1LinkGate env).linkInvoked = false := by
  have hCode : code = BL_ERR_CODE := by
    unfold resolveRtShimOutcome at h
    cases hObj : env.envRtObj with
    | some p =>
      rw [hObj] at h
      dsimp only at h
      split at h
      · cases h
      · injection h with hC _; exact hC.symm
    | none =>
      rw [hObj] at h
      dsimp only at h
      cases hC : env.envRtC with
      | some p =>
        rw [hC] at h
        dsimp only at h
        split at h
        · cases h
        · injection h with hC' _; exact hC'.symm
      | none =>
        rw [hC] at h
        dsimp only at h
        cases hFind : findFirstExisting env.fs.fileExists (buildSearchCandidates env) with
        | some s => rw [hFind] at h; dsimp only at h; cases h
        | none => rw [hFind] at h; dsimp only at h; injection h with hC' _; exact hC'.symm
  refine ⟨hCode, ?_, ?_⟩
  · rw [hCode]; decide
  · simp [stage1LinkGate, h]

/-- Total absence of any runtime shim anywhere in the filesystem always fails
    closed with `shimNotFound _ true` and `linkInvoked = false`. -/
theorem no_shim_anywhere_fails_closed (env : ExecEnv)
    (hNoObj : env.envRtObj = none)
    (hNoC : env.envRtC = none)
    (hEmpty : ∀ p, env.fs.fileExists p = false) :
    resolveRtShimOutcome env =
      .failClosed BL_ERR_CODE (.shimNotFound (buildSearchCandidates env).length true) ∧
    (stage1LinkGate env).linkInvoked = false := by
  have hNone : findFirstExisting env.fs.fileExists (buildSearchCandidates env) = none :=
    (findFirstExisting_none_iff env.fs.fileExists _).mpr (fun c _ => hEmpty c.path)
  have hOut : resolveRtShimOutcome env =
      .failClosed BL_ERR_CODE (.shimNotFound (buildSearchCandidates env).length true) := by
    simp [resolveRtShimOutcome, hNoObj, hNoC, hNone]
  exact ⟨hOut, by simp [stage1LinkGate, hOut]⟩

/-- Strict precedence of explicit `ZED_RT_SHIM_OBJ` over all other sources. -/
theorem env_rt_obj_strict_precedence (env : ExecEnv) (p : PosixPath)
    (hSet : env.envRtObj = some p)
    (hWf : PathWf p)
    (hEx : env.fs.fileExists p = true) :
    resolveRtShimOutcome env = .found (.rtObj p) .envRtObj := by
  have hWfB : pathWfBool p = true := (pathWfBool_iff p).mpr hWf
  simp [resolveRtShimOutcome, hSet, hWfB, hEx]

/-- Broken explicit `ZED_RT_SHIM_OBJ` fails closed immediately (never silently
    falls back to `ZED_RT_SHIM_C`, tarball, `PATH`, or `cwd`). -/
theorem broken_env_rt_obj_fails_closed (env : ExecEnv) (p : PosixPath)
    (hSet : env.envRtObj = some p)
    (hMissing : env.fs.fileExists p = false) :
    resolveRtShimOutcome env = .failClosed BL_ERR_CODE (.envObjMissing p) ∧
    (stage1LinkGate env).linkInvoked = false := by
  have hOut : resolveRtShimOutcome env = .failClosed BL_ERR_CODE (.envObjMissing p) := by
    simp [resolveRtShimOutcome, hSet, hMissing]
  exact ⟨hOut, by simp [stage1LinkGate, hOut]⟩

/-- Clean-tarball self-containment helper: for any prefix `P` with executable
    `P/bin/zedc` (`exePath = joinPath P ["bin", "zedc"]`), `parentDir exePath`
    is `P/bin`, and its parent is `P`, so `P ∈ ancestorDirs AUX_MAX_ANCESTORS (P/bin)`. -/
theorem tarball_prefix_in_exe_ancestors (P : PosixPath) (exeName : String) :
    let exePath := joinPath (joinPath P ["bin"]) [exeName]
    P ∈ ancestorDirs AUX_MAX_ANCESTORS (parentDir exePath) := by
  simp only [parentDir_join_singleton]
  have hPar : parentDir (joinPath P ["bin"]) = P := parentDir_join_singleton P "bin"
  have hNe : parentDir (joinPath P ["bin"]) ≠ joinPath P ["bin"] := by
    rw [hPar]
    intro hEq
    have hLen := congrArg (fun x => x.segs.length) hEq
    simp [joinPath] at hLen
  have hMem := ancestorDirs_mem_parent AUX_MAX_ANCESTORS (joinPath P ["bin"]) (by decide) hNe
  rw [hPar] at hMem
  exact hMem

/-- **Clean-Tarball Self-Containment via `/proc/self/exe`**:
    For ANY well-formed absolute tarball prefix `P` containing `P/bin/zedc`
    (executable) and `P/lib/zed/rt_shim.o` (exists), invoked via `/proc/self/exe`
    from ANY unrelated `cwd` and `inPath` with no env overrides, discovery is
    guaranteed to succeed and invoke the linker with a verified existing shim. -/
theorem clean_tarball_proc_self_exe_self_contained (env : ExecEnv) (P : PosixPath)
    (hPAbs : P.isAbs = true) (hPWf : PathWf P)
    (hNoObj : env.envRtObj = none) (hNoC : env.envRtC = none)
    (hProc : env.procSelfExe = some (joinPath (joinPath P ["bin"]) ["zedc"]))
    (hNotDel : env.procSelfExeDeleted = false)
    (hExec : env.fs.isExec (joinPath (joinPath P ["bin"]) ["zedc"]) = true)
    (hShim : env.fs.fileExists (joinPath P ["lib", "zed", "rt_shim.o"]) = true) :
    ∃ shim, resolveRtShimOutcome env = .found shim .searchWalk ∧
      PathWf shim.path ∧ env.fs.fileExists shim.path = true ∧
      (stage1LinkGate env).linkInvoked = true := by
  let exePath := joinPath (joinPath P ["bin"]) ["zedc"]
  have hBinWf : PathWf (joinPath P ["bin"]) :=
    joinPath_preserves_wf P ["bin"] hPWf (by decide)
  have hExeWf : PathWf exePath :=
    joinPath_preserves_wf (joinPath P ["bin"]) ["zedc"] hBinWf (by decide)
  have hSelf : resolveSelfExe env = some (.procSelfExe, exePath) :=
    resolveSelfExe_proc_precedence env exePath hProc hNotDel hPAbs hExeWf hExec
  have hPinAnc : P ∈ ancestorDirs AUX_MAX_ANCESTORS (parentDir exePath) :=
    tarball_prefix_in_exe_ancestors P "zedc"
  have hCandInDir : RtShimKind.rtObj (joinPath P ["lib", "zed", "rt_shim.o"]) ∈ dirRtCandidates P := by
    simp [dirRtCandidates]
  have hCandInExe : RtShimKind.rtObj (joinPath P ["lib", "zed", "rt_shim.o"]) ∈
      ancestorRtCands (parentDir exePath) := by
    unfold ancestorRtCands candsForDirs
    exact List.mem_flatMap.mpr ⟨P, hPinAnc, hCandInDir⟩
  have hCandInAll : RtShimKind.rtObj (joinPath P ["lib", "zed", "rt_shim.o"]) ∈
      buildSearchCandidates env := by
    unfold buildSearchCandidates
    rw [hSelf]
    simp [hCandInExe]
  obtain ⟨r, hFind⟩ := findFirstExisting_some_of_mem env.fs.fileExists
    (buildSearchCandidates env) (.rtObj (joinPath P ["lib", "zed", "rt_shim.o"]))
    hCandInAll hShim
  have hOut : resolveRtShimOutcome env = .found r .searchWalk := by
    simp [resolveRtShimOutcome, hNoObj, hNoC, hFind]
  have ⟨hRWf, hREx⟩ := found_implies_wf_and_exists env r .searchWalk hOut
  exact ⟨r, hOut, hRWf, hREx, by simp [stage1LinkGate, hOut]⟩

/-- **Clean-Tarball Self-Containment via `PATH` Fallback (Bare `argv[0] = "zedc"`)**:
    Even when `/proc/self/exe` is unavailable (`none`), if `argv[0] = .bareName "zedc"`
    and `PATH` resolves `zedc` to `P/bin/zedc` where `P/share/zed/rt_shim.c` (or
    `P/lib/zed/rt_shim.o`) exists, discovery succeeds from ANY unrelated `cwd` and
    `inPath`. -/
theorem clean_tarball_path_fallback_self_contained (env : ExecEnv) (P : PosixPath)
    (hNoObj : env.envRtObj = none) (hNoC : env.envRtC = none)
    (hNoProc : validateProcSelfExe env.fs env.procSelfExeDeleted env.procSelfExe = none)
    (hArg : env.argv0 = .bareName "zedc")
    (hPathHit : findFirstExecInPath env.fs "zedc" env.pathEnv =
      some (joinPath (joinPath P ["bin"]) ["zedc"]))
    (hShimC : env.fs.fileExists (joinPath P ["share", "zed", "rt_shim.c"]) = true) :
    ∃ shim, resolveRtShimOutcome env = .found shim .searchWalk ∧
      PathWf shim.path ∧ env.fs.fileExists shim.path = true ∧
      (stage1LinkGate env).linkInvoked = true := by
  let exePath := joinPath (joinPath P ["bin"]) ["zedc"]
  have hSelf : resolveSelfExe env = some (.pathSearch, exePath) :=
    resolveSelfExe_bare_argv0_uses_path env "zedc" exePath hNoProc hArg (by decide) hPathHit
  have hPinAnc : P ∈ ancestorDirs AUX_MAX_ANCESTORS (parentDir exePath) :=
    tarball_prefix_in_exe_ancestors P "zedc"
  have hCandInDir : RtShimKind.rtSourceC (joinPath P ["share", "zed", "rt_shim.c"]) ∈
      dirRtCandidates P := by
    simp [dirRtCandidates]
  have hCandInExe : RtShimKind.rtSourceC (joinPath P ["share", "zed", "rt_shim.c"]) ∈
      ancestorRtCands (parentDir exePath) := by
    unfold ancestorRtCands candsForDirs
    exact List.mem_flatMap.mpr ⟨P, hPinAnc, hCandInDir⟩
  have hCandInAll : RtShimKind.rtSourceC (joinPath P ["share", "zed", "rt_shim.c"]) ∈
      buildSearchCandidates env := by
    unfold buildSearchCandidates
    rw [hSelf]
    simp [hCandInExe]
  obtain ⟨r, hFind⟩ := findFirstExisting_some_of_mem env.fs.fileExists
    (buildSearchCandidates env) (.rtSourceC (joinPath P ["share", "zed", "rt_shim.c"]))
    hCandInAll hShimC
  have hOut : resolveRtShimOutcome env = .found r .searchWalk := by
    simp [resolveRtShimOutcome, hNoObj, hNoC, hFind]
  have ⟨hRWf, hREx⟩ := found_implies_wf_and_exists env r .searchWalk hOut
  exact ⟨r, hOut, hRWf, hREx, by simp [stage1LinkGate, hOut]⟩

/-- **Prebuilt `.o` Preference over `.c` Source in Clean Tarball**:
    When a clean tarball at prefix `P` has no shim in `P/bin`, no `P/rt_shim.o`,
    and ships BOTH `P/lib/zed/rt_shim.o` and `P/share/zed/rt_shim.c`, discovery
    deterministically selects `.rtObj (P/lib/zed/rt_shim.o)` (zero C recompilation). -/
theorem clean_tarball_prefers_prebuilt_obj_over_source_c (env : ExecEnv) (P : PosixPath)
    (hNoObj : env.envRtObj = none) (hNoC : env.envRtC = none)
    (hSelf : resolveSelfExe env = some (.procSelfExe, joinPath (joinPath P ["bin"]) ["zedc"]))
    (hBinNone : ∀ c, c ∈ dirRtCandidates (joinPath P ["bin"]) → env.fs.fileExists c.path = false)
    (hNoRootObj : env.fs.fileExists (joinPath P ["rt_shim.o"]) = false)
    (hHasLibObj : env.fs.fileExists (joinPath P ["lib", "zed", "rt_shim.o"]) = true) :
    resolveRtShimOutcome env =
      .found (.rtObj (joinPath P ["lib", "zed", "rt_shim.o"])) .searchWalk := by
  have hParBin : parentDir (joinPath (joinPath P ["bin"]) ["zedc"]) = joinPath P ["bin"] :=
    parentDir_join_singleton (joinPath P ["bin"]) "zedc"
  have hParP : parentDir (joinPath P ["bin"]) = P :=
    parentDir_join_singleton P "bin"
  have hNe : parentDir (joinPath P ["bin"]) ≠ joinPath P ["bin"] := by
    rw [hParP]
    intro hEq
    have hLen := congrArg (fun x => x.segs.length) hEq
    simp [joinPath] at hLen
  have hBinFindNone : findFirstExisting env.fs.fileExists (dirRtCandidates (joinPath P ["bin"])) = none :=
    (findFirstExisting_none_iff env.fs.fileExists _).mpr hBinNone
  have hPFindSome : findFirstExisting env.fs.fileExists (dirRtCandidates P) =
      some (.rtObj (joinPath P ["lib", "zed", "rt_shim.o"])) := by
    simp [dirRtCandidates, findFirstExisting, RtShimKind.path, hNoRootObj, hHasLibObj]
  obtain ⟨tail, hTwo⟩ := ancestorDirs_two_steps 6 (joinPath P ["bin"]) hNe
  rw [hParP] at hTwo
  have hAncFind : findFirstExisting env.fs.fileExists
      (ancestorRtCands (joinPath P ["bin"])) =
      some (.rtObj (joinPath P ["lib", "zed", "rt_shim.o"])) := by
    unfold ancestorRtCands candsForDirs AUX_MAX_ANCESTORS
    rw [hTwo]
    simp only [List.flatMap_cons]
    rw [findFirstExisting_append_right _ _ _ hBinFindNone]
    exact findFirstExisting_append_left _ _ _ _ hPFindSome
  have hAllFind : findFirstExisting env.fs.fileExists (buildSearchCandidates env) =
      some (.rtObj (joinPath P ["lib", "zed", "rt_shim.o"])) := by
    unfold buildSearchCandidates
    rw [hSelf]
    dsimp only
    rw [hParBin, List.append_assoc]
    exact findFirstExisting_append_left _ _ _ _ hAncFind
  simp [resolveRtShimOutcome, hNoObj, hNoC, hAllFind]

/-! ## 6. Master Soundness Theorem -/

/-- Master zero-trust soundness theorem for Issue #18 self-contained
    executable-relative `/proc/self/exe` & `PATH` runtime-shim discovery
    and fail-closed diagnostics. -/
theorem clean_tarball_rt_shim_path_resolve_master_sound :
    -- 1. Every resolved self-executable is absolute, well-formed, and executable.
    (∀ env src p, resolveSelfExe env = some (src, p) →
      p.isAbs = true ∧ PathWf p ∧ env.fs.isExec p = true) ∧
    -- 2. Candidate search is strictly O(1)-bounded (≤ 192 probes) and well-formed.
    (∀ env, (buildSearchCandidates env).length ≤ 192 ∧
      ∀ c, c ∈ buildSearchCandidates env → PathWf c.path) ∧
    -- 3. Every found shim is well-formed and exists; every fail-closed outcome
    --    exits non-zero (BL_ERR_CODE = 1) and never invokes the linker.
    (∀ env shim src, resolveRtShimOutcome env = .found shim src →
      PathWf shim.path ∧ env.fs.fileExists shim.path = true) ∧
    (∀ env code diag, resolveRtShimOutcome env = .failClosed code diag →
      code = BL_ERR_CODE ∧ code ≠ 0 ∧ (stage1LinkGate env).linkInvoked = false) ∧
    -- 4. Clean tarball self-containment via `/proc/self/exe` from any cwd/inPath.
    (∀ env P, P.isAbs = true → PathWf P →
      env.envRtObj = none → env.envRtC = none →
      env.procSelfExe = some (joinPath (joinPath P ["bin"]) ["zedc"]) →
      env.procSelfExeDeleted = false →
      env.fs.isExec (joinPath (joinPath P ["bin"]) ["zedc"]) = true →
      env.fs.fileExists (joinPath P ["lib", "zed", "rt_shim.o"]) = true →
      ∃ shim, resolveRtShimOutcome env = .found shim .searchWalk ∧
        PathWf shim.path ∧ env.fs.fileExists shim.path = true ∧
        (stage1LinkGate env).linkInvoked = true) ∧
    -- 5. Clean tarball self-containment via bare `argv[0]` + `PATH` fallback.
    (∀ env P, env.envRtObj = none → env.envRtC = none →
      validateProcSelfExe env.fs env.procSelfExeDeleted env.procSelfExe = none →
      env.argv0 = .bareName "zedc" →
      findFirstExecInPath env.fs "zedc" env.pathEnv =
        some (joinPath (joinPath P ["bin"]) ["zedc"]) →
      env.fs.fileExists (joinPath P ["share", "zed", "rt_shim.c"]) = true →
      ∃ shim, resolveRtShimOutcome env = .found shim .searchWalk ∧
        PathWf shim.path ∧ env.fs.fileExists shim.path = true ∧
        (stage1LinkGate env).linkInvoked = true) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact resolveSelfExe_sound
  · intro env
    exact ⟨buildSearchCandidates_length_bound env, buildSearchCandidates_preserves_wf env⟩
  · exact found_implies_wf_and_exists
  · exact fail_closed_nonzero_and_no_link
  · intro env P hPAbs hPWf hNoObj hNoC hProc hNotDel hExec hShim
    exact clean_tarball_proc_self_exe_self_contained env P hPAbs hPWf hNoObj hNoC
      hProc hNotDel hExec hShim
  · intro env P hNoObj hNoC hNoProc hArg hPathHit hShimC
    exact clean_tarball_path_fallback_self_contained env P hNoObj hNoC hNoProc hArg hPathHit hShimC

/-! ## 7. Concrete Negative-Control Refutation Theorems -/

/-- Legacy pre-Issue-#18 resolver that ONLY inspects `argv[0]` when it contains
    a slash (ignoring `/proc/self/exe` and `PATH`). -/
def legacyArgv0OnlyCandidates (env : ExecEnv) : List RtShimKind :=
  let exeCands := match env.argv0 with
    | .withSlash p =>
      if pathWfBool p then ancestorRtCands (parentDir (resolveRelative env.cwd p)) else []
    | _ => []
  let inDir := parentDir (resolveRelative env.cwd env.inPath)
  exeCands ++ ancestorRtCands inDir ++ ancestorRtCands env.cwd

def legacyResolveRtShimOutcome (env : ExecEnv) : RtShimResolveOutcome :=
  let cands := legacyArgv0OnlyCandidates env
  match findFirstExisting env.fs.fileExists cands with
  | some shim => .found shim .searchWalk
  | none      => .failClosed BL_ERR_CODE (.shimNotFound cands.length true)

/-- Sample clean tarball paths at `/opt/zed`. -/
def optZedPrefix : PosixPath := ⟨true, ["opt", "zed"]⟩
def optZedBin    : PosixPath := ⟨true, ["opt", "zed", "bin"]⟩
def optZedExe    : PosixPath := ⟨true, ["opt", "zed", "bin", "zedc"]⟩
def optZedRtObj  : PosixPath := ⟨true, ["opt", "zed", "lib", "zed", "rt_shim.o"]⟩
def optZedRtC    : PosixPath := ⟨true, ["opt", "zed", "share", "zed", "rt_shim.c"]⟩
def tmpWorkDir   : PosixPath := ⟨true, ["tmp", "myproject"]⟩
def tmpInputFile : PosixPath := ⟨true, ["tmp", "myproject", "hello.zed"]⟩

/-- Negative Control 1 (Legacy `argv[0]`-Only Resolver Fails on Clean Tarball via `PATH`):
    When `zedc` is installed at `/opt/zed/bin/zedc` with `/opt/zed/lib/zed/rt_shim.o`
    and invoked as bare `argv[0] = "zedc"` via `PATH=/opt/zed/bin` from `/tmp/myproject`,
    the legacy resolver FAILS CLOSED (cannot find any shim), whereas the Issue #18
    resolver SUCCEEDS and selects `/opt/zed/lib/zed/rt_shim.o`. -/
theorem neg1_legacy_argv0_fails_but_issue18_succeeds_on_path_tarball :
    let fs : FsOracle := {
      fileExists := fun p => p == optZedRtObj || p == optZedRtC,
      isExec     := fun p => p == optZedExe
    }
    let env : ExecEnv := {
      procSelfExe        := none,
      procSelfExeDeleted := false,
      argv0              := .bareName "zedc",
      pathEnv            := [.absDir optZedBin],
      cwd                := tmpWorkDir,
      cwdAbs             := rfl,
      cwdWf              := (pathWfBool_iff tmpWorkDir).mp (by decide),
      inPath             := tmpInputFile,
      inPathWf           := (pathWfBool_iff tmpInputFile).mp (by decide),
      envRtObj           := none,
      envRtC             := none,
      fs                 := fs
    }
    (match legacyResolveRtShimOutcome env with
     | .failClosed 1 (.shimNotFound _ true) => true
     | _ => false) = true ∧
    resolveRtShimOutcome env = .found (.rtObj optZedRtObj) .searchWalk ∧
    (stage1LinkGate env).linkInvoked = true := by
  decide

/-- Negative Control 2 (Broken Explicit `ZED_RT_SHIM_OBJ` Fails Closed, No Silent Fallback):
    Even when a valid clean-tarball shim exists at `/opt/zed/lib/zed/rt_shim.o` and
    `/proc/self/exe` points to `/opt/zed/bin/zedc`, setting `ZED_RT_SHIM_OBJ` to a
    non-existent path `/nonexistent/rt_shim.o` MUST fail closed with `.envObjMissing`
    and `linkInvoked = false` (never silently linking a different shim). -/
theorem neg2_broken_env_override_fails_closed_no_fallback :
    let badObj : PosixPath := ⟨true, ["nonexistent", "rt_shim.o"]⟩
    let fs : FsOracle := {
      fileExists := fun p => p == optZedRtObj,
      isExec     := fun p => p == optZedExe
    }
    let env : ExecEnv := {
      procSelfExe        := some optZedExe,
      procSelfExeDeleted := false,
      argv0              := .bareName "zedc",
      pathEnv            := [.absDir optZedBin],
      cwd                := tmpWorkDir,
      cwdAbs             := rfl,
      cwdWf              := (pathWfBool_iff tmpWorkDir).mp (by decide),
      inPath             := tmpInputFile,
      inPathWf           := (pathWfBool_iff tmpInputFile).mp (by decide),
      envRtObj           := some badObj,
      envRtC             := none,
      fs                 := fs
    }
    resolveRtShimOutcome env = .failClosed BL_ERR_CODE (.envObjMissing badObj) ∧
    (stage1LinkGate env).linkInvoked = false ∧
    (stage1LinkGate env).exitCode = 1 := by
  decide

/-- Negative Control 3 (Deleted `/proc/self/exe` Target Rejected, Stale Prefix Ignored):
    When `/proc/self/exe` points to a deleted binary (`procSelfExeDeleted = true`) at
    `/opt/stale/bin/zedc`, `validateProcSelfExe` rejects it so `/opt/stale/lib/zed/rt_shim.o`
    is NEVER used; resolution falls back cleanly to `PATH` (`/opt/zed/bin/zedc`) and
    selects `/opt/zed/lib/zed/rt_shim.o`. -/
theorem neg3_deleted_proc_self_exe_rejected_and_falls_back :
    let staleExe : PosixPath := ⟨true, ["opt", "stale", "bin", "zedc"]⟩
    let staleObj : PosixPath := ⟨true, ["opt", "stale", "lib", "zed", "rt_shim.o"]⟩
    let fs : FsOracle := {
      fileExists := fun p => p == staleObj || p == optZedRtObj,
      isExec     := fun p => p == staleExe || p == optZedExe
    }
    let env : ExecEnv := {
      procSelfExe        := some staleExe,
      procSelfExeDeleted := true,
      argv0              := .bareName "zedc",
      pathEnv            := [.absDir optZedBin],
      cwd                := tmpWorkDir,
      cwdAbs             := rfl,
      cwdWf              := (pathWfBool_iff tmpWorkDir).mp (by decide),
      inPath             := tmpInputFile,
      inPathWf           := (pathWfBool_iff tmpInputFile).mp (by decide),
      envRtObj           := none,
      envRtC             := none,
      fs                 := fs
    }
    resolveSelfExe env = some (.pathSearch, optZedExe) ∧
    resolveRtShimOutcome env = .found (.rtObj optZedRtObj) .searchWalk ∧
    resolveRtShimOutcome env ≠ .found (.rtObj staleObj) .searchWalk := by
  decide

/-- Negative Control 4 (Empty & Relative `PATH` Entries Cannot Hijack Resolution):
    When `PATH` has leading empty (`""`) and relative (`"."`) entries and a decoy
    `rt_shim.o` is placed in `cwd` alongside a decoy `./zedc`, hardened `PATH` search
    strictly skips non-absolute entries, resolves the legitimate `/opt/zed/bin/zedc`,
    and picks `/opt/zed/lib/zed/rt_shim.o` (NOT the CWD decoy `/tmp/myproject/rt_shim.o`). -/
theorem neg4_empty_and_relative_path_entries_cannot_hijack :
    let decoyExe : PosixPath := ⟨true, ["tmp", "myproject", "zedc"]⟩
    let decoyObj : PosixPath := ⟨true, ["tmp", "myproject", "rt_shim.o"]⟩
    let fs : FsOracle := {
      fileExists := fun p => p == decoyObj || p == optZedRtObj,
      isExec     := fun p => p == decoyExe || p == optZedExe
    }
    let env : ExecEnv := {
      procSelfExe        := none,
      procSelfExeDeleted := false,
      argv0              := .bareName "zedc",
      pathEnv            := [.emptyEntry, .relDir ["."], .absDir optZedBin],
      cwd                := tmpWorkDir,
      cwdAbs             := rfl,
      cwdWf              := (pathWfBool_iff tmpWorkDir).mp (by decide),
      inPath             := tmpInputFile,
      inPathWf           := (pathWfBool_iff tmpInputFile).mp (by decide),
      envRtObj           := none,
      envRtC             := none,
      fs                 := fs
    }
    resolveSelfExe env = some (.pathSearch, optZedExe) ∧
    resolveRtShimOutcome env = .found (.rtObj optZedRtObj) .searchWalk ∧
    resolveRtShimOutcome env ≠ .found (.rtObj decoyObj) .searchWalk := by
  decide

/-- Negative Control 5 (Symlink Wrapper `/usr/local/bin/zedc -> /opt/zed/bin/zedc`
    vs. Missing Shim Everywhere Fail-Closed):
    Part A: Symlinked `/usr/local/bin/zedc` resolved via `/proc/self/exe = /opt/zed/bin/zedc`
    finds `/opt/zed/lib/zed/rt_shim.o` even when `/usr/local/bin` has no shim.
    Part B: When no shim exists anywhere in the filesystem, resolution fails closed
    with `exitCode = 1`, `hintEnvVars = true`, and `linkInvoked = false`. -/
theorem neg5_symlink_resolution_and_total_absence_fail_closed :
    let usrLocalBin : PosixPath := ⟨true, ["usr", "local", "bin"]⟩
    let usrLocalExe : PosixPath := ⟨true, ["usr", "local", "bin", "zedc"]⟩
    let fsSymlink : FsOracle := {
      fileExists := fun p => p == optZedRtObj,
      isExec     := fun p => p == usrLocalExe || p == optZedExe
    }
    let envSymlink : ExecEnv := {
      procSelfExe        := some optZedExe,
      procSelfExeDeleted := false,
      argv0              := .withSlash usrLocalExe,
      pathEnv            := [.absDir usrLocalBin],
      cwd                := tmpWorkDir,
      cwdAbs             := rfl,
      cwdWf              := (pathWfBool_iff tmpWorkDir).mp (by decide),
      inPath             := tmpInputFile,
      inPathWf           := (pathWfBool_iff tmpInputFile).mp (by decide),
      envRtObj           := none,
      envRtC             := none,
      fs                 := fsSymlink
    }
    let fsEmpty : FsOracle := {
      fileExists := fun _ => false,
      isExec     := fun p => p == optZedExe
    }
    let envEmpty : ExecEnv := {
      procSelfExe        := some optZedExe,
      procSelfExeDeleted := false,
      argv0              := .bareName "zedc",
      pathEnv            := [.absDir optZedBin],
      cwd                := tmpWorkDir,
      cwdAbs             := rfl,
      cwdWf              := (pathWfBool_iff tmpWorkDir).mp (by decide),
      inPath             := tmpInputFile,
      inPathWf           := (pathWfBool_iff tmpInputFile).mp (by decide),
      envRtObj           := none,
      envRtC             := none,
      fs                 := fsEmpty
    }
    resolveSelfExe envSymlink = some (.procSelfExe, optZedExe) ∧
    resolveRtShimOutcome envSymlink = .found (.rtObj optZedRtObj) .searchWalk ∧
    (match resolveRtShimOutcome envEmpty with
     | .failClosed 1 (.shimNotFound _ true) => true
     | _ => false) = true ∧
    (stage1LinkGate envEmpty).linkInvoked = false := by
  decide

end CleanTarballRtShimPathResolve

/-! ## 8. Kernel Axiom Verification -/

#print axioms CleanTarballRtShimPathResolve.clean_tarball_rt_shim_path_resolve_master_sound
