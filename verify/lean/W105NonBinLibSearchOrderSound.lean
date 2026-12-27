/-!
# `zedc-cross` Non-`bin/lib` Dynlib Search Order Soundness

Standalone zero-trust Lean 4 formalization (zero `import`, zero `sorry`, zero `admit`,
zero custom `axiom`, zero `opaque`, zero `unsafe`, zero `partial`, zero `native_decide`,
zero `#eval`, zero warnings) of the `zedc-cross` dynamic backend library directory
search priority and the anti-`<prefix>/bin/lib/` structural invariant:

  `--backend-dir` > `$ZED_BACKEND_DIR` > `<prefix>/lib64/zed/backends`
    > `<prefix>/lib/zed/backends` > `<exe_dir>/backends`

## Main Theorems Proved

1. **Strict 5-Tier Search Priority & Rank Injectivity**:
   - `originRank_injective` and `originRank_chain`: strict total order
     `0 < 1 < 2 < 3 < 4` across the five `SearchOrigin` tiers.
   - `rawSearchOrder_strictly_ranked` and `searchPlan_strictly_ranked`: every
     `SearchConfig` yields a strictly rank-ordered search plan before and after
     deduplication.
2. **Deduplication Soundness**:
   - `searchPlan_nodup_dirs`: no directory is probed twice in `searchPlan cfg`.
   - `searchPlan_dir_mem_iff`: deduplication preserves the exact set of candidate
     directories (neither dropping nor fabricating entries).
   - `searchPlan_first_occurrence_wins`: whenever two tiers produce the same
     directory, deduplication retains strictly the higher-priority (lower-rank) origin.
3. **Priority-Optimal Backend Resolution**:
   - `resolveBackend_minimal_rank`: any resolved entry `chosen` exists and has
     strictly smaller `originRank` than every other matching entry in `searchPlan cfg`.
   - Tier-by-tier override theorems:
     - `resolveBackend_cli_overrides_all` (`--backend-dir` beats all lower tiers)
     - `resolveBackend_env_overrides_lower` (`$ZED_BACKEND_DIR` beats `lib64`, `lib`, `exe_dir`)
     - `resolveBackend_lib64_overrides_lib_and_exe` (`<prefix>/lib64/zed/backends` beats `lib` and `exe_dir`)
     - `resolveBackend_lib_overrides_exe` (`<prefix>/lib/zed/backends` beats `<exe_dir>/backends`)
     - `resolveBackend_exe_fallback` (`<exe_dir>/backends` is selected when tiers 0–3 miss)
   - `resolveBackend_none_iff`: resolution returns `none` iff every candidate directory misses.
4. **Anti-`<prefix>/bin/lib/` Structural Invariant (Unconditional & Global)**:
   - `derivePrefix_bin_exe`: for any normalized executable path `pfx ++ ["bin", name]`,
     `exeDir` is `pfx ++ ["bin"]` and `derivePrefix` strips the trailing `"bin"` to `pfx`.
   - `exeDerivedDirs_pairwise_distinct_bin_exe`: the three executable-derived directories
     `<prefix>/lib64/zed/backends`, `<prefix>/lib/zed/backends`, and `<prefix>/bin/backends`
     are pairwise distinct for all `pfx` and `name`.
   - `never_generates_prefix_bin_lib` and `never_generates_prefix_bin_lib64`:
     for ANY `pfx : NormPath`, ANY executable `name : PathSeg`, and ANY trailing suffix
     `suf : NormPath`, NO executable-derived candidate is `pfx ++ ["bin", "lib"] ++ suf`
     or `pfx ++ ["bin", "lib64"] ++ suf`.
   - `exeDerivedDirs_globally_no_bin_lib` and `searchPlan_globally_no_bin_lib`:
     if `pfx` has no contiguous `["bin", "lib"]` / `["bin", "lib64"]` and does not end
     in `"bin"`, then NO executable-derived candidate (and no entry in `searchPlan cfg`
     under clean CLI/env overrides) contains `["bin", "lib"]` or `["bin", "lib64"]`
     anywhere as a contiguous segment sequence.
5. **String-Level Canonical Path Rendering & Necessity Counterexample**:
   - `renderDirPath_injective_on_norm`: canonical directory rendering is injective on
     well-formed normalized paths, lifting segment-level exclusion directly to string
     inequality (`renderDirPath d ≠ renderDirPath (pfx ++ ["bin", "lib"] ++ suf)`).
   - `naive_resolver_violates_non_bin_lib`: omitting trailing-`bin` stripping produces
     `/usr/bin/lib/zed/backends/` for `/usr/bin/zedc-cross`, proving that stripping
     trailing `bin` is mathematically necessary.
-/

namespace W105NonBinLibSearchOrderSound

/-! ## 1. Normalized POSIX Path Model & Segment Helpers -/

/-- A single normalized path segment (e.g. `"usr"`, `"local"`, `"bin"`, `"zedc-cross"`). -/
abbrev PathSeg := String

/-- A normalized absolute POSIX path represented as its ordered list of segments
    after the leading `'/'` (so `[]` denotes `"/"`, and `["usr", "bin", "zedc-cross"]`
    denotes `"/usr/bin/zedc-cross"`). -/
abbrev NormPath := List PathSeg

/-- A segment is well-formed in a normalized POSIX path when it is non-empty,
    not `"."` or `".."`, and contains no `'/'` separator character. -/
def ValidSeg (s : PathSeg) : Prop :=
  s ≠ "" ∧ s ≠ "." ∧ s ≠ ".." ∧ ∀ c ∈ s.toList, c ≠ '/'

/-- A normalized path has exclusively well-formed segments. -/
def IsNormPath (p : NormPath) : Prop :=
  ∀ s ∈ p, ValidSeg s

/-- Total `dropLast` on lists, dropping the final element if present. -/
def dropLast {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: y :: rest => x :: dropLast (y :: rest)

/-- Total `lastSeg?` returning the final element of a list if non-empty. -/
def lastSeg? {α : Type} : List α → Option α
  | [] => none
  | [x] => some x
  | _ :: y :: rest => lastSeg? (y :: rest)

theorem dropLast_append_singleton {α : Type} (xs : List α) (a : α) :
    dropLast (xs ++ [a]) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [List.cons_append, dropLast]
          exact congrArg (List.cons x) ih

theorem lastSeg?_append_singleton {α : Type} (xs : List α) (a : α) :
    lastSeg? (xs ++ [a]) = some a := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
      cases xs with
      | nil => rfl
      | cons y ys =>
          simp only [List.cons_append, lastSeg?]
          exact ih

theorem isNormPath_append_iff {p q : NormPath} :
    IsNormPath (p ++ q) ↔ IsNormPath p ∧ IsNormPath q := by
  constructor
  · intro h
    exact ⟨fun s hs => h s (List.mem_append_left q hs),
           fun s hs => h s (List.mem_append_right p hs)⟩
  · intro ⟨hp, hq⟩ s hs
    cases List.mem_append.mp hs with
    | inl h => exact hp s h
    | inr h => exact hq s h

theorem validSeg_lib64 : ValidSeg "lib64" := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro c hc
  simp at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl <;> decide

theorem validSeg_lib : ValidSeg "lib" := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro c hc
  simp at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem validSeg_zed : ValidSeg "zed" := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro c hc
  simp at hc
  rcases hc with rfl | rfl | rfl <;> decide

theorem validSeg_backends : ValidSeg "backends" := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro c hc
  simp at hc
  rcases hc with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem validSeg_bin : ValidSeg "bin" := by
  refine ⟨by decide, by decide, by decide, ?_⟩
  intro c hc
  simp at hc
  rcases hc with rfl | rfl | rfl <;> decide

/-! ## 2. Executable Directory, Prefix Derivation & Contiguous-Sublist Predicates -/

/-- Parent directory of a normalized executable path (`dropLast exe`). -/
def exeDir (exe : NormPath) : NormPath :=
  dropLast exe

/-- Strips a single trailing `"bin"` segment from a directory path so that
    `<prefix>/bin` normalizes to `<prefix>`. -/
def stripTrailingBin (dir : NormPath) : NormPath :=
  if lastSeg? dir = some "bin" then dropLast dir else dir

/-- Derives the installation prefix from a normalized executable path by taking
    its parent directory and stripping any trailing `"bin"` segment. -/
def derivePrefix (exe : NormPath) : NormPath :=
  stripTrailingBin (exeDir exe)

/-- Predicate stating that `sub` occurs as a contiguous slice inside `path`. -/
def ContainsContiguous (sub path : NormPath) : Prop :=
  ∃ pre suf : NormPath, path = pre ++ sub ++ suf

/-- A normalized path is `bin/lib`-free when it contains neither `["bin", "lib"]`
    nor `["bin", "lib64"]` as a contiguous segment slice. -/
def NoBinLib (path : NormPath) : Prop :=
  ¬ ContainsContiguous ["bin", "lib"] path ∧ ¬ ContainsContiguous ["bin", "lib64"] path

theorem exeDir_bin_exe (pfx : NormPath) (name : PathSeg) :
    exeDir (pfx ++ ["bin", name]) = pfx ++ ["bin"] := by
  have h : pfx ++ ["bin", name] = (pfx ++ ["bin"]) ++ [name] := by simp
  rw [exeDir, h, dropLast_append_singleton]

theorem stripTrailingBin_append_bin (pfx : NormPath) :
    stripTrailingBin (pfx ++ ["bin"]) = pfx := by
  simp [stripTrailingBin, lastSeg?_append_singleton, dropLast_append_singleton]

/-- Theorem 1: For any normalized executable path ending in `/bin/<name>`,
    `exeDir` is `<prefix>/bin` and `derivePrefix` recovers `<prefix>` exactly. -/
theorem derivePrefix_bin_exe (pfx : NormPath) (name : PathSeg) :
    exeDir (pfx ++ ["bin", name]) = pfx ++ ["bin"] ∧
    derivePrefix (pfx ++ ["bin", name]) = pfx := by
  refine ⟨exeDir_bin_exe pfx name, ?_⟩
  rw [derivePrefix, exeDir_bin_exe, stripTrailingBin_append_bin]

/-! ## 3. `zedc-cross` 5-Tier Dynlib Search Priority Model -/

/-- Provenance of a candidate backend directory in strict priority order:
    `--backend-dir` > `$ZED_BACKEND_DIR` > `<prefix>/lib64/zed/backends`
      > `<prefix>/lib/zed/backends` > `<exe_dir>/backends`. -/
inductive SearchOrigin where
  | cliBackendDir
  | envBackendDir
  | prefixLib64
  | prefixLib
  | exeDirBackends
  deriving DecidableEq

/-- Numeric priority rank (lower rank = higher search priority). -/
def originRank : SearchOrigin → Nat
  | .cliBackendDir  => 0
  | .envBackendDir  => 1
  | .prefixLib64    => 2
  | .prefixLib      => 3
  | .exeDirBackends => 4

/-- Theorem 2: `originRank` is injective and strictly orders all five search tiers. -/
theorem originRank_injective {o₁ o₂ : SearchOrigin}
    (h : originRank o₁ = originRank o₂) : o₁ = o₂ := by
  cases o₁ <;> cases o₂ <;> simp [originRank] at h <;> rfl

theorem originRank_chain :
    originRank .cliBackendDir < originRank .envBackendDir ∧
    originRank .envBackendDir < originRank .prefixLib64 ∧
    originRank .prefixLib64 < originRank .prefixLib ∧
    originRank .prefixLib < originRank .exeDirBackends := by
  decide

/-- A candidate backend directory paired with its search-priority provenance. -/
structure SearchEntry where
  dir : NormPath
  origin : SearchOrigin
  deriving DecidableEq

/-- Configuration inputs to the `zedc-cross` backend directory resolver. -/
structure SearchConfig where
  cliBackendDir : Option NormPath
  envBackendDir : Option NormPath
  exePath : NormPath
  deriving DecidableEq

/-- Tier 2 candidate directory: `<prefix>/lib64/zed/backends`. -/
def prefixLib64Dir (exe : NormPath) : NormPath :=
  derivePrefix exe ++ ["lib64", "zed", "backends"]

/-- Tier 3 candidate directory: `<prefix>/lib/zed/backends`. -/
def prefixLibDir (exe : NormPath) : NormPath :=
  derivePrefix exe ++ ["lib", "zed", "backends"]

/-- Tier 4 candidate directory: `<exe_dir>/backends`. -/
def exeBackendsDir (exe : NormPath) : NormPath :=
  exeDir exe ++ ["backends"]

/-- The three executable-derived backend directories in exact priority order. -/
def exeDerivedDirs (exe : NormPath) : List NormPath :=
  [prefixLib64Dir exe, prefixLibDir exe, exeBackendsDir exe]

/-- Raw (pre-deduplication) search list in exact 5-tier priority order. -/
def rawSearchOrder (cfg : SearchConfig) : List SearchEntry :=
  let cliPart : List SearchEntry :=
    match cfg.cliBackendDir with
    | some d => [⟨d, .cliBackendDir⟩]
    | none => []
  let envPart : List SearchEntry :=
    match cfg.envBackendDir with
    | some d => [⟨d, .envBackendDir⟩]
    | none => []
  cliPart ++ envPart ++
    [ ⟨prefixLib64Dir cfg.exePath, .prefixLib64⟩
    , ⟨prefixLibDir cfg.exePath, .prefixLib⟩
    , ⟨exeBackendsDir cfg.exePath, .exeDirBackends⟩ ]

/-- First-occurrence-preserving deduplication by `SearchEntry.dir`. -/
def dedupByDirAux (seen : List NormPath) : List SearchEntry → List SearchEntry
  | [] => []
  | e :: rest =>
      if e.dir ∈ seen then dedupByDirAux seen rest
      else e :: dedupByDirAux (e.dir :: seen) rest

/-- Deduplicate a raw search order by directory path, preserving the highest-priority
    (earliest) occurrence of every directory. -/
def dedupByDir (entries : List SearchEntry) : List SearchEntry :=
  dedupByDirAux [] entries

/-- Canonical `zedc-cross` backend directory search plan. -/
def searchPlan (cfg : SearchConfig) : List SearchEntry :=
  dedupByDir (rawSearchOrder cfg)

/-- First-match resolution against an abstract filesystem predicate `existsLib`. -/
def resolveBackend (cfg : SearchConfig) (existsLib : NormPath → Bool) : Option SearchEntry :=
  (searchPlan cfg).find? (fun e => existsLib e.dir)

/-! ## 4. Strict Priority Ordering & Deduplication Soundness -/

/-- Every entry in `entries` has strictly greater `originRank` than all preceding entries. -/
def StrictlyRanked : List SearchEntry → Prop
  | [] => True
  | e :: rest =>
      (∀ e' ∈ rest, originRank e.origin < originRank e'.origin) ∧ StrictlyRanked rest

private theorem mem_dedupByDirAux_imp_mem (seen : List NormPath)
    (entries : List SearchEntry) {e : SearchEntry}
    (h : e ∈ dedupByDirAux seen entries) : e ∈ entries := by
  induction entries generalizing seen with
  | nil => cases h
  | cons a rest ih =>
      simp only [dedupByDirAux] at h
      split at h
      · exact List.mem_cons_of_mem a (ih seen h)
      · cases List.mem_cons.mp h with
        | inl heq => exact heq ▸ List.mem_cons_self
        | inr htail => exact List.mem_cons_of_mem a (ih (a.dir :: seen) htail)

private theorem mem_dedupByDirAux_not_in_seen (seen : List NormPath)
    (entries : List SearchEntry) {e : SearchEntry}
    (h : e ∈ dedupByDirAux seen entries) : e.dir ∉ seen := by
  induction entries generalizing seen with
  | nil => cases h
  | cons a rest ih =>
      simp only [dedupByDirAux] at h
      split at h
      · exact ih seen h
      · rename_i hnot
        cases List.mem_cons.mp h with
        | inl heq => exact heq ▸ hnot
        | inr htail =>
            have hns := ih (a.dir :: seen) htail
            intro hmem
            exact hns (List.mem_cons_of_mem a.dir hmem)

private theorem dedupByDirAux_preserves_strictly_ranked (seen : List NormPath)
    (entries : List SearchEntry) (hs : StrictlyRanked entries) :
    StrictlyRanked (dedupByDirAux seen entries) := by
  induction entries generalizing seen with
  | nil => trivial
  | cons a rest ih =>
      rcases hs with ⟨hlt, hrest⟩
      simp only [dedupByDirAux]
      split
      · exact ih seen hrest
      · refine ⟨?_, ih (a.dir :: seen) hrest⟩
        intro e' he'
        exact hlt e' (mem_dedupByDirAux_imp_mem (a.dir :: seen) rest he')

private theorem dedupByDirAux_nodup_dirs (seen : List NormPath)
    (entries : List SearchEntry) :
    ((dedupByDirAux seen entries).map SearchEntry.dir).Nodup := by
  induction entries generalizing seen with
  | nil => exact List.nodup_nil
  | cons a rest ih =>
      simp only [dedupByDirAux]
      split
      · exact ih seen
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (a.dir :: seen)⟩
        intro hmem
        rcases List.mem_map.mp hmem with ⟨e, he, hdir⟩
        have hns := mem_dedupByDirAux_not_in_seen (a.dir :: seen) rest he
        rw [hdir] at hns
        exact hns List.mem_cons_self

private theorem mem_map_dir_dedupByDirAux_iff (seen : List NormPath)
    (entries : List SearchEntry) (d : NormPath) :
    d ∈ (dedupByDirAux seen entries).map SearchEntry.dir ↔
      d ∉ seen ∧ d ∈ entries.map SearchEntry.dir := by
  induction entries generalizing seen with
  | nil => simp [dedupByDirAux]
  | cons a rest ih =>
      simp only [dedupByDirAux, List.map_cons]
      split
      · rename_i hain
        rw [ih seen]
        constructor
        · intro ⟨hnot, hmem⟩
          exact ⟨hnot, List.mem_cons_of_mem a.dir hmem⟩
        · intro ⟨hnot, hmem⟩
          cases List.mem_cons.mp hmem with
          | inl heq => exact absurd (heq ▸ hain) hnot
          | inr htail => exact ⟨hnot, htail⟩
      · rename_i hanot
        simp only [List.map_cons, List.mem_cons]
        rw [ih (a.dir :: seen)]
        constructor
        · intro h
          cases h with
          | inl heq =>
              subst heq
              exact ⟨hanot, Or.inl rfl⟩
          | inr hrest =>
              rcases hrest with ⟨hnot, hmem⟩
              exact ⟨fun hs => hnot (List.mem_cons_of_mem a.dir hs), Or.inr hmem⟩
        · intro ⟨hnot, hmem⟩
          cases hmem with
          | inl heq => exact Or.inl heq
          | inr htail =>
              by_cases hda : d = a.dir
              · exact Or.inl hda
              · refine Or.inr ⟨?_, htail⟩
                intro hcons
                cases List.mem_cons.mp hcons with
                | inl heq => exact hda heq
                | inr hs => exact hnot hs

/-- Theorem 3: `rawSearchOrder cfg` is strictly rank-ordered for every configuration. -/
theorem rawSearchOrder_strictly_ranked (cfg : SearchConfig) :
    StrictlyRanked (rawSearchOrder cfg) := by
  rcases cfg with ⟨cli, env, exe⟩
  cases cli <;> cases env <;>
    simp [rawSearchOrder, StrictlyRanked, originRank]

/-- Theorem 4: Deduplication preserves strict rank ordering, so `searchPlan cfg`
    is strictly rank-ordered for every configuration. -/
theorem searchPlan_strictly_ranked (cfg : SearchConfig) :
    StrictlyRanked (searchPlan cfg) :=
  dedupByDirAux_preserves_strictly_ranked [] (rawSearchOrder cfg)
    (rawSearchOrder_strictly_ranked cfg)

/-- Theorem 5: Every directory in `searchPlan cfg` appears at most once (no duplicate probes). -/
theorem searchPlan_nodup_dirs (cfg : SearchConfig) :
    ((searchPlan cfg).map SearchEntry.dir).Nodup :=
  dedupByDirAux_nodup_dirs [] (rawSearchOrder cfg)

/-- Theorem 6: Deduplication preserves the exact set of candidate directories. -/
theorem searchPlan_dir_mem_iff (cfg : SearchConfig) (d : NormPath) :
    d ∈ (searchPlan cfg).map SearchEntry.dir ↔
      d ∈ (rawSearchOrder cfg).map SearchEntry.dir := by
  have h := mem_map_dir_dedupByDirAux_iff [] (rawSearchOrder cfg) d
  simpa [searchPlan, dedupByDir] using h

private theorem dedupByDirAux_first_occurrence_wins (seen : List NormPath)
    (entries : List SearchEntry) (hs : StrictlyRanked entries)
    {e₁ e₂ : SearchEntry} (h1 : e₁ ∈ entries) (h2 : e₂ ∈ dedupByDirAux seen entries)
    (hdir : e₁.dir = e₂.dir) (hnot : e₁.dir ∉ seen) :
    originRank e₂.origin ≤ originRank e₁.origin := by
  induction entries generalizing seen with
  | nil => cases h1
  | cons a rest ih =>
      rcases hs with ⟨hlt, hrest⟩
      simp only [dedupByDirAux] at h2
      split at h2
      · rename_i hain
        cases List.mem_cons.mp h1 with
        | inl heq => exact absurd (heq ▸ hain) hnot
        | inr h1rest => exact ih seen hrest h1rest h2 hnot
      · rename_i hanot
        cases List.mem_cons.mp h2 with
        | inl h2eq =>
            subst h2eq
            cases List.mem_cons.mp h1 with
            | inl h1eq => subst h1eq; exact Nat.le_refl _
            | inr h1rest => exact Nat.le_of_lt (hlt e₁ h1rest)
        | inr h2tail =>
            have hns := mem_dedupByDirAux_not_in_seen (a.dir :: seen) rest h2tail
            have hneq : e₂.dir ≠ a.dir := fun heq => hns (heq ▸ List.mem_cons_self)
            cases List.mem_cons.mp h1 with
            | inl h1eq =>
                subst h1eq
                exact absurd hdir.symm hneq
            | inr h1rest =>
                have hnot' : e₁.dir ∉ a.dir :: seen := by
                  intro hm
                  cases List.mem_cons.mp hm with
                  | inl heq => exact hneq (hdir ▸ heq)
                  | inr hms => exact hnot hms
                exact ih (a.dir :: seen) hrest h1rest h2tail hnot'

/-- Theorem 7: When two tiers in `rawSearchOrder cfg` yield the same directory,
    `searchPlan cfg` retains the entry with strictly higher priority (smaller rank). -/
theorem searchPlan_first_occurrence_wins (cfg : SearchConfig)
    {e_raw e_kept : SearchEntry}
    (hraw : e_raw ∈ rawSearchOrder cfg)
    (hkept : e_kept ∈ searchPlan cfg)
    (hdir : e_raw.dir = e_kept.dir) :
    originRank e_kept.origin ≤ originRank e_raw.origin :=
  dedupByDirAux_first_occurrence_wins [] (rawSearchOrder cfg)
    (rawSearchOrder_strictly_ranked cfg) hraw hkept hdir (by simp)

/-! ## 5. Priority-Optimal Resolution & Tier Override Theorems -/

private theorem find?_strictly_ranked_minimal (entries : List SearchEntry)
    (p : SearchEntry → Bool) (hs : StrictlyRanked entries)
    {chosen : SearchEntry} (hf : entries.find? p = some chosen) :
    chosen ∈ entries ∧ p chosen = true ∧
    ∀ other ∈ entries, p other = true →
      originRank chosen.origin ≤ originRank other.origin ∧
      (other ≠ chosen → originRank chosen.origin < originRank other.origin) := by
  induction entries with
  | nil => simp at hf
  | cons a rest ih =>
      rcases hs with ⟨hlt, hrest⟩
      simp only [List.find?] at hf
      cases hpa : p a with
      | true =>
          rw [hpa] at hf
          injection hf with hca
          subst hca
          refine ⟨List.mem_cons_self, hpa, ?_⟩
          intro other hm hp
          cases List.mem_cons.mp hm with
          | inl heq =>
              subst heq
              exact ⟨Nat.le_refl _, fun hne => absurd rfl hne⟩
          | inr htail =>
              have hlt' := hlt other htail
              exact ⟨Nat.le_of_lt hlt', fun _ => hlt'⟩
      | false =>
          rw [hpa] at hf
          rcases ih hrest hf with ⟨hmem, hpc, hmin⟩
          refine ⟨List.mem_cons_of_mem a hmem, hpc, ?_⟩
          intro other hm hp
          cases List.mem_cons.mp hm with
          | inl heq =>
              subst heq
              rw [hpa] at hp
              cases hp
          | inr htail => exact hmin other htail hp

/-- Theorem 8 (Priority Optimality): Whenever `resolveBackend cfg existsLib = some chosen`,
    `chosen` belongs to `searchPlan cfg`, contains the library, and has strictly smaller
    `originRank` than every other matching candidate in `searchPlan cfg`. -/
theorem resolveBackend_minimal_rank (cfg : SearchConfig) (existsLib : NormPath → Bool)
    {chosen : SearchEntry} (h : resolveBackend cfg existsLib = some chosen) :
    chosen ∈ searchPlan cfg ∧ existsLib chosen.dir = true ∧
    ∀ other ∈ searchPlan cfg, existsLib other.dir = true →
      originRank chosen.origin ≤ originRank other.origin ∧
      (other ≠ chosen → originRank chosen.origin < originRank other.origin) :=
  find?_strictly_ranked_minimal (searchPlan cfg) (fun e => existsLib e.dir)
    (searchPlan_strictly_ranked cfg) h

/-- Theorem 9: `--backend-dir` unconditionally overrides `$ZED_BACKEND_DIR`,
    `<prefix>/lib64/zed/backends`, `<prefix>/lib/zed/backends`, and `<exe_dir>/backends`. -/
theorem resolveBackend_cli_overrides_all (d : NormPath) (env : Option NormPath)
    (exe : NormPath) (existsLib : NormPath → Bool) (hd : existsLib d = true) :
    resolveBackend ⟨some d, env, exe⟩ existsLib = some ⟨d, .cliBackendDir⟩ := by
  simp [resolveBackend, searchPlan, dedupByDir, dedupByDirAux, rawSearchOrder, hd]

/-- Theorem 10: `$ZED_BACKEND_DIR` overrides all executable-derived directories
    when `--backend-dir` is absent (or misses). -/
theorem resolveBackend_env_overrides_lower (d : NormPath) (exe : NormPath)
    (existsLib : NormPath → Bool) (hd : existsLib d = true) :
    resolveBackend ⟨none, some d, exe⟩ existsLib = some ⟨d, .envBackendDir⟩ := by
  simp [resolveBackend, searchPlan, dedupByDir, dedupByDirAux, rawSearchOrder, hd]

theorem resolveBackend_env_overrides_when_cli_misses (d_cli d_env : NormPath)
    (exe : NormPath) (existsLib : NormPath → Bool)
    (hcli : existsLib d_cli = false) (henv : existsLib d_env = true) :
    resolveBackend ⟨some d_cli, some d_env, exe⟩ existsLib = some ⟨d_env, .envBackendDir⟩ := by
  have hne : d_env ≠ d_cli := by
    intro heq
    rw [heq, hcli] at henv
    cases henv
  simp [resolveBackend, searchPlan, dedupByDir, dedupByDirAux, rawSearchOrder, hcli, henv, hne]

/-- Theorem 11: `<prefix>/lib64/zed/backends` overrides `<prefix>/lib/zed/backends`
    and `<exe_dir>/backends` when neither `--backend-dir` nor `$ZED_BACKEND_DIR` matches. -/
theorem resolveBackend_lib64_overrides_lib_and_exe (exe : NormPath)
    (existsLib : NormPath → Bool) (h64 : existsLib (prefixLib64Dir exe) = true) :
    resolveBackend ⟨none, none, exe⟩ existsLib =
      some ⟨prefixLib64Dir exe, .prefixLib64⟩ := by
  simp [resolveBackend, searchPlan, dedupByDir, dedupByDirAux, rawSearchOrder, h64]

/-- Theorem 12: `<prefix>/lib/zed/backends` overrides `<exe_dir>/backends` when
    tiers 0–2 miss. -/
theorem resolveBackend_lib_overrides_exe (exe : NormPath)
    (existsLib : NormPath → Bool)
    (h64 : existsLib (prefixLib64Dir exe) = false)
    (hlib : existsLib (prefixLibDir exe) = true) :
    resolveBackend ⟨none, none, exe⟩ existsLib =
      some ⟨prefixLibDir exe, .prefixLib⟩ := by
  have hne : prefixLibDir exe ≠ prefixLib64Dir exe := by
    intro heq
    rw [heq, h64] at hlib
    cases hlib
  simp [resolveBackend, searchPlan, dedupByDir, dedupByDirAux, rawSearchOrder, h64, hlib, hne]

/-- Theorem 13: `<exe_dir>/backends` is selected as the final fallback when tiers 0–3 miss. -/
theorem resolveBackend_exe_fallback (exe : NormPath)
    (existsLib : NormPath → Bool)
    (h64 : existsLib (prefixLib64Dir exe) = false)
    (hlib : existsLib (prefixLibDir exe) = false)
    (hexe : existsLib (exeBackendsDir exe) = true) :
    resolveBackend ⟨none, none, exe⟩ existsLib =
      some ⟨exeBackendsDir exe, .exeDirBackends⟩ := by
  have hne1 : prefixLibDir exe ≠ prefixLib64Dir exe := by
    simp [prefixLibDir, prefixLib64Dir]
  have hne2 : exeBackendsDir exe ≠ prefixLibDir exe := by
    intro heq
    rw [heq, hlib] at hexe
    cases hexe
  have hne3 : exeBackendsDir exe ≠ prefixLib64Dir exe := by
    intro heq
    rw [heq, h64] at hexe
    cases hexe
  simp [resolveBackend, searchPlan, dedupByDir, dedupByDirAux, rawSearchOrder,
        h64, hlib, hexe, hne1, hne2, hne3]

private theorem find?_eq_none_iff {α : Type} (xs : List α) (p : α → Bool) :
    xs.find? p = none ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp
  | cons a rest ih =>
      simp only [List.find?]
      cases hpa : p a with
      | true =>
          constructor
          · intro h; cases h
          · intro h
            have hfalse := h a List.mem_cons_self
            rw [hpa] at hfalse
            cases hfalse
      | false =>
          rw [ih]
          constructor
          · intro h x hx
            cases List.mem_cons.mp hx with
            | inl heq => exact heq ▸ hpa
            | inr htail => exact h x htail
          · intro h x hx
            exact h x (List.mem_cons_of_mem a hx)

/-- Theorem 14: `resolveBackend` returns `none` if and only if every directory in
    `rawSearchOrder cfg` lacks the requested library. -/
theorem resolveBackend_none_iff (cfg : SearchConfig) (existsLib : NormPath → Bool) :
    resolveBackend cfg existsLib = none ↔
      ∀ e ∈ rawSearchOrder cfg, existsLib e.dir = false := by
  rw [resolveBackend, find?_eq_none_iff]
  constructor
  · intro h e he
    have hmem : e.dir ∈ (searchPlan cfg).map SearchEntry.dir :=
      (searchPlan_dir_mem_iff cfg e.dir).mpr (List.mem_map_of_mem he)
    rcases List.mem_map.mp hmem with ⟨e', he', hdir⟩
    rw [← hdir]
    exact h e' he'
  · intro h e he
    exact h e (mem_dedupByDirAux_imp_mem [] (rawSearchOrder cfg) he)

/-! ## 6. Anti-`<prefix>/bin/lib/` Structural Invariant -/

/-- Exact forms of the three executable-derived directories for any executable
    path ending in `/bin/<name>`. -/
theorem exeDerivedDirs_exact_bin_exe (pfx : NormPath) (name : PathSeg) :
    prefixLib64Dir (pfx ++ ["bin", name]) = pfx ++ ["lib64", "zed", "backends"] ∧
    prefixLibDir (pfx ++ ["bin", name]) = pfx ++ ["lib", "zed", "backends"] ∧
    exeBackendsDir (pfx ++ ["bin", name]) = pfx ++ ["bin", "backends"] := by
  have ⟨hed, hdp⟩ := derivePrefix_bin_exe pfx name
  refine ⟨?_, ?_, ?_⟩
  · simp [prefixLib64Dir, hdp]
  · simp [prefixLibDir, hdp]
  · simp [exeBackendsDir, hed]

/-- Theorem 15: For any executable path ending in `/bin/<name>`, the three
    executable-derived backend directories are pairwise distinct. -/
theorem exeDerivedDirs_pairwise_distinct_bin_exe (pfx : NormPath) (name : PathSeg) :
    prefixLib64Dir (pfx ++ ["bin", name]) ≠ prefixLibDir (pfx ++ ["bin", name]) ∧
    prefixLib64Dir (pfx ++ ["bin", name]) ≠ exeBackendsDir (pfx ++ ["bin", name]) ∧
    prefixLibDir (pfx ++ ["bin", name]) ≠ exeBackendsDir (pfx ++ ["bin", name]) := by
  have ⟨h64, hlib, hexe⟩ := exeDerivedDirs_exact_bin_exe pfx name
  rw [h64, hlib, hexe]
  refine ⟨?_, ?_, ?_⟩
  · intro h
    have h' := List.append_cancel_left h
    simp at h'
  · intro h
    have h' := List.append_cancel_left h
    simp at h'
  · intro h
    have h' := List.append_cancel_left h
    simp at h'

/-- Theorem 16 (Headline Anti-`<prefix>/bin/lib/` Theorem):
    For ANY prefix `pfx : NormPath`, ANY executable `name : PathSeg`, and ANY
    trailing suffix `suf : NormPath`, NO executable-derived candidate directory
    ever equals `<prefix>/bin/lib/<suf>` (in particular, `<prefix>/bin/lib/` and
    `<prefix>/bin/lib/zed/backends/` are NEVER generated). -/
theorem never_generates_prefix_bin_lib (pfx : NormPath) (name : PathSeg)
    (suf : NormPath) :
    ∀ d ∈ exeDerivedDirs (pfx ++ ["bin", name]),
      d ≠ pfx ++ ["bin", "lib"] ++ suf := by
  have ⟨h64, hlib, hexe⟩ := exeDerivedDirs_exact_bin_exe pfx name
  intro d hd
  simp only [exeDerivedDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [h64, List.append_assoc]
    intro h
    have h' := List.append_cancel_left h
    simp at h'
  · rw [hlib, List.append_assoc]
    intro h
    have h' := List.append_cancel_left h
    simp at h'
  · rw [hexe, List.append_assoc]
    intro h
    have h' := List.append_cancel_left h
    simp at h'

/-- Theorem 17 (Anti-`<prefix>/bin/lib64/` Theorem):
    For ANY prefix `pfx : NormPath`, ANY executable `name : PathSeg`, and ANY
    trailing suffix `suf : NormPath`, NO executable-derived candidate directory
    ever equals `<prefix>/bin/lib64/<suf>`. -/
theorem never_generates_prefix_bin_lib64 (pfx : NormPath) (name : PathSeg)
    (suf : NormPath) :
    ∀ d ∈ exeDerivedDirs (pfx ++ ["bin", name]),
      d ≠ pfx ++ ["bin", "lib64"] ++ suf := by
  have ⟨h64, hlib, hexe⟩ := exeDerivedDirs_exact_bin_exe pfx name
  intro d hd
  simp only [exeDerivedDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [h64, List.append_assoc]
    intro h
    have h' := List.append_cancel_left h
    simp at h'
  · rw [hlib, List.append_assoc]
    intro h
    have h' := List.append_cancel_left h
    simp at h'
  · rw [hexe, List.append_assoc]
    intro h
    have h' := List.append_cancel_left h
    simp at h'

/-! ### Global Contiguous-Sublist Exclusion Across Arbitrary Prefixes -/

/-- Helper lemma: if a 2-element pattern `[a, b]` occurs contiguously inside `xs ++ ys`,
    then either it occurs entirely in `xs`, or it occurs entirely in `ys`, or it straddles
    the boundary (`lastSeg? xs = some a` and `ys` begins with `b`). -/
private theorem contiguous_pair_append_cases {α : Type} (a b : α) (xs ys : List α)
    (h : ∃ pre suf : List α, xs ++ ys = pre ++ [a, b] ++ suf) :
    (∃ pre suf : List α, xs = pre ++ [a, b] ++ suf) ∨
    (∃ pre suf : List α, ys = pre ++ [a, b] ++ suf) ∨
    (lastSeg? xs = some a ∧ ∃ ys', ys = b :: ys') := by
  induction xs with
  | nil =>
      right; left
      simpa using h
  | cons x xs' ih =>
      rcases h with ⟨pre, suf, heq⟩
      cases pre with
      | nil =>
          simp only [List.nil_append, List.cons_append] at heq
          injection heq with hxa htail
          subst hxa
          cases xs' with
          | nil =>
              right; right
              simp only [List.nil_append] at htail
              exact ⟨rfl, ⟨suf, htail⟩⟩
          | cons x2 xs'' =>
              left
              simp only [List.cons_append] at htail
              injection htail with hx2b _
              subst hx2b
              exact ⟨[], xs'', by simp⟩
      | cons p pre' =>
          simp only [List.cons_append] at heq
          injection heq with hxp htail
          subst hxp
          have hsub : ∃ pre suf : List α, xs' ++ ys = pre ++ [a, b] ++ suf :=
            ⟨pre', suf, htail⟩
          rcases ih hsub with ⟨p1, s1, hx⟩ | ⟨p2, s2, hy⟩ | ⟨hlast, ys', hy⟩
          · left
            exact ⟨x :: p1, s1, by simp [hx]⟩
          · right; left
            exact ⟨p2, s2, hy⟩
          · right; right
            refine ⟨?_, ys', hy⟩
            cases xs' with
            | nil => cases hlast
            | cons y ys'' =>
                simp only [lastSeg?]
                exact hlast

private theorem not_contiguous_pair_in_tail_lib64 :
    ¬ ContainsContiguous ["bin", "lib"] ["lib64", "zed", "backends"] ∧
    ¬ ContainsContiguous ["bin", "lib64"] ["lib64", "zed", "backends"] := by
  constructor
  · rintro ⟨pre, suf, h⟩
    cases pre with
    | nil => simp at h
    | cons p1 pre1 =>
        cases pre1 with
        | nil => simp at h
        | cons p2 pre2 =>
            cases pre2 with
            | nil => simp at h
            | cons p3 pre3 =>
                have hlen := congrArg List.length h
                simp at hlen
  · rintro ⟨pre, suf, h⟩
    cases pre with
    | nil => simp at h
    | cons p1 pre1 =>
        cases pre1 with
        | nil => simp at h
        | cons p2 pre2 =>
            cases pre2 with
            | nil => simp at h
            | cons p3 pre3 =>
                have hlen := congrArg List.length h
                simp at hlen

private theorem not_contiguous_pair_in_tail_lib :
    ¬ ContainsContiguous ["bin", "lib"] ["lib", "zed", "backends"] ∧
    ¬ ContainsContiguous ["bin", "lib64"] ["lib", "zed", "backends"] := by
  constructor
  · rintro ⟨pre, suf, h⟩
    cases pre with
    | nil => simp at h
    | cons p1 pre1 =>
        cases pre1 with
        | nil => simp at h
        | cons p2 pre2 =>
            cases pre2 with
            | nil => simp at h
            | cons p3 pre3 =>
                have hlen := congrArg List.length h
                simp at hlen
  · rintro ⟨pre, suf, h⟩
    cases pre with
    | nil => simp at h
    | cons p1 pre1 =>
        cases pre1 with
        | nil => simp at h
        | cons p2 pre2 =>
            cases pre2 with
            | nil => simp at h
            | cons p3 pre3 =>
                have hlen := congrArg List.length h
                simp at hlen

private theorem not_contiguous_pair_in_tail_bin_backends :
    ¬ ContainsContiguous ["bin", "lib"] ["bin", "backends"] ∧
    ¬ ContainsContiguous ["bin", "lib64"] ["bin", "backends"] := by
  constructor
  · rintro ⟨pre, suf, h⟩
    cases pre with
    | nil => simp at h
    | cons p1 pre1 =>
        cases pre1 with
        | nil => simp at h
        | cons p2 pre2 =>
            have hlen := congrArg List.length h
            simp at hlen
  · rintro ⟨pre, suf, h⟩
    cases pre with
    | nil => simp at h
    | cons p1 pre1 =>
        cases pre1 with
        | nil => simp at h
        | cons p2 pre2 =>
            have hlen := congrArg List.length h
            simp at hlen

/-- Theorem 18 (Global Contiguous `bin/lib` & `bin/lib64` Absence):
    If the prefix `pfx` is itself `NoBinLib` and does not end with a redundant
    `"bin"` segment (`lastSeg? pfx ≠ some "bin"`), then EVERY executable-derived
    directory for `pfx ++ ["bin", name]` is globally `NoBinLib`. -/
theorem exeDerivedDirs_globally_no_bin_lib (pfx : NormPath) (name : PathSeg)
    (hpfx : NoBinLib pfx) (hnotbin : lastSeg? pfx ≠ some "bin") :
    ∀ d ∈ exeDerivedDirs (pfx ++ ["bin", name]), NoBinLib d := by
  have ⟨h64, hlib, hexe⟩ := exeDerivedDirs_exact_bin_exe pfx name
  rcases hpfx with ⟨hno1, hno2⟩
  intro d hd
  simp only [exeDerivedDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [h64]
    constructor
    · intro hc
      rcases contiguous_pair_append_cases "bin" "lib" pfx ["lib64", "zed", "backends"] hc with
        hl | hr | ⟨hlast, _, hy⟩
      · exact hno1 hl
      · exact not_contiguous_pair_in_tail_lib64.1 hr
      · exact hnotbin hlast
    · intro hc
      rcases contiguous_pair_append_cases "bin" "lib64" pfx ["lib64", "zed", "backends"] hc with
        hl | hr | ⟨hlast, _, hy⟩
      · exact hno2 hl
      · exact not_contiguous_pair_in_tail_lib64.2 hr
      · exact hnotbin hlast
  · rw [hlib]
    constructor
    · intro hc
      rcases contiguous_pair_append_cases "bin" "lib" pfx ["lib", "zed", "backends"] hc with
        hl | hr | ⟨hlast, _, hy⟩
      · exact hno1 hl
      · exact not_contiguous_pair_in_tail_lib.1 hr
      · exact hnotbin hlast
    · intro hc
      rcases contiguous_pair_append_cases "bin" "lib64" pfx ["lib", "zed", "backends"] hc with
        hl | hr | ⟨hlast, _, hy⟩
      · exact hno2 hl
      · exact not_contiguous_pair_in_tail_lib.2 hr
      · exact hnotbin hlast
  · rw [hexe]
    constructor
    · intro hc
      rcases contiguous_pair_append_cases "bin" "lib" pfx ["bin", "backends"] hc with
        hl | hr | ⟨_, _, hy⟩
      · exact hno1 hl
      · exact not_contiguous_pair_in_tail_bin_backends.1 hr
      · simp at hy
    · intro hc
      rcases contiguous_pair_append_cases "bin" "lib64" pfx ["bin", "backends"] hc with
        hl | hr | ⟨_, _, hy⟩
      · exact hno2 hl
      · exact not_contiguous_pair_in_tail_bin_backends.2 hr
      · simp at hy

/-- Theorem 19 (Full Search Plan `NoBinLib` Preservation):
    Under valid CLI and environment overrides (each satisfying `NoBinLib` when present),
    and a clean prefix `pfx` (`NoBinLib pfx` and `lastSeg? pfx ≠ some "bin"`),
    EVERY entry in `searchPlan cfg` satisfies `NoBinLib`. -/
theorem searchPlan_globally_no_bin_lib (cfg : SearchConfig) (pfx : NormPath) (name : PathSeg)
    (hexe : cfg.exePath = pfx ++ ["bin", name])
    (hpfx : NoBinLib pfx) (hnotbin : lastSeg? pfx ≠ some "bin")
    (hcli : ∀ d, cfg.cliBackendDir = some d → NoBinLib d)
    (henv : ∀ d, cfg.envBackendDir = some d → NoBinLib d) :
    ∀ e ∈ searchPlan cfg, NoBinLib e.dir := by
  intro e he
  have hraw : e ∈ rawSearchOrder cfg := mem_dedupByDirAux_imp_mem [] (rawSearchOrder cfg) he
  have hder := exeDerivedDirs_globally_no_bin_lib pfx name hpfx hnotbin
  rcases cfg with ⟨cli, env, ep⟩
  simp only at hexe hcli henv
  subst hexe
  cases cli with
  | none =>
      cases env with
      | none =>
          simp only [rawSearchOrder, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at hraw
          rcases hraw with rfl | rfl | rfl
          · exact hder _ (by simp [exeDerivedDirs])
          · exact hder _ (by simp [exeDerivedDirs])
          · exact hder _ (by simp [exeDerivedDirs])
      | some de =>
          simp only [rawSearchOrder, List.nil_append, List.cons_append, List.mem_cons,
                     List.not_mem_nil, or_false] at hraw
          rcases hraw with rfl | rfl | rfl | rfl
          · exact henv de rfl
          · exact hder _ (by simp [exeDerivedDirs])
          · exact hder _ (by simp [exeDerivedDirs])
          · exact hder _ (by simp [exeDerivedDirs])
  | some dc =>
      cases env with
      | none =>
          simp only [rawSearchOrder, List.nil_append, List.cons_append, List.mem_cons,
                     List.not_mem_nil, or_false] at hraw
          rcases hraw with rfl | rfl | rfl | rfl
          · exact hcli dc rfl
          · exact hder _ (by simp [exeDerivedDirs])
          · exact hder _ (by simp [exeDerivedDirs])
          · exact hder _ (by simp [exeDerivedDirs])
      | some de =>
          simp only [rawSearchOrder, List.nil_append, List.cons_append, List.mem_cons,
                     List.not_mem_nil, or_false] at hraw
          rcases hraw with rfl | rfl | rfl | rfl | rfl
          · exact hcli dc rfl
          · exact henv de rfl
          · exact hder _ (by simp [exeDerivedDirs])
          · exact hder _ (by simp [exeDerivedDirs])
          · exact hder _ (by simp [exeDerivedDirs])

/-- Theorem 20: Well-formedness preservation — if `pfx` is a normalized path
    (`IsNormPath pfx`), then all three executable-derived directories are also
    well-formed normalized paths (`IsNormPath`). -/
theorem exeDerivedDirs_isNormPath (pfx : NormPath) (name : PathSeg)
    (hpfx : IsNormPath pfx) :
    ∀ d ∈ exeDerivedDirs (pfx ++ ["bin", name]), IsNormPath d := by
  have ⟨h64, hlib, hexe⟩ := exeDerivedDirs_exact_bin_exe pfx name
  intro d hd
  simp only [exeDerivedDirs, List.mem_cons, List.not_mem_nil, or_false] at hd
  rcases hd with rfl | rfl | rfl
  · rw [h64, isNormPath_append_iff]
    refine ⟨hpfx, ?_⟩
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact validSeg_lib64
    · exact validSeg_zed
    · exact validSeg_backends
  · rw [hlib, isNormPath_append_iff]
    refine ⟨hpfx, ?_⟩
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl | rfl
    · exact validSeg_lib
    · exact validSeg_zed
    · exact validSeg_backends
  · rw [hexe, isNormPath_append_iff]
    refine ⟨hpfx, ?_⟩
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact validSeg_bin
    · exact validSeg_backends

/-! ## 7. String-Level Canonical Directory Rendering & Injectivity -/

/-- Character-list canonical rendering of a normalized directory path with leading
    and trailing `'/'` (e.g. `["usr", "lib", "zed", "backends"]` renders to
    `"/usr/lib/zed/backends/"`, and `[]` renders to `"/"`). -/
def renderDirChars : NormPath → List Char
  | [] => ['/']
  | s :: rest => '/' :: s.toList ++ renderDirChars rest

/-- String-level canonical directory rendering. -/
def renderDirPath (p : NormPath) : String :=
  String.ofList (renderDirChars p)

private theorem renderDirChars_head_slash (p : NormPath) :
    ∃ cs, renderDirChars p = '/' :: cs := by
  cases p with
  | nil => exact ⟨[], rfl⟩
  | cons s rest => exact ⟨s.toList ++ renderDirChars rest, rfl⟩

private theorem no_slash_append_eq {a b r1 r2 : List Char}
    (ha : ∀ c ∈ a, c ≠ '/') (hb : ∀ c ∈ b, c ≠ '/')
    (heq : a ++ '/' :: r1 = b ++ '/' :: r2) : a = b ∧ r1 = r2 := by
  induction a generalizing b with
  | nil =>
      cases b with
      | nil =>
          simp only [List.nil_append] at heq
          injection heq with _ hr
          exact ⟨rfl, hr⟩
      | cons c cs =>
          simp only [List.nil_append, List.cons_append] at heq
          injection heq with hc _
          exact absurd hc.symm (hb c List.mem_cons_self)
  | cons c1 a' ih =>
      cases b with
      | nil =>
          simp only [List.nil_append, List.cons_append] at heq
          injection heq with hc _
          exact absurd hc (ha c1 List.mem_cons_self)
      | cons c2 b' =>
          simp only [List.cons_append] at heq
          injection heq with hc htail
          subst hc
          have ⟨hab, hr⟩ := ih
            (fun c hc => ha c (List.mem_cons_of_mem c1 hc))
            (fun c hc => hb c (List.mem_cons_of_mem c1 hc))
            htail
          exact ⟨congrArg (List.cons c1) hab, hr⟩

private theorem renderDirChars_injective {p1 p2 : NormPath}
    (h1 : IsNormPath p1) (h2 : IsNormPath p2)
    (heq : renderDirChars p1 = renderDirChars p2) : p1 = p2 := by
  induction p1 generalizing p2 with
  | nil =>
      cases p2 with
      | nil => rfl
      | cons s2 rest2 =>
          simp only [renderDirChars] at heq
          injection heq with _ htail
          have hs2 : ValidSeg s2 := h2 s2 List.mem_cons_self
          have ⟨cs, hcs⟩ := renderDirChars_head_slash rest2
          rw [hcs] at htail
          cases hlist : s2.toList with
          | nil =>
              rw [hlist] at htail
              simp at htail
          | cons c cs' =>
              rw [hlist] at htail
              simp at htail
  | cons s1 rest1 ih =>
      cases p2 with
      | nil =>
          simp only [renderDirChars] at heq
          injection heq with _ htail
          have ⟨cs, hcs⟩ := renderDirChars_head_slash rest1
          rw [hcs] at htail
          cases hlist : s1.toList with
          | nil =>
              rw [hlist] at htail
              simp at htail
          | cons c cs' =>
              rw [hlist] at htail
              simp at htail
      | cons s2 rest2 =>
          simp only [renderDirChars] at heq
          injection heq with _ htail
          have hs1 : ValidSeg s1 := h1 s1 List.mem_cons_self
          have hs2 : ValidSeg s2 := h2 s2 List.mem_cons_self
          have ⟨cs1, hcs1⟩ := renderDirChars_head_slash rest1
          have ⟨cs2, hcs2⟩ := renderDirChars_head_slash rest2
          rw [hcs1, hcs2] at htail
          have ⟨hseg, hrest⟩ := no_slash_append_eq hs1.2.2.2 hs2.2.2.2 htail
          have hsEq : s1 = s2 := by
            have := congrArg String.ofList hseg
            simpa using this
          have hrEq : renderDirChars rest1 = renderDirChars rest2 := by
            rw [hcs1, hcs2, hrest]
          have hrestEq := ih
            (fun s hs => h1 s (List.mem_cons_of_mem s1 hs))
            (fun s hs => h2 s (List.mem_cons_of_mem s2 hs))
            hrEq
          rw [hsEq, hrestEq]

/-- Theorem 21 (String-Level Injectivity & Anti-`<prefix>/bin/lib/` Lift):
    `renderDirPath` is injective on well-formed normalized paths, so for any
    well-formed prefix `pfx`, executable `name`, and well-formed suffix `suf`,
    the rendered string of every executable-derived directory is strictly distinct
    from `renderDirPath (pfx ++ ["bin", "lib"] ++ suf)`. -/
theorem renderDirPath_injective_on_norm {p1 p2 : NormPath}
    (h1 : IsNormPath p1) (h2 : IsNormPath p2)
    (heq : renderDirPath p1 = renderDirPath p2) : p1 = p2 := by
  apply renderDirChars_injective h1 h2
  have h := congrArg String.toList heq
  simpa [renderDirPath] using h

theorem never_generates_prefix_bin_lib_string (pfx : NormPath) (name : PathSeg)
    (suf : NormPath) (hpfx : IsNormPath pfx) (hsuf : IsNormPath suf) :
    ∀ d ∈ exeDerivedDirs (pfx ++ ["bin", name]),
      renderDirPath d ≠ renderDirPath (pfx ++ ["bin", "lib"] ++ suf) := by
  intro d hd hstr
  have hdNorm : IsNormPath d := exeDerivedDirs_isNormPath pfx name hpfx d hd
  have hbadNorm : IsNormPath (pfx ++ ["bin", "lib"] ++ suf) := by
    rw [isNormPath_append_iff, isNormPath_append_iff]
    refine ⟨⟨hpfx, ?_⟩, hsuf⟩
    intro s hs
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hs
    rcases hs with rfl | rfl
    · exact validSeg_bin
    · exact validSeg_lib
  have heq := renderDirPath_injective_on_norm hdNorm hbadNorm hstr
  exact never_generates_prefix_bin_lib pfx name suf d hd heq

/-! ## 8. Concrete Standard Unix Layouts & Necessity Counterexample -/

/-- Standard FHS layout (`/usr/bin/zedc-cross`): verifies exact rendered search dirs. -/
theorem example_usr_bin_layout :
    (exeDerivedDirs ["usr", "bin", "zedc-cross"]).map renderDirPath =
      ["/usr/lib64/zed/backends/", "/usr/lib/zed/backends/", "/usr/bin/backends/"] := by
  decide

/-- Local prefix layout (`/usr/local/bin/zedc-cross`). -/
theorem example_usr_local_bin_layout :
    (exeDerivedDirs ["usr", "local", "bin", "zedc-cross"]).map renderDirPath =
      [ "/usr/local/lib64/zed/backends/"
      , "/usr/local/lib/zed/backends/"
      , "/usr/local/bin/backends/" ] := by
  decide

/-- User-home layout (`/home/user/.local/bin/zedc-cross`). -/
theorem example_home_local_bin_layout :
    (exeDerivedDirs ["home", "user", ".local", "bin", "zedc-cross"]).map renderDirPath =
      [ "/home/user/.local/lib64/zed/backends/"
      , "/home/user/.local/lib/zed/backends/"
      , "/home/user/.local/bin/backends/" ] := by
  decide

/-- Root `/bin/zedc-cross` layout (empty prefix `[]`). -/
theorem example_root_bin_layout :
    (exeDerivedDirs ["bin", "zedc-cross"]).map renderDirPath =
      ["/lib64/zed/backends/", "/lib/zed/backends/", "/bin/backends/"] := by
  decide

/-- Naive prefix-lib derivation that forgets to strip trailing `"bin"` from `exeDir`. -/
def naivePrefixLibDir (exe : NormPath) : NormPath :=
  exeDir exe ++ ["lib", "zed", "backends"]

/-- Theorem 22 (Necessity Counterexample): Without `stripTrailingBin`, a naive
    resolver generates `/usr/bin/lib/zed/backends/` for `/usr/bin/zedc-cross`,
    violating the `NoBinLib` invariant. -/
theorem naive_resolver_violates_non_bin_lib :
    naivePrefixLibDir ["usr", "bin", "zedc-cross"] = ["usr", "bin", "lib", "zed", "backends"] ∧
    renderDirPath (naivePrefixLibDir ["usr", "bin", "zedc-cross"]) =
      "/usr/bin/lib/zed/backends/" ∧
    ContainsContiguous ["bin", "lib"] (naivePrefixLibDir ["usr", "bin", "zedc-cross"]) := by
  refine ⟨rfl, by decide, ?_⟩
  exact ⟨["usr"], ["zed", "backends"], rfl⟩

/-! ## 9. Master Soundness Certificate -/

/-- Master soundness theorem for `zedc-cross` dynlib search priority and the
    non-`<prefix>/bin/lib/` structural invariant:
    1. Every `SearchConfig` produces a strictly rank-ordered, duplicate-free search plan
       preserving the exact set of candidate directories.
    2. `resolveBackend` is priority-optimal (`--backend-dir` > `$ZED_BACKEND_DIR` >
       `<prefix>/lib64/zed/backends` > `<prefix>/lib/zed/backends` > `<exe_dir>/backends`).
    3. For any normalized executable path ending in `/bin/<name>`, neither
       `<prefix>/bin/lib/<suf>` nor `<prefix>/bin/lib64/<suf>` is ever generated
       (at both the segment level and the rendered string level).
    4. Under a clean prefix (`NoBinLib pfx` and `lastSeg? pfx ≠ some "bin"`) and
       clean overrides, every entry in `searchPlan cfg` is globally `NoBinLib`. -/
theorem w105_non_bin_lib_search_order_sound :
    (∀ cfg : SearchConfig,
      StrictlyRanked (searchPlan cfg) ∧
      ((searchPlan cfg).map SearchEntry.dir).Nodup ∧
      (∀ d : NormPath, d ∈ (searchPlan cfg).map SearchEntry.dir ↔
        d ∈ (rawSearchOrder cfg).map SearchEntry.dir)) ∧
    (∀ (cfg : SearchConfig) (existsLib : NormPath → Bool) (chosen : SearchEntry),
      resolveBackend cfg existsLib = some chosen →
      chosen ∈ searchPlan cfg ∧ existsLib chosen.dir = true ∧
      ∀ other ∈ searchPlan cfg, existsLib other.dir = true →
        originRank chosen.origin ≤ originRank other.origin ∧
        (other ≠ chosen → originRank chosen.origin < originRank other.origin)) ∧
    (∀ (pfx : NormPath) (name : PathSeg) (suf : NormPath)
       (d : NormPath), d ∈ exeDerivedDirs (pfx ++ ["bin", name]) →
      d ≠ pfx ++ ["bin", "lib"] ++ suf ∧ d ≠ pfx ++ ["bin", "lib64"] ++ suf) ∧
    (∀ (pfx : NormPath) (name : PathSeg) (suf : NormPath),
      IsNormPath pfx → IsNormPath suf →
      ∀ d ∈ exeDerivedDirs (pfx ++ ["bin", name]),
        renderDirPath d ≠ renderDirPath (pfx ++ ["bin", "lib"] ++ suf)) ∧
    (∀ (cfg : SearchConfig) (pfx : NormPath) (name : PathSeg),
      cfg.exePath = pfx ++ ["bin", name] →
      NoBinLib pfx → lastSeg? pfx ≠ some "bin" →
      (∀ d, cfg.cliBackendDir = some d → NoBinLib d) →
      (∀ d, cfg.envBackendDir = some d → NoBinLib d) →
      ∀ e ∈ searchPlan cfg, NoBinLib e.dir) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro cfg
    exact ⟨searchPlan_strictly_ranked cfg, searchPlan_nodup_dirs cfg,
           searchPlan_dir_mem_iff cfg⟩
  · intro cfg existsLib chosen h
    exact resolveBackend_minimal_rank cfg existsLib h
  · intro pfx name suf d hd
    exact ⟨never_generates_prefix_bin_lib pfx name suf d hd,
           never_generates_prefix_bin_lib64 pfx name suf d hd⟩
  · intro pfx name suf hpfx hsuf
    exact never_generates_prefix_bin_lib_string pfx name suf hpfx hsuf
  · intro cfg pfx name hexe hpfx hnotbin hcli henv
    exact searchPlan_globally_no_bin_lib cfg pfx name hexe hpfx hnotbin hcli henv

end W105NonBinLibSearchOrderSound
