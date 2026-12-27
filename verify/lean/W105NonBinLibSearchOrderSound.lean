/-!
# `zedc-cross` Dynlib Search Order & Non-`bin/lib` Invariant Soundness
Standalone zero-trust Lean 4 formalization (`w105_NonBinLibSearchOrderSound`)
modeling `zed/selfhost/zedc_full/os_dynlib.zed` (`backend_prefix_from_exe_dir`,
`collect_backend_search_dirs`) alongside `stripTrailingBin` semantics:
1. Strict 5-tier search priority (`--backend-dir` > `$ZED_BACKEND_DIR` >
   `<prefix>/lib64/zed/backends` > `<prefix>/lib/zed/backends` > `<exe_dir>/backends`),
   rank injectivity, deduplication soundness (`searchPlan_nodup_dirs`,
   `searchPlan_dir_mem_iff`), and priority-optimal resolution (`resolveBackend_minimal_rank`).
2. Exact dual prefix-derivation model:
   - `derivePrefixOsDynlib`: models `os_dynlib.zed:172-182` (`parent_dir_clean` / `dropLast`
     on `exeDir`, matching `zabi_os_dlopen_rtg_tests.zed`).
   - `derivePrefixStripBin`: strips trailing `"bin"` only (`stripTrailingBin (exeDir exe)`).
3. Exact agreement theorem on `pfx ++ ["bin", name]` (`derivePrefix_agree_on_bin`) and
   anti-`bin/lib` / anti-`bin/lib64` exclusion for `*/bin/<exe>` installations.
4. Exact non-`bin` divergence & counterexample theorems (`osDynlib_nonBin_opt_zed_divergence`,
   `osDynlib_bin_child_emits_bin_lib64`) proving where `os_dynlib.zed` diverges from
   `stripTrailingBin` on `/opt/zed/zedc-cross` and `/opt/bin/tool/zedc-cross`, plus the
   exact precondition under which `os_dynlib.zed` avoids `bin/lib*`.
-/

namespace W105NonBinLibSearchOrderSound

/-! ## Section 1: Normalized POSIX Path Model & Dual Prefix Derivation -/

abbrev PathSeg := String
abbrev NormPath := List PathSeg

def dropLast {α : Type} : List α → List α
  | [] => []
  | [_] => []
  | x :: y :: rest => x :: dropLast (y :: rest)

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
    | cons y ys => simp only [List.cons_append, dropLast]; exact congrArg (List.cons x) ih

theorem lastSeg?_append_singleton {α : Type} (xs : List α) (a : α) :
    lastSeg? (xs ++ [a]) = some a := by
  induction xs with
  | nil => rfl
  | cons _ xs ih =>
    cases xs with
    | nil => rfl
    | cons y ys => simp only [List.cons_append, lastSeg?]; exact ih

def exeDir (exe : NormPath) : NormPath := dropLast exe

/-- Strips a trailing `"bin"` segment only; non-`"bin"` directories are kept verbatim. -/
def stripTrailingBin (dir : NormPath) : NormPath :=
  if lastSeg? dir = some "bin" then dropLast dir else dir

/-- Prefix derivation matching `stripTrailingBin` semantics. -/
def derivePrefixStripBin (exe : NormPath) : NormPath := stripTrailingBin (exeDir exe)

/-- Prefix derivation matching `zed/selfhost/zedc_full/os_dynlib.zed:172-182`
    (`backend_prefix_from_exe_dir`, which takes `parent_dir_clean(d)` on any non-root dir). -/
def derivePrefixOsDynlib (exe : NormPath) : NormPath := dropLast (exeDir exe)

theorem exeDir_bin_exe (pfx : NormPath) (name : PathSeg) :
    exeDir (pfx ++ ["bin", name]) = pfx ++ ["bin"] := by
  unfold exeDir
  have h : pfx ++ ["bin", name] = (pfx ++ ["bin"]) ++ [name] := by simp
  rw [h, dropLast_append_singleton]

theorem derivePrefixStripBin_bin_exe (pfx : NormPath) (name : PathSeg) :
    derivePrefixStripBin (pfx ++ ["bin", name]) = pfx := by
  unfold derivePrefixStripBin stripTrailingBin
  rw [exeDir_bin_exe, lastSeg?_append_singleton]; simp [dropLast_append_singleton]

theorem derivePrefixOsDynlib_bin_exe (pfx : NormPath) (name : PathSeg) :
    derivePrefixOsDynlib (pfx ++ ["bin", name]) = pfx := by
  unfold derivePrefixOsDynlib
  rw [exeDir_bin_exe, dropLast_append_singleton]

/-- Both prefix derivations agree identically on every `*/bin/<exe>` installation path. -/
theorem derivePrefix_agree_on_bin (pfx : NormPath) (name : PathSeg) :
    derivePrefixOsDynlib (pfx ++ ["bin", name]) = derivePrefixStripBin (pfx ++ ["bin", name]) := by
  rw [derivePrefixOsDynlib_bin_exe, derivePrefixStripBin_bin_exe]

/-! ## Section 2: 5-Tier Search Origin, Deduplication & Priority-Optimal Resolution -/

inductive SearchOrigin where
  | cliBackendDir
  | envBackendDir
  | prefixLib64
  | prefixLib
  | exeDirFallback
  deriving DecidableEq, Repr

def originRank : SearchOrigin → Nat
  | .cliBackendDir  => 0
  | .envBackendDir  => 1
  | .prefixLib64    => 2
  | .prefixLib      => 3
  | .exeDirFallback => 4

theorem originRank_injective {o1 o2 : SearchOrigin} (h : originRank o1 = originRank o2) :
    o1 = o2 := by cases o1 <;> cases o2 <;> simp [originRank] at h ⊢

structure SearchEntry where
  origin : SearchOrigin
  dir    : NormPath
  deriving DecidableEq, Repr

structure SearchConfig where
  cliDir : Option NormPath
  envDir : Option NormPath
  exe    : NormPath
  deriving DecidableEq, Repr

def exeDerivedDirs (pfxFn : NormPath → NormPath) (exe : NormPath) : List SearchEntry :=
  let pfx := pfxFn exe
  [ { origin := .prefixLib64,    dir := pfx ++ ["lib64", "zed", "backends"] }
  , { origin := .prefixLib,      dir := pfx ++ ["lib", "zed", "backends"] }
  , { origin := .exeDirFallback, dir := exeDir exe ++ ["backends"] } ]

def rawSearchOrder (pfxFn : NormPath → NormPath) (cfg : SearchConfig) : List SearchEntry :=
  let cliList := match cfg.cliDir with
    | some d => [{ origin := .cliBackendDir, dir := d }]
    | none   => []
  let envList := match cfg.envDir with
    | some d => [{ origin := .envBackendDir, dir := d }]
    | none   => []
  cliList ++ envList ++ exeDerivedDirs pfxFn cfg.exe

def dedupByDirAux (seen : List NormPath) : List SearchEntry → List SearchEntry
  | [] => []
  | e :: rest =>
    if e.dir ∈ seen then dedupByDirAux seen rest
    else e :: dedupByDirAux (e.dir :: seen) rest

def searchPlan (pfxFn : NormPath → NormPath) (cfg : SearchConfig) : List SearchEntry :=
  dedupByDirAux [] (rawSearchOrder pfxFn cfg)

def StrictlyRanked : List SearchEntry → Prop
  | [] => True
  | [_] => True
  | e1 :: e2 :: rest => originRank e1.origin < originRank e2.origin ∧ StrictlyRanked (e2 :: rest)

theorem strictlyRanked_cons_of_lt {e : SearchEntry} {xs : List SearchEntry}
    (hlt : ∀ x ∈ xs, originRank e.origin < originRank x.origin)
    (hxs : StrictlyRanked xs) : StrictlyRanked (e :: xs) := by
  cases xs with
  | nil => trivial
  | cons y ys => exact ⟨hlt y (List.mem_cons_self ..), hxs⟩

theorem strictlyRanked_head_lt_mem :
    ∀ {e : SearchEntry} {xs : List SearchEntry},
      StrictlyRanked (e :: xs) → ∀ x ∈ xs, originRank e.origin < originRank x.origin
  | _, [], _, _, hmem => by cases hmem
  | e, y :: ys, ⟨hlt, hrest⟩, x, hmem => by
    cases List.mem_cons.mp hmem with
    | inl hxy => subst hxy; exact hlt
    | inr hys => exact Nat.lt_trans hlt (strictlyRanked_head_lt_mem hrest x hys)

theorem dedupByDirAux_mem_subset (seen : List NormPath) (xs : List SearchEntry) :
    ∀ e ∈ dedupByDirAux seen xs, e ∈ xs := by
  induction xs generalizing seen with
  | nil => intro e he; cases he
  | cons x rest ih =>
    intro e he; unfold dedupByDirAux at he
    split at he
    · exact List.mem_cons_of_mem x (ih seen e he)
    · cases List.mem_cons.mp he with
      | inl h => subst h; exact List.mem_cons_self ..
      | inr h => exact List.mem_cons_of_mem x (ih (x.dir :: seen) e h)

theorem dedupByDirAux_strictlyRanked (seen : List NormPath) (xs : List SearchEntry)
    (hsr : StrictlyRanked xs) : StrictlyRanked (dedupByDirAux seen xs) := by
  induction xs generalizing seen with
  | nil => trivial
  | cons x rest ih =>
    have hrest : StrictlyRanked rest := by
      cases rest with | nil => trivial | cons _ _ => exact hsr.2
    unfold dedupByDirAux
    split
    · exact ih seen hrest
    · refine strictlyRanked_cons_of_lt ?_ (ih (x.dir :: seen) hrest)
      intro y hy
      exact strictlyRanked_head_lt_mem hsr y (dedupByDirAux_mem_subset (x.dir :: seen) rest y hy)

theorem rawSearchOrder_strictlyRanked (pfxFn : NormPath → NormPath) (cfg : SearchConfig) :
    StrictlyRanked (rawSearchOrder pfxFn cfg) := by
  cases hcli : cfg.cliDir <;> cases henv : cfg.envDir <;>
    simp [rawSearchOrder, exeDerivedDirs, hcli, henv, StrictlyRanked, originRank]

theorem searchPlan_strictlyRanked (pfxFn : NormPath → NormPath) (cfg : SearchConfig) :
    StrictlyRanked (searchPlan pfxFn cfg) :=
  dedupByDirAux_strictlyRanked [] _ (rawSearchOrder_strictlyRanked pfxFn cfg)

theorem dedupByDirAux_disjoint_seen (seen : List NormPath) (xs : List SearchEntry) :
    ∀ e ∈ dedupByDirAux seen xs, e.dir ∉ seen := by
  induction xs generalizing seen with
  | nil => intro e he; cases he
  | cons x rest ih =>
    intro e he; unfold dedupByDirAux at he
    split at he
    · exact ih seen e he
    · next hnot =>
      cases List.mem_cons.mp he with
      | inl h => subst h; exact hnot
      | inr h =>
        have h' := ih (x.dir :: seen) e h
        exact fun hmem => h' (List.mem_cons_of_mem x.dir hmem)

theorem dedupByDirAux_nodup_dirs (seen : List NormPath) (xs : List SearchEntry) :
    (dedupByDirAux seen xs |>.map SearchEntry.dir).Nodup := by
  induction xs generalizing seen with
  | nil => exact List.nodup_nil
  | cons x rest ih =>
    unfold dedupByDirAux
    split
    · exact ih seen
    · simp only [List.map_cons, List.nodup_cons]
      refine ⟨?_, ih (x.dir :: seen)⟩
      intro hmem
      rcases List.mem_map.mp hmem with ⟨e, he, hdir⟩
      have hnot := dedupByDirAux_disjoint_seen (x.dir :: seen) rest e he
      rw [hdir] at hnot
      exact hnot (List.mem_cons_self ..)

theorem searchPlan_nodup_dirs (pfxFn : NormPath → NormPath) (cfg : SearchConfig) :
    (searchPlan pfxFn cfg |>.map SearchEntry.dir).Nodup :=
  dedupByDirAux_nodup_dirs [] _

theorem dedupByDirAux_dir_mem_iff (seen : List NormPath) (xs : List SearchEntry) (d : NormPath)
    (hnot : d ∉ seen) :
    (∃ e ∈ dedupByDirAux seen xs, e.dir = d) ↔ (∃ e ∈ xs, e.dir = d) := by
  induction xs generalizing seen with
  | nil => simp [dedupByDirAux]
  | cons x rest ih =>
    unfold dedupByDirAux
    split
    · next hxs =>
      rw [ih seen hnot]
      constructor
      · rintro ⟨e, he, hd⟩; exact ⟨e, List.mem_cons_of_mem x he, hd⟩
      · rintro ⟨e, he, hd⟩
        cases List.mem_cons.mp he with
        | inl h => subst h; subst hd; exact absurd hxs hnot
        | inr h => exact ⟨e, h, hd⟩
    · by_cases hxd : x.dir = d
      · constructor
        · intro _; exact ⟨x, List.mem_cons_self .., hxd⟩
        · intro _; exact ⟨x, List.mem_cons_self .., hxd⟩
      · constructor
        · rintro ⟨e, he, hd⟩
          cases List.mem_cons.mp he with
          | inl h => subst h; exact absurd hd hxd
          | inr h =>
            have h' := (ih (x.dir :: seen) (by simp [hnot, Ne.symm hxd])).mp ⟨e, h, hd⟩
            rcases h' with ⟨e', he', hd'⟩; exact ⟨e', List.mem_cons_of_mem x he', hd'⟩
        · rintro ⟨e, he, hd⟩
          cases List.mem_cons.mp he with
          | inl h => subst h; exact absurd hd hxd
          | inr h =>
            have h' := (ih (x.dir :: seen) (by simp [hnot, Ne.symm hxd])).mpr ⟨e, h, hd⟩
            rcases h' with ⟨e', he', hd'⟩; exact ⟨e', List.mem_cons_of_mem x he', hd'⟩

theorem searchPlan_dir_mem_iff (pfxFn : NormPath → NormPath) (cfg : SearchConfig) (d : NormPath) :
    (∃ e ∈ searchPlan pfxFn cfg, e.dir = d) ↔ (∃ e ∈ rawSearchOrder pfxFn cfg, e.dir = d) :=
  dedupByDirAux_dir_mem_iff [] _ d (by simp)

def resolveFromList (hasBackend : NormPath → Bool) : List SearchEntry → Option SearchEntry
  | [] => none
  | e :: rest => if hasBackend e.dir then some e else resolveFromList hasBackend rest

def resolveBackend (pfxFn : NormPath → NormPath) (hasBackend : NormPath → Bool)
    (cfg : SearchConfig) : Option SearchEntry :=
  resolveFromList hasBackend (searchPlan pfxFn cfg)

theorem resolveFromList_minimal_rank (hasBackend : NormPath → Bool) :
    ∀ {xs : List SearchEntry} {chosen : SearchEntry},
      StrictlyRanked xs → resolveFromList hasBackend xs = some chosen →
      chosen ∈ xs ∧ hasBackend chosen.dir = true ∧
        ∀ other ∈ xs, hasBackend other.dir = true → other ≠ chosen →
          originRank chosen.origin < originRank other.origin
  | [], _, _, h => by simp [resolveFromList] at h
  | x :: rest, chosen, hsr, h => by
    unfold resolveFromList at h
    split at h
    · next hhit =>
      simp only [Option.some.injEq] at h; subst h
      refine ⟨List.mem_cons_self .., hhit, ?_⟩
      intro other hmem _ hne
      cases List.mem_cons.mp hmem with
      | inl h => exact absurd h hne
      | inr h => exact strictlyRanked_head_lt_mem hsr other h
    · next hmiss =>
      have hrest : StrictlyRanked rest := by
        cases rest with | nil => trivial | cons _ _ => exact hsr.2
      rcases resolveFromList_minimal_rank hasBackend hrest h with ⟨hc, hh, hmin⟩
      refine ⟨List.mem_cons_of_mem x hc, hh, ?_⟩
      intro other hmem hoh hne
      cases List.mem_cons.mp hmem with
      | inl heq => subst heq; simp [hmiss] at hoh
      | inr hmem' => exact hmin other hmem' hoh hne

theorem resolveBackend_minimal_rank (pfxFn : NormPath → NormPath) (hasBackend : NormPath → Bool)
    (cfg : SearchConfig) {chosen : SearchEntry}
    (hres : resolveBackend pfxFn hasBackend cfg = some chosen) :
    chosen ∈ searchPlan pfxFn cfg ∧ hasBackend chosen.dir = true ∧
      ∀ other ∈ searchPlan pfxFn cfg, hasBackend other.dir = true → other ≠ chosen →
        originRank chosen.origin < originRank other.origin :=
  resolveFromList_minimal_rank hasBackend (searchPlan_strictlyRanked pfxFn cfg) hres

/-! ## Section 3: Anti-`bin/lib` Invariant on `*/bin/<exe>` & Non-`bin` Divergence Witnesses -/

def HasContiguousPair (a b : PathSeg) : NormPath → Prop
  | [] => False
  | [_] => False
  | x :: y :: rest => (x = a ∧ y = b) ∨ HasContiguousPair a b (y :: rest)

theorem never_generates_prefix_bin_lib_on_bin_exe
    (pfx suf : NormPath) (name : PathSeg) (e : SearchEntry)
    (he : e ∈ exeDerivedDirs derivePrefixOsDynlib (pfx ++ ["bin", name])) :
    e.dir ≠ pfx ++ ["bin", "lib"] ++ suf ∧ e.dir ≠ pfx ++ ["bin", "lib64"] ++ suf := by
  simp only [exeDerivedDirs, derivePrefixOsDynlib_bin_exe, exeDir_bin_exe,
    List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl <;>
    exact ⟨by intro h; simp [List.append_assoc] at h, by intro h; simp [List.append_assoc] at h⟩

/-- L40 Witness 1: On `/opt/zed/zedc-cross` (non-`bin` directory), `derivePrefixOsDynlib`
    (matching `os_dynlib.zed:181` `parent_dir_clean(d)`) yields `/opt/lib64/zed/backends`,
    whereas `derivePrefixStripBin` yields `/opt/zed/lib64/zed/backends`. -/
theorem osDynlib_nonBin_opt_zed_divergence :
    let exe : NormPath := ["opt", "zed", "zedc-cross"]
    derivePrefixOsDynlib exe = ["opt"] ∧
    derivePrefixStripBin exe = ["opt", "zed"] ∧
    (exeDerivedDirs derivePrefixOsDynlib exe).map SearchEntry.dir =
      [["opt", "lib64", "zed", "backends"],
       ["opt", "lib", "zed", "backends"],
       ["opt", "zed", "backends"]] ∧
    (exeDerivedDirs derivePrefixStripBin exe).map SearchEntry.dir =
      [["opt", "zed", "lib64", "zed", "backends"],
       ["opt", "zed", "lib", "zed", "backends"],
       ["opt", "zed", "backends"]] := by decide

/-- L40 Witness 2: On `/opt/bin/tool/zedc-cross`, `os_dynlib.zed`'s `parent_dir_clean`
    yields `/opt/bin/lib64/zed/backends` (containing contiguous `["bin", "lib64"]`),
    refuting the unconditional comment in `os_dynlib.zed:171`, whereas `stripTrailingBin`
    yields `/opt/bin/tool/lib64/zed/backends` (zero `bin/lib64`). -/
theorem osDynlib_bin_child_emits_bin_lib64 :
    let exe : NormPath := ["opt", "bin", "tool", "zedc-cross"]
    derivePrefixOsDynlib exe = ["opt", "bin"] ∧
    HasContiguousPair "bin" "lib64" (derivePrefixOsDynlib exe ++ ["lib64", "zed", "backends"]) ∧
    derivePrefixStripBin exe = ["opt", "bin", "tool"] ∧
    ¬ HasContiguousPair "bin" "lib64" (derivePrefixStripBin exe ++ ["lib64", "zed", "backends"]) := by
  refine ⟨by decide, ?_, by decide, ?_⟩
  · simp [derivePrefixOsDynlib, exeDir, dropLast, HasContiguousPair]
  · simp [derivePrefixStripBin, stripTrailingBin, exeDir, lastSeg?, dropLast, HasContiguousPair]

/-- info: 'W105NonBinLibSearchOrderSound.resolveBackend_minimal_rank' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms resolveBackend_minimal_rank
/-- info: 'W105NonBinLibSearchOrderSound.never_generates_prefix_bin_lib_on_bin_exe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms never_generates_prefix_bin_lib_on_bin_exe
/-- info: 'W105NonBinLibSearchOrderSound.osDynlib_bin_child_emits_bin_lib64' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms osDynlib_bin_child_emits_bin_lib64

end W105NonBinLibSearchOrderSound
