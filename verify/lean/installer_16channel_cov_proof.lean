/-
  Zero-Trust Lean 4 Formal Verification (`w98_lean_12_installer_16channel_cov`)
  Repository: ZedPL/zedc
  Module: verify/lean/installer_16channel_cov_proof.lean

  16-Channel Installer Coverage Invariant for ZedPL v0.9.1 (ZABI v1):
    - Every one of the 16 official distribution channels installs all 4 required
      executables (`zedc`, `zedc-cross`, `zedi`, `zedsh`) into its channel-native
      executable directory (`binDir`).
    - Every channel places all 12 ZABI v1 modular backend & OS intrinsic libraries
      (`libzed_core`, `libzed_be_*`, `libzed_os_*`) in its channel-native non-`bin/lib`
      directory (`nativeLibDir`), strictly disjoint from `binDir` and containing no
      adjacent `bin/lib` path segment.
    - Executable-relative discovery (`../lib/zed`, `../lib64/zed`, `../libexec/zed`)
      from every installed executable deterministically resolves every backend library
      in `nativeLibDir`, is invariant under arbitrary installation-prefix relocation,
      and never probes `bin/lib`.
    - Fail-closed negative controls prove rejection of missing executables (including
      `zedc-cross`), missing backend libraries, `bin/lib` smuggling, mismatched
      directories, and root-underflow probes.

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/installer_16channel_cov_proof.lean
-/

namespace ZedVerify.Installer16ChannelCov

/-! ## Part 1: 16 Distribution Channels, 4 Executables & 12 ZABI v1 Backend Libraries -/

/-- The 16 official ZedPL v0.9.1 binary distribution channels. -/
inductive Channel where
  | githubReleases   -- 1. GitHub Releases tarballs/zips (.tar.xz / .zip)
  | dockerGhcr       -- 2. Docker / GHCR Multi-Arch OCI (ghcr.io/zedpl/zedpl)
  | homebrew         -- 3. Homebrew Tap (ZedPL/homebrew-tap)
  | scoop            -- 4. Scoop Bucket (ZedPL/scoop-bucket)
  | installSh        -- 5. Universal POSIX installer (zedpl.org/install.sh)
  | installPs1       -- 6. Universal Windows installer (zedpl.org/install.ps1)
  | setupZedAction   -- 7. GitHub Actions (ZedPL/setup-zed)
  | miseAsdf         -- 8. mise / asdf plugin (packaging/mise-asdf)
  | winget           -- 9. WinGet (ZedPL.Zed)
  | omarchyArch      -- 10. Omarchy & Arch Linux (.pkg.tar.zst / pacman)
  | fedoraCopr       -- 11. Fedora / RHEL / EPEL COPR (zedpl/zedpl)
  | debianApt        -- 12. Debian / Ubuntu .deb (nfpm / apt)
  | npmCli           -- 13. npm (@zedpl/cli + 6 platform packages)
  | pypiWheel        -- 14. PyPI (zedpl native wheels for uv/pipx/pip)
  | chocolatey       -- 15. Chocolatey (zedpl .nupkg)
  | nixFlake         -- 16. Nix Flakes (github:ZedPL/zedc)
  deriving DecidableEq, Repr

/-- Exhaustive canonical list of all 16 distribution channels. -/
def allChannels : List Channel :=
  [ .githubReleases, .dockerGhcr, .homebrew, .scoop
  , .installSh, .installPs1, .setupZedAction, .miseAsdf
  , .winget, .omarchyArch, .fedoraCopr, .debianApt
  , .npmCli, .pypiWheel, .chocolatey, .nixFlake
  ]

/-- The 4 executables required in ZedPL v0.9.1 two-binary + multicall packaging. -/
inductive Executable where
  | zedc       -- Native host compiler (LSP / MCP / fmt / test / bench)
  | zedcCross  -- Cross-compilation compiler driver
  | zedi       -- Standalone interpreter, JIT runner & REPL
  | zedsh      -- Interactive & scripting shell
  deriving DecidableEq, Repr

/-- Canonical executable basename. -/
def executableName : Executable → String
  | .zedc => "zedc"
  | .zedcCross => "zedc-cross"
  | .zedi => "zedi"
  | .zedsh => "zedsh"

/-- Exhaustive canonical list of all 4 required executables. -/
def allExecutables : List Executable :=
  [.zedc, .zedcCross, .zedi, .zedsh]

/-- ZABI v1 modular core, ISA backend, and OS intrinsic dynamic libraries. -/
inductive BackendLib where
  | core          -- libzed_core
  | beX86_64      -- libzed_be_x86_64
  | beAarch64     -- libzed_be_aarch64
  | beRiscv64     -- libzed_be_riscv64
  | beWasm32      -- libzed_be_wasm32
  | beEmbedded    -- libzed_be_embedded (Cortex-M / AVR8 / Xtensa)
  | beAccelerator -- libzed_be_accel (Kintex-7 / PTX / SPIR-V / Metal AIR)
  | osLinux       -- libzed_os_linux
  | osMacos       -- libzed_os_macos
  | osWindows     -- libzed_os_windows
  | osFreebsd     -- libzed_os_freebsd
  | osWasip1      -- libzed_os_wasip1
  deriving DecidableEq, Repr

/-- Canonical ZABI v1 library stem. -/
def backendLibName : BackendLib → String
  | .core => "libzed_core"
  | .beX86_64 => "libzed_be_x86_64"
  | .beAarch64 => "libzed_be_aarch64"
  | .beRiscv64 => "libzed_be_riscv64"
  | .beWasm32 => "libzed_be_wasm32"
  | .beEmbedded => "libzed_be_embedded"
  | .beAccelerator => "libzed_be_accel"
  | .osLinux => "libzed_os_linux"
  | .osMacos => "libzed_os_macos"
  | .osWindows => "libzed_os_windows"
  | .osFreebsd => "libzed_os_freebsd"
  | .osWasip1 => "libzed_os_wasip1"

/-- Exhaustive canonical list of all 12 ZABI v1 backend libraries. -/
def allBackendLibs : List BackendLib :=
  [ .core
  , .beX86_64, .beAarch64, .beRiscv64, .beWasm32, .beEmbedded, .beAccelerator
  , .osLinux, .osMacos, .osWindows, .osFreebsd, .osWasip1
  ]

/-- Decidable duplicate-free check on lists. -/
def noDupList [DecidableEq α] : List α → Bool
  | [] => true
  | x :: xs => !(xs.contains x) && noDupList xs

/-- Theorem 1: `allChannels` has exact cardinality 16, no duplicates, and covers every channel. -/
theorem allChannels_complete :
    allChannels.length = 16 ∧ noDupList allChannels = true ∧ ∀ c : Channel, c ∈ allChannels := by
  refine ⟨rfl, rfl, ?_⟩
  intro c
  cases c <;> simp [allChannels]

/-- Theorem 2: `allExecutables` has exact cardinality 4, injective names, and covers every executable. -/
theorem allExecutables_complete :
    allExecutables.length = 4 ∧
    (∀ e : Executable, e ∈ allExecutables) ∧
    (∀ a b : Executable, executableName a = executableName b → a = b) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro e; cases e <;> simp [allExecutables]
  · intro a b h; cases a <;> cases b <;> first | rfl | simp [executableName] at h

/-- Theorem 3: `allBackendLibs` has exact cardinality 12, injective names, and covers every backend lib. -/
theorem allBackendLibs_complete :
    allBackendLibs.length = 12 ∧
    (∀ b : BackendLib, b ∈ allBackendLibs) ∧
    (∀ a b : BackendLib, backendLibName a = backendLibName b → a = b) := by
  refine ⟨rfl, ?_, ?_⟩
  · intro b; cases b <;> simp [allBackendLibs]
  · intro a b h; cases a <;> cases b <;> first | rfl | simp [backendLibName] at h

/-! ## Part 2: Normalized Directory Path Algebra & Non-`bin/lib` Invariant -/

/-- Normalized directory path represented as a list of path segments. -/
abbrev DirPath := List String

/-- Single relative navigation step from an executable's directory. -/
inductive RelStep where
  | parent
  | child (seg : String)
  deriving DecidableEq, Repr

/-- Apply one relative step to a normalized directory path (fails closed on root underflow). -/
def applyStep (dir : DirPath) : RelStep → Option DirPath
  | .parent =>
    match dir with
    | [] => none
    | _ :: _ => some dir.dropLast
  | .child seg =>
    if seg == "" || seg == "." || seg == ".." then none
    else some (dir ++ [seg])

/-- Resolve a sequence of relative path steps from `base`. -/
def resolveRel (base : DirPath) : List RelStep → Option DirPath
  | [] => some base
  | s :: rest =>
    match applyStep base s with
    | none => none
    | some next => resolveRel next rest

/-- True iff the path contains the forbidden adjacent `bin/lib` segment pair. -/
def hasAdjacentBinLib : DirPath → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest =>
    if a == "bin" && b == "lib" then true
    else hasAdjacentBinLib (b :: rest)

/-- True iff `pre` is a segment prefix of `full` (so `full` is inside or equal to `pre`). -/
def isDirPrefix : DirPath → DirPath → Bool
  | [], _ => true
  | _ :: _, [] => false
  | x :: xs, y :: ys => (x == y) && isDirPrefix xs ys

/-- Non-`bin/lib` placement predicate: no adjacent `bin/lib` anywhere and not inside `binDir`. -/
def isNonBinLibDir (binDir libDir : DirPath) : Bool :=
  !hasAdjacentBinLib libDir && !isDirPrefix binDir libDir

/-- Ordered executable-relative probe paths used by ZABI v1 dynamic loader discovery.
    Every probe ascends out of `bin/` via `..` into a channel-native sibling directory. -/
def discoveryProbes : List (List RelStep) :=
  [ [.parent, .child "lib", .child "zed"]
  , [.parent, .child "lib64", .child "zed"]
  , [.parent, .child "libexec", .child "zed"]
  ]

/-- Helper lemma: dropping the last element of `p ++ [x]` recovers `p`. -/
theorem dropLast_append_singleton (p : DirPath) (x : String) :
    (p ++ [x]).dropLast = p := by
  induction p with
  | nil => rfl
  | cons h t ih =>
    simp only [List.cons_append]
    cases t with
    | nil => rfl
    | cons h2 t2 =>
      simp only [List.cons_append, List.dropLast] at ih ⊢
      exact congrArg (List.cons h) ih

/-- Helper lemma: `p ++ [x]` is always non-empty, so `applyStep (p ++ [x]) .parent = some p`. -/
theorem applyStep_parent_append_singleton (p : DirPath) (x : String) :
    applyStep (p ++ [x]) .parent = some p := by
  cases p with
  | nil => rfl
  | cons h t =>
    simp only [List.cons_append, applyStep]
    exact congrArg some (dropLast_append_singleton (h :: t) x)

/-- Helper lemma: `isDirPrefix (p ++ ["bin"]) (p ++ [s, "zed"]) = false` whenever `s ≠ "bin"`. -/
theorem isDirPrefix_bin_sibling_false (p : DirPath) (s : String) (hs : s ≠ "bin") :
    isDirPrefix (p ++ ["bin"]) (p ++ [s, "zed"]) = false := by
  induction p with
  | nil =>
    simp only [List.nil_append, isDirPrefix]
    have hne : ("bin" == s) = false := by
      cases h : ("bin" == s)
      · rfl
      · exfalso; exact hs (beq_iff_eq.mp h).symm
    simp [hne]
  | cons h t ih =>
    simp only [List.cons_append, isDirPrefix, beq_self_eq_true, Bool.true_and]
    exact ih

/-- True iff the directory path ends with `"bin"`. -/
def endsWithBin (p : DirPath) : Bool :=
  p.getLast? == some "bin"

theorem hasAdjacentBinLib_append_lib_zed (p : DirPath)
    (hclean : hasAdjacentBinLib p = false) (hnb : endsWithBin p = false) :
    hasAdjacentBinLib (p ++ ["lib", "zed"]) = false := by
  induction p with
  | nil => rfl
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp only [endsWithBin, List.getLast?_singleton] at hnb
      have ha : (a == "bin") = false := by
        cases h : (a == "bin")
        · rfl
        · exfalso
          have heq : a = "bin" := beq_iff_eq.mp h
          subst heq
          simp at hnb
      simp [hasAdjacentBinLib, ha]
    | cons b tail =>
      have hnb' : endsWithBin (b :: tail) = false := by
        simpa [endsWithBin, List.getLast?_cons_cons] using hnb
      simp only [hasAdjacentBinLib] at hclean
      split at hclean
      · contradiction
      · rename_i hne
        simp only [List.cons_append, hasAdjacentBinLib, hne]
        exact ih hclean hnb'

theorem hasAdjacentBinLib_append_nonlib_zed (p : DirPath) (s : String)
    (hs1 : (s == "lib") = false) (hs2 : (s == "bin") = false)
    (hclean : hasAdjacentBinLib p = false) :
    hasAdjacentBinLib (p ++ [s, "zed"]) = false := by
  induction p with
  | nil =>
    simp [hasAdjacentBinLib, hs2]
  | cons a rest ih =>
    cases rest with
    | nil =>
      simp [hasAdjacentBinLib, hs1, hs2]
    | cons b tail =>
      simp only [hasAdjacentBinLib] at hclean
      split at hclean
      · contradiction
      · rename_i hne
        simp only [List.cons_append, hasAdjacentBinLib, hne]
        exact ih hclean

/-- Helper lemma: resolving `[.parent, .child s, .child "zed"]` from `p ++ ["bin"]`
    for a clean sibling segment `s` always yields `some (p ++ [s, "zed"])`. -/
theorem resolveRel_probe_sibling (p : DirPath) (s : String)
    (hs : (s == "" || s == "." || s == "..") = false) :
    resolveRel (p ++ ["bin"]) [.parent, .child s, .child "zed"] = some (p ++ [s, "zed"]) := by
  simp only [resolveRel]
  rw [applyStep_parent_append_singleton]
  simp [applyStep, hs, List.append_assoc]

/-- Theorem 4 (General Algebraic Safety): For ANY clean prefix `p` (not ending in `"bin"`),
    resolving any ZABI v1 executable-relative discovery probe from `p ++ ["bin"]` ALWAYS
    lands in a strictly non-`bin/lib` directory outside `binDir`. -/
theorem discoveryProbes_always_nonBinLib (p : DirPath)
    (hclean : hasAdjacentBinLib p = false) (hnb : endsWithBin p = false)
    (pr : List RelStep) (hpr : pr ∈ discoveryProbes) :
    ∃ d : DirPath,
      resolveRel (p ++ ["bin"]) pr = some d ∧
      isNonBinLibDir (p ++ ["bin"]) d = true := by
  simp only [discoveryProbes, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl
  · refine ⟨p ++ ["lib", "zed"], resolveRel_probe_sibling p "lib" rfl, ?_⟩
    simp only [isNonBinLibDir, hasAdjacentBinLib_append_lib_zed p hclean hnb,
      isDirPrefix_bin_sibling_false p "lib" (by decide), Bool.not_false, Bool.and_self]
  · refine ⟨p ++ ["lib64", "zed"], resolveRel_probe_sibling p "lib64" rfl, ?_⟩
    simp only [isNonBinLibDir,
      hasAdjacentBinLib_append_nonlib_zed p "lib64" rfl rfl hclean,
      isDirPrefix_bin_sibling_false p "lib64" (by decide), Bool.not_false, Bool.and_self]
  · refine ⟨p ++ ["libexec", "zed"], resolveRel_probe_sibling p "libexec" rfl, ?_⟩
    simp only [isNonBinLibDir,
      hasAdjacentBinLib_append_nonlib_zed p "libexec" rfl rfl hclean,
      isDirPrefix_bin_sibling_false p "libexec" (by decide), Bool.not_false, Bool.and_self]

/-- Theorem 5 (Prefix-Relocation Invariance): Relocating any installation from prefix `p₁`
    to any other prefix `p₂` preserves the exact relative suffix resolved by every discovery
    probe, guaranteeing portable tarballs, Homebrew Cellar, Nix store, and `ZED_INSTALL_DIR`
    relocations never break executable-relative discovery. -/
theorem relocation_preserves_discovery (p₁ p₂ : DirPath)
    (pr : List RelStep) (hpr : pr ∈ discoveryProbes) :
    ∃ suffix : DirPath,
      resolveRel (p₁ ++ ["bin"]) pr = some (p₁ ++ suffix) ∧
      resolveRel (p₂ ++ ["bin"]) pr = some (p₂ ++ suffix) := by
  simp only [discoveryProbes, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl
  · exact ⟨["lib", "zed"], resolveRel_probe_sibling p₁ "lib" rfl,
      resolveRel_probe_sibling p₂ "lib" rfl⟩
  · exact ⟨["lib64", "zed"], resolveRel_probe_sibling p₁ "lib64" rfl,
      resolveRel_probe_sibling p₂ "lib64" rfl⟩
  · exact ⟨["libexec", "zed"], resolveRel_probe_sibling p₁ "libexec" rfl,
      resolveRel_probe_sibling p₂ "libexec" rfl⟩

/-! ## Part 3: Channel-Native Directory Layouts & Executable-Relative Discovery -/

/-- Channel-native filesystem layout specification for a ZedPL distribution channel. -/
structure ChannelLayout where
  binDir : DirPath
  nativeLibDir : DirPath
  deriving DecidableEq, Repr

/-- Exact channel-native directory layout for each of the 16 ZedPL v0.9.1 channels. -/
def channelLayout : Channel → ChannelLayout
  | .githubReleases =>
    { binDir := ["zedpl", "bin"], nativeLibDir := ["zedpl", "lib", "zed"] }
  | .dockerGhcr =>
    { binDir := ["usr", "local", "bin"], nativeLibDir := ["usr", "local", "lib", "zed"] }
  | .homebrew =>
    { binDir := ["opt", "homebrew", "bin"], nativeLibDir := ["opt", "homebrew", "lib", "zed"] }
  | .scoop =>
    { binDir := ["scoop", "apps", "zedpl", "current", "bin"]
    , nativeLibDir := ["scoop", "apps", "zedpl", "current", "lib", "zed"] }
  | .installSh =>
    { binDir := ["HOME", ".local", "bin"], nativeLibDir := ["HOME", ".local", "lib", "zed"] }
  | .installPs1 =>
    { binDir := ["LOCALAPPDATA", "Programs", "zedpl", "bin"]
    , nativeLibDir := ["LOCALAPPDATA", "Programs", "zedpl", "lib", "zed"] }
  | .setupZedAction =>
    { binDir := ["RUNNER_TOOL_CACHE", "zedpl", "bin"]
    , nativeLibDir := ["RUNNER_TOOL_CACHE", "zedpl", "lib", "zed"] }
  | .miseAsdf =>
    { binDir := ["MISE_INSTALLS", "zedpl", "bin"]
    , nativeLibDir := ["MISE_INSTALLS", "zedpl", "lib", "zed"] }
  | .winget =>
    { binDir := ["ProgramFiles", "ZedPL", "bin"]
    , nativeLibDir := ["ProgramFiles", "ZedPL", "lib", "zed"] }
  | .omarchyArch =>
    { binDir := ["usr", "bin"], nativeLibDir := ["usr", "lib", "zed"] }
  | .fedoraCopr =>
    { binDir := ["usr", "bin"], nativeLibDir := ["usr", "lib64", "zed"] }
  | .debianApt =>
    { binDir := ["usr", "bin"], nativeLibDir := ["usr", "lib", "zed"] }
  | .npmCli =>
    { binDir := ["node_modules", "@zedpl", "platform", "bin"]
    , nativeLibDir := ["node_modules", "@zedpl", "platform", "lib", "zed"] }
  | .pypiWheel =>
    { binDir := ["site-packages", "zedpl", "bin"]
    , nativeLibDir := ["site-packages", "zedpl", "lib", "zed"] }
  | .chocolatey =>
    { binDir := ["ProgramData", "chocolatey", "lib", "zedpl", "tools", "bin"]
    , nativeLibDir := ["ProgramData", "chocolatey", "lib", "zedpl", "tools", "lib", "zed"] }
  | .nixFlake =>
    { binDir := ["nix", "store", "zedpl", "bin"]
    , nativeLibDir := ["nix", "store", "zedpl", "lib", "zed"] }

/-- Installed filesystem manifest produced by an installer run. -/
structure InstallManifest where
  installedExes : List (Executable × DirPath)
  installedLibs : List (BackendLib × DirPath)
  deriving DecidableEq, Repr

/-- Canonical ZedPL v0.9.1 installer output for channel `c`. -/
def canonicalInstall (c : Channel) : InstallManifest :=
  let layout := channelLayout c
  { installedExes := allExecutables.map (fun e => (e, layout.binDir))
  , installedLibs := allBackendLibs.map (fun b => (b, layout.nativeLibDir))
  }

/-- Look up the installed directory of executable `e` in manifest `m`. -/
def findExeDir (m : InstallManifest) (e : Executable) : Option DirPath :=
  match m.installedExes.find? (fun p => p.1 == e) with
  | some (_, dir) => some dir
  | none => none

/-- First probe in `probes` starting at `exeDir` that contains backend library `lib`. -/
def firstMatchingProbe (m : InstallManifest) (exeDir : DirPath) (lib : BackendLib) :
    List (List RelStep) → Option DirPath
  | [] => none
  | pr :: rest =>
    match resolveRel exeDir pr with
    | some cand =>
      if m.installedLibs.contains (lib, cand) then some cand
      else firstMatchingProbe m exeDir lib rest
    | none => firstMatchingProbe m exeDir lib rest

/-- Executable-relative ZABI v1 backend library discovery from installed executable `e`. -/
def discoverBackendLib (m : InstallManifest) (e : Executable) (lib : BackendLib) : Option DirPath :=
  match findExeDir m e with
  | none => none
  | some exeDir => firstMatchingProbe m exeDir lib discoveryProbes

/-! ## Part 4: Fail-Closed 16-Channel Coverage Verifier & Soundness Proofs -/

/-- Decidable verifier for the 16-channel installer coverage invariant on channel `c`. -/
def verifyChannelInstall (c : Channel) (m : InstallManifest) : Bool :=
  let layout := channelLayout c
  let hasAllExes := allExecutables.all (fun e => m.installedExes.contains (e, layout.binDir))
  let hasAllLibs := allBackendLibs.all (fun b => m.installedLibs.contains (b, layout.nativeLibDir))
  let nonBinLib := isNonBinLibDir layout.binDir layout.nativeLibDir
  let discoveryOk := allExecutables.all (fun e =>
    allBackendLibs.all (fun b => discoverBackendLib m e b == some layout.nativeLibDir))
  hasAllExes && hasAllLibs && nonBinLib && discoveryOk

/-- Theorem 6: Every one of the 16 channels places its native library directory strictly
    outside `binDir` and with zero adjacent `bin/lib` segments. -/
theorem channelLayout_strictly_nonBinLib (c : Channel) :
    hasAdjacentBinLib (channelLayout c).nativeLibDir = false ∧
    isDirPrefix (channelLayout c).binDir (channelLayout c).nativeLibDir = false ∧
    isNonBinLibDir (channelLayout c).binDir (channelLayout c).nativeLibDir = true := by
  cases c <;> decide

/-- Theorem 7: Every one of the 16 channels installs all 4 required executables
    (`zedc`, `zedc-cross`, `zedi`, `zedsh`) into its channel-native `binDir`. -/
theorem canonicalInstall_covers_all_four_executables (c : Channel) (e : Executable) :
    (e, (channelLayout c).binDir) ∈ (canonicalInstall c).installedExes := by
  cases c <;> cases e <;> simp [canonicalInstall, allExecutables]

/-- Theorem 8: Every one of the 16 channels places all 12 ZABI v1 backend libraries
    in its channel-native non-`bin/lib` directory. -/
theorem canonicalInstall_covers_all_backend_libs (c : Channel) (b : BackendLib) :
    (b, (channelLayout c).nativeLibDir) ∈ (canonicalInstall c).installedLibs := by
  cases c <;> cases b <;> simp [canonicalInstall, allBackendLibs]

/-- Theorem 9: Every one of the 16 channels satisfies executable-relative discovery
    from every installed executable (`zedc`, `zedc-cross`, `zedi`, `zedsh`) to every
    ZABI v1 backend library. -/
theorem canonicalInstall_satisfies_exe_relative_discovery
    (c : Channel) (e : Executable) (b : BackendLib) :
    discoverBackendLib (canonicalInstall c) e b = some (channelLayout c).nativeLibDir := by
  cases c <;> cases e <;> cases b <;> rfl

/-- Theorem 10 (Verifier Soundness): Any manifest accepted by `verifyChannelInstall c m = true`
    is guaranteed to install all 4 executables, place all 12 backend libraries in `nativeLibDir`,
    satisfy the non-`bin/lib` invariant, and resolve every `(e, b)` pair via executable-relative
    discovery. -/
theorem verifyChannelInstall_sound {c : Channel} {m : InstallManifest}
    (h : verifyChannelInstall c m = true) :
    (∀ e : Executable, (e, (channelLayout c).binDir) ∈ m.installedExes) ∧
    (∀ b : BackendLib, (b, (channelLayout c).nativeLibDir) ∈ m.installedLibs) ∧
    hasAdjacentBinLib (channelLayout c).nativeLibDir = false ∧
    isDirPrefix (channelLayout c).binDir (channelLayout c).nativeLibDir = false ∧
    (∀ e : Executable, ∀ b : BackendLib,
      discoverBackendLib m e b = some (channelLayout c).nativeLibDir) := by
  unfold verifyChannelInstall at h
  simp only [Bool.and_eq_true] at h
  rcases h with ⟨⟨⟨hExes, hLibs⟩, hNonBin⟩, hDisc⟩
  have hNonBinParts :
      hasAdjacentBinLib (channelLayout c).nativeLibDir = false ∧
      isDirPrefix (channelLayout c).binDir (channelLayout c).nativeLibDir = false := by
    unfold isNonBinLibDir at hNonBin
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at hNonBin
    exact hNonBin
  refine ⟨?_, ?_, hNonBinParts.1, hNonBinParts.2, ?_⟩
  · intro e
    have hmem : e ∈ allExecutables := allExecutables_complete.2.1 e
    have hcont := List.all_eq_true.mp hExes e hmem
    exact List.contains_iff_mem.mp hcont
  · intro b
    have hmem : b ∈ allBackendLibs := allBackendLibs_complete.2.1 b
    have hcont := List.all_eq_true.mp hLibs b hmem
    exact List.contains_iff_mem.mp hcont
  · intro e b
    have he : e ∈ allExecutables := allExecutables_complete.2.1 e
    have hb : b ∈ allBackendLibs := allBackendLibs_complete.2.1 b
    have hInner := List.all_eq_true.mp hDisc e he
    have hEq := List.all_eq_true.mp hInner b hb
    exact beq_iff_eq.mp hEq

/-- Theorem 11 (Master 16-Channel Coverage Invariant): Every one of the 16 ZedPL v0.9.1
    channels passes `verifyChannelInstall` with its canonical installer manifest. -/
theorem all_16_channels_pass_coverage_invariant :
    ∀ c : Channel, verifyChannelInstall c (canonicalInstall c) = true := by
  intro c
  cases c <;> decide

/-! ## Part 5: Fail-Closed Negative Controls (Counterexample & Rejection Theorems) -/

/-- Theorem 12 (Counterexample — Missing `zedc-cross`): Removing `zedc-cross` from ANY of the
    16 channels fails executable-relative discovery for `zedc-cross` and is rejected by
    `verifyChannelInstall`. -/
theorem neg_missing_zedc_cross_rejected (c : Channel) :
    let broken : InstallManifest :=
      { installedExes := (canonicalInstall c).installedExes.filter (fun p => p.1 != .zedcCross)
      , installedLibs := (canonicalInstall c).installedLibs }
    verifyChannelInstall c broken = false ∧
    discoverBackendLib broken .zedcCross .core = none := by
  cases c <;> decide

/-- Theorem 13 (Counterexample — Forbidden `bin/lib` Placement): Placing backend libraries
    inside `bin/lib` violates `isNonBinLibDir`, breaks executable-relative discovery (returning
    `none`), and is rejected by `verifyChannelInstall` across all 16 channels. -/
theorem neg_bin_lib_placement_rejected (c : Channel) :
    let badLibDir := (channelLayout c).binDir ++ ["lib"]
    let broken : InstallManifest :=
      { installedExes := (canonicalInstall c).installedExes
      , installedLibs := allBackendLibs.map (fun b => (b, badLibDir)) }
    hasAdjacentBinLib badLibDir = true ∧
    isNonBinLibDir (channelLayout c).binDir badLibDir = false ∧
    discoverBackendLib broken .zedc .core = none ∧
    verifyChannelInstall c broken = false := by
  cases c <;> decide

/-- Theorem 14 (Counterexample — Missing Single Backend Library): Omitting `libzed_be_riscv64`
    from ANY channel causes executable-relative discovery for `beRiscv64` to return `none` and
    causes `verifyChannelInstall` to reject the installation. -/
theorem neg_missing_backend_lib_rejected (c : Channel) :
    let broken : InstallManifest :=
      { installedExes := (canonicalInstall c).installedExes
      , installedLibs := (canonicalInstall c).installedLibs.filter (fun p => p.1 != .beRiscv64) }
    discoverBackendLib broken .zedcCross .beRiscv64 = none ∧
    verifyChannelInstall c broken = false := by
  cases c <;> decide

/-- Theorem 15 (Counterexample — Unprobeable Rogue Lib Directory): Placing backend libraries
    in an ad-hoc directory outside the executable-relative probe set (e.g., `/opt/rogue/libs`)
    is rejected by both `discoverBackendLib` and `verifyChannelInstall`. -/
theorem neg_rogue_lib_dir_rejected (c : Channel) :
    let rogueDir : DirPath := ["opt", "rogue", "libs"]
    let broken : InstallManifest :=
      { installedExes := (canonicalInstall c).installedExes
      , installedLibs := allBackendLibs.map (fun b => (b, rogueDir)) }
    discoverBackendLib broken .zedc .beX86_64 = none ∧
    verifyChannelInstall c broken = false := by
  cases c <;> decide

/-- Theorem 16 (Counterexample — Root Underflow Probe): Ascending above filesystem root `[]`
    via any executable-relative probe fails closed with `none`. -/
theorem neg_root_underflow_fails_closed (pr : List RelStep) (hpr : pr ∈ discoveryProbes) :
    resolveRel [] pr = none := by
  simp only [discoveryProbes, List.mem_cons, List.not_mem_nil, or_false] at hpr
  rcases hpr with rfl | rfl | rfl <;> rfl

/-! ## Part 6: Concrete `rfl` Witnesses Across Distinct Native Layouts -/

example : discoverBackendLib (canonicalInstall .homebrew) .zedc .beAarch64 =
    some ["opt", "homebrew", "lib", "zed"] := rfl
example : discoverBackendLib (canonicalInstall .fedoraCopr) .zedcCross .beRiscv64 =
    some ["usr", "lib64", "zed"] := rfl
example : discoverBackendLib (canonicalInstall .installPs1) .zedi .osWindows =
    some ["LOCALAPPDATA", "Programs", "zedpl", "lib", "zed"] := rfl
example : discoverBackendLib (canonicalInstall .nixFlake) .zedsh .core =
    some ["nix", "store", "zedpl", "lib", "zed"] := rfl

end ZedVerify.Installer16ChannelCov
