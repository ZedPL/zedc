/-
  Wave 108 — Zero-Trust Lean 4.36 Formal Proof (`w108_88`)
  Repository: ZedPL/zedc — Module: verify/lean/W108MacosEntitlementsAndDylibAuthSound.lean
  Formally proves:
    1. macOS Hardened Runtime entitlement sufficiency & unique minimality (`allow-jit`,
       `allow-unsigned-executable-memory`, `disable-library-validation`) across all 4
       standalone Mach-O binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`).
    2. Strict 5-tier non-`bin/lib` dylib resolution order soundness
       (`--backend-dir` > `$ZED_BACKEND_DIR` > `<prefix>/lib64/zed/backends`
        > `<prefix>/lib/zed/backends` > `<exe_dir>/backends`), deduplication preservation,
       priority optimality, and global absence of `["bin", "lib"]` / `["bin", "lib64"]`.
    3. End-to-end combined soundness linking Hardened Runtime dylib authorization with
       priority-optimal non-`bin/lib` resolution, plus negative-control counterexamples.
  Pure Lean 4 core + `Init` (zero external imports, zero trust escapes).
  Verify: lean --trust=0 -DwarningAsError=true verify/lean/W108MacosEntitlementsAndDylibAuthSound.lean
-/
namespace ZedVerify.W108MacosEntitlementsAndDylibAuthSound

/-! ## Section 1: Standalone Mach-O Binaries & Hardened Runtime Entitlements -/
inductive StandaloneBinary where
  | zedc | zedcCross | zedi | zedsh
  deriving DecidableEq, Repr
def allStandaloneBinaries : List StandaloneBinary := [.zedc, .zedcCross, .zedi, .zedsh]
theorem allStandaloneBinaries_complete (b : StandaloneBinary) : b ∈ allStandaloneBinaries := by
  cases b <;> simp [allStandaloneBinaries]
theorem allStandaloneBinaries_length : allStandaloneBinaries.length = 4 := rfl
def bundleIdentifier : StandaloneBinary → String
  | .zedc => "org.zedpl.zedc" | .zedcCross => "org.zedpl.zedc-cross"
  | .zedi => "org.zedpl.zedi" | .zedsh => "org.zedpl.zedsh"
theorem bundleIdentifier_injective {a b : StandaloneBinary}
    (h : bundleIdentifier a = bundleIdentifier b) : a = b := by
  cases a <;> cases b <;> simp [bundleIdentifier] at h ⊢
inductive EntitlementKey where
  | allowJit | allowUnsignedExecMem | disableLibraryValidation
  deriving DecidableEq, Repr
structure EntitlementSet where
  allowJit : Bool
  allowUnsignedExecMem : Bool
  disableLibraryValidation : Bool
  deriving DecidableEq, Repr
/-- Exact entitlement profile granted by `packaging/macos/entitlements.plist`. -/
def zedReleaseEntitlements : EntitlementSet :=
  { allowJit := true, allowUnsignedExecMem := true, disableLibraryValidation := true }
def EntitlementSet.has (e : EntitlementSet) : EntitlementKey → Bool
  | .allowJit => e.allowJit
  | .allowUnsignedExecMem => e.allowUnsignedExecMem
  | .disableLibraryValidation => e.disableLibraryValidation
def EntitlementSet.subset (e1 e2 : EntitlementSet) : Prop :=
  (e1.allowJit = true → e2.allowJit = true) ∧
  (e1.allowUnsignedExecMem = true → e2.allowUnsignedExecMem = true) ∧
  (e1.disableLibraryValidation = true → e2.disableLibraryValidation = true)

/-! ## Section 2: Hardened Runtime Policy, Sufficiency & Minimality -/
inductive MacArch where | arm64 | x86_64 deriving DecidableEq, Repr
inductive DylibSignature where
  | applePlatform | sameTeamDeveloperId | thirdPartyDeveloperId | adHocSigned | unsignedUserCompiled
  deriving DecidableEq, Repr
inductive RuntimeOp where
  | jitMapWx (arch : MacArch)
  | legacyUnsignedExecAlloc (arch : MacArch)
  | dlopenDylib (sig : DylibSignature)
  deriving DecidableEq, Repr
inductive HardenedRuntimeDecision where
  | permitted | deniedMissingAllowJit | deniedMissingUnsignedExec | deniedLibraryValidation
  deriving DecidableEq, Repr
/-- Exact macOS Hardened Runtime (AMFI / `CS_RUNTIME`) policy evaluation. -/
def evalHardenedRuntime (e : EntitlementSet) : RuntimeOp → HardenedRuntimeDecision
  | .jitMapWx _ => if e.allowJit then .permitted else .deniedMissingAllowJit
  | .legacyUnsignedExecAlloc _ =>
      if e.allowUnsignedExecMem then .permitted else .deniedMissingUnsignedExec
  | .dlopenDylib sig =>
      match sig with
      | .applePlatform | .sameTeamDeveloperId => .permitted
      | .thirdPartyDeveloperId | .adHocSigned | .unsignedUserCompiled =>
          if e.disableLibraryValidation then .permitted else .deniedLibraryValidation
/-- Required runtime operations exercised by each standalone binary on macOS arm64 & x86_64. -/
def requiredOps : StandaloneBinary → List RuntimeOp
  | .zedc => [.jitMapWx .arm64, .jitMapWx .x86_64, .legacyUnsignedExecAlloc .x86_64,
      .dlopenDylib .sameTeamDeveloperId, .dlopenDylib .adHocSigned, .dlopenDylib .unsignedUserCompiled]
  | .zedcCross => [.jitMapWx .arm64, .jitMapWx .x86_64, .legacyUnsignedExecAlloc .x86_64,
      .dlopenDylib .sameTeamDeveloperId, .dlopenDylib .thirdPartyDeveloperId,
      .dlopenDylib .adHocSigned, .dlopenDylib .unsignedUserCompiled]
  | .zedi => [.jitMapWx .arm64, .jitMapWx .x86_64, .legacyUnsignedExecAlloc .x86_64,
      .dlopenDylib .sameTeamDeveloperId, .dlopenDylib .adHocSigned, .dlopenDylib .unsignedUserCompiled]
  | .zedsh => [.jitMapWx .arm64, .jitMapWx .x86_64, .legacyUnsignedExecAlloc .x86_64,
      .dlopenDylib .sameTeamDeveloperId, .dlopenDylib .adHocSigned, .dlopenDylib .unsignedUserCompiled]
structure SignedBinary where
  bin : StandaloneBinary
  hardenedRuntime : Bool
  timestamped : Bool
  entitlements : EntitlementSet
  identifier : String
  deriving DecidableEq, Repr
def ciSignedBinary (b : StandaloneBinary) : SignedBinary :=
  { bin := b, hardenedRuntime := true, timestamped := true,
    entitlements := zedReleaseEntitlements, identifier := bundleIdentifier b }
theorem zedReleaseEntitlements_permits_all_ops (op : RuntimeOp) :
    evalHardenedRuntime zedReleaseEntitlements op = .permitted := by
  cases op with
  | jitMapWx _ => rfl
  | legacyUnsignedExecAlloc _ => rfl
  | dlopenDylib sig => cases sig <;> rfl
theorem all_four_binaries_entitlement_sufficient (b : StandaloneBinary) (op : RuntimeOp) :
    evalHardenedRuntime (ciSignedBinary b).entitlements op = .permitted :=
  zedReleaseEntitlements_permits_all_ops op
theorem all_four_binaries_required_ops_permitted (b : StandaloneBinary) :
    ∀ op ∈ requiredOps b, evalHardenedRuntime (ciSignedBinary b).entitlements op = .permitted := by
  intro op _; exact all_four_binaries_entitlement_sufficient b op
theorem entitlement_monotonic (e1 e2 : EntitlementSet) (op : RuntimeOp)
    (hsub : e1.subset e2) (hperm : evalHardenedRuntime e1 op = .permitted) :
    evalHardenedRuntime e2 op = .permitted := by
  rcases hsub with ⟨h1, h2, h3⟩
  cases op with
  | jitMapWx _ =>
      simp only [evalHardenedRuntime] at hperm ⊢
      cases hj : e1.allowJit with | false => simp [hj] at hperm | true => simp [h1 hj]
  | legacyUnsignedExecAlloc _ =>
      simp only [evalHardenedRuntime] at hperm ⊢
      cases hu : e1.allowUnsignedExecMem with | false => simp [hu] at hperm | true => simp [h2 hu]
  | dlopenDylib sig =>
      cases sig <;> simp only [evalHardenedRuntime] at hperm ⊢
      · cases hl : e1.disableLibraryValidation with | false => simp [hl] at hperm | true => simp [h3 hl]
      · cases hl : e1.disableLibraryValidation with | false => simp [hl] at hperm | true => simp [h3 hl]
      · cases hl : e1.disableLibraryValidation with | false => simp [hl] at hperm | true => simp [h3 hl]
/-- Minimality: any entitlement set permitting all runtime ops MUST equal `zedReleaseEntitlements`. -/
theorem zedReleaseEntitlements_unique_sufficient (e : EntitlementSet)
    (hall : ∀ op : RuntimeOp, evalHardenedRuntime e op = .permitted) :
    e = zedReleaseEntitlements := by
  have h1 := hall (.jitMapWx .arm64)
  have h2 := hall (.legacyUnsignedExecAlloc .x86_64)
  have h3 := hall (.dlopenDylib .adHocSigned)
  cases e with
  | mk aj au dlv =>
      simp only [evalHardenedRuntime] at h1 h2 h3
      cases aj <;> cases au <;> cases dlv <;> simp_all [zedReleaseEntitlements]

/-! ### Negative-Control Counterexamples for Entitlement Necessity -/
theorem neg_control_missing_allow_jit_blocks_wx (b : StandaloneBinary) :
    let broken := { (ciSignedBinary b).entitlements with allowJit := false }
    evalHardenedRuntime broken (.jitMapWx .arm64) = .deniedMissingAllowJit := by
  cases b <;> rfl
theorem neg_control_missing_unsigned_exec_blocks_intel_jit (b : StandaloneBinary) :
    let broken := { (ciSignedBinary b).entitlements with allowUnsignedExecMem := false }
    evalHardenedRuntime broken (.legacyUnsignedExecAlloc .x86_64) = .deniedMissingUnsignedExec := by
  cases b <;> rfl
theorem neg_control_missing_disable_lv_blocks_user_dylib (b : StandaloneBinary) :
    let broken := { (ciSignedBinary b).entitlements with disableLibraryValidation := false }
    evalHardenedRuntime broken (.dlopenDylib .adHocSigned) = .deniedLibraryValidation ∧
    evalHardenedRuntime broken (.dlopenDylib .unsignedUserCompiled) = .deniedLibraryValidation := by
  cases b <;> exact ⟨rfl, rfl⟩

/-! ## Section 3: Non-`bin/lib` Dylib Resolution Order Model -/
abbrev PathSeg := String
abbrev NormPath := List PathSeg
def dropLast {α : Type} : List α → List α
  | [] => [] | [_] => [] | x :: y :: rest => x :: dropLast (y :: rest)
def lastSeg? {α : Type} : List α → Option α
  | [] => none | [x] => some x | _ :: y :: rest => lastSeg? (y :: rest)
theorem dropLast_append_singleton {α : Type} (xs : List α) (a : α) :
    dropLast (xs ++ [a]) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with | nil => rfl | cons y ys => simp only [List.cons_append, dropLast]; exact congrArg (List.cons x) ih
theorem lastSeg_append_singleton {α : Type} (xs : List α) (a : α) :
    lastSeg? (xs ++ [a]) = some a := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      cases xs with | nil => rfl | cons y ys => simp only [List.cons_append, lastSeg?]; exact ih
def exeDir (exePath : NormPath) : NormPath := dropLast exePath
def derivePrefix (exePath : NormPath) : NormPath :=
  let d := exeDir exePath
  if lastSeg? d = some "bin" then dropLast d else d
theorem derivePrefix_bin_exe (pfx : NormPath) (name : PathSeg) :
    derivePrefix (pfx ++ ["bin", name]) = pfx := by
  have h1 : pfx ++ ["bin", name] = (pfx ++ ["bin"]) ++ [name] := by simp [List.append_assoc]
  rw [derivePrefix, exeDir, h1, dropLast_append_singleton, lastSeg_append_singleton]
  simp [dropLast_append_singleton]
inductive SearchOrigin where
  | cliBackendDir | envBackendDir | prefixLib64 | prefixLib | exeDirBackends
  deriving DecidableEq, Repr
def originRank : SearchOrigin → Nat
  | .cliBackendDir => 0 | .envBackendDir => 1 | .prefixLib64 => 2
  | .prefixLib => 3 | .exeDirBackends => 4
theorem originRank_injective {a b : SearchOrigin} (h : originRank a = originRank b) : a = b := by
  cases a <;> cases b <;> simp [originRank] at h ⊢
structure SearchEntry where
  origin : SearchOrigin
  dir : NormPath
  deriving DecidableEq, Repr
structure SearchConfig where
  cliDir : Option NormPath
  envDir : Option NormPath
  exePath : NormPath
  deriving DecidableEq, Repr
def exeDerivedEntries (exePath : NormPath) : List SearchEntry :=
  let pfx := derivePrefix exePath; let ed := exeDir exePath
  [ ⟨.prefixLib64, pfx ++ ["lib64", "zed", "backends"]⟩
  , ⟨.prefixLib, pfx ++ ["lib", "zed", "backends"]⟩
  , ⟨.exeDirBackends, ed ++ ["backends"]⟩ ]
def rawSearchOrder (cfg : SearchConfig) : List SearchEntry :=
  let cli := match cfg.cliDir with | some d => [⟨.cliBackendDir, d⟩] | none => []
  let env := match cfg.envDir with | some d => [⟨.envBackendDir, d⟩] | none => []
  cli ++ env ++ exeDerivedEntries cfg.exePath
def dedupByDir (seen : List NormPath) : List SearchEntry → List SearchEntry
  | [] => []
  | e :: es => if e.dir ∈ seen then dedupByDir seen es else e :: dedupByDir (e.dir :: seen) es
def searchPlan (cfg : SearchConfig) : List SearchEntry := dedupByDir [] (rawSearchOrder cfg)
def resolveDylib (cfg : SearchConfig) (hasDylib : NormPath → Bool) : Option SearchEntry :=
  (searchPlan cfg).find? (fun e => hasDylib e.dir)

/-! ## Section 4: Priority Optimality & Deduplication Soundness -/
def StrictlyRanked : List SearchEntry → Prop
  | [] => True
  | e :: es => (∀ e' ∈ es, originRank e.origin < originRank e'.origin) ∧ StrictlyRanked es
theorem dedupByDir_mem_imp {seen : List NormPath} {xs : List SearchEntry} {e : SearchEntry}
    (h : e ∈ dedupByDir seen xs) : e ∈ xs := by
  induction xs generalizing seen with
  | nil => simp [dedupByDir] at h
  | cons x xs ih =>
      simp only [dedupByDir] at h
      split at h
      · exact List.mem_cons_of_mem x (ih h)
      · cases List.mem_cons.mp h with
        | inl heq => subst heq; exact List.mem_cons_self
        | inr htail => exact List.mem_cons_of_mem x (ih htail)
theorem dedupByDir_strictly_ranked {seen : List NormPath} {xs : List SearchEntry}
    (hr : StrictlyRanked xs) : StrictlyRanked (dedupByDir seen xs) := by
  induction xs generalizing seen with
  | nil => trivial
  | cons x xs ih =>
      rcases hr with ⟨hhead, htail⟩
      simp only [dedupByDir]
      split
      · exact ih htail
      · exact ⟨fun e' he' => hhead e' (dedupByDir_mem_imp he'), ih htail⟩
theorem rawSearchOrder_strictly_ranked (cfg : SearchConfig) :
    StrictlyRanked (rawSearchOrder cfg) := by
  rcases cfg with ⟨cli, env, exe⟩
  cases cli <;> cases env <;> simp [rawSearchOrder, exeDerivedEntries, StrictlyRanked, originRank]
theorem searchPlan_strictly_ranked (cfg : SearchConfig) : StrictlyRanked (searchPlan cfg) :=
  dedupByDir_strictly_ranked (rawSearchOrder_strictly_ranked cfg)
theorem dedupByDir_not_mem_seen {seen : List NormPath} {xs : List SearchEntry} {e : SearchEntry}
    (h : e ∈ dedupByDir seen xs) : e.dir ∉ seen := by
  induction xs generalizing seen with
  | nil => simp [dedupByDir] at h
  | cons x xs ih =>
      simp only [dedupByDir] at h
      split at h
      · exact ih h
      · rename_i hnot
        cases List.mem_cons.mp h with
        | inl heq => subst heq; exact hnot
        | inr htail => intro hmem; exact ih htail (List.mem_cons_of_mem x.dir hmem)
theorem dedupByDir_nodup_dirs (seen : List NormPath) (xs : List SearchEntry) :
    ((dedupByDir seen xs).map SearchEntry.dir).Nodup := by
  induction xs generalizing seen with
  | nil => simp [dedupByDir]
  | cons x xs ih =>
      simp only [dedupByDir]
      split
      · exact ih seen
      · simp only [List.map_cons, List.nodup_cons]
        refine ⟨?_, ih (x.dir :: seen)⟩
        intro hmem; rcases List.mem_map.mp hmem with ⟨e, he, hdir⟩
        have hns := dedupByDir_not_mem_seen he; rw [hdir] at hns
        exact hns List.mem_cons_self
theorem searchPlan_nodup_dirs (cfg : SearchConfig) :
    ((searchPlan cfg).map SearchEntry.dir).Nodup :=
  dedupByDir_nodup_dirs [] (rawSearchOrder cfg)
theorem dedupByDir_dir_mem_iff {seen : List NormPath} {xs : List SearchEntry} {d : NormPath}
    (hnot : d ∉ seen) :
    (∃ e ∈ dedupByDir seen xs, e.dir = d) ↔ (∃ e ∈ xs, e.dir = d) := by
  constructor
  · rintro ⟨e, he, hd⟩; exact ⟨e, dedupByDir_mem_imp he, hd⟩
  · induction xs generalizing seen with
    | nil => rintro ⟨_, h, _⟩; cases h
    | cons x xs ih =>
        rintro ⟨e, he, hd⟩; simp only [dedupByDir]
        by_cases hxs : x.dir ∈ seen
        · simp only [hxs, ↓reduceIte]
          cases List.mem_cons.mp he with
          | inl heq => subst heq; rw [hd] at hxs; exact absurd hxs hnot
          | inr htail => exact ih hnot ⟨e, htail, hd⟩
        · simp only [hxs, ↓reduceIte]
          by_cases hxd : x.dir = d
          · exact ⟨x, List.mem_cons_self, hxd⟩
          · cases List.mem_cons.mp he with
            | inl heq => subst heq; exact absurd hd hxd
            | inr htail =>
                have hnot' : d ∉ x.dir :: seen := by
                  intro hm; cases List.mem_cons.mp hm with
                  | inl hEq => exact hxd hEq.symm | inr hS => exact hnot hS
                rcases ih hnot' ⟨e, htail, hd⟩ with ⟨e', he', hd'⟩
                exact ⟨e', List.mem_cons_of_mem x he', hd'⟩
theorem searchPlan_dir_mem_iff (cfg : SearchConfig) (d : NormPath) :
    (∃ e ∈ searchPlan cfg, e.dir = d) ↔ (∃ e ∈ rawSearchOrder cfg, e.dir = d) :=
  dedupByDir_dir_mem_iff (by simp)
theorem find_minimal_rank {xs : List SearchEntry} {p : SearchEntry → Bool} {chosen : SearchEntry}
    (hr : StrictlyRanked xs) (hfind : xs.find? p = some chosen) :
    chosen ∈ xs ∧ p chosen = true ∧
      ∀ other ∈ xs, p other = true → other ≠ chosen →
        originRank chosen.origin < originRank other.origin := by
  induction xs with
  | nil => simp at hfind
  | cons x xs ih =>
      rcases hr with ⟨hhead, htail⟩; simp only [List.find?] at hfind
      cases hpx : p x with
      | true =>
          simp only [hpx] at hfind; injection hfind with hxc; subst hxc
          refine ⟨List.mem_cons_self, hpx, fun other hmem _ hne => ?_⟩
          cases List.mem_cons.mp hmem with
          | inl heq => exact absurd heq hne | inr hin => exact hhead other hin
      | false =>
          simp only [hpx] at hfind
          rcases ih htail hfind with ⟨hcmem, hpc, hmin⟩
          refine ⟨List.mem_cons_of_mem x hcmem, hpc, fun other hmem hpo hne => ?_⟩
          cases List.mem_cons.mp hmem with
          | inl heq => subst heq; rw [hpx] at hpo; cases hpo
          | inr hin => exact hmin other hin hpo hne
theorem resolveDylib_minimal_rank (cfg : SearchConfig) (hasDylib : NormPath → Bool)
    {chosen : SearchEntry} (hres : resolveDylib cfg hasDylib = some chosen) :
    chosen ∈ searchPlan cfg ∧ hasDylib chosen.dir = true ∧
      ∀ other ∈ searchPlan cfg, hasDylib other.dir = true → other ≠ chosen →
        originRank chosen.origin < originRank other.origin :=
  find_minimal_rank (searchPlan_strictly_ranked cfg) hres
theorem resolveDylib_cli_overrides_all (cfg : SearchConfig) (hasDylib : NormPath → Bool)
    (d : NormPath) (hcli : cfg.cliDir = some d) (hhas : hasDylib d = true) :
    resolveDylib cfg hasDylib = some ⟨.cliBackendDir, d⟩ := by
  rcases cfg with ⟨cli, env, exe⟩; simp only at hcli; subst hcli
  simp [resolveDylib, searchPlan, rawSearchOrder, dedupByDir, hhas]
theorem resolveDylib_env_overrides_lower (cfg : SearchConfig) (hasDylib : NormPath → Bool)
    (d : NormPath) (hcli : cfg.cliDir = none) (henv : cfg.envDir = some d)
    (hhas : hasDylib d = true) :
    resolveDylib cfg hasDylib = some ⟨.envBackendDir, d⟩ := by
  rcases cfg with ⟨cli, env, exe⟩; simp only at hcli henv; subst hcli; subst henv
  simp [resolveDylib, searchPlan, rawSearchOrder, dedupByDir, hhas]
theorem resolveDylib_none_iff (cfg : SearchConfig) (hasDylib : NormPath → Bool) :
    resolveDylib cfg hasDylib = none ↔ ∀ e ∈ searchPlan cfg, hasDylib e.dir = false := by
  simp [resolveDylib, List.find?_eq_none]

/-! ## Section 5: Anti-`<prefix>/bin/lib` Structural Invariant & Counterexample -/
/-- Decidable check for a forbidden contiguous `["bin", "lib"]` or `["bin", "lib64"]` pair. -/
def hasBinLibSeg : NormPath → Bool
  | [] => false
  | [_] => false
  | a :: b :: rest => (a == "bin" && (b == "lib" || b == "lib64")) || hasBinLibSeg (b :: rest)
def headNotLib : NormPath → Prop
  | b :: _ => b ≠ "lib" ∧ b ≠ "lib64"
  | [] => True
theorem hasBinLibSeg_append_false {xs ys : NormPath}
    (hx : hasBinLibSeg xs = false) (hy : hasBinLibSeg ys = false)
    (hseam : lastSeg? xs ≠ some "bin" ∨ headNotLib ys) :
    hasBinLibSeg (xs ++ ys) = false := by
  induction xs with
  | nil => simpa using hy
  | cons x xs ih =>
      cases xs with
      | nil =>
          cases ys with
          | nil => rfl
          | cons b bs =>
              simp only [List.singleton_append, hasBinLibSeg, Bool.or_eq_false_iff, hy, and_true]
              rcases hseam with hlast | ⟨h1, h2⟩
              · have hxne : x ≠ "bin" := fun heq => hlast (by simp [lastSeg?, heq])
                simp [hxne]
              · simp [h1, h2]
      | cons y ys' =>
          simp only [hasBinLibSeg, Bool.or_eq_false_iff] at hx
          have hseam' : lastSeg? (y :: ys') ≠ some "bin" ∨ headNotLib ys := by
            simpa [lastSeg?] using hseam
          simp only [List.cons_append, hasBinLibSeg, Bool.or_eq_false_iff]
          exact ⟨hx.1, ih hx.2 hseam'⟩
theorem exeDerivedEntries_globally_no_bin_lib (pfx : NormPath) (name : PathSeg)
    (hclean : hasBinLibSeg pfx = false) (hnobin : lastSeg? pfx ≠ some "bin") :
    ∀ e ∈ exeDerivedEntries (pfx ++ ["bin", name]), hasBinLibSeg e.dir = false := by
  intro e he
  have h1 : pfx ++ ["bin", name] = (pfx ++ ["bin"]) ++ [name] := by simp [List.append_assoc]
  have hed : exeDir (pfx ++ ["bin", name]) = pfx ++ ["bin"] := by
    rw [exeDir, h1, dropLast_append_singleton]
  have hpfx : derivePrefix (pfx ++ ["bin", name]) = pfx := derivePrefix_bin_exe pfx name
  simp only [exeDerivedEntries, hpfx, hed, List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl
  · exact hasBinLibSeg_append_false hclean rfl (Or.inl hnobin)
  · exact hasBinLibSeg_append_false hclean rfl (Or.inl hnobin)
  · have hassoc : (pfx ++ ["bin"]) ++ ["backends"] = pfx ++ ["bin", "backends"] := by
      simp [List.append_assoc]
    rw [hassoc]
    exact hasBinLibSeg_append_false hclean rfl (Or.inr ⟨by decide, by decide⟩)
theorem searchPlan_globally_no_bin_lib (cfg : SearchConfig) (pfx : NormPath) (name : PathSeg)
    (hexe : cfg.exePath = pfx ++ ["bin", name])
    (hclean : hasBinLibSeg pfx = false) (hnobin : lastSeg? pfx ≠ some "bin")
    (hcli : ∀ d, cfg.cliDir = some d → hasBinLibSeg d = false)
    (henv : ∀ d, cfg.envDir = some d → hasBinLibSeg d = false) :
    ∀ e ∈ searchPlan cfg, hasBinLibSeg e.dir = false := by
  intro e he
  have hraw : e ∈ rawSearchOrder cfg := dedupByDir_mem_imp he
  rcases cfg with ⟨cli, env, exe⟩; simp only at hexe hcli henv; subst hexe
  simp only [rawSearchOrder, List.mem_append] at hraw
  rcases hraw with (h1 | h2) | h3
  · cases cli with | none => simp at h1 | some d => simp at h1; subst h1; exact hcli d rfl
  · cases env with | none => simp at h2 | some d => simp at h2; subst h2; exact henv d rfl
  · exact exeDerivedEntries_globally_no_bin_lib pfx name hclean hnobin e h3
/-- Negative-control counterexample: omitting trailing-`"bin"` stripping produces
    `/opt/homebrew/bin/lib/zed/backends`, triggering `hasBinLibSeg = true`. -/
def naivePrefixLibDir (exePath : NormPath) : NormPath :=
  exeDir exePath ++ ["lib", "zed", "backends"]
theorem neg_control_naive_resolver_violates_non_bin_lib :
    hasBinLibSeg (naivePrefixLibDir ["opt", "homebrew", "bin", "zedc-cross"]) = true := rfl

/-! ## Section 6: End-to-End Combined Soundness Theorem -/
structure DylibArtifact where
  dir : NormPath
  name : String
  sig : DylibSignature
  deriving DecidableEq, Repr
def loadResolvedDylib (sb : SignedBinary) (cfg : SearchConfig)
    (lookup : NormPath → Option DylibArtifact) :
    Option (SearchEntry × DylibArtifact × HardenedRuntimeDecision) :=
  match resolveDylib cfg (fun d => (lookup d).isSome) with
  | none => none
  | some entry =>
      match lookup entry.dir with
      | none => none
      | some art => some (entry, art, evalHardenedRuntime sb.entitlements (.dlopenDylib art.sig))
/-- Master Theorem (`w108_88`):
    For all 4 standalone macOS binaries (`zedc`, `zedc-cross`, `zedi`, `zedsh`) signed with
    `packaging/macos/entitlements.plist` and any clean `<prefix>/bin/<name>` installation:
      1. Every required W^X JIT, legacy/Intel exec-memory, and ZABI `.dylib` op is permitted.
      2. Every dylib resolved by `loadResolvedDylib` is Hardened-Runtime-authorized,
         free of `bin/lib` & `bin/lib64` segments, and strictly priority-optimal. -/
theorem w108_88_macos_entitlements_and_dylib_auth_sound
    (b : StandaloneBinary) (cfg : SearchConfig) (pfx : NormPath) (name : PathSeg)
    (lookup : NormPath → Option DylibArtifact)
    (hexe : cfg.exePath = pfx ++ ["bin", name])
    (hclean : hasBinLibSeg pfx = false) (hnobin : lastSeg? pfx ≠ some "bin")
    (hcli : ∀ d, cfg.cliDir = some d → hasBinLibSeg d = false)
    (henv : ∀ d, cfg.envDir = some d → hasBinLibSeg d = false) :
    (∀ op ∈ requiredOps b, evalHardenedRuntime (ciSignedBinary b).entitlements op = .permitted) ∧
    (∀ entry art dec,
      loadResolvedDylib (ciSignedBinary b) cfg lookup = some (entry, art, dec) →
        dec = .permitted ∧
        hasBinLibSeg entry.dir = false ∧
        (∀ other ∈ searchPlan cfg, (lookup other.dir).isSome = true → other ≠ entry →
          originRank entry.origin < originRank other.origin)) := by
  refine ⟨all_four_binaries_required_ops_permitted b, ?_⟩
  intro entry art dec hload
  simp only [loadResolvedDylib] at hload
  cases hres : resolveDylib cfg (fun d => (lookup d).isSome) with
  | none => simp [hres] at hload
  | some e =>
      simp only [hres] at hload
      cases hlook : lookup e.dir with
      | none => simp [hlook] at hload
      | some a =>
          simp only [hlook, Option.some.injEq, Prod.mk.injEq] at hload
          rcases hload with ⟨rfl, rfl, rfl⟩
          have hmin := resolveDylib_minimal_rank cfg (fun d => (lookup d).isSome) hres
          refine ⟨all_four_binaries_entitlement_sufficient b (.dlopenDylib a.sig), ?_, hmin.2.2⟩
          exact searchPlan_globally_no_bin_lib cfg pfx name hexe hclean hnobin hcli henv e hmin.1

end ZedVerify.W108MacosEntitlementsAndDylibAuthSound
