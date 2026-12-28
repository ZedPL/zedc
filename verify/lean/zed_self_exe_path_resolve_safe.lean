/-!
# Termination & Deterministic Precedence of `s1_self_exe_path` + `PATH` Runtime Shim Resolution

Standalone zero-trust Lean 4 formalization (`Init` only, kernel-checked) modeling:
1. `zed/prelude/rt_exports_s1_gap/s1_gap_os_cli.zed::s1_self_exe_path` bounded doubling-buffer read loop.
2. `zed/selfhost/zedc_full/rt_shim_path_resolve.zed` executable-directory resolution
   (`proc_self_exe` > explicit `argv[0]` > `PATH` scan), bounded ancestor walk (`RES_MAX_ANCESTORS = 8`),
   path deduplication, and deterministic runtime shim precedence (`rt_shim.o` / `lib/zed/rt_shim.o` /
   `share/zed/rt_shim.c`) with fail-closed diagnostics.
-/

namespace ZedSelfExePathResolveSafe

/-! ## 1. Generic First-Match List Scan -/

def firstMatch {α : Type} (p : α → Bool) : List α → Option α
  | [] => none
  | x :: xs => if p x then some x else firstMatch p xs

theorem firstMatch_append {α : Type} (p : α → Bool) (xs ys : List α) :
    firstMatch p (xs ++ ys) =
      match firstMatch p xs with | some hit => some hit | none => firstMatch p ys := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.cons_append, firstMatch]; cases p x <;> simp [ih]

theorem firstMatch_some_iff {α : Type} (p : α → Bool) (xs : List α) (y : α) :
    firstMatch p xs = some y ↔
      ∃ pre suf, xs = pre ++ y :: suf ∧ (∀ x ∈ pre, p x = false) ∧ p y = true := by
  induction xs with
  | nil => simp [firstMatch]
  | cons hd tl ih =>
    unfold firstMatch
    cases hhd : p hd
    · simp only [Bool.false_eq_true, ↓reduceIte]; rw [ih]
      constructor
      · rintro ⟨pre, suf, htl, hpre, hy⟩
        refine ⟨hd :: pre, suf, by simp [htl], ?_, hy⟩
        intro x hx; simp only [List.mem_cons] at hx; rcases hx with rfl | hmem; exact hhd; exact hpre x hmem
      · rintro ⟨pre, suf, heq, hpre, hy⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, _⟩; rw [hhd] at hy; cases hy
        | cons _ qs =>
          simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, htl⟩
          exact ⟨qs, suf, htl, fun x hx => hpre x (List.mem_cons_of_mem hd hx), hy⟩
    · simp only [↓reduceIte, Option.some.injEq]
      constructor
      · intro h; subst h; exact ⟨[], tl, rfl, by simp, hhd⟩
      · rintro ⟨pre, suf, heq, hpre, _⟩
        cases pre with
        | nil => simp only [List.nil_append, List.cons.injEq] at heq; exact heq.1
        | cons _ _ =>
          simp only [List.cons_append, List.cons.injEq] at heq; rcases heq with ⟨rfl, _⟩
          have hf := hpre hd (List.mem_cons_self ..); rw [hhd] at hf; cases hf

theorem firstMatch_none_iff {α : Type} (p : α → Bool) (xs : List α) :
    firstMatch p xs = none ↔ ∀ x ∈ xs, p x = false := by
  induction xs with
  | nil => simp [firstMatch]
  | cons hd tl ih => unfold firstMatch; cases hhd : p hd <;> simp [ih, hhd]

/-! ## 2. `s1_self_exe_path` Doubling-Buffer Termination & Fail-Closed Exactness -/

def selfExeInitCap : Nat := 4096
def selfExeMaxCap : Nat := 65536

def s1SelfExeLoop (cap maxCap targetLen : Nat) : Option Nat :=
  if 0 < cap ∧ cap ≤ maxCap then
    if 0 < targetLen ∧ targetLen + 1 < cap then some targetLen
    else s1SelfExeLoop (cap * 2) maxCap targetLen
  else none
termination_by maxCap + 1 - cap
decreasing_by omega

def s1SelfExeRead (targetLen : Nat) : Option Nat :=
  s1SelfExeLoop selfExeInitCap selfExeMaxCap targetLen

def s1SelfExeSteps (cap maxCap targetLen : Nat) : Nat :=
  if 0 < cap ∧ cap ≤ maxCap then
    if 0 < targetLen ∧ targetLen + 1 < cap then 1
    else 1 + s1SelfExeSteps (cap * 2) maxCap targetLen
  else 0
termination_by maxCap + 1 - cap
decreasing_by omega

theorem s1SelfExeSteps_le (cap maxCap targetLen : Nat) :
    s1SelfExeSteps cap maxCap targetLen ≤ maxCap + 1 - cap := by
  unfold s1SelfExeSteps
  split
  · next h =>
    split
    · omega
    · have ih := s1SelfExeSteps_le (cap * 2) maxCap targetLen; omega
  · omega
termination_by maxCap + 1 - cap
decreasing_by omega

private theorem s1SelfExeSteps_step (cap maxCap targetLen : Nat) (h : 0 < cap ∧ cap ≤ maxCap) :
    s1SelfExeSteps cap maxCap targetLen ≤ 1 + s1SelfExeSteps (cap * 2) maxCap targetLen := by
  rw [s1SelfExeSteps]; simp only [h.1, h.2, and_self, ↓reduceIte]; split <;> omega

/-- Linux `s1_self_exe_path` (`4096 -> 8192 -> 16384 -> 32768 -> 65536`) runs at most 5 probes. -/
theorem s1SelfExeRead_at_most_five_probes (targetLen : Nat) :
    s1SelfExeSteps selfExeInitCap selfExeMaxCap targetLen ≤ 5 := by
  unfold selfExeInitCap selfExeMaxCap
  have h1 : s1SelfExeSteps 4096 65536 targetLen ≤ 1 + s1SelfExeSteps 8192 65536 targetLen :=
    s1SelfExeSteps_step 4096 65536 targetLen (by omega)
  have h2 : s1SelfExeSteps 8192 65536 targetLen ≤ 1 + s1SelfExeSteps 16384 65536 targetLen :=
    s1SelfExeSteps_step 8192 65536 targetLen (by omega)
  have h3 : s1SelfExeSteps 16384 65536 targetLen ≤ 1 + s1SelfExeSteps 32768 65536 targetLen :=
    s1SelfExeSteps_step 16384 65536 targetLen (by omega)
  have h4 : s1SelfExeSteps 32768 65536 targetLen ≤ 1 + s1SelfExeSteps 65536 65536 targetLen :=
    s1SelfExeSteps_step 32768 65536 targetLen (by omega)
  have h5 : s1SelfExeSteps 65536 65536 targetLen ≤ 1 + s1SelfExeSteps 131072 65536 targetLen :=
    s1SelfExeSteps_step 65536 65536 targetLen (by omega)
  have h6 : s1SelfExeSteps 131072 65536 targetLen = 0 := by rw [s1SelfExeSteps]; simp
  omega

theorem s1SelfExeLoop_some_sound (cap maxCap targetLen n : Nat)
    (h : s1SelfExeLoop cap maxCap targetLen = some n) :
    n = targetLen ∧ 0 < n ∧ n + 1 < maxCap := by
  unfold s1SelfExeLoop at h
  split at h
  · next hcap =>
    split at h
    · next hfit => injection h with hn; subst hn; exact ⟨rfl, hfit.1, by omega⟩
    · exact s1SelfExeLoop_some_sound (cap * 2) maxCap targetLen n h
  · cases h
termination_by maxCap + 1 - cap
decreasing_by omega

theorem s1SelfExeLoop_fail_closed (cap maxCap targetLen : Nat)
    (hbad : targetLen = 0 ∨ maxCap ≤ targetLen + 1) :
    s1SelfExeLoop cap maxCap targetLen = none := by
  unfold s1SelfExeLoop
  split
  · next hcap =>
    have hnot : ¬(0 < targetLen ∧ targetLen + 1 < cap) := by omega
    simp only [hnot, ↓reduceIte]; exact s1SelfExeLoop_fail_closed (cap * 2) maxCap targetLen hbad
  · rfl
termination_by maxCap + 1 - cap
decreasing_by omega

private theorem s1SelfExeLoop_step_some (cap maxCap targetLen : Nat) (h : 0 < cap ∧ cap ≤ maxCap)
    (hnext : s1SelfExeLoop (cap * 2) maxCap targetLen = some targetLen) :
    s1SelfExeLoop cap maxCap targetLen = some targetLen := by
  rw [s1SelfExeLoop]; simp only [h.1, h.2, and_self, ↓reduceIte]
  split
  · rfl
  · exact hnext

theorem s1SelfExeRead_iff (targetLen : Nat) :
    s1SelfExeRead targetLen = some targetLen ↔ (0 < targetLen ∧ targetLen + 1 < selfExeMaxCap) := by
  constructor
  · intro h
    have ⟨_, hpos, hlt⟩ := s1SelfExeLoop_some_sound selfExeInitCap selfExeMaxCap targetLen targetLen h
    exact ⟨hpos, hlt⟩
  · intro ⟨hpos, hlt⟩
    unfold s1SelfExeRead selfExeInitCap selfExeMaxCap at *
    have h5 : s1SelfExeLoop 65536 65536 targetLen = some targetLen := by rw [s1SelfExeLoop]; simp [hpos, hlt]
    exact s1SelfExeLoop_step_some 4096 65536 targetLen (by omega)
      (s1SelfExeLoop_step_some 8192 65536 targetLen (by omega)
        (s1SelfExeLoop_step_some 16384 65536 targetLen (by omega)
          (s1SelfExeLoop_step_some 32768 65536 targetLen (by omega) h5)))

/-! ## 3. Directory Resolution, Bounded Ancestor Walk, and Candidate Precedence -/

abbrev Dir := List String

inductive ExeArgv where
  | empty | explicitPath (dir : Dir) | bareName (name : String)
  deriving Repr, DecidableEq

def searchExeDirInPath (name : String) (exeExists : Dir → String → Bool) (dirs : List Dir) : Option Dir :=
  firstMatch (fun d => exeExists d name) dirs

def resolveExeDir (procSelfExeDir : Option Dir) (argv0 : ExeArgv) (pathDirs : List Dir)
    (exeExists : Dir → String → Bool) : Option Dir :=
  match procSelfExeDir with
  | some d => some d
  | none => match argv0 with
      | .empty => none
      | .explicitPath d => some d
      | .bareName name => searchExeDirInPath name exeExists pathDirs

theorem resolveExeDir_proc_wins (d : Dir) (argv0 : ExeArgv) (pathDirs : List Dir)
    (exeExists : Dir → String → Bool) : resolveExeDir (some d) argv0 pathDirs exeExists = some d := rfl

theorem resolveExeDir_explicit_argv0_wins (d : Dir) (pathDirs : List Dir)
    (exeExists : Dir → String → Bool) :
    resolveExeDir none (.explicitPath d) pathDirs exeExists = some d := rfl

def resMaxAncestors : Nat := 8

def ancestorDirs (fuel : Nat) (cur : Dir) : List Dir :=
  match fuel with
  | 0 => []
  | fuel' + 1 => match cur with | [] => [[]] | _ :: par => cur :: ancestorDirs fuel' par

theorem ancestorDirs_length_le (fuel : Nat) (cur : Dir) :
    (ancestorDirs fuel cur).length ≤ Nat.min fuel (cur.length + 1) := by
  induction fuel generalizing cur with
  | zero => simp [ancestorDirs]
  | succ f ih =>
    cases cur with
    | nil => simp [ancestorDirs]
    | cons _ par =>
      simp only [ancestorDirs, List.length_cons]
      have h := ih par; simp only [Nat.min_def] at h ⊢; split at h <;> split <;> omega

theorem ancestorDirs_sibling_parent (binSeg : String) (prefixDir : Dir) (fuel : Nat) (hfuel : 2 ≤ fuel) :
    ∃ rest, ancestorDirs fuel (binSeg :: prefixDir) = (binSeg :: prefixDir) :: prefixDir :: rest := by
  cases fuel with
  | zero => omega
  | succ f1 =>
    cases f1 with
    | zero => omega
    | succ f2 => cases prefixDir with | nil => exact ⟨[], rfl⟩ | cons _ ps => exact ⟨ancestorDirs f2 ps, rfl⟩

inductive ShimPath where
  | explicit (path : String) | joined (dir : Dir) (rel : String)
  deriving Repr, DecidableEq

inductive ResolvedRtShim where
  | rtShimObj (path : ShimPath) | rtShimSourceC (path : ShimPath)
  deriving Repr, DecidableEq

def shimPathOf : ResolvedRtShim → ShimPath
  | .rtShimObj p => p | .rtShimSourceC p => p

def perDirCandidates (d : Dir) : List ResolvedRtShim :=
  [ .rtShimObj (.joined d "rt_shim.o"), .rtShimObj (.joined d "lib/zed/rt_shim.o")
  , .rtShimObj (.joined d "lib/rt_shim.o"), .rtShimSourceC (.joined d "share/zed/rt_shim.c")
  , .rtShimSourceC (.joined d ("zed/" ++ "selfhost/stage1_driver/rt_shim.c"))
  , .rtShimSourceC (.joined d "selfhost/stage1_driver/rt_shim.c")
  , .rtShimSourceC (.joined d "stage1_driver/rt_shim.c"), .rtShimSourceC (.joined d "rt_shim.c") ]

def ancestorCandidates (startDir : Option Dir) : List ResolvedRtShim :=
  match startDir with | none => [] | some d => (ancestorDirs resMaxAncestors d).flatMap perDirCandidates

def dedupAux (seen : List ShimPath) : List ResolvedRtShim → List ResolvedRtShim
  | [] => []
  | c :: cs => if seen.contains (shimPathOf c) then dedupAux seen cs
               else c :: dedupAux (shimPathOf c :: seen) cs

def dedupCandidates (cs : List ResolvedRtShim) : List ResolvedRtShim := dedupAux [] cs

def findFirstShim (existsFn : ShimPath → Bool) (cs : List ResolvedRtShim) : Option ResolvedRtShim :=
  firstMatch (fun c => existsFn (shimPathOf c)) cs

structure ResolveConfig where
  envRtObj : Option String
  envRtC : Option String
  procSelfExeDir : Option Dir
  argv0 : ExeArgv
  pathDirs : List Dir
  inPathParent : Option Dir
  cwdDir : Dir
  deriving Repr, DecidableEq

def rawCandidates (cfg : ResolveConfig) (exeExists : Dir → String → Bool) : List ResolvedRtShim :=
  let cObj := match cfg.envRtObj with | some p => [.rtShimObj (.explicit p)] | none => []
  let cSrc := match cfg.envRtC with | some p => [.rtShimSourceC (.explicit p)] | none => []
  let exeDir := resolveExeDir cfg.procSelfExeDir cfg.argv0 cfg.pathDirs exeExists
  cObj ++ cSrc ++ ancestorCandidates exeDir ++ ancestorCandidates cfg.inPathParent ++
    ancestorCandidates (some cfg.cwdDir)

def collectCandidates (cfg : ResolveConfig) (exeExists : Dir → String → Bool) : List ResolvedRtShim :=
  dedupCandidates (rawCandidates cfg exeExists)

inductive ResolveResult where
  | ok (shim : ResolvedRtShim) | err (searched : List ShimPath)
  deriving Repr, DecidableEq

def resolveRtShim (cfg : ResolveConfig) (exeExists : Dir → String → Bool)
    (shimExists : ShimPath → Bool) : ResolveResult :=
  match findFirstShim shimExists (collectCandidates cfg exeExists) with
  | some hit => .ok hit | none => .err ((collectCandidates cfg exeExists).map shimPathOf)

/-! ## 4. Deduplication Invariance, Size Bounds, and Deterministic Precedence Theorems -/

theorem findFirstShim_dedupAux (existsFn : ShimPath → Bool) (seen : List ShimPath)
    (cs : List ResolvedRtShim) (hseen : ∀ p ∈ seen, existsFn p = false) :
    findFirstShim existsFn (dedupAux seen cs) = findFirstShim existsFn cs := by
  induction cs generalizing seen with
  | nil => rfl
  | cons c cs ih =>
    unfold dedupAux
    cases hmem : seen.contains (shimPathOf c)
    · simp only [Bool.false_eq_true, ↓reduceIte, findFirstShim, firstMatch]
      by_cases hex : existsFn (shimPathOf c) = true
      · simp [hex]
      · have hexF : existsFn (shimPathOf c) = false := Bool.eq_false_iff.mpr hex
        simp only [hexF, Bool.false_eq_true, ↓reduceIte]
        apply ih; intro p hp; simp only [List.mem_cons] at hp
        rcases hp with rfl | hp'; exact hexF; exact hseen p hp'
    · simp only [↓reduceIte]
      have hfalse : existsFn (shimPathOf c) = false := hseen (shimPathOf c) (List.contains_iff_mem.mp hmem)
      simp only [findFirstShim, firstMatch, hfalse, Bool.false_eq_true, ↓reduceIte]; exact ih seen hseen

theorem findFirstShim_dedup (existsFn : ShimPath → Bool) (cs : List ResolvedRtShim) :
    findFirstShim existsFn (dedupCandidates cs) = findFirstShim existsFn cs :=
  findFirstShim_dedupAux existsFn [] cs (by simp)

theorem dedupAux_length_le (seen : List ShimPath) (cs : List ResolvedRtShim) :
    (dedupAux seen cs).length ≤ cs.length := by
  induction cs generalizing seen with
  | nil => simp [dedupAux]
  | cons c cs ih =>
    unfold dedupAux; split
    · have h := ih seen; simp only [List.length_cons]; omega
    · have h := ih (shimPathOf c :: seen); simp only [List.length_cons]; omega

theorem ancestorCandidates_length_le (startDir : Option Dir) : (ancestorCandidates startDir).length ≤ 64 := by
  cases startDir with
  | none => simp [ancestorCandidates]
  | some d =>
    simp only [ancestorCandidates, List.length_flatMap]
    have hsum : ∀ l : List Dir, (l.map (fun x => (perDirCandidates x).length)).sum = 8 * l.length := by
      intro l; induction l with
      | nil => simp
      | cons _ tl ihtl => simp only [List.map_cons, List.sum_cons, List.length_cons, perDirCandidates, List.length_nil] at *; omega
    rw [hsum]; have hlen := ancestorDirs_length_le resMaxAncestors d
    simp only [resMaxAncestors, Nat.min_def] at hlen ⊢; split at hlen <;> omega

theorem collectCandidates_length_le (cfg : ResolveConfig) (exeExists : Dir → String → Bool) :
    (collectCandidates cfg exeExists).length ≤ 194 := by
  unfold collectCandidates dedupCandidates
  have h1 := dedupAux_length_le [] (rawCandidates cfg exeExists)
  have hraw : (rawCandidates cfg exeExists).length ≤ 194 := by
    unfold rawCandidates; simp only [List.length_append]
    have hObj : (match cfg.envRtObj with | some p => [ResolvedRtShim.rtShimObj (.explicit p)] | none => []).length ≤ 1 := by
      cases cfg.envRtObj <;> simp
    have hSrc : (match cfg.envRtC with | some p => [ResolvedRtShim.rtShimSourceC (.explicit p)] | none => []).length ≤ 1 := by
      cases cfg.envRtC <;> simp
    have hExe := ancestorCandidates_length_le (resolveExeDir cfg.procSelfExeDir cfg.argv0 cfg.pathDirs exeExists)
    have hIn := ancestorCandidates_length_le cfg.inPathParent
    have hCwd := ancestorCandidates_length_le (some cfg.cwdDir); omega
  omega

theorem resolveRtShim_err_complete (cfg : ResolveConfig) (exeExists : Dir → String → Bool)
    (shimExists : ShimPath → Bool) (searched : List ShimPath) :
    resolveRtShim cfg exeExists shimExists = .err searched ↔
      (searched = (collectCandidates cfg exeExists).map shimPathOf ∧
        ∀ c ∈ collectCandidates cfg exeExists, shimExists (shimPathOf c) = false) := by
  unfold resolveRtShim
  cases h : findFirstShim shimExists (collectCandidates cfg exeExists) with
  | none =>
    simp only [ResolveResult.err.injEq]
    have hall := (firstMatch_none_iff (fun c => shimExists (shimPathOf c)) (collectCandidates cfg exeExists)).mp h
    exact ⟨fun hs => ⟨hs.symm, hall⟩, fun ⟨hs, _⟩ => hs.symm⟩
  | some hit =>
    simp only [reduceCtorEq, false_iff, not_and]; intro _ hall
    have hnone := (firstMatch_none_iff (fun c => shimExists (shimPathOf c)) (collectCandidates cfg exeExists)).mpr hall
    rw [findFirstShim] at h; rw [h] at hnone; cases hnone

theorem resolveRtShim_explicit_obj_wins (cfg : ResolveConfig) (exeExists : Dir → String → Bool)
    (shimExists : ShimPath → Bool) (p : String) (hobj : cfg.envRtObj = some p)
    (hex : shimExists (.explicit p) = true) :
    resolveRtShim cfg exeExists shimExists = .ok (.rtShimObj (.explicit p)) := by
  unfold resolveRtShim collectCandidates; rw [findFirstShim_dedup]
  unfold rawCandidates findFirstShim; simp [hobj, firstMatch, shimPathOf, hex]

theorem resolveRtShim_explicit_c_wins (cfg : ResolveConfig) (exeExists : Dir → String → Bool)
    (shimExists : ShimPath → Bool) (p : String)
    (hnoObj : ∀ o, cfg.envRtObj = some o → shimExists (.explicit o) = false)
    (hc : cfg.envRtC = some p) (hex : shimExists (.explicit p) = true) :
    resolveRtShim cfg exeExists shimExists = .ok (.rtShimSourceC (.explicit p)) := by
  unfold resolveRtShim collectCandidates; rw [findFirstShim_dedup]; unfold rawCandidates findFirstShim
  cases ho : cfg.envRtObj with
  | none => simp [hc, firstMatch, shimPathOf, hex]
  | some o => have hof := hnoObj o ho; simp [hc, firstMatch, shimPathOf, hof, hex]

theorem resolveRtShim_sibling_lib_zed_obj_beats_share_c
    (cfg : ResolveConfig) (exeExists : Dir → String → Bool) (shimExists : ShimPath → Bool)
    (binSeg : String) (prefixDir : Dir) (hnoObj : cfg.envRtObj = none) (hnoC : cfg.envRtC = none)
    (hexe : resolveExeDir cfg.procSelfExeDir cfg.argv0 cfg.pathDirs exeExists = some (binSeg :: prefixDir))
    (hbinEmpty : ∀ c ∈ perDirCandidates (binSeg :: prefixDir), shimExists (shimPathOf c) = false)
    (hnoRootObj : shimExists (.joined prefixDir "rt_shim.o") = false)
    (hlibObj : shimExists (.joined prefixDir "lib/zed/rt_shim.o") = true) :
    resolveRtShim cfg exeExists shimExists = .ok (.rtShimObj (.joined prefixDir "lib/zed/rt_shim.o")) := by
  unfold resolveRtShim collectCandidates; rw [findFirstShim_dedup]
  unfold rawCandidates findFirstShim; simp only [hnoObj, hnoC, hexe, List.nil_append, firstMatch_append]
  have ⟨rest, hanc⟩ := ancestorDirs_sibling_parent binSeg prefixDir resMaxAncestors (by decide)
  have hbinNone : firstMatch (fun c => shimExists (shimPathOf c)) (perDirCandidates (binSeg :: prefixDir)) = none :=
    (firstMatch_none_iff _ _).mpr hbinEmpty
  have hpreHit : firstMatch (fun c => shimExists (shimPathOf c)) (perDirCandidates prefixDir) =
      some (.rtShimObj (.joined prefixDir "lib/zed/rt_shim.o")) := by
    simp [perDirCandidates, firstMatch, shimPathOf, hnoRootObj, hlibObj]
  simp [ancestorCandidates, hanc, List.flatMap_cons, firstMatch_append, hbinNone, hpreHit]

theorem resolveRtShim_path_lookup_sibling_fallback_c
    (cfg : ResolveConfig) (exeExists : Dir → String → Bool) (shimExists : ShimPath → Bool)
    (exeName binSeg : String) (prefixDir : Dir) (pre suf : List Dir)
    (hnoObj : cfg.envRtObj = none) (hnoC : cfg.envRtC = none) (hnoProc : cfg.procSelfExeDir = none)
    (hargv : cfg.argv0 = .bareName exeName) (hpath : cfg.pathDirs = pre ++ (binSeg :: prefixDir) :: suf)
    (hpreMiss : ∀ d ∈ pre, exeExists d exeName = false) (hdirHit : exeExists (binSeg :: prefixDir) exeName = true)
    (hbinEmpty : ∀ c ∈ perDirCandidates (binSeg :: prefixDir), shimExists (shimPathOf c) = false)
    (hnoObj1 : shimExists (.joined prefixDir "rt_shim.o") = false)
    (hnoObj2 : shimExists (.joined prefixDir "lib/zed/rt_shim.o") = false)
    (hnoObj3 : shimExists (.joined prefixDir "lib/rt_shim.o") = false)
    (hshareC : shimExists (.joined prefixDir "share/zed/rt_shim.c") = true) :
    resolveRtShim cfg exeExists shimExists = .ok (.rtShimSourceC (.joined prefixDir "share/zed/rt_shim.c")) := by
  have hexe : resolveExeDir cfg.procSelfExeDir cfg.argv0 cfg.pathDirs exeExists = some (binSeg :: prefixDir) := by
    simp only [resolveExeDir, hnoProc, hargv, searchExeDirInPath]
    exact (firstMatch_some_iff (fun d => exeExists d exeName) cfg.pathDirs (binSeg :: prefixDir)).mpr
      ⟨pre, suf, hpath, hpreMiss, hdirHit⟩
  unfold resolveRtShim collectCandidates; rw [findFirstShim_dedup]
  unfold rawCandidates findFirstShim; simp only [hnoObj, hnoC, hexe, List.nil_append, firstMatch_append]
  have ⟨rest, hanc⟩ := ancestorDirs_sibling_parent binSeg prefixDir resMaxAncestors (by decide)
  have hbinNone : firstMatch (fun c => shimExists (shimPathOf c)) (perDirCandidates (binSeg :: prefixDir)) = none :=
    (firstMatch_none_iff _ _).mpr hbinEmpty
  have hpreHit : firstMatch (fun c => shimExists (shimPathOf c)) (perDirCandidates prefixDir) =
      some (.rtShimSourceC (.joined prefixDir "share/zed/rt_shim.c")) := by
    simp [perDirCandidates, firstMatch, shimPathOf, hnoObj1, hnoObj2, hnoObj3, hshareC]
  simp [ancestorCandidates, hanc, List.flatMap_cons, firstMatch_append, hbinNone, hpreHit]

/-! ## 5. Negative-Control Counterexample Theorems -/

theorem neg_ctrl_missing_explicit_obj_falls_through :
    let cfg : ResolveConfig := {
      envRtObj := some "/missing/rt_shim.o", envRtC := none,
      procSelfExeDir := some ["bin", "zedpl", "opt"], argv0 := .bareName "zedc",
      pathDirs := [], inPathParent := none, cwdDir := ["work", "tmp"] }
    resolveRtShim cfg (fun _ _ => false)
      (fun p => p == .joined ["zedpl", "opt"] "lib/zed/rt_shim.o") =
      .ok (.rtShimObj (.joined ["zedpl", "opt"] "lib/zed/rt_shim.o")) := by decide

theorem neg_ctrl_path_order_non_commutative :
    let d1 : Dir := ["bin", "first", "opt"]; let d2 : Dir := ["bin", "second", "opt"]
    let exeExists : Dir → String → Bool := fun d nm => nm == "zedc" && (d == d1 || d == d2)
    resolveExeDir none (.bareName "zedc") [d1, d2] exeExists ≠
      resolveExeDir none (.bareName "zedc") [d2, d1] exeExists := by decide

theorem neg_ctrl_self_exe_overflow_fails_closed :
    s1SelfExeRead 65535 = none ∧ s1SelfExeRead 0 = none :=
  ⟨s1SelfExeLoop_fail_closed selfExeInitCap selfExeMaxCap 65535 (by decide),
   s1SelfExeLoop_fail_closed selfExeInitCap selfExeMaxCap 0 (by decide)⟩

theorem neg_ctrl_all_missing_fails_closed (cfg : ResolveConfig) (exeExists : Dir → String → Bool) :
    ∀ hit, resolveRtShim cfg exeExists (fun _ => false) ≠ .ok hit := by
  intro hit h
  have herr := (resolveRtShim_err_complete cfg exeExists (fun _ => false)
    ((collectCandidates cfg exeExists).map shimPathOf)).mpr ⟨rfl, fun _ _ => rfl⟩
  rw [herr] at h; cases h

end ZedSelfExePathResolveSafe
