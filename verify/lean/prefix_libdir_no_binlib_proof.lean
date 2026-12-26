/-
  ZedPL v0.9.1 / ZABI v1 — Prefix & Libdir Normalization Invariant
  Zero-trust Lean 4 formal proof (`--trust=0 -DwarningAsError=true`).

  Models install-path normalization for ZedPL's two-binary packaging (`zedc` +
  `zed-kernel`) and modular backend shared-library lookup:
  stripping arbitrary trailing `/` slashes and then a trailing `/bin` component
  yields `<prefix>/lib/zed/backends` (and `<prefix>/lib64/zed/backends`) and
  NEVER produces a path containing `/bin/lib`.
-/

namespace ZedVerify.PrefixLibdirNoBinlib

/-- A POSIX path modeled directly as a list of characters. -/
abbrev Path := List Char

/-- Path separator character `'/'`. -/
def slash : Char := '/'

/-- Canonical `/bin` install directory suffix. -/
def binSuffix : Path := ['/', 'b', 'i', 'n']

/-- Canonical modular-backend relative library path `/lib/zed/backends`. -/
def libBackendsRel : Path :=
  ['/', 'l', 'i', 'b', '/', 'z', 'e', 'd', '/', 'b', 'a', 'c', 'k', 'e', 'n', 'd', 's']

/-- Canonical 64-bit modular-backend relative library path `/lib64/zed/backends`. -/
def lib64BackendsRel : Path :=
  ['/', 'l', 'i', 'b', '6', '4', '/', 'z', 'e', 'd', '/', 'b', 'a', 'c', 'k', 'e', 'n', 'd', 's']

/-- Forbidden `/bin/lib` path segment sequence. -/
def forbiddenBinLib : Path := ['/', 'b', 'i', 'n', '/', 'l', 'i', 'b']

/-- `HasSublist needle haystack` holds iff `needle` occurs contiguously in `haystack`. -/
def HasSublist (needle haystack : Path) : Prop :=
  ∃ pre suf, haystack = pre ++ needle ++ suf

/-- `EndsWith suf p` holds iff `p` ends with `suf`. -/
def EndsWith (suf p : Path) : Prop :=
  ∃ pre, p = pre ++ suf

/-- `NoTrailingSlash p` holds iff `p` does not end with `'/'`. -/
def NoTrailingSlash (p : Path) : Prop :=
  ∀ pre, p ≠ pre ++ [slash]

/-- Precondition for a clean installation prefix:
    no trailing slash, does not already contain `/bin/lib`, and does not end in `/bin`. -/
structure CleanPrefix (pfx : Path) : Prop where
  noTrailingSlash : NoTrailingSlash pfx
  noBinLib : ¬ HasSublist forbiddenBinLib pfx
  notEndsWithBin : ¬ EndsWith binSuffix pfx

/-- Strip leading `'/'` characters from a reversed path (i.e. trailing slashes of the original). -/
def stripTrailingSlashesRev : Path → Path
  | '/' :: rest => stripTrailingSlashesRev rest
  | cs => cs

/-- Strip all trailing `'/'` characters from a path. -/
def stripTrailingSlashes (p : Path) : Path :=
  (stripTrailingSlashesRev p.reverse).reverse

/-- Strip a trailing `/bin` component (and any extra `'/'` immediately preceding it). -/
def stripBinSuffix (p : Path) : Option Path :=
  match p.reverse with
  | 'n' :: 'i' :: 'b' :: '/' :: rest => some (stripTrailingSlashesRev rest).reverse
  | _ => none

/-- Normalize an install `bin` directory path to its install prefix:
    first strip arbitrary trailing slashes, then strip `/bin`. -/
def normalizePrefixFromBinDir (installBinDir : Path) : Option Path :=
  stripBinSuffix (stripTrailingSlashes installBinDir)

/-- Resolve the modular backend library directory `<prefix>/lib/zed/backends`
    from an install `bin` directory. -/
def resolveBackendLibDir (installBinDir : Path) : Option Path :=
  match normalizePrefixFromBinDir installBinDir with
  | some pfx => some (pfx ++ libBackendsRel)
  | none => none

/-- Resolve the 64-bit modular backend library directory `<prefix>/lib64/zed/backends`
    from an install `bin` directory. -/
def resolveBackendLib64Dir (installBinDir : Path) : Option Path :=
  match normalizePrefixFromBinDir installBinDir with
  | some pfx => some (pfx ++ lib64BackendsRel)
  | none => none

/-- Two-binary ZedPL v0.9.1 / ZABI v1 packaging layout derived from an install `bin` directory. -/
structure InstallLayout where
  binDir : Path
  backendLibDir : Path
  backendLib64Dir : Path
  deriving DecidableEq, Repr

/-- Build the normalized packaging layout from a raw install `bin` directory. -/
def buildInstallLayout (rawBinDir : Path) : Option InstallLayout :=
  match normalizePrefixFromBinDir rawBinDir with
  | some pfx =>
      some {
        binDir := stripTrailingSlashes rawBinDir
        backendLibDir := pfx ++ libBackendsRel
        backendLib64Dir := pfx ++ lib64BackendsRel
      }
  | none => none

/-- Buggy model A (negative control): strips trailing slashes, forgets to strip `/bin`. -/
def naiveAppendLibDir (installBinDir : Path) : Path :=
  stripTrailingSlashes installBinDir ++ libBackendsRel

/-- Buggy model B (negative control): attempts `/bin` stripping before stripping trailing slashes. -/
def buggyStripBinBeforeSlashes (installBinDir : Path) : Option Path :=
  match stripBinSuffix installBinDir with
  | some pfx => some (pfx ++ libBackendsRel)
  | none => none

/-! ### Helper Lemmas on Trailing-Slash Stripping -/

private theorem stripTrailingSlashesRev_append_slashes (k : Nat) (cs : Path) :
    stripTrailingSlashesRev (List.replicate k slash ++ cs) = stripTrailingSlashesRev cs := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simpa [List.replicate, slash, stripTrailingSlashesRev] using ih

private theorem stripTrailingSlashesRev_no_leading_slash :
    ∀ cs : Path, (∀ rest, cs ≠ slash :: rest) → stripTrailingSlashesRev cs = cs
  | [], _ => rfl
  | c :: rest, h => by
    cases hEq : c == '/'
    · have hne : c ≠ '/' := by
        intro hc
        subst hc
        simp at hEq
      unfold stripTrailingSlashesRev
      split
      · rename_i r heq
        cases heq
        exact absurd rfl hne
      · rfl
    · have hc : c = '/' := by simpa using hEq
      subst hc
      exact absurd rfl (h rest)

private theorem noTrailingSlash_iff_rev_no_leading_slash (p : Path) :
    NoTrailingSlash p ↔ ∀ rest, p.reverse ≠ slash :: rest := by
  constructor
  · intro h rest hrev
    have hp : p = rest.reverse ++ [slash] := by
      have := congrArg List.reverse hrev
      simpa using this
    exact h rest.reverse hp
  · intro h pre hp
    have hrev : p.reverse = slash :: pre.reverse := by
      have := congrArg List.reverse hp
      simpa using this
    exact h pre.reverse hrev

private theorem stripTrailingSlashesRev_head_ne_slash (cs : Path) :
    ∀ rest : Path, stripTrailingSlashesRev cs ≠ slash :: rest := by
  induction cs with
  | nil =>
    intro rest
    simp [stripTrailingSlashesRev]
  | cons c tl ih =>
    intro rest
    cases hEq : c == '/'
    · have hne : c ≠ '/' := by
        intro hc
        subst hc
        simp at hEq
      unfold stripTrailingSlashesRev
      split
      · rename_i r heq
        cases heq
        exact absurd rfl hne
      · intro heq
        cases heq
        exact hne rfl
    · have hc : c = '/' := by simpa using hEq
      subst hc
      simpa [stripTrailingSlashesRev] using ih rest

private theorem stripTrailingSlashesRev_idempotent (cs : Path) :
    stripTrailingSlashesRev (stripTrailingSlashesRev cs) = stripTrailingSlashesRev cs := by
  apply stripTrailingSlashesRev_no_leading_slash
  intro rest
  exact stripTrailingSlashesRev_head_ne_slash cs rest

/-! ### Core Normalization Theorems -/

/-- Theorem 1: Stripping trailing slashes removes any number `k` of trailing `'/'`
    from a path that otherwise has no trailing slash. -/
theorem stripTrailingSlashes_append_slashes (p : Path) (hp : NoTrailingSlash p) (k : Nat) :
    stripTrailingSlashes (p ++ List.replicate k slash) = p := by
  unfold stripTrailingSlashes
  rw [List.reverse_append, List.reverse_replicate]
  rw [stripTrailingSlashesRev_append_slashes]
  have hrev : ∀ rest, p.reverse ≠ slash :: rest :=
    (noTrailingSlash_iff_rev_no_leading_slash p).mp hp
  rw [stripTrailingSlashesRev_no_leading_slash p.reverse hrev]
  simp

/-- Theorem 2: `stripTrailingSlashes` is idempotent on all paths. -/
theorem stripTrailingSlashes_idempotent (p : Path) :
    stripTrailingSlashes (stripTrailingSlashes p) = stripTrailingSlashes p := by
  unfold stripTrailingSlashes
  simp [stripTrailingSlashesRev_idempotent]

/-- Theorem 3: The output of `stripTrailingSlashes` never ends with `'/'`. -/
theorem stripTrailingSlashes_no_trailing_slash (p : Path) :
    NoTrailingSlash (stripTrailingSlashes p) := by
  rw [noTrailingSlash_iff_rev_no_leading_slash]
  unfold stripTrailingSlashes
  simpa using stripTrailingSlashesRev_head_ne_slash p.reverse

/-- Theorem 4: For any clean-ended prefix `pfx` and arbitrary trailing slashes `k`,
    `normalizePrefixFromBinDir (pfx ++ "/bin" ++ replicate k '/') = some pfx`. -/
theorem normalizePrefixFromBinDir_exact (pfx : Path) (hp : NoTrailingSlash pfx) (k : Nat) :
    normalizePrefixFromBinDir (pfx ++ binSuffix ++ List.replicate k slash) = some pfx := by
  have hbin : NoTrailingSlash (pfx ++ binSuffix) := by
    rw [noTrailingSlash_iff_rev_no_leading_slash]
    intro rest hrev
    simp [binSuffix, slash] at hrev
  unfold normalizePrefixFromBinDir
  rw [stripTrailingSlashes_append_slashes (pfx ++ binSuffix) hbin k]
  have hrev : (pfx ++ binSuffix).reverse = 'n' :: 'i' :: 'b' :: '/' :: pfx.reverse := by
    simp [binSuffix]
  have hstrip : stripBinSuffix (pfx ++ binSuffix) = some (stripTrailingSlashesRev pfx.reverse).reverse := by
    unfold stripBinSuffix
    rw [hrev]
    rfl
  rw [hstrip]
  have hno : ∀ rest, pfx.reverse ≠ slash :: rest :=
    (noTrailingSlash_iff_rev_no_leading_slash pfx).mp hp
  rw [stripTrailingSlashesRev_no_leading_slash pfx.reverse hno]
  simp

/-- Theorem 5: Normalization also collapses arbitrary redundant slashes immediately
    before `/bin` as well as arbitrary trailing slashes after `/bin`. -/
theorem normalizePrefixFromBinDir_extra_inner_slashes
    (pfx : Path) (hp : NoTrailingSlash pfx) (m k : Nat) :
    normalizePrefixFromBinDir (pfx ++ List.replicate m slash ++ binSuffix ++ List.replicate k slash) =
      some pfx := by
  have hbin : NoTrailingSlash (pfx ++ List.replicate m slash ++ binSuffix) := by
    rw [noTrailingSlash_iff_rev_no_leading_slash]
    intro rest hrev
    simp [binSuffix, slash] at hrev
  unfold normalizePrefixFromBinDir
  rw [stripTrailingSlashes_append_slashes _ hbin k]
  have hrev :
      (pfx ++ List.replicate m slash ++ binSuffix).reverse =
        'n' :: 'i' :: 'b' :: '/' :: (List.replicate m slash ++ pfx.reverse) := by
    simp [binSuffix, List.reverse_append, List.reverse_replicate, List.append_assoc]
  have hstrip :
      stripBinSuffix (pfx ++ List.replicate m slash ++ binSuffix) =
        some (stripTrailingSlashesRev (List.replicate m slash ++ pfx.reverse)).reverse := by
    unfold stripBinSuffix
    rw [hrev]
    rfl
  rw [hstrip]
  rw [stripTrailingSlashesRev_append_slashes]
  have hno : ∀ rest, pfx.reverse ≠ slash :: rest :=
    (noTrailingSlash_iff_rev_no_leading_slash pfx).mp hp
  rw [stripTrailingSlashesRev_no_leading_slash pfx.reverse hno]
  simp

/-- Theorem 6: `resolveBackendLibDir` produces `<prefix>/lib/zed/backends` for any
    prefix without trailing slash and any number of trailing slashes after `/bin`. -/
theorem resolveBackendLibDir_exact (pfx : Path) (hp : NoTrailingSlash pfx) (k : Nat) :
    resolveBackendLibDir (pfx ++ binSuffix ++ List.replicate k slash) =
      some (pfx ++ libBackendsRel) := by
  unfold resolveBackendLibDir
  rw [normalizePrefixFromBinDir_exact pfx hp k]

/-- Theorem 7: Trailing-slash invariance — appending any number `k` of `'/'`
    to any path leaves `resolveBackendLibDir` completely unchanged. -/
theorem resolveBackendLibDir_slash_invariant (p : Path) (k : Nat) :
    resolveBackendLibDir (p ++ List.replicate k slash) = resolveBackendLibDir p := by
  unfold resolveBackendLibDir normalizePrefixFromBinDir stripTrailingSlashes
  rw [List.reverse_append, List.reverse_replicate, stripTrailingSlashesRev_append_slashes]

/-! ### List Boundary Analysis for `/bin/lib` Absence -/

private theorem append_eq_append_cases {α : Type} :
    ∀ {a b c d : List α}, a ++ b = c ++ d →
      (∃ m, a = c ++ m ∧ d = m ++ b) ∨ (∃ m, c = a ++ m ∧ b = m ++ d)
  | [], _, c, _, h => Or.inr ⟨c, by simp, by simpa using h⟩
  | a :: as, _, [], _, h => Or.inl ⟨a :: as, by simp, by simpa using h.symm⟩
  | a :: as, b, c :: cs, d, h => by
    simp only [List.cons_append, List.cons.injEq] at h
    rcases h with ⟨rfl, htl⟩
    rcases append_eq_append_cases htl with ⟨m, rfl, rfl⟩ | ⟨m, rfl, rfl⟩
    · exact Or.inl ⟨m, by simp, rfl⟩
    · exact Or.inr ⟨m, by simp, rfl⟩

/-- If `a ++ b` contains `needle`, then `needle` lies in `a`, lies in `b`,
    or splits non-trivially across the boundary between `a` and `b`. -/
private theorem hasSublist_append_cases (needle a b : Path) (h : HasSublist needle (a ++ b)) :
    HasSublist needle a ∨
    HasSublist needle b ∨
    (∃ u v, u ≠ [] ∧ v ≠ [] ∧ needle = u ++ v ∧ EndsWith u a ∧ ∃ rest, b = v ++ rest) := by
  rcases h with ⟨pre, suf, heq⟩
  rw [List.append_assoc] at heq
  rcases append_eq_append_cases heq with ⟨m, ha, hrest⟩ | ⟨m, hpre, hb⟩
  · rcases append_eq_append_cases hrest with ⟨t, hneedle, hb_eq⟩ | ⟨t, hm, hsuf⟩
    · cases m with
      | nil =>
        right; left
        refine ⟨[], suf, ?_⟩
        simp only [List.nil_append] at hneedle
        subst hneedle
        simpa using hb_eq
      | cons m0 ms =>
        cases t with
        | nil =>
          left
          refine ⟨pre, [], ?_⟩
          simp only [List.append_nil] at hneedle
          subst hneedle
          simpa using ha
        | cons t0 ts =>
          right; right
          exact ⟨m0 :: ms, t0 :: ts, List.cons_ne_nil _ _, List.cons_ne_nil _ _,
            hneedle, ⟨pre, ha⟩, ⟨suf, hb_eq⟩⟩
    · left
      exact ⟨pre, t, by rw [ha, hm, List.append_assoc]⟩
  · right; left
    exact ⟨m, suf, by simpa [List.append_assoc] using hb⟩

private theorem not_hasSublist_forbidden_in_libBackends :
    ¬ HasSublist forbiddenBinLib libBackendsRel := by
  intro ⟨pre, suf, h⟩
  match pre with
  | [] => simp [forbiddenBinLib, libBackendsRel] at h
  | [_] => simp [forbiddenBinLib, libBackendsRel] at h
  | [_, _] => simp [forbiddenBinLib, libBackendsRel] at h
  | [_, _, _] => simp [forbiddenBinLib, libBackendsRel] at h
  | [_, _, _, _] => simp [forbiddenBinLib, libBackendsRel] at h
  | [_, _, _, _, _] => simp [forbiddenBinLib, libBackendsRel] at h
  | [_, _, _, _, _, _] => simp [forbiddenBinLib, libBackendsRel] at h
  | [_, _, _, _, _, _, _] => simp [forbiddenBinLib, libBackendsRel] at h
  | [_, _, _, _, _, _, _, _] => simp [forbiddenBinLib, libBackendsRel] at h
  | [_, _, _, _, _, _, _, _, _] => simp [forbiddenBinLib, libBackendsRel] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    have hlen := congrArg List.length h
    simp [forbiddenBinLib, libBackendsRel] at hlen
    omega

private theorem not_hasSublist_forbidden_in_lib64Backends :
    ¬ HasSublist forbiddenBinLib lib64BackendsRel := by
  intro ⟨pre, suf, h⟩
  match pre with
  | [] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _, _, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _, _, _, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _, _, _, _, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _, _, _, _, _, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _, _, _, _, _, _, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _, _, _, _, _, _, _, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _, _, _, _, _, _, _, _, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | [_, _, _, _, _, _, _, _, _, _, _] => simp [forbiddenBinLib, lib64BackendsRel] at h
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    have hlen := congrArg List.length h
    simp [forbiddenBinLib, lib64BackendsRel] at hlen
    omega

/-- Any non-empty split `forbiddenBinLib = u ++ v` whose suffix `v` begins with `'/'`
    must have `u = binSuffix` (`"/bin"`). -/
private theorem forbiddenBinLib_split_slash (u v : Path)
    (hu : u ≠ [])
    (hsplit : forbiddenBinLib = u ++ v)
    (hv_slash : ∃ r, v = '/' :: r) :
    u = binSuffix := by
  rcases hv_slash with ⟨r, rfl⟩
  match u with
  | [] => exact absurd rfl hu
  | [_] => simp [forbiddenBinLib] at hsplit
  | [_, _] => simp [forbiddenBinLib] at hsplit
  | [_, _, _] => simp [forbiddenBinLib] at hsplit
  | [c1, c2, c3, c4] =>
    simp [forbiddenBinLib] at hsplit
    rcases hsplit with ⟨rfl, rfl, rfl, rfl, _⟩
    rfl
  | [_, _, _, _, _] => simp [forbiddenBinLib] at hsplit
  | [_, _, _, _, _, _] => simp [forbiddenBinLib] at hsplit
  | [_, _, _, _, _, _, _] => simp [forbiddenBinLib] at hsplit
  | _ :: _ :: _ :: _ :: _ :: _ :: _ :: _ :: rest =>
    have hlen := congrArg List.length hsplit
    simp [forbiddenBinLib] at hlen

/-- Joining a clean prefix with any relative suffix starting with `'/'` that itself
    contains no `/bin/lib` NEVER introduces `/bin/lib`. -/
private theorem cleanPrefix_append_no_binlib (pfx rel : Path)
    (hclean : CleanPrefix pfx)
    (hrel_slash : ∃ r, rel = '/' :: r)
    (hrel_no : ¬ HasSublist forbiddenBinLib rel) :
    ¬ HasSublist forbiddenBinLib (pfx ++ rel) := by
  intro hsub
  rcases hasSublist_append_cases forbiddenBinLib pfx rel hsub with
    hleft | hright | ⟨u, v, hu, hv, hsplit, hends, rest, hrel_eq⟩
  · exact hclean.noBinLib hleft
  · exact hrel_no hright
  · rcases hrel_slash with ⟨r, rfl⟩
    cases v with
    | nil => exact absurd rfl hv
    | cons v0 vs =>
      simp only [List.cons_append, List.cons.injEq] at hrel_eq
      rcases hrel_eq with ⟨hv0, _⟩
      have hu_bin : u = binSuffix :=
        forbiddenBinLib_split_slash u (v0 :: vs) hu hsplit ⟨vs, by rw [hv0]⟩
      rw [hu_bin] at hends
      exact hclean.notEndsWithBin hends

/-! ### Main Safety Theorems -/

/-- Theorem 8 (Main Invariant): For any clean install prefix `pfx` and any number `k`
    of trailing slashes on `<pfx>/bin///...`, `resolveBackendLibDir` produces exactly
    `<pfx>/lib/zed/backends` and NEVER produces a path containing `/bin/lib`. -/
theorem resolveBackendLibDir_no_binlib (pfx : Path) (hclean : CleanPrefix pfx) (k : Nat) :
    ∃ out,
      resolveBackendLibDir (pfx ++ binSuffix ++ List.replicate k slash) = some out ∧
      out = pfx ++ libBackendsRel ∧
      ¬ HasSublist forbiddenBinLib out := by
  refine ⟨pfx ++ libBackendsRel, resolveBackendLibDir_exact pfx hclean.noTrailingSlash k, rfl, ?_⟩
  exact cleanPrefix_append_no_binlib pfx libBackendsRel hclean
    ⟨libBackendsRel.tail, rfl⟩ not_hasSublist_forbidden_in_libBackends

/-- Theorem 9 (Two-Binary ZABI v1 Packaging Layout Safety): `buildInstallLayout` on
    `<pfx>/bin///...` produces both `<pfx>/lib/zed/backends` and `<pfx>/lib64/zed/backends`,
    neither containing `/bin/lib` and neither ending with a trailing slash. -/
theorem buildInstallLayout_both_libdirs_no_binlib
    (pfx : Path) (hclean : CleanPrefix pfx) (k : Nat) :
    ∃ layout,
      buildInstallLayout (pfx ++ binSuffix ++ List.replicate k slash) = some layout ∧
      layout.backendLibDir = pfx ++ libBackendsRel ∧
      layout.backendLib64Dir = pfx ++ lib64BackendsRel ∧
      ¬ HasSublist forbiddenBinLib layout.backendLibDir ∧
      ¬ HasSublist forbiddenBinLib layout.backendLib64Dir ∧
      NoTrailingSlash layout.backendLibDir ∧
      NoTrailingSlash layout.backendLib64Dir := by
  have hnorm := normalizePrefixFromBinDir_exact pfx hclean.noTrailingSlash k
  refine ⟨{
    binDir := stripTrailingSlashes (pfx ++ binSuffix ++ List.replicate k slash)
    backendLibDir := pfx ++ libBackendsRel
    backendLib64Dir := pfx ++ lib64BackendsRel
  }, ?_, rfl, rfl, ?_, ?_, ?_, ?_⟩
  · unfold buildInstallLayout
    rw [hnorm]
  · exact cleanPrefix_append_no_binlib pfx libBackendsRel hclean
      ⟨libBackendsRel.tail, rfl⟩ not_hasSublist_forbidden_in_libBackends
  · exact cleanPrefix_append_no_binlib pfx lib64BackendsRel hclean
      ⟨lib64BackendsRel.tail, rfl⟩ not_hasSublist_forbidden_in_lib64Backends
  · rw [noTrailingSlash_iff_rev_no_leading_slash]
    intro rest hrev
    simp [libBackendsRel, slash] at hrev
  · rw [noTrailingSlash_iff_rev_no_leading_slash]
    intro rest hrev
    simp [lib64BackendsRel, slash] at hrev

/-- Theorem 10 (Root `/bin` Edge Case): Installing directly at `/bin` with any number
    of trailing slashes resolves cleanly to `/lib/zed/backends` with no `/bin/lib`. -/
theorem root_bin_install_safe (k : Nat) :
    resolveBackendLibDir (binSuffix ++ List.replicate k slash) = some libBackendsRel ∧
    ¬ HasSublist forbiddenBinLib libBackendsRel := by
  have hclean : CleanPrefix [] := {
    noTrailingSlash := by intro pre h; cases pre <;> simp [slash] at h
    noBinLib := by intro ⟨pre, suf, h⟩; cases pre <;> simp [forbiddenBinLib] at h
    notEndsWithBin := by intro ⟨pre, h⟩; cases pre <;> simp [binSuffix] at h
  }
  have h := resolveBackendLibDir_no_binlib [] hclean k
  rcases h with ⟨out, hres, hout, hno⟩
  simp only [List.nil_append] at hres hout
  subst hout
  exact ⟨hres, hno⟩

/-! ### Negative-Control Counterexamples & Rejection Theorems -/

/-- Theorem 11 (Counterexample 1 — necessity of stripping `/bin`):
    Without stripping `/bin`, appending `/lib/zed/backends` to `/usr/local/bin///`
    produces `/usr/local/bin/lib/zed/backends`, which DOES contain `/bin/lib`. -/
theorem counterexample_naive_join_produces_binlib :
    HasSublist forbiddenBinLib (naiveAppendLibDir "/usr/local/bin///".toList) := by
  refine ⟨"/usr/local".toList, "/zed/backends".toList, ?_⟩
  decide

/-- Theorem 12 (Counterexample 2 — necessity of stripping trailing slashes BEFORE `/bin`):
    Stripping `/bin` before trailing slashes fails (`none`) on `/usr/local/bin/`,
    whereas `normalizePrefixFromBinDir` succeeds with `some "/usr/local"`. -/
theorem counterexample_unstripped_trailing_slash_fails :
    buggyStripBinBeforeSlashes "/usr/local/bin/".toList = none ∧
    resolveBackendLibDir "/usr/local/bin/".toList = some "/usr/local/lib/zed/backends".toList := by
  constructor <;> decide

/-- Theorem 13 (Counterexample 3 — necessity of `CleanPrefix.notEndsWithBin`):
    A nested `/opt/zed/bin/bin///` install path violates `CleanPrefix` (its prefix
    `/opt/zed/bin` ends with `/bin`), and stripping one `/bin` yields `/opt/zed/bin/lib/zed/backends`,
    which DOES contain `/bin/lib`. -/
theorem counterexample_nested_bin_requires_clean_prefix :
    ∃ out,
      resolveBackendLibDir "/opt/zed/bin/bin///".toList = some out ∧
      HasSublist forbiddenBinLib out := by
  refine ⟨"/opt/zed/bin/lib/zed/backends".toList, by decide,
    ⟨"/opt/zed".toList, "/zed/backends".toList, by decide⟩⟩

/-- Theorem 14 (Rejection Property — non-`/bin` directories are never falsely stripped):
    Install directories ending in `/sbin` or `/libexec` (with arbitrary trailing slashes)
    are rejected (`none`) by `normalizePrefixFromBinDir` and `resolveBackendLibDir`. -/
theorem reject_non_bin_suffixes (k : Nat) :
    normalizePrefixFromBinDir ("/usr/local/sbin".toList ++ List.replicate k slash) = none ∧
    resolveBackendLibDir ("/opt/zed/libexec".toList ++ List.replicate k slash) = none := by
  have hsbin : NoTrailingSlash "/usr/local/sbin".toList := by
    rw [noTrailingSlash_iff_rev_no_leading_slash]
    intro rest hrev
    simp [slash] at hrev
  have hlibexec : NoTrailingSlash "/opt/zed/libexec".toList := by
    rw [noTrailingSlash_iff_rev_no_leading_slash]
    intro rest hrev
    simp [slash] at hrev
  constructor
  · unfold normalizePrefixFromBinDir
    rw [stripTrailingSlashes_append_slashes _ hsbin k]
    decide
  · unfold resolveBackendLibDir normalizePrefixFromBinDir
    rw [stripTrailingSlashes_append_slashes _ hlibexec k]
    decide

/-! ### Zero-Axiom Verification Guards -/

/--
info: 'ZedVerify.PrefixLibdirNoBinlib.resolveBackendLibDir_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PrefixLibdirNoBinlib.resolveBackendLibDir_exact

/--
info: 'ZedVerify.PrefixLibdirNoBinlib.resolveBackendLibDir_no_binlib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PrefixLibdirNoBinlib.resolveBackendLibDir_no_binlib

/--
info: 'ZedVerify.PrefixLibdirNoBinlib.buildInstallLayout_both_libdirs_no_binlib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PrefixLibdirNoBinlib.buildInstallLayout_both_libdirs_no_binlib

/--
info: 'ZedVerify.PrefixLibdirNoBinlib.root_bin_install_safe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PrefixLibdirNoBinlib.root_bin_install_safe

/--
info: 'ZedVerify.PrefixLibdirNoBinlib.counterexample_naive_join_produces_binlib' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PrefixLibdirNoBinlib.counterexample_naive_join_produces_binlib

/--
info: 'ZedVerify.PrefixLibdirNoBinlib.counterexample_unstripped_trailing_slash_fails' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PrefixLibdirNoBinlib.counterexample_unstripped_trailing_slash_fails

/--
info: 'ZedVerify.PrefixLibdirNoBinlib.counterexample_nested_bin_requires_clean_prefix' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PrefixLibdirNoBinlib.counterexample_nested_bin_requires_clean_prefix

/--
info: 'ZedVerify.PrefixLibdirNoBinlib.reject_non_bin_suffixes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.PrefixLibdirNoBinlib.reject_non_bin_suffixes

end ZedVerify.PrefixLibdirNoBinlib
