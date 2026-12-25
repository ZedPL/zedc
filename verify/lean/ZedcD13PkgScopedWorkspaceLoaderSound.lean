/-
  D13 Package-Scoped Module Identity & Transitive Dependency Isolation Soundness

  Formally verifies the D13 package-scoped workspace loader (`workspace_loader_pkg.zed`):
  1. Canonical `(PkgRoot, DiskPath)` identity, path normalization, and pre-D13 flat shadowing bug.
  2. Deterministic `zp<id>__` / `zp<id>_<n>__` disambiguation, injectivity, and fresh-name synthesis.
  3. Loader state machine (`assign_scoped_mod_name`) invariants & zero cross-package shadowing.
  4. Per-package `[dependencies]` manifests, `probe_pkg_mod`, and own-package-first precedence.
  5. Transitive dependency resolution (`app -> foo -> bar`, arbitrary depth, diamond dedup) and
     fail-closed isolation against unauthorized root-module & phantom-dependency access.

  Pure Lean 4.36 core + `Init`, zero external imports, zero `sorry`/`axiom`/`native_decide`/`opaque`.
-/

namespace ZedVerify.ZedcD13PkgScopedWorkspaceLoaderSound

/-! === PART 1: CANONICAL `(PkgRoot, DiskPath)` IDENTITY & PATH NORMALIZATION === -/
abbrev PathSeg := String
abbrev RawPath := List PathSeg
abbrev CanonPath := List PathSeg
abbrev DottedName := List PathSeg
/-- Normalizes path segments by removing empty `""` and self-reference `"."` segments. -/
def normalizePath : RawPath → CanonPath
  | [] => []
  | seg :: rest =>
      if seg = "" ∨ seg = "." then normalizePath rest else seg :: normalizePath rest
/-- Canonical `(PkgRoot, DiskPath)` identity key for workspace module deduplication. -/
structure ScopeKey where
  pkgRoot  : CanonPath
  diskPath : CanonPath
deriving DecidableEq, Repr
/-- Constructs a canonical `ScopeKey` from raw package root and disk path. -/
def mkScopeKey (pkgRoot : RawPath) (diskPath : RawPath) : ScopeKey :=
  { pkgRoot := normalizePath pkgRoot, diskPath := normalizePath diskPath }
/-- Theorem 1: Path normalization is idempotent. -/
theorem normalizePath_idempotent (p : RawPath) :
    normalizePath (normalizePath p) = normalizePath p := by
  induction p with
  | nil => rfl
  | cons seg rest ih =>
      by_cases h : seg = "" ∨ seg = "."
      · simp [normalizePath, h, ih]
      · simp [normalizePath, h, ih]
/-- Theorem 2: Two canonical `ScopeKey`s are equal iff both normalized components agree. -/
theorem mkScopeKey_eq_iff (r1 d1 r2 d2 : RawPath) :
    mkScopeKey r1 d1 = mkScopeKey r2 d2 ↔
      normalizePath r1 = normalizePath r2 ∧ normalizePath d1 = normalizePath d2 := by
  constructor
  · intro h; exact ⟨congrArg ScopeKey.pkgRoot h, congrArg ScopeKey.diskPath h⟩
  · intro ⟨hr, hd⟩; simp [mkScopeKey, hr, hd]
/-- Theorem 3: Re-normalizing inputs leaves `mkScopeKey` invariant. -/
theorem mkScopeKey_idempotent (r d : RawPath) :
    mkScopeKey (normalizePath r) (normalizePath d) = mkScopeKey r d := by
  simp [mkScopeKey, normalizePath_idempotent]
/-- Theorem 4: Distinct canonical package roots yield distinct `ScopeKey`s even for identical disk paths. -/
theorem mkScopeKey_distinct_pkg_roots {r1 r2 d1 d2 : RawPath}
    (hr : normalizePath r1 ≠ normalizePath r2) :
    mkScopeKey r1 d1 ≠ mkScopeKey r2 d2 :=
  fun h => hr (congrArg ScopeKey.pkgRoot h)
/-- Theorem 5: Distinct canonical disk paths yield distinct `ScopeKey`s even in the same package. -/
theorem mkScopeKey_distinct_disk_paths {r1 r2 d1 d2 : RawPath}
    (hd : normalizePath d1 ≠ normalizePath d2) :
    mkScopeKey r1 d1 ≠ mkScopeKey r2 d2 :=
  fun h => hd (congrArg ScopeKey.diskPath h)
/-- Legacy pre-D13 flat lookup keyed only by `DottedName`, ignoring `PkgRoot`. -/
def lookupFlat {α : Type} : List (DottedName × α) → DottedName → Option α
  | [], _ => none
  | (k, v) :: rest, target => if k = target then some v else lookupFlat rest target
/-- Theorem 6: Constructive counterexample showing pre-D13 flat lookup allows `app/util` to shadow `foo/util`. -/
theorem flat_name_shadowing_counterexample :
    let tbl : List (DottedName × Nat) := [(["util"], 1), (["util"], 2)]
    lookupFlat tbl ["util"] = some 1 ∧ lookupFlat tbl ["util"] ≠ some 2 := by decide
/-- D13 keyed lookup by exact canonical `(PkgRoot, DiskPath)` `ScopeKey`. -/
def lookupScope {α : Type} : List (ScopeKey × α) → ScopeKey → Option α
  | [], _ => none
  | (k, v) :: rest, target => if k = target then some v else lookupScope rest target
/-- Theorem 7: Inserting a module under `k1` never interferes with lookup of `k2` in another package. -/
theorem scopeKey_lookup_noninterference {α : Type} {k1 k2 : ScopeKey}
    (hpkg : k1.pkgRoot ≠ k2.pkgRoot) (v : α) (tbl : List (ScopeKey × α)) :
    lookupScope ((k1, v) :: tbl) k2 = lookupScope tbl k2 := by
  have hne : k1 ≠ k2 := fun heq => hpkg (congrArg ScopeKey.pkgRoot heq)
  simp [lookupScope, hne]

/-! === PART 2: DETERMINISTIC `zp<id>__` DISAMBIGUATION & FRESH NAME SYNTHESIS === -/
abbrev SymChars := List Char
def digitToChar (d : Nat) : Char := Char.ofNat ('0'.toNat + d)
def charToDigit (c : Char) : Option Nat :=
  if '0'.toNat ≤ c.toNat ∧ c.toNat ≤ '9'.toNat then some (c.toNat - '0'.toNat) else none
private theorem charToDigit_digitToChar {d : Nat} (hd : d < 10) :
    charToDigit (digitToChar d) = some d := by
  match d with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => rfl
  | _ + 10 => omega
def natDigitsAux : Nat → Nat → SymChars → SymChars
  | 0, _, acc => acc
  | fuel + 1, n, acc =>
      let c := digitToChar (n % 10)
      if n < 10 then c :: acc else natDigitsAux fuel (n / 10) (c :: acc)
def natDigits (n : Nat) : SymChars := natDigitsAux (n + 1) n []
def AllDigits : SymChars → Prop
  | [] => True
  | c :: rest => (charToDigit c ≠ none) ∧ AllDigits rest
private theorem allDigits_natDigitsAux :
    ∀ (fuel n : Nat) (acc : SymChars), AllDigits acc → AllDigits (natDigitsAux fuel n acc)
  | 0, _, _, hacc => hacc
  | fuel + 1, n, acc, hacc => by
      unfold natDigitsAux
      have hcd : charToDigit (digitToChar (n % 10)) ≠ none := by
        rw [charToDigit_digitToChar (Nat.mod_lt n (by omega))]; intro h; cases h
      split
      · exact ⟨hcd, hacc⟩
      · exact allDigits_natDigitsAux fuel (n / 10) (digitToChar (n % 10) :: acc) ⟨hcd, hacc⟩
private theorem allDigits_natDigits (n : Nat) : AllDigits (natDigits n) :=
  allDigits_natDigitsAux (n + 1) n [] trivial
private theorem natDigitsAux_nonempty :
    ∀ (fuel n : Nat) (acc : SymChars), fuel ≥ 1 → natDigitsAux fuel n acc ≠ []
  | 0, _, _, h => by omega
  | fuel + 1, n, acc, _ => by
      unfold natDigitsAux; split
      · intro h; cases h
      · cases fuel with
        | zero => simp [natDigitsAux]
        | succ fuel' => exact natDigitsAux_nonempty (fuel' + 1) (n / 10) _ (by omega)
private theorem natDigits_nonempty (n : Nat) : natDigits n ≠ [] :=
  natDigitsAux_nonempty (n + 1) n [] (by omega)
def parseDigitsAcc (acc : Nat) : SymChars → Option Nat
  | [] => some acc
  | c :: rest =>
      match charToDigit c with
      | none => none
      | some d => parseDigitsAcc (acc * 10 + d) rest
private theorem parseDigitsAcc_natDigitsAux :
    ∀ (fuel n : Nat) (acc : SymChars), n < fuel →
      parseDigitsAcc 0 (natDigitsAux fuel n acc) = parseDigitsAcc n acc
  | 0, _, _, hlt => by omega
  | fuel + 1, n, acc, hlt => by
      unfold natDigitsAux; split
      · rename_i hsmall
        have hmod : n % 10 = n := Nat.mod_eq_of_lt hsmall
        simp [parseDigitsAcc, hmod, charToDigit_digitToChar hsmall]
      · rename_i hbig
        have ih := parseDigitsAcc_natDigitsAux fuel (n / 10) (digitToChar (n % 10) :: acc) (by omega)
        rw [ih]
        have hlt10 : n % 10 < 10 := Nat.mod_lt n (by omega)
        simp only [parseDigitsAcc, charToDigit_digitToChar hlt10]
        have hrecomp : n / 10 * 10 + n % 10 = n := by omega
        rw [hrecomp]
private theorem parseDigitsAcc_natDigits (n : Nat) :
    parseDigitsAcc 0 (natDigits n) = some n := by
  unfold natDigits; rw [parseDigitsAcc_natDigitsAux (n + 1) n [] (by omega)]; rfl
def splitLeadingDigits : SymChars → SymChars × SymChars
  | [] => ([], [])
  | c :: rest =>
      match charToDigit c with
      | some _ => let (ds, tl) := splitLeadingDigits rest; (c :: ds, tl)
      | none => ([], c :: rest)
private theorem splitLeadingDigits_append_nonDigit {ds rest : SymChars} {sep : Char}
    (hds : AllDigits ds) (hsep : charToDigit sep = none) :
    splitLeadingDigits (ds ++ sep :: rest) = (ds, sep :: rest) := by
  induction ds with
  | nil => simp [splitLeadingDigits, hsep]
  | cons c cs ih =>
      rcases hds with ⟨hc, hcs⟩
      cases hcd : charToDigit c with
      | none => exact absurd hcd hc
      | some _ => simp [splitLeadingDigits, hcd, ih hcs]
private theorem charToDigit_underscore : charToDigit '_' = none := by decide
/-- Primary D13 scoped module name `zp<pid>__.<raw>`. -/
def scopedModName (pid : Nat) (raw : SymChars) : SymChars :=
  ['z', 'p'] ++ natDigits pid ++ ['_', '_', '.'] ++ raw
/-- Collision-retry D13 scoped module name `zp<pid>_<n>__.<raw>`. -/
def scopedModNameAlt (pid n : Nat) (raw : SymChars) : SymChars :=
  ['z', 'p'] ++ natDigits pid ++ ['_'] ++ natDigits n ++ ['_', '_', '.'] ++ raw
/-- Deterministic parser for primary `zp<pid>__.<raw>` scoped names. -/
def parseScopedModName : SymChars → Option (Nat × SymChars)
  | 'z' :: 'p' :: rest =>
      let (ds, tl) := splitLeadingDigits rest
      match ds, tl with
      | _ :: _, '_' :: '_' :: '.' :: raw =>
          match parseDigitsAcc 0 ds with
          | some pid => some (pid, raw)
          | none => none
      | _, _ => none
  | _ => none
/-- Deterministic parser for retry `zp<pid>_<n>__.<raw>` scoped names. -/
def parseScopedModNameAlt : SymChars → Option (Nat × Nat × SymChars)
  | 'z' :: 'p' :: rest =>
      let (ds1, tl1) := splitLeadingDigits rest
      match ds1, tl1 with
      | _ :: _, '_' :: rest2 =>
          let (ds2, tl2) := splitLeadingDigits rest2
          match ds2, tl2 with
          | _ :: _, '_' :: '_' :: '.' :: raw =>
              match parseDigitsAcc 0 ds1, parseDigitsAcc 0 ds2 with
              | some pid, some n => some (pid, n, raw)
              | _, _ => none
          | _, _ => none
      | _, _ => none
  | _ => none
/-- Theorem 8: `parseScopedModName` is an exact left inverse of `scopedModName`. -/
theorem parseScopedModName_scopedModName (pid : Nat) (raw : SymChars) :
    parseScopedModName (scopedModName pid raw) = some (pid, raw) := by
  have hne := natDigits_nonempty pid
  have hsp : splitLeadingDigits (natDigits pid ++ '_' :: '_' :: '.' :: raw) =
      (natDigits pid, '_' :: '_' :: '.' :: raw) :=
    splitLeadingDigits_append_nonDigit (allDigits_natDigits pid) charToDigit_underscore
  unfold scopedModName parseScopedModName
  simp only [List.cons_append, List.nil_append, List.append_assoc, hsp]
  cases hds : natDigits pid with
  | nil => exact absurd hds hne
  | cons d ds =>
      have hp : parseDigitsAcc 0 (d :: ds) = some pid := by rw [← hds]; exact parseDigitsAcc_natDigits pid
      simp [hp]
/-- Theorem 9: `scopedModName` is jointly injective in package ID and raw module name. -/
theorem scopedModName_injective {p1 p2 : Nat} {r1 r2 : SymChars}
    (h : scopedModName p1 r1 = scopedModName p2 r2) : p1 = p2 ∧ r1 = r2 := by
  have h1 := congrArg parseScopedModName h
  rw [parseScopedModName_scopedModName, parseScopedModName_scopedModName] at h1
  injection h1 with hpair
  exact ⟨congrArg Prod.fst hpair, congrArg Prod.snd hpair⟩
/-- Theorem 10: Distinct package IDs always produce strictly distinct `zp<id>__` scoped names. -/
theorem scopedModName_disjoint_pkgs {p1 p2 : Nat} (hne : p1 ≠ p2) (r1 r2 : SymChars) :
    scopedModName p1 r1 ≠ scopedModName p2 r2 :=
  fun heq => hne (scopedModName_injective heq).1
/-- Theorem 11: Any `zp<id>__` scoped name is disjoint from bare module names not starting with `"zp"`. -/
theorem scopedModName_disjoint_bare (pid : Nat) (r bare : SymChars)
    (hbare : ∀ rest, bare ≠ 'z' :: 'p' :: rest) : scopedModName pid r ≠ bare := by
  intro heq; unfold scopedModName at heq
  simp only [List.cons_append, List.nil_append] at heq
  exact hbare _ heq.symm
/-- Theorem 12: `parseScopedModNameAlt` is an exact left inverse of `scopedModNameAlt`. -/
theorem parseScopedModNameAlt_scopedModNameAlt (pid n : Nat) (raw : SymChars) :
    parseScopedModNameAlt (scopedModNameAlt pid n raw) = some (pid, n, raw) := by
  have hne1 := natDigits_nonempty pid
  have hne2 := natDigits_nonempty n
  have hsp1 : splitLeadingDigits (natDigits pid ++ '_' :: (natDigits n ++ '_' :: '_' :: '.' :: raw)) =
      (natDigits pid, '_' :: (natDigits n ++ '_' :: '_' :: '.' :: raw)) :=
    splitLeadingDigits_append_nonDigit (allDigits_natDigits pid) charToDigit_underscore
  have hsp2 : splitLeadingDigits (natDigits n ++ '_' :: '_' :: '.' :: raw) =
      (natDigits n, '_' :: '_' :: '.' :: raw) :=
    splitLeadingDigits_append_nonDigit (allDigits_natDigits n) charToDigit_underscore
  unfold scopedModNameAlt parseScopedModNameAlt
  simp only [List.cons_append, List.nil_append, List.append_assoc, hsp1]
  cases hds1 : natDigits pid with
  | nil => exact absurd hds1 hne1
  | cons d1 ds1 =>
      simp only [hsp2]
      cases hds2 : natDigits n with
      | nil => exact absurd hds2 hne2
      | cons d2 ds2 =>
          have hp1 : parseDigitsAcc 0 (d1 :: ds1) = some pid := by rw [← hds1]; exact parseDigitsAcc_natDigits pid
          have hp2 : parseDigitsAcc 0 (d2 :: ds2) = some n := by rw [← hds2]; exact parseDigitsAcc_natDigits n
          simp [hp1, hp2]
/-- Theorem 13: Retry-scoped names `zp<id>_<n>__.<raw>` are jointly injective in `(id, n, raw)`. -/
theorem scopedModNameAlt_injective {p1 p2 n1 n2 : Nat} {r1 r2 : SymChars}
    (h : scopedModNameAlt p1 n1 r1 = scopedModNameAlt p2 n2 r2) :
    p1 = p2 ∧ n1 = n2 ∧ r1 = r2 := by
  have h1 := congrArg parseScopedModNameAlt h
  rw [parseScopedModNameAlt_scopedModNameAlt, parseScopedModNameAlt_scopedModNameAlt] at h1
  injection h1 with htriple
  exact ⟨congrArg Prod.fst htriple,
         congrArg (fun x => x.2.1) htriple,
         congrArg (fun x => x.2.2) htriple⟩
/-- Theorem 14: Primary `zp<id>__.<raw>` and retry `zp<id>_<n>__.<raw>` namespaces never collide. -/
theorem scopedModNameAlt_ne_scopedModName (p1 n p2 : Nat) (r1 r2 : SymChars) :
    scopedModNameAlt p1 n r1 ≠ scopedModName p2 r2 := by
  intro heq
  have hparse := congrArg parseScopedModName heq
  rw [parseScopedModName_scopedModName] at hparse
  have hne1 := natDigits_nonempty p1
  have hne2 := natDigits_nonempty n
  have hall2 := allDigits_natDigits n
  have hsp1 : splitLeadingDigits (natDigits p1 ++ '_' :: (natDigits n ++ '_' :: '_' :: '.' :: r1)) =
      (natDigits p1, '_' :: (natDigits n ++ '_' :: '_' :: '.' :: r1)) :=
    splitLeadingDigits_append_nonDigit (allDigits_natDigits p1) charToDigit_underscore
  unfold scopedModNameAlt parseScopedModName at hparse
  simp only [List.cons_append, List.nil_append, List.append_assoc, hsp1] at hparse
  cases hds1 : natDigits p1 with
  | nil => exact absurd hds1 hne1
  | cons d1 ds1 =>
      cases hds2 : natDigits n with
      | nil => exact absurd hds2 hne2
      | cons d2 ds2 =>
          rw [hds2] at hall2
          have hd2_ne : d2 ≠ '_' := by
            intro hEq; subst hEq; exact hall2.1 charToDigit_underscore
          rw [hds1, hds2] at hparse
          simp only [List.cons_append] at hparse
          cases hparse_eq : d2 == '_'
          · simp [hd2_ne] at hparse
          · exact absurd (eq_of_beq hparse_eq) hd2_ne
/-- Bounded search for the first unused retry index in `[start .. start + fuel]`. -/
def findFreshAltAux (pid : Nat) (raw : SymChars) (used : List SymChars) : Nat → Nat → SymChars
  | start, 0 => scopedModNameAlt pid start raw
  | start, fuel + 1 =>
      let cand := scopedModNameAlt pid start raw
      if cand ∈ used then findFreshAltAux pid raw used (start + 1) fuel else cand
/-- Deterministic fresh scoped name synthesizer matching `assign_scoped_mod_name`'s loop. -/
def findFreshScoped (pid : Nat) (raw : SymChars) (used : List SymChars) : SymChars :=
  let primary := scopedModName pid raw
  if primary ∈ used then findFreshAltAux pid raw used 2 used.length else primary
private theorem exists_not_mem_of_nodup_gt {α : Type} [DecidableEq α] :
    ∀ (xs ys : List α), ys.length < xs.length → xs.Nodup → ∃ x ∈ xs, x ∉ ys := by
  intro xs; induction xs with
  | nil => intro ys hlen _; simp at hlen
  | cons a rest ih =>
      intro ys hlen hnd
      by_cases hmem : a ∈ ys
      · have hnd_rest : rest.Nodup := (List.nodup_cons.mp hnd).2
        have ha_not_rest : a ∉ rest := (List.nodup_cons.mp hnd).1
        have hpos : 0 < ys.length := List.length_pos_of_mem hmem
        have herase : (ys.erase a).length = ys.length - 1 := List.length_erase_of_mem hmem
        have hlen' : (ys.erase a).length < rest.length := by
          simp only [List.length_cons] at hlen; omega
        rcases ih (ys.erase a) hlen' hnd_rest with ⟨x, hx_rest, hx_not⟩
        refine ⟨x, List.mem_cons_of_mem a hx_rest, ?_⟩
        intro hx_ys
        have hxa : x ≠ a := fun heq => ha_not_rest (heq ▸ hx_rest)
        exact hx_not ((List.mem_erase_of_ne hxa).mpr hx_ys)
      · exact ⟨a, List.mem_cons_self, hmem⟩
private def altRange (pid : Nat) (raw : SymChars) : Nat → Nat → List SymChars
  | _, 0 => []
  | start, count + 1 => scopedModNameAlt pid start raw :: altRange pid raw (start + 1) count
private theorem altRange_length (pid : Nat) (raw : SymChars) (start count : Nat) :
    (altRange pid raw start count).length = count := by
  induction count generalizing start with
  | zero => rfl
  | succ c ih => simp [altRange, ih]
private theorem mem_altRange_iff (pid : Nat) (raw : SymChars) (start count : Nat) (x : SymChars) :
    x ∈ altRange pid raw start count ↔
      ∃ k, start ≤ k ∧ k < start + count ∧ x = scopedModNameAlt pid k raw := by
  induction count generalizing start with
  | zero => simp [altRange]; intro k h1 h2; omega
  | succ c ih =>
      simp only [altRange, List.mem_cons, ih]
      constructor
      · rintro (rfl | ⟨k, hge, hlt, rfl⟩)
        · exact ⟨start, Nat.le_refl _, by omega, rfl⟩
        · exact ⟨k, by omega, by omega, rfl⟩
      · rintro ⟨k, hge, hlt, rfl⟩
        by_cases heq : k = start
        · left; subst heq; rfl
        · right; exact ⟨k, by omega, by omega, rfl⟩
private theorem altRange_nodup (pid : Nat) (raw : SymChars) (start count : Nat) :
    (altRange pid raw start count).Nodup := by
  induction count generalizing start with
  | zero => simp [altRange]
  | succ c ih =>
      rw [altRange, List.nodup_cons]
      refine ⟨?_, ih (start + 1)⟩
      intro hmem
      rcases (mem_altRange_iff pid raw (start + 1) c _).mp hmem with ⟨k, hge, _, heq⟩
      have hn : start = k := (scopedModNameAlt_injective heq).2.1
      omega
private theorem findFreshAltAux_not_mem (pid : Nat) (raw : SymChars) (used : List SymChars)
    (start fuel : Nat) (hex : ∃ x ∈ altRange pid raw start (fuel + 1), x ∉ used) :
    findFreshAltAux pid raw used start fuel ∉ used := by
  induction fuel generalizing start with
  | zero =>
      rcases hex with ⟨x, hx_mem, hx_not⟩
      simp only [altRange, List.mem_singleton] at hx_mem
      subst hx_mem; exact hx_not
  | succ f ih =>
      unfold findFreshAltAux; dsimp only; split
      · rename_i hhead
        apply ih (start + 1)
        rcases hex with ⟨x, hx_mem, hx_not⟩
        rw [altRange, List.mem_cons] at hx_mem
        rcases hx_mem with rfl | htail
        · exact absurd hhead hx_not
        · exact ⟨x, htail, hx_not⟩
      · rename_i hhead; exact hhead
/-- Theorem 15: `findFreshScoped` ALWAYS produces a deterministic scoped name not in `used`. -/
theorem findFreshScoped_not_mem (pid : Nat) (raw : SymChars) (used : List SymChars) :
    findFreshScoped pid raw used ∉ used := by
  unfold findFreshScoped; dsimp only; split
  · apply findFreshAltAux_not_mem
    have hlt : used.length < (altRange pid raw 2 (used.length + 1)).length := by
      rw [altRange_length]; omega
    exact exists_not_mem_of_nodup_gt _ used hlt (altRange_nodup pid raw 2 (used.length + 1))
  · rename_i hnot; exact hnot

/-! === PART 3: LOADER STATE MACHINE & ZERO CROSS-PACKAGE SHADOWING === -/
def lookupPkgId : List (CanonPath × Nat) → CanonPath → Option Nat
  | [], _ => none
  | (r, pid) :: rest, target => if r = target then some pid else lookupPkgId rest target
/-- Workspace loader naming state mirroring `workspace_loader_pkg.zed::assign_scoped_mod_name`. -/
structure LoaderState where
  scopeToMod : List (ScopeKey × SymChars)
  usedMods   : List SymChars
  pkgIds     : List (CanonPath × Nat)
deriving Repr
def LoaderState.empty : LoaderState := { scopeToMod := [], usedMods := [], pkgIds := [] }
/-- Soundness invariant: every registered `ScopeKey` is tracked in `usedMods` and maps injectively. -/
structure StateInv (st : LoaderState) : Prop where
  used_complete : ∀ k m, lookupScope st.scopeToMod k = some m → m ∈ st.usedMods
  scope_injective : ∀ k1 k2 m,
    lookupScope st.scopeToMod k1 = some m →
    lookupScope st.scopeToMod k2 = some m → k1 = k2
theorem stateInv_empty : StateInv LoaderState.empty where
  used_complete := by intro k m h; simp [LoaderState.empty, lookupScope] at h
  scope_injective := by intro k1 k2 m h1 _; simp [LoaderState.empty, lookupScope] at h1
/-- Deterministic package-scoped module name assignment (`assign_scoped_mod_name`). -/
def assignScopedMod (st : LoaderState) (baseDir : CanonPath)
    (pkgRoot : RawPath) (isDep : Bool) (fpath : RawPath)
    (rawMod : SymChars) (rootClaimsMod : Bool) : SymChars × LoaderState × Bool :=
  let skey := mkScopeKey pkgRoot fpath
  match lookupScope st.scopeToMod skey with
  | some existing => (existing, st, false)
  | none =>
      let nr := normalizePath pkgRoot
      let (pid, pkgIds1) :=
        match lookupPkgId st.pkgIds nr with
        | some p => (p, st.pkgIds)
        | none => let p := st.pkgIds.length + 1; (p, (nr, p) :: st.pkgIds)
      let rootClaims := isDep && (nr != baseDir) && rootClaimsMod
      let assigned :=
        if (rawMod ∈ st.usedMods) ∨ rootClaims = true then findFreshScoped pid rawMod st.usedMods
        else rawMod
      (assigned, { scopeToMod := (skey, assigned) :: st.scopeToMod
                   usedMods   := assigned :: st.usedMods
                   pkgIds     := pkgIds1 }, true)
/-- Theorem 16: Re-registering an already-loaded `(PkgRoot, DiskPath)` is idempotent (cache hit). -/
theorem assignScopedMod_cache_hit_idempotent (st : LoaderState) (baseDir : CanonPath)
    (pkgRoot : RawPath) (isDep : Bool) (fpath : RawPath) (rawMod : SymChars) (rootClaimsMod : Bool)
    (existing : SymChars)
    (hhit : lookupScope st.scopeToMod (mkScopeKey pkgRoot fpath) = some existing) :
    assignScopedMod st baseDir pkgRoot isDep fpath rawMod rootClaimsMod = (existing, st, false) := by
  unfold assignScopedMod; simp [hhit]
/-- Theorem 17: Assigning a new `(PkgRoot, DiskPath)` always yields a name not in `st.usedMods`. -/
theorem assignScopedMod_fresh_not_used (st : LoaderState) (baseDir : CanonPath)
    (pkgRoot : RawPath) (isDep : Bool) (fpath : RawPath) (rawMod : SymChars) (rootClaimsMod : Bool)
    (hmiss : lookupScope st.scopeToMod (mkScopeKey pkgRoot fpath) = none) :
    (assignScopedMod st baseDir pkgRoot isDep fpath rawMod rootClaimsMod).1 ∉ st.usedMods := by
  unfold assignScopedMod; simp only [hmiss]; split
  · exact findFreshScoped_not_mem _ rawMod st.usedMods
  · rename_i hnot; intro hmem; exact hnot (Or.inl hmem)
/-- Theorem 18: `assignScopedMod` preserves `StateInv` (completeness + global injectivity). -/
theorem assignScopedMod_preserves_inv (st : LoaderState) (baseDir : CanonPath)
    (pkgRoot : RawPath) (isDep : Bool) (fpath : RawPath) (rawMod : SymChars) (rootClaimsMod : Bool)
    (hinv : StateInv st) :
    StateInv (assignScopedMod st baseDir pkgRoot isDep fpath rawMod rootClaimsMod).2.1 := by
  cases hlook : lookupScope st.scopeToMod (mkScopeKey pkgRoot fpath) with
  | some existing =>
      rw [assignScopedMod_cache_hit_idempotent st baseDir pkgRoot isDep fpath rawMod
            rootClaimsMod existing hlook]
      exact hinv
  | none =>
      have hfresh := assignScopedMod_fresh_not_used st baseDir pkgRoot isDep fpath rawMod
        rootClaimsMod hlook
      unfold assignScopedMod at hfresh ⊢
      simp only [hlook] at hfresh ⊢
      refine ⟨?_, ?_⟩
      · intro k m hm
        unfold lookupScope at hm; split at hm
        · injection hm with hm; subst hm; exact List.mem_cons_self
        · exact List.mem_cons_of_mem _ (hinv.used_complete k m hm)
      · intro k1 k2 m h1 h2
        unfold lookupScope at h1 h2; split at h1 <;> split at h2
        · rename_i heq1 heq2; exact heq1.symm.trans heq2
        · rename_i _ _; injection h1 with hm; subst hm
          exact absurd (hinv.used_complete k2 _ h2) hfresh
        · rename_i _ _; injection h2 with hm; subst hm
          exact absurd (hinv.used_complete k1 _ h1) hfresh
        · exact hinv.scope_injective k1 k2 m h1 h2
/-- Theorem 19: After `assignScopedMod`, looking up `mkScopeKey pkgRoot fpath` returns the assigned name. -/
theorem assignScopedMod_records_key (st : LoaderState) (baseDir : CanonPath)
    (pkgRoot : RawPath) (isDep : Bool) (fpath : RawPath) (rawMod : SymChars) (rootClaimsMod : Bool) :
    let res := assignScopedMod st baseDir pkgRoot isDep fpath rawMod rootClaimsMod
    lookupScope res.2.1.scopeToMod (mkScopeKey pkgRoot fpath) = some res.1 := by
  cases hlook : lookupScope st.scopeToMod (mkScopeKey pkgRoot fpath) with
  | some existing => simp [assignScopedMod, hlook]
  | none => simp [assignScopedMod, hlook, lookupScope]
/-- Theorem 20: Assigning a new key `k` never alters the assigned module name of any existing key `k0 ≠ k`. -/
theorem assignScopedMod_preserves_existing (st : LoaderState) (baseDir : CanonPath)
    (pkgRoot : RawPath) (isDep : Bool) (fpath : RawPath) (rawMod : SymChars) (rootClaimsMod : Bool)
    (k0 : ScopeKey) (hne : k0 ≠ mkScopeKey pkgRoot fpath) :
    let st' := (assignScopedMod st baseDir pkgRoot isDep fpath rawMod rootClaimsMod).2.1
    lookupScope st'.scopeToMod k0 = lookupScope st.scopeToMod k0 := by
  cases hlook : lookupScope st.scopeToMod (mkScopeKey pkgRoot fpath) with
  | some existing => simp [assignScopedMod, hlook]
  | none =>
      have hne' : mkScopeKey pkgRoot fpath ≠ k0 := fun h => hne h.symm
      simp [assignScopedMod, hlook, lookupScope, hne']
/-- Theorem 21 (Zero Cross-Package Shadowing): In any valid `LoaderState`, two distinct
    canonical `(PkgRoot, DiskPath)` keys NEVER receive the same workspace module name. -/
theorem zero_cross_package_shadowing {st : LoaderState} (hinv : StateInv st)
    {k1 k2 : ScopeKey} {m1 m2 : SymChars} (hne : k1 ≠ k2)
    (h1 : lookupScope st.scopeToMod k1 = some m1)
    (h2 : lookupScope st.scopeToMod k2 = some m2) : m1 ≠ m2 := by
  intro heq; subst heq; exact hne (hinv.scope_injective k1 k2 m1 h1 h2)
/-- Theorem 22 (Order Independence of Zero Shadowing): Registering `app/util` and `foo/util`
    preserves both entries with strictly distinct workspace module names. -/
theorem zero_shadowing_order_independent (st : LoaderState) (hinv : StateInv st)
    (baseDir : CanonPath) (appRoot fooRoot appUtil fooUtil : RawPath)
    (hpkg : normalizePath appRoot ≠ normalizePath fooRoot)
    (rawMod : SymChars) (rc1 rc2 : Bool) :
    let kApp := mkScopeKey appRoot appUtil
    let kFoo := mkScopeKey fooRoot fooUtil
    let r1 := assignScopedMod st baseDir appRoot false appUtil rawMod rc1
    let r2 := assignScopedMod r1.2.1 baseDir fooRoot true fooUtil rawMod rc2
    lookupScope r2.2.1.scopeToMod kApp = some r1.1 ∧
    lookupScope r2.2.1.scopeToMod kFoo = some r2.1 ∧
    r1.1 ≠ r2.1 := by
  have hk_ne : mkScopeKey appRoot appUtil ≠ mkScopeKey fooRoot fooUtil :=
    mkScopeKey_distinct_pkg_roots hpkg
  have hinv1 := assignScopedMod_preserves_inv st baseDir appRoot false appUtil rawMod rc1 hinv
  have hinv2 := assignScopedMod_preserves_inv _ baseDir fooRoot true fooUtil rawMod rc2 hinv1
  have hrec1 := assignScopedMod_records_key st baseDir appRoot false appUtil rawMod rc1
  have hrec2 := assignScopedMod_records_key
    (assignScopedMod st baseDir appRoot false appUtil rawMod rc1).2.1
    baseDir fooRoot true fooUtil rawMod rc2
  have hpres := assignScopedMod_preserves_existing
    (assignScopedMod st baseDir appRoot false appUtil rawMod rc1).2.1
    baseDir fooRoot true fooUtil rawMod rc2 (mkScopeKey appRoot appUtil) hk_ne
  dsimp only at hrec1 hrec2 hpres ⊢
  rw [hrec1] at hpres
  exact ⟨hpres, hrec2, zero_cross_package_shadowing hinv2 hk_ne hpres hrec2⟩

/-! === PART 4: PER-PACKAGE `[dependencies]` MANIFESTS, PROBING & OWN-PACKAGE-FIRST === -/
abbrev FsModel := CanonPath → Bool
abbrev DepManifest := List (PathSeg × CanonPath)
abbrev WorkspaceManifests := CanonPath → DepManifest
def lookupDep : DepManifest → PathSeg → Option CanonPath
  | [], _ => none
  | (alias, root) :: rest, target => if alias = target then some root else lookupDep rest target
def modFilePath (root : CanonPath) (segs : List PathSeg) : CanonPath :=
  match segs.reverse with
  | [] => root ++ ["lib.zed"]
  | last :: revInit => root ++ revInit.reverse ++ [last ++ ".zed"]
def modLibPath (root : CanonPath) (segs : List PathSeg) : CanonPath :=
  root ++ segs ++ ["lib.zed"]
/-- Probes `<root>/<segs>.zed` then `<root>/<segs>/lib.zed` (`<root>/lib.zed` for `segs = []`). -/
def probePkgMod (fs : FsModel) (root : CanonPath) (segs : List PathSeg) : Option CanonPath :=
  match segs with
  | [] => let p := root ++ ["lib.zed"]; if fs p then some p else none
  | _ :: _ =>
      let pFile := modFilePath root segs
      if fs pFile then some pFile
      else let pLib := modLibPath root segs; if fs pLib then some pLib else none
structure ResolveResult where
  diskPath : CanonPath
  pkgRoot  : CanonPath
  isDep    : Bool
deriving DecidableEq, Repr
/-- Resolves `segs` from `curPkgRoot`: own package first, then `manifests curPkgRoot`,
    then optional `libzed`, otherwise fail-closed inside `curPkgRoot`. -/
def resolvePkgScopedTarget (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (curPkgRoot : CanonPath) (curIsDep : Bool)
    (segs : List PathSeg) : ResolveResult :=
  match probePkgMod fs curPkgRoot segs with
  | some hitOwn => { diskPath := hitOwn, pkgRoot := curPkgRoot, isDep := curIsDep }
  | none =>
      match segs with
      | pkg :: rest =>
          match lookupDep (manifests curPkgRoot) pkg with
          | some depRoot =>
              let p :=
                match probePkgMod fs depRoot rest with
                | some hit1 => hit1
                | none =>
                    match probePkgMod fs depRoot segs with
                    | some hit2 => hit2
                    | none => modFilePath depRoot rest
              { diskPath := p, pkgRoot := depRoot, isDep := true }
          | none =>
              match libzedRoot with
              | some lz =>
                  if pkg = "libzed" then
                    let p := match probePkgMod fs lz rest with
                      | some hit => hit
                      | none => modFilePath lz rest
                    { diskPath := p, pkgRoot := lz, isDep := true }
                  else { diskPath := modFilePath curPkgRoot segs, pkgRoot := curPkgRoot, isDep := curIsDep }
              | none => { diskPath := modFilePath curPkgRoot segs, pkgRoot := curPkgRoot, isDep := curIsDep }
      | [] => { diskPath := modFilePath curPkgRoot [], pkgRoot := curPkgRoot, isDep := curIsDep }
/-- Theorem 23: For non-empty module paths, `probePkgMod` prefers `<root>/<segs>.zed` over `lib.zed`. -/
theorem probePkgMod_file_before_dir (fs : FsModel) (root : CanonPath)
    (s : PathSeg) (rest : List PathSeg)
    (hfile : fs (modFilePath root (s :: rest)) = true) :
    probePkgMod fs root (s :: rest) = some (modFilePath root (s :: rest)) := by simp [probePkgMod, hfile]
/-- Theorem 24: When `<root>/<segs>.zed` is absent and `lib.zed` exists, `probePkgMod` picks `lib.zed`. -/
theorem probePkgMod_dir_fallback (fs : FsModel) (root : CanonPath)
    (s : PathSeg) (rest : List PathSeg)
    (hnofile : fs (modFilePath root (s :: rest)) = false)
    (hlib : fs (modLibPath root (s :: rest)) = true) :
    probePkgMod fs root (s :: rest) = some (modLibPath root (s :: rest)) := by
  simp [probePkgMod, hnofile, hlib]
/-- Theorem 25 (Own-Package-First Precedence): Whenever `curPkgRoot` contains `segs`,
    `resolvePkgScopedTarget` resolves strictly inside `curPkgRoot`. -/
theorem own_package_first_precedence (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (curPkgRoot : CanonPath) (curIsDep : Bool)
    (segs : List PathSeg) (hit : CanonPath)
    (hown : probePkgMod fs curPkgRoot segs = some hit) :
    resolvePkgScopedTarget fs manifests libzedRoot curPkgRoot curIsDep segs =
      { diskPath := hit, pkgRoot := curPkgRoot, isDep := curIsDep } := by
  simp [resolvePkgScopedTarget, hown]
/-- Theorem 26: An own-package module `u` strictly beats a declared dependency with alias `u`. -/
theorem own_package_beats_same_name_dep (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (curPkgRoot depRoot : CanonPath) (curIsDep : Bool)
    (u : PathSeg) (hfile : fs (modFilePath curPkgRoot [u]) = true)
    (_hdep : lookupDep (manifests curPkgRoot) u = some depRoot) :
    (resolvePkgScopedTarget fs manifests libzedRoot curPkgRoot curIsDep [u]).pkgRoot = curPkgRoot := by
  have hown := probePkgMod_file_before_dir fs curPkgRoot u [] hfile
  rw [own_package_first_precedence fs manifests libzedRoot curPkgRoot curIsDep [u] _ hown]
/-- Theorem 27: When `pkg :: rest` is absent locally and `pkg` is in `curPkgRoot`'s manifest,
    `resolvePkgScopedTarget` resolves to `depRoot` with `isDep = true`. -/
theorem direct_dep_resolution_when_absent_locally (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (curPkgRoot depRoot : CanonPath) (curIsDep : Bool)
    (pkg : PathSeg) (rest : List PathSeg)
    (hnoown : probePkgMod fs curPkgRoot (pkg :: rest) = none)
    (hdep : lookupDep (manifests curPkgRoot) pkg = some depRoot) :
    let res := resolvePkgScopedTarget fs manifests libzedRoot curPkgRoot curIsDep (pkg :: rest)
    res.pkgRoot = depRoot ∧ res.isDep = true := by simp [resolvePkgScopedTarget, hnoown, hdep]

/-! === PART 5: TRANSITIVE DEPENDENCY RESOLUTION & FAIL-CLOSED ISOLATION === -/
def DepEdge (manifests : WorkspaceManifests) (p q : CanonPath) : Prop :=
  ∃ alias, lookupDep (manifests p) alias = some q

inductive TransDep (manifests : WorkspaceManifests) : CanonPath → CanonPath → Prop where
  | refl (p : CanonPath) : TransDep manifests p p
  | step {p q r : CanonPath} :
      DepEdge manifests p q → TransDep manifests q r → TransDep manifests p r
def AuthorizedTarget (manifests : WorkspaceManifests) (libzedRoot : Option CanonPath)
    (curPkgRoot targetRoot : CanonPath) : Prop :=
  targetRoot = curPkgRoot ∨ DepEdge manifests curPkgRoot targetRoot ∨ libzedRoot = some targetRoot
/-- Theorem 28 (Master Isolation Theorem): `resolvePkgScopedTarget` ONLY resolves to
    `curPkgRoot`, a direct dependency in `manifests curPkgRoot`, or `libzedRoot`. -/
theorem resolvePkgScopedTarget_authorized_only (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (curPkgRoot : CanonPath) (curIsDep : Bool)
    (segs : List PathSeg) :
    AuthorizedTarget manifests libzedRoot curPkgRoot
      (resolvePkgScopedTarget fs manifests libzedRoot curPkgRoot curIsDep segs).pkgRoot := by
  unfold resolvePkgScopedTarget
  cases hown : probePkgMod fs curPkgRoot segs with
  | some _ => exact Or.inl rfl
  | none =>
      cases segs with
      | nil => exact Or.inl rfl
      | cons pkg rest =>
          cases hdep : lookupDep (manifests curPkgRoot) pkg with
          | some depRoot =>
              simp only [hdep]
              exact Or.inr (Or.inl ⟨pkg, hdep⟩)
          | none =>
              simp only [hdep]
              cases libzedRoot with
              | none => exact Or.inl rfl
              | some lz =>
                  dsimp only; split
                  · exact Or.inr (Or.inr rfl)
                  · exact Or.inl rfl
/-- Theorem 29 (Fail-Closed Isolation Against Unauthorized Root Access):
    A dependency `depRoot ≠ appRoot` not declaring `appRoot` in its own `[dependencies]`
    (and `libzedRoot ≠ some appRoot`) can NEVER resolve an import to `appRoot`. -/
theorem fail_closed_no_unauthorized_root_access (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (appRoot depRoot : CanonPath) (segs : List PathSeg)
    (hne : depRoot ≠ appRoot)
    (hnodep : ¬ DepEdge manifests depRoot appRoot)
    (hnolib : libzedRoot ≠ some appRoot) :
    (resolvePkgScopedTarget fs manifests libzedRoot depRoot true segs).pkgRoot ≠ appRoot := by
  intro heq
  have hauth := resolvePkgScopedTarget_authorized_only fs manifests libzedRoot depRoot true segs
  rw [heq] at hauth
  rcases hauth with hself | hdepedge | hlibeq
  · exact hne hself.symm
  · exact hnodep hdepedge
  · exact hnolib hlibeq
/-- Theorem 30 (Fail-Closed Missing Import Stays Local): Missing undeclared non-`libzed`
    imports stay strictly inside `curPkgRoot` with `curIsDep` unchanged. -/
theorem fail_closed_missing_stays_in_cur_pkg (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (curPkgRoot : CanonPath) (curIsDep : Bool)
    (pkg : PathSeg) (rest : List PathSeg)
    (hnoown : probePkgMod fs curPkgRoot (pkg :: rest) = none)
    (hnodep : lookupDep (manifests curPkgRoot) pkg = none)
    (hnolib : pkg ≠ "libzed") :
    resolvePkgScopedTarget fs manifests libzedRoot curPkgRoot curIsDep (pkg :: rest) =
      { diskPath := modFilePath curPkgRoot (pkg :: rest), pkgRoot := curPkgRoot, isDep := curIsDep } := by
  unfold resolvePkgScopedTarget; simp [hnoown, hnodep]
  cases libzedRoot with
  | none => rfl
  | some _ => simp [hnolib]
/-- Theorem 31 (No Phantom Transitive Imports): In `app -> foo -> bar`, if `bar` is not
    declared in `app`'s own `[dependencies]` (and `bar ≠ app`, `libzedRoot ≠ some bar`),
    `app` can NEVER directly resolve an import to `bar`. -/
theorem no_phantom_transitive_import (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (appRoot fooRoot barRoot : CanonPath) (segs : List PathSeg)
    (_happ_foo : DepEdge manifests appRoot fooRoot)
    (_hfoo_bar : DepEdge manifests fooRoot barRoot)
    (hne : appRoot ≠ barRoot)
    (hno_direct : ¬ DepEdge manifests appRoot barRoot)
    (hnolib : libzedRoot ≠ some barRoot) :
    (resolvePkgScopedTarget fs manifests libzedRoot appRoot false segs).pkgRoot ≠ barRoot := by
  intro heq
  have hauth := resolvePkgScopedTarget_authorized_only fs manifests libzedRoot appRoot false segs
  rw [heq] at hauth
  rcases hauth with hself | hdepedge | hlibeq
  · exact hne hself.symm
  · exact hno_direct hdepedge
  · exact hnolib hlibeq
/-- Theorem 32 (Two-Hop Transitive Dependency Resolution `app -> foo -> bar`). -/
theorem transitive_dep_chain_resolution (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (appRoot fooRoot barRoot : CanonPath)
    (fooAlias barAlias : PathSeg) (fooSub barSub : List PathSeg)
    (hno_app_foo : probePkgMod fs appRoot (fooAlias :: fooSub) = none)
    (hdep_app_foo : lookupDep (manifests appRoot) fooAlias = some fooRoot)
    (hno_foo_bar : probePkgMod fs fooRoot (barAlias :: barSub) = none)
    (hdep_foo_bar : lookupDep (manifests fooRoot) barAlias = some barRoot) :
    let r1 := resolvePkgScopedTarget fs manifests libzedRoot appRoot false (fooAlias :: fooSub)
    let r2 := resolvePkgScopedTarget fs manifests libzedRoot r1.pkgRoot r1.isDep (barAlias :: barSub)
    r1.pkgRoot = fooRoot ∧ r1.isDep = true ∧
    r2.pkgRoot = barRoot ∧ r2.isDep = true ∧
    TransDep manifests appRoot barRoot := by
  have h1 := direct_dep_resolution_when_absent_locally fs manifests libzedRoot
    appRoot fooRoot false fooAlias fooSub hno_app_foo hdep_app_foo
  have h2 := direct_dep_resolution_when_absent_locally fs manifests libzedRoot
    fooRoot barRoot true barAlias barSub hno_foo_bar hdep_foo_bar
  dsimp only at h1 h2 ⊢
  refine ⟨h1.1, h1.2, ?_, ?_, ?_⟩
  · rw [h1.1, h1.2]; exact h2.1
  · rw [h1.1, h1.2]; exact h2.2
  · exact TransDep.step ⟨fooAlias, hdep_app_foo⟩
      (TransDep.step ⟨barAlias, hdep_foo_bar⟩ (TransDep.refl barRoot))
/-- Multi-hop resolution sequence walking a chain of package imports. -/
def resolveChain (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (curPkg : CanonPath) (curIsDep : Bool) :
    List (List PathSeg) → CanonPath
  | [] => curPkg
  | segs :: rest =>
      let res := resolvePkgScopedTarget fs manifests libzedRoot curPkg curIsDep segs
      resolveChain fs manifests libzedRoot res.pkgRoot res.isDep rest
/-- Theorem 33 (Arbitrary-Depth Transitive Resolution Soundness): Every step of `resolveChain`
    stays within `TransDep` when `libzedRoot = none`. -/
theorem transitive_dep_arbitrary_depth_sound (fs : FsModel) (manifests : WorkspaceManifests)
    (curPkg : CanonPath) (curIsDep : Bool) (hops : List (List PathSeg)) :
    TransDep manifests curPkg (resolveChain fs manifests none curPkg curIsDep hops) := by
  induction hops generalizing curPkg curIsDep with
  | nil => exact TransDep.refl curPkg
  | cons segs rest ih =>
      unfold resolveChain; dsimp only
      have hauth := resolvePkgScopedTarget_authorized_only fs manifests none curPkg curIsDep segs
      have htail := ih
        (resolvePkgScopedTarget fs manifests none curPkg curIsDep segs).pkgRoot
        (resolvePkgScopedTarget fs manifests none curPkg curIsDep segs).isDep
      rcases hauth with hself | hdepedge | hlib
      · rw [hself] at htail ⊢; exact htail
      · exact TransDep.step hdepedge htail
      · cases hlib
/-- Theorem 34 (Diamond Dependency Canonical Deduplication): `foo` and `baz` importing
    `common.util` resolve to the same canonical `ScopeKey` and deduplicate in `assignScopedMod`. -/
theorem diamond_dep_dedup_sound (fs : FsModel) (manifests : WorkspaceManifests)
    (libzedRoot : Option CanonPath) (baseDir fooRoot bazRoot commonRoot : CanonPath)
    (hno_foo : probePkgMod fs fooRoot ["common", "util"] = none)
    (hno_baz : probePkgMod fs bazRoot ["common", "util"] = none)
    (hdep_foo : lookupDep (manifests fooRoot) "common" = some commonRoot)
    (hdep_baz : lookupDep (manifests bazRoot) "common" = some commonRoot)
    (hcommon_util : fs (modFilePath commonRoot ["util"]) = true)
    (st : LoaderState) (rawMod : SymChars) (rc : Bool) :
    let rFoo := resolvePkgScopedTarget fs manifests libzedRoot fooRoot true ["common", "util"]
    let rBaz := resolvePkgScopedTarget fs manifests libzedRoot bazRoot true ["common", "util"]
    let a1 := assignScopedMod st baseDir rFoo.pkgRoot rFoo.isDep rFoo.diskPath rawMod rc
    let a2 := assignScopedMod a1.2.1 baseDir rBaz.pkgRoot rBaz.isDep rBaz.diskPath rawMod rc
    rFoo = rBaz ∧ a2 = (a1.1, a1.2.1, false) := by
  have hprobe := probePkgMod_file_before_dir fs commonRoot "util" [] hcommon_util
  have hrFoo : resolvePkgScopedTarget fs manifests libzedRoot fooRoot true ["common", "util"] =
      { diskPath := modFilePath commonRoot ["util"], pkgRoot := commonRoot, isDep := true } := by
    simp [resolvePkgScopedTarget, hno_foo, hdep_foo, hprobe]
  have hrBaz : resolvePkgScopedTarget fs manifests libzedRoot bazRoot true ["common", "util"] =
      { diskPath := modFilePath commonRoot ["util"], pkgRoot := commonRoot, isDep := true } := by
    simp [resolvePkgScopedTarget, hno_baz, hdep_baz, hprobe]
  dsimp only; rw [hrFoo, hrBaz]
  refine ⟨rfl, ?_⟩
  have hrec := assignScopedMod_records_key st baseDir commonRoot true
    (modFilePath commonRoot ["util"]) rawMod rc
  dsimp only at hrec
  exact assignScopedMod_cache_hit_idempotent
    (assignScopedMod st baseDir commonRoot true (modFilePath commonRoot ["util"]) rawMod rc).2.1
    baseDir commonRoot true (modFilePath commonRoot ["util"]) rawMod rc
    (assignScopedMod st baseDir commonRoot true (modFilePath commonRoot ["util"]) rawMod rc).1
    hrec

/-! === PART 6: END-TO-END CONSTRUCTIVE 3-PACKAGE WORKSPACE WITNESS (`app -> foo -> bar`) === -/
private def wApp : CanonPath := ["ws", "app"]
private def wFoo : CanonPath := ["ws", "deps", "foo"]
private def wBar : CanonPath := ["ws", "deps", "bar"]
private def wFs : FsModel := fun p =>
  p == ["ws", "app", "util.zed"] ||
  p == ["ws", "app", "secret.zed"] ||
  p == ["ws", "deps", "foo", "lib.zed"] ||
  p == ["ws", "deps", "foo", "util.zed"] ||
  p == ["ws", "deps", "bar", "lib.zed"]
private def wManifests : WorkspaceManifests := fun root =>
  if root == wApp then [("foo", wFoo)]
  else if root == wFoo then [("bar", wBar)]
  else []
/-- Theorem 35 (End-to-End 3-Package D13 Workspace Witness): verifies zero shadowing,
    own-package-first, transitive `app -> foo -> bar`, fail-closed root & phantom isolation,
    and deterministic `"util"` vs `"zp2__.util"` disambiguation. -/
theorem d13_end_to_end_three_pkg_witness :
    let rAppUtil := resolvePkgScopedTarget wFs wManifests none wApp false ["util"]
    let rFooUtil := resolvePkgScopedTarget wFs wManifests none wFoo true ["util"]
    let rAppFoo  := resolvePkgScopedTarget wFs wManifests none wApp false ["foo"]
    let rFooBar  := resolvePkgScopedTarget wFs wManifests none wFoo true ["bar"]
    let rFooSec  := resolvePkgScopedTarget wFs wManifests none wFoo true ["secret"]
    let rAppBar  := resolvePkgScopedTarget wFs wManifests none wApp false ["bar"]
    let utilRaw  : SymChars := ['u', 't', 'i', 'l']
    let a1 := assignScopedMod LoaderState.empty wApp rAppUtil.pkgRoot rAppUtil.isDep
                rAppUtil.diskPath utilRaw false
    let a2 := assignScopedMod a1.2.1 wApp rFooUtil.pkgRoot rFooUtil.isDep
                rFooUtil.diskPath utilRaw true
    rAppUtil = { diskPath := ["ws", "app", "util.zed"], pkgRoot := wApp, isDep := false } ∧
    rFooUtil = { diskPath := ["ws", "deps", "foo", "util.zed"], pkgRoot := wFoo, isDep := true } ∧
    rAppFoo  = { diskPath := ["ws", "deps", "foo", "lib.zed"], pkgRoot := wFoo, isDep := true } ∧
    rFooBar  = { diskPath := ["ws", "deps", "bar", "lib.zed"], pkgRoot := wBar, isDep := true } ∧
    rFooSec.pkgRoot = wFoo ∧ rFooSec.pkgRoot ≠ wApp ∧
    rAppBar.pkgRoot = wApp ∧ rAppBar.pkgRoot ≠ wBar ∧
    a1.1 = utilRaw ∧ a2.1 = scopedModName 2 utilRaw ∧ a1.1 ≠ a2.1 := by decide

end ZedVerify.ZedcD13PkgScopedWorkspaceLoaderSound
