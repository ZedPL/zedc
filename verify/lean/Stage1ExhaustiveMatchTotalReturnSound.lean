/-
  Wave 57 — Stage1 Exhaustive Match Coverage & Bool/Enum/Union Narrowing Progress Soundness
  (`w57_lean_s1_match_exhaust`).
  Mirrors `zed/selfhost/stage1_driver/lower_pat.zed` (`check_match_exhaustive`, `verify_cov`,
  `step_cov_one`, `narrow_union_after_atoms`, `filter_union`, `lookup_atom_payload_ty`),
  `lower_pat_cov.zed` (`pat_is_irrefutable`, `atom_arms_cover_payload`), `lower_pat_or.zed`
  (or-pattern flattening), and `lower_match.zed` (exhaustive match total return).
  Standalone zero-trust Lean 4.36 proof (pure core + `Init`, zero external imports,
  checked with `lean --trust=0 -DwarningAsError=true`).
-/

namespace ZedVerify.Stage1ExhaustiveMatchTotalReturnSound

/-! === PART 1: TYPES, RUNTIME VALUES, AND INTEGER RANGE COVERAGE === -/
abbrev TagId := Nat
abbrev VarId := Nat
/-- Inclusive integer interval `[lo, hi]`. Empty when `hi < lo`. -/
structure IntRange where
  lo : Int
  hi : Int
  deriving Repr, BEq, DecidableEq
def IntRange.contains (r : IntRange) (n : Int) : Bool := decide (r.lo ≤ n ∧ n ≤ r.hi)
def rangesContain (rs : List IntRange) (n : Int) : Bool := rs.any (fun r => r.contains n)
def rangesCoverDomain (dom : IntRange) (rs : List IntRange) : Prop :=
  ∀ n : Int, dom.contains n = true → rangesContain rs n = true
/-- Finds the largest `r.hi` among intervals in `rs` containing `lo`. -/
def findCoverMaxHi (lo : Int) : List IntRange → Option Int
  | [] => none
  | r :: rs =>
      if r.lo ≤ lo ∧ lo ≤ r.hi then
        match findCoverMaxHi lo rs with
        | none => some r.hi
        | some m => some (if r.hi ≤ m then m else r.hi)
      else findCoverMaxHi lo rs
/-- Executable, structurally terminating interval-sweep coverage checker. -/
def sweepCover (lo hi : Int) (rs : List IntRange) : Nat → Bool
  | 0 => decide (hi < lo)
  | fuel + 1 =>
      if hi < lo then true
      else match findCoverMaxHi lo rs with
        | none => false
        | some m => sweepCover (m + 1) hi rs fuel
/-- Atomic member types in Stage1 union decomposition. -/
inductive AtomTy where
  | boolTy
  | intRangeTy (dom : IntRange)
  | enumTag (tag : TagId)
  | taggedVal (tag : TagId) (payload : AtomTy)
  deriving Repr, BEq, DecidableEq
abbrev UnionTy := List AtomTy
/-- Runtime values for Stage1 match scrutinees. -/
inductive Val where
  | vBool (b : Bool)
  | vInt (n : Int)
  | vEnum (tag : TagId)
  | vTagged (tag : TagId) (payload : Val)
  deriving Repr, BEq, DecidableEq
/-- Typing judgment for a single atomic union member. -/
inductive HasAtomType : Val → AtomTy → Prop where
  | bool {b : Bool} : HasAtomType (.vBool b) .boolTy
  | intRange {n : Int} {dom : IntRange} (h : dom.contains n = true) :
      HasAtomType (.vInt n) (.intRangeTy dom)
  | enumTag {t : TagId} : HasAtomType (.vEnum t) (.enumTag t)
  | taggedVal {t : TagId} {v : Val} {pty : AtomTy} (hv : HasAtomType v pty) :
      HasAtomType (.vTagged t v) (.taggedVal t pty)
/-- Union typing: `v` inhabits at least one member of `ty`. -/
def HasUnionType (v : Val) (ty : UnionTy) : Prop := ∃ m ∈ ty, HasAtomType v m
theorem intRange_contains_iff (r : IntRange) (n : Int) :
    r.contains n = true ↔ r.lo ≤ n ∧ n ≤ r.hi := by simp [IntRange.contains]
theorem rangesContain_iff (rs : List IntRange) (n : Int) :
    rangesContain rs n = true ↔ ∃ r ∈ rs, r.contains n = true := by simp [rangesContain]
theorem rangesContain_append (rs1 rs2 : List IntRange) (n : Int) :
    rangesContain (rs1 ++ rs2) n = (rangesContain rs1 n || rangesContain rs2 n) := by
  simp [rangesContain, List.any_append]
theorem rangesContain_mono_subset {rs1 rs2 : List IntRange}
    (hsub : ∀ r ∈ rs1, r ∈ rs2) {n : Int} (h : rangesContain rs1 n = true) :
    rangesContain rs2 n = true := by
  rw [rangesContain_iff] at h ⊢
  rcases h with ⟨r, hr, hcnt⟩; exact ⟨r, hsub r hr, hcnt⟩
theorem findCoverMaxHi_sound {lo : Int} {rs : List IntRange} {m : Int}
    (h : findCoverMaxHi lo rs = some m) : ∃ r ∈ rs, r.lo ≤ lo ∧ lo ≤ r.hi ∧ r.hi = m := by
  induction rs generalizing m with
  | nil => simp [findCoverMaxHi] at h
  | cons r rest ih =>
      unfold findCoverMaxHi at h; split at h
      · rename_i hcov; cases hrest : findCoverMaxHi lo rest with
        | none => rw [hrest] at h; injection h with hm; exact ⟨r, .head _, hcov.1, hcov.2, hm⟩
        | some _ =>
            rw [hrest] at h; injection h with hm; split at hm
            · rcases ih hrest with ⟨r', hr', hlo', hhi', heq'⟩
              exact ⟨r', .tail _ hr', hlo', hhi', heq'.trans hm⟩
            · exact ⟨r, .head _, hcov.1, hcov.2, hm⟩
      · rcases ih h with ⟨r', hr', hlo', hhi', heq'⟩; exact ⟨r', .tail _ hr', hlo', hhi', heq'⟩
theorem sweepCover_sound :
    ∀ (fuel : Nat) (lo hi : Int) (rs : List IntRange),
      sweepCover lo hi rs fuel = true →
      ∀ n : Int, lo ≤ n → n ≤ hi → rangesContain rs n = true
  | 0, lo, hi, _, h, _, hlo, hhi => by simp [sweepCover] at h; omega
  | fuel + 1, lo, hi, rs, h, n, hlo, hhi => by
      unfold sweepCover at h
      split at h
      · omega
      · cases hf : findCoverMaxHi lo rs with
        | none => rw [hf] at h; cases h
        | some m =>
            rw [hf] at h
            rcases findCoverMaxHi_sound hf with ⟨r, hr, hrlo, _, hrhi⟩
            by_cases hnm : n ≤ m
            · rw [rangesContain_iff]; refine ⟨r, hr, ?_⟩
              rw [intRange_contains_iff]; omega
            · exact sweepCover_sound fuel (m + 1) hi rs h n (by omega) hhi
theorem sweepCover_domain_sound (dom : IntRange) (rs : List IntRange) (fuel : Nat)
    (h : sweepCover dom.lo dom.hi rs fuel = true) : rangesCoverDomain dom rs := by
  intro n hn; rw [intRange_contains_iff] at hn
  exact sweepCover_sound fuel dom.lo dom.hi rs h n hn.1 hn.2
theorem sweepCover_empty_domain (dom : IntRange) (h : dom.hi < dom.lo) :
    sweepCover dom.lo dom.hi [] 0 = true ∧ rangesCoverDomain dom [] := by
  refine ⟨by simp [sweepCover, h], fun n hn => ?_⟩
  rw [intRange_contains_iff] at hn; omega

/-! === PART 2: PATTERNS, OR-PATTERN FLATTENING, AND MATCHING SEMANTICS === -/
inductive Pat where
  | wild
  | var (x : VarId)
  | pBool (b : Bool)
  | pInt (n : Int)
  | pRange (r : IntRange)
  | pEnum (tag : TagId)
  | pTagged (tag : TagId) (sub : Pat)
  | pOr (alts : List Pat)
abbrev Env := List (VarId × Val)
def isAtomicPat : Pat → Bool
  | .pOr _ => false
  | _ => true
mutual
  def flattenOr : Pat → List Pat
    | .pOr alts => flattenOrList alts
    | p => [p]
  def flattenOrList : List Pat → List Pat
    | [] => []
    | p :: ps => flattenOr p ++ flattenOrList ps
end
mutual
  def matchPat : Pat → Val → Option Env
    | .wild, _ => some []
    | .var x, v => some [(x, v)]
    | .pBool b, .vBool b' => if b == b' then some [] else none
    | .pInt n, .vInt n' => if n == n' then some [] else none
    | .pRange r, .vInt n' => if r.contains n' then some [] else none
    | .pEnum t, .vEnum t' => if t == t' then some [] else none
    | .pTagged t sub, .vTagged t' v' => if t == t' then matchPat sub v' else none
    | .pOr alts, v => matchPatOr alts v
    | _, _ => none
  def matchPatOr : List Pat → Val → Option Env
    | [], _ => none
    | p :: ps, v =>
        match matchPat p v with
        | some env => some env
        | none => matchPatOr ps v
end
theorem matchPatOr_append (ps1 ps2 : List Pat) (v : Val) :
    matchPatOr (ps1 ++ ps2) v =
      match matchPatOr ps1 v with
      | some env => some env
      | none => matchPatOr ps2 v := by
  induction ps1 with
  | nil => simp [matchPatOr]
  | cons p rest ih =>
      simp only [List.cons_append, matchPatOr]
      cases matchPat p v with
      | some _ => rfl
      | none => exact ih
mutual
  theorem flattenOr_all_atomic : ∀ (p : Pat), ∀ q ∈ flattenOr p, isAtomicPat q = true
    | .pOr alts, q, hq => flattenOrList_all_atomic alts q hq
    | .wild, q, hq | .var _, q, hq | .pBool _, q, hq | .pInt _, q, hq
    | .pRange _, q, hq | .pEnum _, q, hq | .pTagged _ _, q, hq => by
        simp [flattenOr] at hq; subst hq; rfl
  theorem flattenOrList_all_atomic : ∀ (ps : List Pat), ∀ q ∈ flattenOrList ps, isAtomicPat q = true
    | [], _, hq => by cases hq
    | p :: rest, q, hq => by
        simp only [flattenOrList, List.mem_append] at hq
        rcases hq with h1 | h2
        · exact flattenOr_all_atomic p q h1
        · exact flattenOrList_all_atomic rest q h2
end
theorem flattenOrList_append (ps1 ps2 : List Pat) :
    flattenOrList (ps1 ++ ps2) = flattenOrList ps1 ++ flattenOrList ps2 := by
  induction ps1 with
  | nil => simp [flattenOrList]
  | cons p rest ih => simp [flattenOrList, ih, List.append_assoc]
mutual
  theorem flattenOr_idempotent : ∀ (p : Pat), flattenOrList (flattenOr p) = flattenOr p
    | .pOr alts => flattenOrList_idempotent alts
    | .wild | .var _ | .pBool _ | .pInt _ | .pRange _ | .pEnum _ | .pTagged _ _ => by
        simp [flattenOr, flattenOrList]
  theorem flattenOrList_idempotent : ∀ (ps : List Pat),
      flattenOrList (flattenOrList ps) = flattenOrList ps
    | [] => rfl
    | p :: rest => by
        simp only [flattenOrList, flattenOrList_append]
        rw [flattenOr_idempotent p, flattenOrList_idempotent rest]
end
mutual
  theorem matchPat_flattenOr_equiv : ∀ (p : Pat) (v : Val),
      matchPat p v = matchPatOr (flattenOr p) v
    | .pOr alts, v => matchPatOr_flattenOrList_equiv alts v
    | .wild, _ | .var _, _ | .pBool _, _ | .pInt _, _
    | .pRange _, _ | .pEnum _, _ | .pTagged _ _, _ => by
        simp only [flattenOr, matchPatOr]; cases matchPat _ _ <;> rfl
  theorem matchPatOr_flattenOrList_equiv : ∀ (ps : List Pat) (v : Val),
      matchPatOr ps v = matchPatOr (flattenOrList ps) v
    | [], _ => rfl
    | p :: rest, v => by
        simp only [matchPatOr, flattenOrList, matchPatOr_append]
        rw [matchPat_flattenOr_equiv p v, matchPatOr_flattenOrList_equiv rest v]
end
theorem matchPatOr_some_of_mem {ps : List Pat} {q : Pat} {v : Val} {env : Env}
    (hq : q ∈ ps) (hm : matchPat q v = some env) :
    ∃ env', matchPatOr ps v = some env' := by
  induction ps with
  | nil => cases hq
  | cons p rest ih =>
      simp only [matchPatOr]
      cases hp : matchPat p v with
      | some e => exact ⟨e, rfl⟩
      | none =>
          cases hq with
          | head => rw [hp] at hm; cases hm
          | tail _ hmem => exact ih hmem
theorem matchPat_or_bool_total (b : Bool) :
    matchPat (.pOr [.pBool true, .pBool false]) (.vBool b) = some [] := by cases b <;> rfl

/-! === PART 3: MATCH ARMS, GUARDED ARMS, AND BIG-STEP EVALUATION === -/
structure MatchArm where
  pat : Pat
  hasGuard : Bool
  bodyId : Nat
abbrev GuardOracle := Nat → Env → Bool
def evalMatch (g : GuardOracle) : List MatchArm → Val → Option (Nat × Env)
  | [], _ => none
  | arm :: rest, v =>
      match matchPat arm.pat v with
      | some env =>
          if !arm.hasGuard || g arm.bodyId env then some (arm.bodyId, env)
          else evalMatch g rest v
      | none => evalMatch g rest v
theorem evalMatch_append (g : GuardOracle) (a1 a2 : List MatchArm) (v : Val) :
    evalMatch g (a1 ++ a2) v =
      match evalMatch g a1 v with
      | some res => some res
      | none => evalMatch g a2 v := by
  induction a1 with
  | nil => simp [evalMatch]
  | cons arm rest ih =>
      simp only [List.cons_append, evalMatch]
      cases matchPat arm.pat v with
      | none => exact ih
      | some env =>
          dsimp only
          cases (!arm.hasGuard || g arm.bodyId env) with
          | true => rfl
          | false => exact ih
theorem evalMatch_some_of_unguarded_mem {g : GuardOracle} {arms : List MatchArm}
    {arm : MatchArm} {v : Val} {env : Env}
    (hmem : arm ∈ arms) (hung : arm.hasGuard = false) (hm : matchPat arm.pat v = some env) :
    ∃ res, evalMatch g arms v = some res := by
  induction arms with
  | nil => cases hmem
  | cons a rest ih =>
      simp only [evalMatch]; cases ha : matchPat a.pat v with
      | some e =>
          dsimp only; cases hg : (!a.hasGuard || g a.bodyId e) with
          | false =>
              simp only [Bool.false_eq_true, ↓reduceIte]
              cases hmem with | head => simp [hung] at hg | tail _ hr => exact ih hr
          | true => simp only [↓reduceIte]; exact ⟨(a.bodyId, e), rfl⟩
      | none =>
          dsimp only; cases hmem with | head => rw [ha] at hm; cases hm | tail _ hr => exact ih hr
/-- Structural witness of the exact first arm index that fires when `evalMatch` succeeds. -/
theorem evalMatch_first_firing_index (g : GuardOracle) (arms : List MatchArm) (v : Val)
    {bid : Nat} {env : Env} (heval : evalMatch g arms v = some (bid, env)) :
    ∃ (k : Nat) (hk : k < arms.length), let arm := arms[k]
      arm.bodyId = bid ∧ matchPat arm.pat v = some env ∧
      (!arm.hasGuard || g arm.bodyId env) = true ∧ evalMatch g (arms.take k) v = none := by
  induction arms with
  | nil => simp [evalMatch] at heval
  | cons a rest ih =>
      simp only [evalMatch] at heval; cases ha : matchPat a.pat v with
      | some e =>
          rw [ha] at heval; dsimp only at heval; cases hg : (!a.hasGuard || g a.bodyId e) with
          | false =>
              rw [hg] at heval; simp only [Bool.false_eq_true, ↓reduceIte] at heval
              rcases ih heval with ⟨k, hk, hbid, hpat, hgrd, htake⟩
              exact ⟨k + 1, Nat.succ_lt_succ hk, hbid, hpat, hgrd, by simp [List.take, evalMatch, ha, hg, htake]⟩
          | true =>
              rw [hg] at heval; simp only [↓reduceIte, Option.some.injEq, Prod.mk.injEq] at heval
              exact ⟨0, Nat.zero_lt_succ _, heval.1, by rw [← heval.2]; exact ha,
                     by rw [← heval.2]; exact hg, by simp [evalMatch]⟩
      | none =>
          rw [ha] at heval; dsimp only at heval
          rcases ih heval with ⟨k, hk, hbid, hpat, hgrd, htake⟩
          exact ⟨k + 1, Nat.succ_lt_succ hk, hbid, hpat, hgrd, by simp [List.take, evalMatch, ha, htake]⟩

/-! === PART 4: IRREFUTABILITY, COVERAGE STATE, AND EXHAUSTIVENESS CHECKER === -/
def isIrrefutable : Pat → Bool
  | .wild => true
  | .var _ => true
  | .pOr alts => isIrrefutableAny alts
  | _ => false
where
  isIrrefutableAny : List Pat → Bool
    | [] => false
    | p :: ps => isIrrefutable p || isIrrefutableAny ps
mutual
  theorem isIrrefutable_total : ∀ (p : Pat), isIrrefutable p = true →
      ∀ v : Val, ∃ env, matchPat p v = some env
    | .wild, _, _ => ⟨[], rfl⟩
    | .var x, _, v => ⟨[(x, v)], rfl⟩
    | .pOr alts, hp, v => isIrrefutableAny_total alts hp v
    | .pBool _, hp, _ | .pInt _, hp, _ | .pRange _, hp, _
    | .pEnum _, hp, _ | .pTagged _ _, hp, _ => by cases hp
  theorem isIrrefutableAny_total : ∀ (ps : List Pat), isIrrefutable.isIrrefutableAny ps = true →
      ∀ v : Val, ∃ env, matchPatOr ps v = some env
    | [], hps, _ => by cases hps
    | p :: rest, hps, v => by
        simp only [isIrrefutable.isIrrefutableAny, Bool.or_eq_true] at hps
        simp only [matchPatOr]
        cases hmp : matchPat p v with
        | some e => exact ⟨e, rfl⟩
        | none =>
            rcases hps with hp | hrest
            · rcases isIrrefutable_total p hp v with ⟨e, he⟩; rw [hmp] at he; cases he
            · exact isIrrefutableAny_total rest hrest v
end
structure CovState where
  hasAll : Bool := false
  hasTrue : Bool := false
  hasFalse : Bool := false
  coveredEnums : List TagId := []
  coveredTagged : List TagId := []
  coveredRanges : List IntRange := []
  deriving Repr, BEq
structure CovLe (s1 s2 : CovState) : Prop where
  all_le : s1.hasAll = true → s2.hasAll = true
  true_le : s1.hasTrue = true → s2.hasTrue = true
  false_le : s1.hasFalse = true → s2.hasFalse = true
  enums_le : ∀ t ∈ s1.coveredEnums, t ∈ s2.coveredEnums
  tagged_le : ∀ t ∈ s1.coveredTagged, t ∈ s2.coveredTagged
  ranges_le : ∀ r ∈ s1.coveredRanges, r ∈ s2.coveredRanges
theorem CovLe.refl (s : CovState) : CovLe s s :=
  ⟨id, id, id, fun _ h => h, fun _ h => h, fun _ h => h⟩
theorem CovLe.trans {s1 s2 s3 : CovState} (h12 : CovLe s1 s2) (h23 : CovLe s2 s3) :
    CovLe s1 s3 :=
  ⟨fun h => h23.all_le (h12.all_le h), fun h => h23.true_le (h12.true_le h),
   fun h => h23.false_le (h12.false_le h), fun t h => h23.enums_le t (h12.enums_le t h),
   fun t h => h23.tagged_le t (h12.tagged_le t h), fun r h => h23.ranges_le r (h12.ranges_le r h)⟩
def stepCovAtomic (p : Pat) (st : CovState) : CovState :=
  match p with
  | .wild | .var _ => { st with hasAll := true }
  | .pBool true => { st with hasTrue := true }
  | .pBool false => { st with hasFalse := true }
  | .pInt n => { st with coveredRanges := ⟨n, n⟩ :: st.coveredRanges }
  | .pRange r => if r.lo ≤ r.hi then { st with coveredRanges := r :: st.coveredRanges } else st
  | .pEnum t => { st with coveredEnums := t :: st.coveredEnums }
  | .pTagged t sub =>
      if isIrrefutable sub then { st with coveredTagged := t :: st.coveredTagged } else st
  | .pOr _ => st
def stepCovPat (p : Pat) (st : CovState) : CovState :=
  (flattenOr p).foldl (fun s q => stepCovAtomic q s) st
def collectCovFrom (st : CovState) : List MatchArm → CovState
  | [] => st
  | arm :: rest => collectCovFrom (if arm.hasGuard then st else stepCovPat arm.pat st) rest
def collectCov (arms : List MatchArm) : CovState := collectCovFrom {} arms
def extractPayloadArms (t : TagId) (arms : List MatchArm) : List MatchArm :=
  arms.flatMap fun arm =>
    if arm.hasGuard then []
    else (flattenOr arm.pat).filterMap fun q =>
      match q with
      | .pTagged t' sub =>
          if t' == t then some { pat := sub, hasGuard := false, bodyId := arm.bodyId } else none
      | _ => none
def memberCovered (st : CovState) (arms : List MatchArm) : AtomTy → Bool
  | .boolTy => st.hasAll || (st.hasTrue && st.hasFalse)
  | .intRangeTy dom =>
      st.hasAll || sweepCover dom.lo dom.hi st.coveredRanges st.coveredRanges.length
  | .enumTag t => st.hasAll || st.coveredEnums.contains t
  | .taggedVal t pty =>
      st.hasAll || st.coveredTagged.contains t ||
      let subArms := extractPayloadArms t arms
      memberCovered (collectCov subArms) subArms pty
def checkMatchExhaustive (arms : List MatchArm) (sty : UnionTy) : Bool :=
  !arms.isEmpty &&
  let st := collectCov arms
  st.hasAll || sty.all (fun m => memberCovered st arms m)
theorem covLe_stepCovAtomic (p : Pat) (st : CovState) : CovLe st (stepCovAtomic p st) := by
  cases p with
  | wild | var _ | pOr _ =>
      exact ⟨fun h => by simp [stepCovAtomic, h], fun h => by simp [stepCovAtomic, h],
             fun h => by simp [stepCovAtomic, h], fun _ h => h, fun _ h => h, fun _ h => h⟩
  | pBool b =>
      cases b <;>
        exact ⟨fun h => by simp [stepCovAtomic, h], fun h => by simp [stepCovAtomic, h],
               fun h => by simp [stepCovAtomic, h], fun _ h => h, fun _ h => h, fun _ h => h⟩
  | pInt _ => exact ⟨id, id, id, fun _ h => h, fun _ h => h, fun _ h => List.Mem.tail _ h⟩
  | pRange _ =>
      simp only [stepCovAtomic]; split
      · exact ⟨id, id, id, fun _ h => h, fun _ h => h, fun _ h => List.Mem.tail _ h⟩
      · exact CovLe.refl st
  | pEnum _ => exact ⟨id, id, id, fun _ h => List.Mem.tail _ h, fun _ h => h, fun _ h => h⟩
  | pTagged _ _ =>
      simp only [stepCovAtomic]; split
      · exact ⟨id, id, id, fun _ h => h, fun _ h => List.Mem.tail _ h, fun _ h => h⟩
      · exact CovLe.refl st
theorem covLe_foldl_stepCovAtomic (qs : List Pat) (st : CovState) :
    CovLe st (qs.foldl (fun s q => stepCovAtomic q s) st) := by
  induction qs generalizing st with
  | nil => exact CovLe.refl st
  | cons q rest ih => exact (covLe_stepCovAtomic q st).trans (ih (stepCovAtomic q st))
theorem covLe_collectCovFrom (st : CovState) (arms : List MatchArm) :
    CovLe st (collectCovFrom st arms) := by
  induction arms generalizing st with
  | nil => exact CovLe.refl st
  | cons arm rest ih =>
      simp only [collectCovFrom]; split
      · exact ih st
      · exact (covLe_foldl_stepCovAtomic (flattenOr arm.pat) st).trans (ih _)
theorem collectCovFrom_append (st : CovState) (a1 a2 : List MatchArm) :
    collectCovFrom st (a1 ++ a2) = collectCovFrom (collectCovFrom st a1) a2 := by
  induction a1 generalizing st with
  | nil => rfl
  | cons _ _ ih => simp only [List.cons_append, collectCovFrom]; exact ih _
theorem covLe_collectCov_append (a1 a2 : List MatchArm) :
    CovLe (collectCov a1) (collectCov (a1 ++ a2)) := by
  unfold collectCov; rw [collectCovFrom_append]; exact covLe_collectCovFrom _ a2
theorem collectCovFrom_filter_unguarded (st : CovState) (arms : List MatchArm) :
    collectCovFrom st (arms.filter (fun a => !a.hasGuard)) = collectCovFrom st arms := by
  induction arms generalizing st with
  | nil => rfl
  | cons arm _ ih => cases hg : arm.hasGuard <;> simp [collectCovFrom, hg, ih]
theorem collectCov_guarded_noninterference (arms : List MatchArm) :
    collectCov (arms.filter (fun a => !a.hasGuard)) = collectCov arms :=
  collectCovFrom_filter_unguarded {} arms
theorem collectCov_all_guarded_empty (arms : List MatchArm)
    (hall : ∀ a ∈ arms, a.hasGuard = true) : collectCov arms = {} := by
  rw [← collectCov_guarded_noninterference]
  have hempty : arms.filter (fun a => !a.hasGuard) = [] := by
    induction arms with
    | nil => rfl
    | cons a rest ih =>
        simp [hall a (List.Mem.head _), ih (fun x hx => hall x (List.Mem.tail _ hx))]
  rw [hempty]; rfl

/-! === PART 5: COVERAGE SOUNDNESS & ZERO-FALLTHROUGH PROGRESS === -/
structure CovSound (g : GuardOracle) (arms : List MatchArm) (st : CovState) : Prop where
  all_sound : st.hasAll = true → ∀ v : Val, ∃ res, evalMatch g arms v = some res
  true_sound : st.hasTrue = true → ∃ res, evalMatch g arms (.vBool true) = some res
  false_sound : st.hasFalse = true → ∃ res, evalMatch g arms (.vBool false) = some res
  enum_sound : ∀ t ∈ st.coveredEnums, ∃ res, evalMatch g arms (.vEnum t) = some res
  tagged_sound : ∀ t ∈ st.coveredTagged, ∀ pv : Val,
      ∃ res, evalMatch g arms (.vTagged t pv) = some res
  range_sound : ∀ r ∈ st.coveredRanges, ∀ n : Int, r.contains n = true →
      ∃ res, evalMatch g arms (.vInt n) = some res
theorem covSound_empty (g : GuardOracle) (arms : List MatchArm) : CovSound g arms {} := by
  refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun _ h => ?_, fun _ h => ?_, fun _ h => ?_⟩ <;> cases h
theorem stepCovAtomic_preserves_sound {g : GuardOracle} {arms : List MatchArm}
    {arm : MatchArm} {q : Pat} {st : CovState}
    (hs : CovSound g arms st)
    (hmem : arm ∈ arms) (hung : arm.hasGuard = false) (hq : q ∈ flattenOr arm.pat) :
    CovSound g arms (stepCovAtomic q st) := by
  have hfire : ∀ v env, matchPat q v = some env → ∃ res, evalMatch g arms v = some res := by
    intro v env hqm
    rcases matchPatOr_some_of_mem hq hqm with ⟨env', he'⟩
    rw [← matchPat_flattenOr_equiv arm.pat v] at he'
    exact evalMatch_some_of_unguarded_mem hmem hung he'
  cases q with
  | wild => exact ⟨fun _ v => hfire v [] rfl, hs.true_sound, hs.false_sound,
                   hs.enum_sound, hs.tagged_sound, hs.range_sound⟩
  | var x => exact ⟨fun _ v => hfire v [(x, v)] rfl, hs.true_sound, hs.false_sound,
                    hs.enum_sound, hs.tagged_sound, hs.range_sound⟩
  | pBool b =>
      cases b
      · exact ⟨hs.all_sound, hs.true_sound, fun _ => hfire (.vBool false) [] rfl,
               hs.enum_sound, hs.tagged_sound, hs.range_sound⟩
      · exact ⟨hs.all_sound, fun _ => hfire (.vBool true) [] rfl, hs.false_sound,
               hs.enum_sound, hs.tagged_sound, hs.range_sound⟩
  | pInt k =>
      refine ⟨hs.all_sound, hs.true_sound, hs.false_sound, hs.enum_sound, hs.tagged_sound, ?_⟩
      intro r hr n hn
      cases hr with
      | head =>
          simp only [IntRange.contains, decide_eq_true_eq] at hn
          have hnk : k = n := by omega
          subst hnk; exact hfire (.vInt k) [] (by simp [matchPat])
      | tail _ hrest => exact hs.range_sound r hrest n hn
  | pRange _ =>
      simp only [stepCovAtomic]; split
      · refine ⟨hs.all_sound, hs.true_sound, hs.false_sound, hs.enum_sound, hs.tagged_sound, ?_⟩
        intro r hr n hn
        cases hr with
        | head => exact hfire (.vInt n) [] (by simp [matchPat, hn])
        | tail _ hrest => exact hs.range_sound r hrest n hn
      · exact hs
  | pEnum t0 =>
      refine ⟨hs.all_sound, hs.true_sound, hs.false_sound, ?_, hs.tagged_sound, hs.range_sound⟩
      intro t ht
      cases ht with
      | head => exact hfire (.vEnum t0) [] (by simp [matchPat])
      | tail _ hrest => exact hs.enum_sound t hrest
  | pTagged t0 sub =>
      simp only [stepCovAtomic]; split
      · rename_i hirref
        refine ⟨hs.all_sound, hs.true_sound, hs.false_sound, hs.enum_sound, ?_, hs.range_sound⟩
        intro t ht pv
        cases ht with
        | head =>
            rcases isIrrefutable_total sub hirref pv with ⟨env, henv⟩
            exact hfire (.vTagged t0 pv) env (by simp [matchPat, henv])
        | tail _ hrest => exact hs.tagged_sound t hrest pv
      · exact hs
  | pOr _ => exact hs
theorem stepCovPat_preserves_sound {g : GuardOracle} {arms : List MatchArm}
    {arm : MatchArm} {st : CovState}
    (hs : CovSound g arms st) (hmem : arm ∈ arms) (hung : arm.hasGuard = false) :
    CovSound g arms (stepCovPat arm.pat st) := by
  unfold stepCovPat
  have hfold : ∀ (qs : List Pat) (s : CovState),
      (∀ q ∈ qs, q ∈ flattenOr arm.pat) → CovSound g arms s →
      CovSound g arms (qs.foldl (fun acc q => stepCovAtomic q acc) s) := by
    intro qs; induction qs with
    | nil => intro _ _ hss; exact hss
    | cons q _ ih =>
        intro s hsub hss
        exact ih (stepCovAtomic q s) (fun x hx => hsub x (List.Mem.tail _ hx))
          (stepCovAtomic_preserves_sound hss hmem hung (hsub q (List.Mem.head _)))
  exact hfold (flattenOr arm.pat) st (fun _ h => h) hs
theorem collectCovFrom_sound {g : GuardOracle} {allArms rem : List MatchArm} {st : CovState}
    (hsub : ∀ a ∈ rem, a ∈ allArms) (hs : CovSound g allArms st) :
    CovSound g allArms (collectCovFrom st rem) := by
  induction rem generalizing st with
  | nil => exact hs
  | cons arm rest ih =>
      simp only [collectCovFrom]
      have hrest : ∀ a ∈ rest, a ∈ allArms := fun a ha => hsub a (List.Mem.tail _ ha)
      cases hg : arm.hasGuard
      · simp only [Bool.false_eq_true, ↓reduceIte]
        exact ih hrest (stepCovPat_preserves_sound hs (hsub arm (List.Mem.head _)) hg)
      · simp only [↓reduceIte]; exact ih hrest hs
theorem collectCov_sound (g : GuardOracle) (arms : List MatchArm) :
    CovSound g arms (collectCov arms) :=
  collectCovFrom_sound (fun _ h => h) (covSound_empty g arms)
/-- Lifts a successful match on `extractPayloadArms t arms` back to `arms` on `.vTagged t pv`. -/
theorem evalMatch_lift_payload {g : GuardOracle} {t : TagId} {arms : List MatchArm} {pv : Val}
    {res : Nat × Env} (hsub : evalMatch g (extractPayloadArms t arms) pv = some res) :
    ∃ res', evalMatch g arms (.vTagged t pv) = some res' := by
  rcases evalMatch_first_firing_index g (extractPayloadArms t arms) pv hsub with
    ⟨k, hk, _, hpat, _, _⟩
  have hmem : ∃ arm ∈ arms, (extractPayloadArms t arms)[k] ∈
      (if arm.hasGuard then [] else (flattenOr arm.pat).filterMap fun q =>
        match q with
        | .pTagged t' sub =>
            if t' == t then some { pat := sub, hasGuard := false, bodyId := arm.bodyId } else none
        | _ => none) := List.mem_flatMap.mp (List.getElem_mem hk)
  rcases hmem with ⟨arm, harmMem, hfilt⟩
  cases hg : arm.hasGuard
  · rw [hg] at hfilt; simp only [Bool.false_eq_true, ↓reduceIte, List.mem_filterMap] at hfilt
    rcases hfilt with ⟨q, hqFlat, hqMatch⟩
    cases q with
    | pTagged t' sub =>
        simp only at hqMatch
        split at hqMatch
        · rename_i heq
          have ht : t' = t := beq_iff_eq.mp heq
          subst ht; injection hqMatch with hEqArm
          have hsubPat : matchPat sub pv = some res.2 := by rw [← hEqArm] at hpat; exact hpat
          have hqm : matchPat (.pTagged t' sub) (.vTagged t' pv) = some res.2 := by
            simp [matchPat, hsubPat]
          rcases matchPatOr_some_of_mem hqFlat hqm with ⟨env', he'⟩
          rw [← matchPat_flattenOr_equiv arm.pat (.vTagged t' pv)] at he'
          exact evalMatch_some_of_unguarded_mem harmMem hg he'
        · cases hqMatch
    | wild | var _ | pBool _ | pInt _ | pRange _ | pEnum _ | pOr _ => cases hqMatch
  · rw [hg] at hfilt; simp at hfilt
/-- Core soundness: every covered atomic type member matches all its runtime values. -/
theorem memberCovered_sound :
    ∀ (m : AtomTy) (g : GuardOracle) (arms : List MatchArm) (v : Val),
      memberCovered (collectCov arms) arms m = true → HasAtomType v m →
      ∃ res, evalMatch g arms v = some res
  | .boolTy, g, arms, v, hcov, hv => by
      have hs := collectCov_sound g arms
      simp only [memberCovered, Bool.or_eq_true, Bool.and_eq_true] at hcov
      cases hv with | bool =>
        rename_i b; rcases hcov with hall | ⟨ht, hf⟩
        · exact hs.all_sound hall (.vBool b)
        · cases b; exact hs.false_sound hf; exact hs.true_sound ht
  | .intRangeTy dom, g, arms, v, hcov, hv => by
      have hs := collectCov_sound g arms
      simp only [memberCovered, Bool.or_eq_true] at hcov
      cases hv with
      | intRange hdom =>
          rename_i n; rcases hcov with hall | hsweep
          · exact hs.all_sound hall (.vInt n)
          · have hrc := sweepCover_domain_sound dom _ _ hsweep n hdom
            rw [rangesContain_iff] at hrc
            rcases hrc with ⟨r, hr, hcnt⟩; exact hs.range_sound r hr n hcnt
  | .enumTag t, g, arms, v, hcov, hv => by
      have hs := collectCov_sound g arms
      simp only [memberCovered, Bool.or_eq_true] at hcov
      cases hv with
      | enumTag =>
          rcases hcov with hall | henum
          · exact hs.all_sound hall (.vEnum t)
          · exact hs.enum_sound t (List.contains_iff_mem.mp henum)
  | .taggedVal t pty, g, arms, v, hcov, hv => by
      have hs := collectCov_sound g arms
      simp only [memberCovered, Bool.or_eq_true] at hcov
      cases hv with
      | taggedVal hpv =>
          rename_i pv; rcases hcov with (hall | htag) | hsub
          · exact hs.all_sound hall (.vTagged t pv)
          · exact hs.tagged_sound t (List.contains_iff_mem.mp htag) pv
          · rcases memberCovered_sound pty g (extractPayloadArms t arms) pv hsub hpv with
              ⟨_, hres⟩
            exact evalMatch_lift_payload hres
/-- Zero-fallthrough progress theorem for exhaustive matches under any guard oracle. -/
theorem exhaustive_match_progress {arms : List MatchArm} {sty : UnionTy} {v : Val}
    (hexh : checkMatchExhaustive arms sty = true) (hv : HasUnionType v sty) (g : GuardOracle) :
    ∃ res, evalMatch g arms v = some res := by
  simp only [checkMatchExhaustive, Bool.and_eq_true, Bool.or_eq_true] at hexh
  rcases hexh with ⟨_, hall | hmem⟩
  · exact (collectCov_sound g arms).all_sound hall v
  · rcases hv with ⟨m, hmSty, hvm⟩
    exact memberCovered_sound m g arms v (List.all_eq_true.mp hmem m hmSty) hvm
/-- Adversarial guard safety: zero fallthrough even when every runtime guard returns `false`. -/
theorem exhaustive_match_adversarial_guards_safe {arms : List MatchArm} {sty : UnionTy} {v : Val}
    (hexh : checkMatchExhaustive arms sty = true) (hv : HasUnionType v sty) :
    ∃ res, evalMatch (fun _ _ => false) arms v = some res :=
  exhaustive_match_progress hexh hv (fun _ _ => false)

/-! === PART 6: RESIDUAL TYPE NARROWING ACROSS ARMS === -/
def narrowUnion (prefixArms : List MatchArm) (sty : UnionTy) : UnionTy :=
  let st := collectCov prefixArms
  sty.filter (fun m => !memberCovered st prefixArms m)
theorem evalMatch_none_implies_not_memberCovered {g : GuardOracle} {prefixArms : List MatchArm}
    {v : Val} {m : AtomTy} (hmiss : evalMatch g prefixArms v = none) (hvm : HasAtomType v m) :
    memberCovered (collectCov prefixArms) prefixArms m = false := by
  cases hcov : memberCovered (collectCov prefixArms) prefixArms m with
  | false => rfl
  | true =>
      rcases memberCovered_sound m g prefixArms v hcov hvm with ⟨_, hres⟩
      rw [hmiss] at hres; cases hres
/-- Residual Type Narrowing Preservation across skipped arm prefixes. -/
theorem narrowUnion_preservation {g : GuardOracle} {prefixArms : List MatchArm}
    {sty : UnionTy} {v : Val}
    (hv : HasUnionType v sty) (hmiss : evalMatch g prefixArms v = none) :
    HasUnionType v (narrowUnion prefixArms sty) := by
  rcases hv with ⟨m, hmSty, hvm⟩
  refine ⟨m, ?_, hvm⟩
  unfold narrowUnion; rw [List.mem_filter]
  exact ⟨hmSty, by simp [evalMatch_none_implies_not_memberCovered hmiss hvm]⟩
theorem narrowUnion_subset (prefixArms : List MatchArm) (sty : UnionTy) :
    ∀ m ∈ narrowUnion prefixArms sty, m ∈ sty := fun _ hm => (List.mem_filter.mp hm).1
/-- Emptiness of the residual union is equivalent to exhaustiveness for non-empty arm lists. -/
theorem narrowUnion_empty_iff_exhaustive {arms : List MatchArm} {sty : UnionTy}
    (hne : arms.isEmpty = false) :
    narrowUnion arms sty = [] ↔ checkMatchExhaustive arms sty = true := by
  unfold narrowUnion checkMatchExhaustive; simp only [hne, Bool.not_false, Bool.true_and]
  constructor
  · intro hempty
    have hall : sty.all (fun m => memberCovered (collectCov arms) arms m) = true := by
      rw [List.all_eq_true]; intro m hm
      cases hcov : memberCovered (collectCov arms) arms m with
      | true => rfl
      | false =>
          have hmem : m ∈ sty.filter (fun x => !memberCovered (collectCov arms) arms x) := List.mem_filter.mpr ⟨hm, by simp [hcov]⟩
          rw [hempty] at hmem; cases hmem
    simp [hall]
  · intro hexh; rw [List.filter_eq_nil_iff]; intro m hm
    simp only [Bool.or_eq_true] at hexh; rcases hexh with hall | hmem
    · cases m <;> simp [memberCovered, hall]
    · simp [List.all_eq_true.mp hmem m hm]
theorem narrowUnion_guarded_noninterference (a : MatchArm) (sty : UnionTy)
    (hg : a.hasGuard = true) :
    narrowUnion [a] sty = sty.filter (fun m => !memberCovered {} [] m) := by
  unfold narrowUnion
  have hcov : collectCov [a] = {} := by simp [collectCov, collectCovFrom, hg]
  have hmem : ∀ m : AtomTy, memberCovered (collectCov [a]) [a] m = memberCovered {} [] m := by
    intro m; induction m with
    | boolTy | intRangeTy _ | enumTag _ => simp [memberCovered, hcov]
    | taggedVal _ _ _ => simp [memberCovered, hcov, extractPayloadArms, hg]
  simp [hmem]
theorem narrowUnion_or_bool_eliminates_bool (t : TagId) (bid : Nat) :
    narrowUnion [{ pat := .pOr [.pBool true, .pBool false], hasGuard := false, bodyId := bid }]
      [.boolTy, .enumTag t] = [.enumTag t] := by
  simp [narrowUnion, collectCov, collectCovFrom, stepCovPat, flattenOr, flattenOrList,
        stepCovAtomic, memberCovered]
theorem narrowUnion_enum_peel {t1 t2 : TagId} (hne : t1 ≠ t2) (bid : Nat) :
    narrowUnion [{ pat := .pEnum t1, hasGuard := false, bodyId := bid }]
      [.enumTag t1, .enumTag t2] = [.enumTag t2] := by
  simp [narrowUnion, collectCov, collectCovFrom, stepCovPat, flattenOr,
        stepCovAtomic, memberCovered, Ne.symm hne]

/-! === PART 7: NARROWED BINDING TYPE INFERENCE & HEADLINE TOTAL-RETURN THEOREM === -/
def lookupTaggedPayloads (t : TagId) (ty : UnionTy) : UnionTy :=
  ty.filterMap fun m =>
    match m with
    | .taggedVal t' pty => if t' == t then some pty else none
    | _ => none
theorem lookupTaggedPayloads_sound {t : TagId} {pv : Val} {ty : UnionTy}
    (h : HasUnionType (.vTagged t pv) ty) : HasUnionType pv (lookupTaggedPayloads t ty) := by
  rcases h with ⟨m, hmTy, hvm⟩
  cases hvm with
  | taggedVal hpv =>
      rename_i pty; refine ⟨pty, ?_, hpv⟩
      unfold lookupTaggedPayloads; rw [List.mem_filterMap]
      exact ⟨.taggedVal t pty, hmTy, by simp⟩
mutual
  def inferVarUnionTy (x : VarId) : Pat → UnionTy → UnionTy
    | .var y, resTy => if y == x then resTy else []
    | .pTagged t sub, resTy => inferVarUnionTy x sub (lookupTaggedPayloads t resTy)
    | .pOr alts, resTy => inferVarUnionTyList x alts resTy
    | _, _ => []
  def inferVarUnionTyList (x : VarId) : List Pat → UnionTy → UnionTy
    | [], _ => []
    | p :: ps, resTy => inferVarUnionTy x p resTy ++ inferVarUnionTyList x ps resTy
end
theorem hasUnionType_append_left {v : Val} {t1 t2 : UnionTy} (h : HasUnionType v t1) :
    HasUnionType v (t1 ++ t2) := by
  rcases h with ⟨m, hm, hvm⟩; exact ⟨m, List.mem_append_left t2 hm, hvm⟩
theorem hasUnionType_append_right {v : Val} {t1 t2 : UnionTy} (h : HasUnionType v t2) :
    HasUnionType v (t1 ++ t2) := by
  rcases h with ⟨m, hm, hvm⟩; exact ⟨m, List.mem_append_right t1 hm, hvm⟩
mutual
  theorem matchPat_bindings_wellTyped :
      ∀ (p : Pat) (v : Val) (resTy : UnionTy) (env : Env),
        HasUnionType v resTy → matchPat p v = some env →
        ∀ x w, (x, w) ∈ env → HasUnionType w (inferVarUnionTy x p resTy)
    | .wild, _, _, _, _, hm, _, _, hxw => by
        simp only [matchPat, Option.some.injEq] at hm; subst hm; cases hxw
    | .var y, v, resTy, _, hv, hm, x, w, hxw => by
        simp only [matchPat, Option.some.injEq] at hm; subst hm
        simp only [List.mem_singleton, Prod.mk.injEq] at hxw
        rcases hxw with ⟨rfl, rfl⟩; simp [inferVarUnionTy, hv]
    | .pBool _, v, _, _, _, hm, _, _, hxw => by
        cases v <;> simp [matchPat] at hm; rcases hm with ⟨_, rfl⟩; cases hxw
    | .pInt _, v, _, _, _, hm, _, _, hxw => by
        cases v <;> simp [matchPat] at hm; rcases hm with ⟨_, rfl⟩; cases hxw
    | .pRange _, v, _, _, _, hm, _, _, hxw => by
        cases v <;> simp [matchPat] at hm; rcases hm with ⟨_, rfl⟩; cases hxw
    | .pEnum _, v, _, _, _, hm, _, _, hxw => by
        cases v <;> simp [matchPat] at hm; rcases hm with ⟨_, rfl⟩; cases hxw
    | .pTagged t sub, v, resTy, env, hv, hm, x, w, hxw => by
        cases v with
        | vTagged t' pv =>
            simp only [matchPat] at hm; split at hm
            · rename_i heq
              have ht : t = t' := beq_iff_eq.mp heq; subst ht
              exact matchPat_bindings_wellTyped sub pv (lookupTaggedPayloads t resTy)
                env (lookupTaggedPayloads_sound hv) hm x w hxw
            · cases hm
        | _ => simp [matchPat] at hm
    | .pOr alts, v, resTy, env, hv, hm, x, w, hxw =>
        matchPatOr_bindings_wellTyped alts v resTy env hv hm x w hxw
  theorem matchPatOr_bindings_wellTyped :
      ∀ (ps : List Pat) (v : Val) (resTy : UnionTy) (env : Env),
        HasUnionType v resTy → matchPatOr ps v = some env →
        ∀ x w, (x, w) ∈ env → HasUnionType w (inferVarUnionTyList x ps resTy)
    | [], _, _, _, _, hm, _, _, _ => by simp [matchPatOr] at hm
    | p :: rest, v, resTy, env, hv, hm, x, w, hxw => by
        simp only [matchPatOr] at hm; simp only [inferVarUnionTyList]
        cases hp : matchPat p v with
        | some e =>
            rw [hp] at hm; injection hm with he; subst he
            exact hasUnionType_append_left
              (matchPat_bindings_wellTyped p v resTy e hv hp x w hxw)
        | none =>
            rw [hp] at hm
            exact hasUnionType_append_right
              (matchPatOr_bindings_wellTyped rest v resTy env hv hm x w hxw)
end
/-- HEADLINE THEOREM: Stage1 Exhaustive Match Total-Return & Narrowed-Binding Soundness. -/
theorem exhaustive_match_total_return_and_narrowed_binding_sound
    {arms : List MatchArm} {sty : UnionTy} {v : Val}
    (hexh : checkMatchExhaustive arms sty = true)
    (hv : HasUnionType v sty) (g : GuardOracle) :
    ∃ (k : Nat) (hk : k < arms.length) (env : Env),
      let arm := arms[k]
      let resTy := narrowUnion (arms.take k) sty
      evalMatch g arms v = some (arm.bodyId, env) ∧
      evalMatch g (arms.take k) v = none ∧
      HasUnionType v resTy ∧
      (∀ x w, (x, w) ∈ env → HasUnionType w (inferVarUnionTy x arm.pat resTy)) := by
  rcases exhaustive_match_progress hexh hv g with ⟨⟨bid, env⟩, heval⟩
  rcases evalMatch_first_firing_index g arms v heval with ⟨k, hk, hbid, hpat, _, hmiss⟩
  have hresTy := narrowUnion_preservation hv hmiss
  refine ⟨k, hk, env, by simpa [hbid] using heval, hmiss, hresTy,
          matchPat_bindings_wellTyped arms[k].pat v (narrowUnion (arms.take k) sty) env hresTy hpat⟩

/-! === PART 8: POSITIVE EXAMPLES & ADVERSARIAL NEGATIVE-CONTROL THEOREMS === -/
theorem positive_mixed_union_exhaustive :
    checkMatchExhaustive
      [ ⟨.pOr [.pBool true, .pBool false], false, 0⟩, ⟨.pEnum 1, false, 1⟩,
        ⟨.pRange ⟨0, 5⟩, false, 2⟩, ⟨.pRange ⟨6, 10⟩, false, 3⟩,
        ⟨.pTagged 2 (.pBool true), false, 4⟩, ⟨.pTagged 2 (.pBool false), false, 5⟩ ]
      [.boolTy, .enumTag 1, .intRangeTy ⟨0, 10⟩, .taggedVal 2 .boolTy] = true := by decide
theorem neg_missing_bool_false_falls_through :
    let sty : UnionTy := [.boolTy]
    let arms : List MatchArm := [{ pat := .pBool true, hasGuard := false, bodyId := 0 }]
    checkMatchExhaustive arms sty = false ∧ HasUnionType (.vBool false) sty ∧
    evalMatch (fun _ _ => true) arms (.vBool false) = none :=
  ⟨by decide, ⟨.boolTy, List.Mem.head _, HasAtomType.bool⟩, rfl⟩
theorem neg_guarded_catchall_rejected :
    let sty : UnionTy := [.boolTy]
    let arms : List MatchArm := [{ pat := .wild, hasGuard := true, bodyId := 0 }]
    checkMatchExhaustive arms sty = false ∧ HasUnionType (.vBool true) sty ∧
    evalMatch (fun _ _ => false) arms (.vBool true) = none :=
  ⟨by decide, ⟨.boolTy, List.Mem.head _, HasAtomType.bool⟩, rfl⟩
theorem neg_int_range_gap_falls_through :
    let sty : UnionTy := [.intRangeTy ⟨0, 10⟩]
    let arms : List MatchArm :=
      [ { pat := .pRange ⟨0, 4⟩, hasGuard := false, bodyId := 0 }
      , { pat := .pRange ⟨6, 10⟩, hasGuard := false, bodyId := 1 } ]
    checkMatchExhaustive arms sty = false ∧ HasUnionType (.vInt 5) sty ∧
    evalMatch (fun _ _ => true) arms (.vInt 5) = none :=
  ⟨by decide, ⟨.intRangeTy ⟨0, 10⟩, List.Mem.head _, HasAtomType.intRange (by decide)⟩, rfl⟩
theorem neg_refutable_tagged_payload_falls_through :
    let sty : UnionTy := [.taggedVal 2 .boolTy]
    let arms : List MatchArm :=
      [{ pat := .pTagged 2 (.pBool true), hasGuard := false, bodyId := 0 }]
    checkMatchExhaustive arms sty = false ∧ HasUnionType (.vTagged 2 (.vBool false)) sty ∧
    evalMatch (fun _ _ => true) arms (.vTagged 2 (.vBool false)) = none :=
  ⟨by decide, ⟨.taggedVal 2 .boolTy, List.Mem.head _, HasAtomType.taggedVal HasAtomType.bool⟩, rfl⟩

end ZedVerify.Stage1ExhaustiveMatchTotalReturnSound
