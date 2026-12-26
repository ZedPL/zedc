/-
  CLAUDE C50/C35 Strict Interpreter Evaluation & IntervalSet Canonical Serialization Bijection
  `verify/lean/Stage1InterpStrictIsetBijectionSound.lean`
  Zero-trust Lean 4.36 formalization (pure Lean 4 core + Init, zero external imports,
  zero `sorry`/`admit`/`axiom`/`native_decide`/`partial`/`unsafe`/`opaque`/`implemented_by`):
  1. Canonical sorted non-overlapping `IntervalSet` representation (`IsCanonicalList`,
     decidable `checkCanonicalList`, bound weakening, tail closure, head-tail disjointness).
  2. C35 canonical wire-token `serializeIset` / `deserializeIset` two-sided bijection
     (`deserializeIset (serializeIset s) = some s`, `deserializeIset toks = some s → serializeIset s = toks`,
     soundness, injectivity, and negative rejections for non-canonical/malformed streams).
  3. C50 strict interpreter (`evalInterp`) vs. native stack-IR codegen (`compileExpr` + `execNative` /
     `runNative`) master lockstep simulation, exact failure-atom propagation parity, strict
     left-to-right short-circuiting across all constructs including interpolation prefixes/suffixes,
     `catchAtom` selective recovery, C50 raw-scalar composite rejection, C35 canonical round-trip,
     closure rejection, and constructive negative counterexamples.
-/

namespace ZedVerify.Stage1InterpStrictIsetBijectionSound

/-! ## Part 1: Canonical Sorted Non-Overlapping `IntervalSet` Representation -/

structure Interval where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr
def Interval.wf (iv : Interval) : Prop := iv.lo ≤ iv.hi
def Interval.contains (iv : Interval) (x : Int) : Bool := decide (iv.lo ≤ x ∧ x ≤ iv.hi)

/-- Canonical invariant with optional lower bound `prevHi`: every interval has `lo ≤ hi`,
    and consecutive intervals satisfy `prevHi + 1 < lo` (sorted, disjoint, maximally coalesced). -/
def isCanonicalAfter : Option Int → List Interval → Prop
  | _, [] => True
  | bound, iv :: rest =>
      iv.lo ≤ iv.hi ∧
      (match bound with | none => True | some prevHi => prevHi + 1 < iv.lo) ∧
      isCanonicalAfter (some iv.hi) rest
def IsCanonicalList (ivs : List Interval) : Prop := isCanonicalAfter none ivs
def checkCanonicalAfter : Option Int → List Interval → Bool
  | _, [] => true
  | bound, iv :: rest =>
      decide (iv.lo ≤ iv.hi) &&
      (match bound with | none => true | some prevHi => decide (prevHi + 1 < iv.lo)) &&
      checkCanonicalAfter (some iv.hi) rest
def checkCanonicalList (ivs : List Interval) : Bool := checkCanonicalAfter none ivs
structure IntervalSet where
  intervals : List Interval
  deriving DecidableEq, Repr
def IntervalSet.IsCanonical (s : IntervalSet) : Prop := IsCanonicalList s.intervals
def IntervalSet.checkCanonical (s : IntervalSet) : Bool := checkCanonicalList s.intervals
def IntervalSet.empty : IntervalSet := ⟨[]⟩
def IntervalSet.singleton (x : Int) : IntervalSet := ⟨[⟨x, x⟩]⟩
def memList : List Interval → Int → Bool
  | [], _ => false
  | iv :: rest, x => iv.contains x || memList rest x
def IntervalSet.mem (s : IntervalSet) (x : Int) : Bool := memList s.intervals x

/-- Theorem 1: Weakening the lower bound preserves `isCanonicalAfter`. -/
theorem isCanonicalAfter_weaken {b1 b2 : Int} {ivs : List Interval}
    (hle : b1 ≤ b2) (h : isCanonicalAfter (some b2) ivs) : isCanonicalAfter (some b1) ivs := by
  cases ivs with
  | nil => trivial
  | cons iv rest => rcases h with ⟨hwf, hgt, hrest⟩; exact ⟨hwf, by omega, hrest⟩

/-- Theorem 2: Dropping the previous bound preserves canonicality. -/
theorem isCanonicalAfter_to_none {b : Option Int} {ivs : List Interval}
    (h : isCanonicalAfter b ivs) : IsCanonicalList ivs := by
  cases ivs with
  | nil => trivial
  | cons iv rest => rcases h with ⟨hwf, _, hrest⟩; exact ⟨hwf, trivial, hrest⟩

/-- Theorem 3: The tail of any canonical interval list is canonical. -/
theorem isCanonicalList_tail {iv : Interval} {rest : List Interval}
    (h : IsCanonicalList (iv :: rest)) : IsCanonicalList rest := by
  rcases h with ⟨_, _, hrest⟩; exact isCanonicalAfter_to_none hrest

/-- Theorem 4: Every interval in a canonical list satisfies `lo ≤ hi`. -/
theorem isCanonicalAfter_all_wf {b : Option Int} {ivs : List Interval}
    (h : isCanonicalAfter b ivs) : ∀ iv ∈ ivs, iv.wf := by
  induction ivs generalizing b with
  | nil => intro iv hmem; cases hmem
  | cons hd tl ih =>
      rcases h with ⟨hwf, _, hrest⟩
      intro iv hmem
      cases hmem with
      | head => exact hwf
      | tail _ htl => exact ih hrest iv htl

/-- Theorem 5: Every element contained in `ivs` strictly exceeds `prevHi + 1`. -/
theorem isCanonicalAfter_mem_gt {prevHi : Int} {ivs : List Interval} {x : Int}
    (h : isCanonicalAfter (some prevHi) ivs) (hmem : memList ivs x = true) :
    prevHi + 1 < x := by
  induction ivs generalizing prevHi with
  | nil => simp [memList] at hmem
  | cons iv rest ih =>
      rcases h with ⟨hwf, hgt, hrest⟩
      simp only [memList, Bool.or_eq_true] at hmem
      cases hmem with
      | inl hc => simp only [Interval.contains, decide_eq_true_eq] at hc; omega
      | inr ht => have hgt2 := ih hrest ht; omega

/-- Theorem 6: In a canonical list `iv :: rest`, the head interval and tail are strictly disjoint. -/
theorem isCanonicalList_head_tail_disjoint {iv : Interval} {rest : List Interval} {x : Int}
    (h : IsCanonicalList (iv :: rest)) (hHead : iv.contains x = true) :
    memList rest x = false := by
  rcases h with ⟨_, _, hrest⟩
  cases htail : memList rest x with
  | false => rfl
  | true =>
      have hgt := isCanonicalAfter_mem_gt hrest htail
      simp only [Interval.contains, decide_eq_true_eq] at hHead
      omega

/-- Theorem 7: Decidable canonicality checker is sound and complete. -/
theorem checkCanonicalAfter_eq_true_iff (bound : Option Int) (ivs : List Interval) :
    checkCanonicalAfter bound ivs = true ↔ isCanonicalAfter bound ivs := by
  induction ivs generalizing bound with
  | nil => simp [checkCanonicalAfter, isCanonicalAfter]
  | cons iv rest ih =>
      cases bound with
      | none => simp [checkCanonicalAfter, isCanonicalAfter, ih]
      | some prevHi => simp [checkCanonicalAfter, isCanonicalAfter, ih, and_assoc]

/-- Theorem 8: Top-level `IntervalSet.checkCanonical` reflects `IntervalSet.IsCanonical`. -/
theorem checkCanonical_eq_true_iff (s : IntervalSet) : s.checkCanonical = true ↔ s.IsCanonical :=
  checkCanonicalAfter_eq_true_iff none s.intervals

/-- Theorem 9: Empty and singleton `IntervalSet` constructors are always canonical. -/
theorem empty_and_singleton_canonical (x : Int) :
    IntervalSet.empty.IsCanonical ∧ (IntervalSet.singleton x).IsCanonical :=
  ⟨trivial, ⟨Int.le_refl x, trivial, trivial⟩⟩

/-! ## Part 2: C35 Canonical `IntervalSet` Serialization Bijection -/

inductive WireTok where
  | isetOpen | isetClose | comma | rangeSep
  | intLit (n : Int)
  | badTag (code : Nat)
  deriving DecidableEq, Repr
def serializeBody : List Interval → List WireTok
  | [] => []
  | [iv] => [.intLit iv.lo, .rangeSep, .intLit iv.hi]
  | iv :: next :: rest =>
      .intLit iv.lo :: .rangeSep :: .intLit iv.hi :: .comma :: serializeBody (next :: rest)
def serializeIset (s : IntervalSet) : List WireTok :=
  .isetOpen :: serializeBody s.intervals ++ [.isetClose]
def deserializeNonEmpty : List WireTok → Option (List Interval)
  | [.intLit lo, .rangeSep, .intLit hi, .isetClose] => some [⟨lo, hi⟩]
  | .intLit lo :: .rangeSep :: .intLit hi :: .comma :: rest =>
      match deserializeNonEmpty rest with
      | some tl => some (⟨lo, hi⟩ :: tl)
      | none => none
  | _ => none
def deserializeIset : List WireTok → Option IntervalSet
  | [.isetOpen, .isetClose] => some IntervalSet.empty
  | .isetOpen :: rest =>
      match deserializeNonEmpty rest with
      | some ivs => if checkCanonicalList ivs then some ⟨ivs⟩ else none
      | none => none
  | _ => none
theorem deserializeNonEmpty_serializeBody (iv : Interval) (rest : List Interval) :
    deserializeNonEmpty (serializeBody (iv :: rest) ++ [.isetClose]) = some (iv :: rest) := by
  induction rest generalizing iv with
  | nil => rfl
  | cons next tl ih =>
      simp only [serializeBody, List.cons_append, deserializeNonEmpty]
      rw [ih next]
theorem deserializeIset_serializeIset_nonempty (iv : Interval) (rest : List Interval) :
    deserializeIset (serializeIset ⟨iv :: rest⟩) =
      if checkCanonicalList (iv :: rest) then some ⟨iv :: rest⟩ else none := by
  have hdes := deserializeNonEmpty_serializeBody iv rest
  cases rest with
  | nil =>
      simp only [serializeIset, serializeBody, List.cons_append, List.nil_append, deserializeIset]
      rw [show deserializeNonEmpty [.intLit iv.lo, .rangeSep, .intLit iv.hi, .isetClose] = some [iv] from rfl]
  | cons next tl =>
      simp only [serializeIset, serializeBody, List.cons_append, deserializeIset]
      have hstep : deserializeNonEmpty
          (.intLit iv.lo :: .rangeSep :: .intLit iv.hi :: .comma ::
            (serializeBody (next :: tl) ++ [.isetClose])) = some (iv :: next :: tl) := hdes
      rw [hstep]

/-- Theorem 10: Main C35 left-inverse bijection (`deserialize (serialize s) = some s`). -/
theorem deserializeIset_serializeIset (s : IntervalSet) (h : s.IsCanonical) :
    deserializeIset (serializeIset s) = some s := by
  cases s with
  | mk ivs =>
      cases ivs with
      | nil => rfl
      | cons iv rest =>
          rw [deserializeIset_serializeIset_nonempty]
          have hchk : checkCanonicalList (iv :: rest) = true :=
            (checkCanonicalAfter_eq_true_iff none (iv :: rest)).mpr h
          rw [hchk]; rfl
theorem deserializeIset_some_cases {toks : List WireTok} {s : IntervalSet}
    (h : deserializeIset toks = some s) :
    (toks = [.isetOpen, .isetClose] ∧ s = IntervalSet.empty) ∨
    (∃ rest ivs, toks = .isetOpen :: rest ∧ deserializeNonEmpty rest = some ivs ∧
      checkCanonicalList ivs = true ∧ s = ⟨ivs⟩) := by
  cases toks with
  | nil => simp [deserializeIset] at h
  | cons t1 rest =>
      cases t1 <;> try (simp [deserializeIset] at h)
      cases rest with
      | nil => simp [deserializeNonEmpty] at h
      | cons t2 ts =>
          cases t2 with
          | isetClose =>
              cases ts with
              | nil => simp at h; exact Or.inl ⟨rfl, h.symm⟩
              | cons _ _ => simp [deserializeNonEmpty] at h
          | isetOpen | comma | rangeSep | badTag _ =>
              simp [deserializeNonEmpty] at h
          | intLit n =>
              cases hne : deserializeNonEmpty (.intLit n :: ts) with
              | none => simp [hne] at h
              | some ivs =>
                  simp only [hne] at h
                  cases hchk : checkCanonicalList ivs with
                  | false => simp [hchk] at h
                  | true =>
                      simp [hchk] at h
                      exact Or.inr ⟨.intLit n :: ts, ivs, rfl, hne, hchk, h.symm⟩

/-- Theorem 11: Every successfully deserialized `IntervalSet` is guaranteed canonical. -/
theorem deserializeIset_sound (toks : List WireTok) (s : IntervalSet)
    (h : deserializeIset toks = some s) : s.IsCanonical := by
  rcases deserializeIset_some_cases h with ⟨_, rfl⟩ | ⟨_, ivs, _, _, hchk, rfl⟩
  · trivial
  · exact (checkCanonicalAfter_eq_true_iff none ivs).mp hchk
theorem serializeBody_deserializeNonEmpty_aux :
    ∀ (n : Nat) (ts : List WireTok) (ivs : List Interval),
      ts.length ≤ n → deserializeNonEmpty ts = some ivs →
      ivs ≠ [] ∧ serializeBody ivs ++ [.isetClose] = ts := by
  intro n
  induction n with
  | zero =>
      intro ts ivs hlen h
      cases ts with
      | nil => simp [deserializeNonEmpty] at h
      | cons _ _ => simp at hlen
  | succ k ih =>
      intro ts ivs hlen h
      rcases ts with _ | ⟨t1, _ | ⟨t2, _ | ⟨t3, _ | ⟨t4, rest⟩⟩⟩⟩
      · simp [deserializeNonEmpty] at h
      · simp [deserializeNonEmpty] at h
      · simp [deserializeNonEmpty] at h
      · simp [deserializeNonEmpty] at h
      · cases t1 <;> try (simp [deserializeNonEmpty] at h)
        cases t2 <;> try (simp [deserializeNonEmpty] at h)
        cases t3 <;> try (simp [deserializeNonEmpty] at h)
        cases t4 with
        | isetClose =>
            cases rest with
            | nil => simp [deserializeNonEmpty] at h; subst h; exact ⟨by simp, rfl⟩
            | cons _ _ => simp [deserializeNonEmpty] at h
        | comma =>
            simp only [deserializeNonEmpty] at h
            cases hrec : deserializeNonEmpty rest with
            | none => simp [hrec] at h
            | some tl =>
                simp [hrec] at h; subst h
                have hlenRest : rest.length ≤ k := by simp at hlen; omega
                have ⟨htlNe, htlEq⟩ := ih rest tl hlenRest hrec
                cases tl with
                | nil => exact absurd rfl htlNe
                | cons next tl' =>
                    refine ⟨by simp, ?_⟩
                    simp only [serializeBody, List.cons_append]; rw [htlEq]
        | isetOpen | rangeSep | intLit _ | badTag _ =>
            simp [deserializeNonEmpty] at h

/-- Theorem 12: Main C35 right-inverse bijection (`deserialize toks = some s → serialize s = toks`). -/
theorem serializeIset_deserializeIset (toks : List WireTok) (s : IntervalSet)
    (h : deserializeIset toks = some s) : serializeIset s = toks := by
  rcases deserializeIset_some_cases h with ⟨rfl, rfl⟩ | ⟨rest, ivs, rfl, hne, _, rfl⟩
  · rfl
  · have ⟨_, hser⟩ := serializeBody_deserializeNonEmpty_aux rest.length rest ivs (Nat.le_refl _) hne
    unfold serializeIset; simp only [List.cons_append]; rw [hser]

/-- Theorem 13: `serializeIset` is injective on canonical `IntervalSet`s. -/
theorem serializeIset_injective (s1 s2 : IntervalSet)
    (h1 : s1.IsCanonical) (h2 : s2.IsCanonical)
    (heq : serializeIset s1 = serializeIset s2) : s1 = s2 := by
  have d1 := deserializeIset_serializeIset s1 h1
  have d2 := deserializeIset_serializeIset s2 h2
  rw [heq] at d1; rw [d1] at d2; injection d2

/-- Theorem 14: `deserializeIset` is injective on valid wire token streams. -/
theorem deserializeIset_injective (t1 t2 : List WireTok) (s : IntervalSet)
    (h1 : deserializeIset t1 = some s) (h2 : deserializeIset t2 = some s) : t1 = t2 := by
  rw [← serializeIset_deserializeIset t1 s h1, ← serializeIset_deserializeIset t2 s h2]

/-- Theorem 15: Any non-canonical `IntervalSet` is rejected by `deserializeIset`. -/
theorem deserializeIset_rejects_noncanonical (s : IntervalSet) (h : ¬ s.IsCanonical) :
    deserializeIset (serializeIset s) = none := by
  cases s with
  | mk ivs =>
      cases ivs with
      | nil => exact absurd trivial h
      | cons iv rest =>
          rw [deserializeIset_serializeIset_nonempty]
          have hchkFalse : checkCanonicalList (iv :: rest) = false := by
            cases hc : checkCanonicalList (iv :: rest) with
            | false => rfl
            | true => exact absurd ((checkCanonicalAfter_eq_true_iff none (iv :: rest)).mp hc) h
          rw [hchkFalse]; rfl

/-- Theorem 16 (Negative): Inverted interval `[5, 2]` is non-canonical and rejected. -/
theorem neg_reject_inverted_interval :
    let s : IntervalSet := ⟨[⟨5, 2⟩]⟩
    ¬ s.IsCanonical ∧ deserializeIset (serializeIset s) = none := by
  refine ⟨?_, rfl⟩
  intro h; dsimp only [IntervalSet.IsCanonical, IsCanonicalList, isCanonicalAfter] at h; omega

/-- Theorem 17 (Negative): Overlapping intervals `[1, 5], [4, 8]` are rejected. -/
theorem neg_reject_overlapping_intervals :
    let s : IntervalSet := ⟨[⟨1, 5⟩, ⟨4, 8⟩]⟩
    ¬ s.IsCanonical ∧ deserializeIset (serializeIset s) = none := by
  refine ⟨?_, rfl⟩
  intro h; dsimp only [IntervalSet.IsCanonical, IsCanonicalList, isCanonicalAfter] at h; omega

/-- Theorem 18 (Negative): Unsorted intervals `[10, 12], [1, 3]` are rejected. -/
theorem neg_reject_unsorted_intervals :
    let s : IntervalSet := ⟨[⟨10, 12⟩, ⟨1, 3⟩]⟩
    ¬ s.IsCanonical ∧ deserializeIset (serializeIset s) = none := by
  refine ⟨?_, rfl⟩
  intro h; dsimp only [IntervalSet.IsCanonical, IsCanonicalList, isCanonicalAfter] at h; omega

/-- Theorem 19 (Negative): Adjacent uncoalesced intervals `[1, 3], [4, 6]` are rejected. -/
theorem neg_reject_adjacent_uncoalesced :
    let s : IntervalSet := ⟨[⟨1, 3⟩, ⟨4, 6⟩]⟩
    ¬ s.IsCanonical ∧ deserializeIset (serializeIset s) = none := by
  refine ⟨?_, rfl⟩
  intro h; dsimp only [IntervalSet.IsCanonical, IsCanonicalList, isCanonicalAfter] at h; omega

/-- Theorem 20 (Negative): Truncated wire streams, trailing garbage, and corrupt tags are rejected. -/
theorem neg_reject_malformed_wire_streams :
    deserializeIset [.isetOpen, .intLit 1, .rangeSep, .intLit 3] = none ∧
    deserializeIset [.isetOpen, .intLit 1, .rangeSep, .intLit 3, .isetClose, .comma] = none ∧
    deserializeIset [.isetOpen, .badTag 99, .isetClose] = none :=
  ⟨rfl, rfl, rfl⟩

/-! ## Part 3: C50 Strict Interpreter vs. Native Codegen & Failure-Atom Propagation -/

abbrev AtomId := Nat
inductive ScalarVal where
  | vInt (n : Int) | vBool (b : Bool) | vStr (s : String) | vF64Bits (bits : UInt64) | vUnit
  deriving DecidableEq, Repr
inductive InterpChunk where
  | scalarChunk (sv : ScalarVal) | isetWireChunk (toks : List WireTok)
  deriving DecidableEq, Repr
inductive Val where
  | scalar (sv : ScalarVal)
  | iset (s : IntervalSet)
  | closure (fnId : Nat)
  | interpOut (chunks : List InterpChunk)
  | wireOut (toks : List WireTok)
  deriving DecidableEq, Repr
inductive InterpHoleMode where
  | rawScalar | c35Serialize
  deriving DecidableEq, Repr
inductive StrictErr where
  | unboundVar | typeMismatch | nonCanonicalIset | nonSerializableClosure | stackUnderflow
  deriving DecidableEq, Repr
inductive StrictRes (α : Type) where
  | ok (v : α) | failAtom (atom : AtomId) | staticErr (err : StrictErr)
  deriving DecidableEq, Repr
def formatInterpHole (mode : InterpHoleMode) (v : Val) : StrictRes InterpChunk :=
  match mode, v with
  | .rawScalar, .scalar sv => .ok (.scalarChunk sv)
  | .rawScalar, _ => .staticErr .typeMismatch
  | .c35Serialize, .scalar sv => .ok (.scalarChunk sv)
  | .c35Serialize, .iset s =>
      if s.checkCanonical then .ok (.isetWireChunk (serializeIset s))
      else .staticErr .nonCanonicalIset
  | .c35Serialize, .closure _ => .staticErr .nonSerializableClosure
  | .c35Serialize, _ => .staticErr .typeMismatch
inductive Expr where
  | lit (v : Val)
  | var (idx : Nat)
  | raiseAtom (atom : AtomId)
  | addInt (a b : Expr)
  | isetContains (sExpr xExpr : Expr)
  | serializeIsetExpr (e : Expr)
  | interp (parts : List (InterpHoleMode × Expr))
  | catchAtom (body : Expr) (target : AtomId) (handler : Expr)
  | seq (e1 e2 : Expr)
def lookupEnv : List Val → Nat → StrictRes Val
  | [], _ => .staticErr .unboundVar
  | v :: _, 0 => .ok v
  | _ :: rest, n + 1 => lookupEnv rest n

-- Strict Stage 1 tree-walking interpreter with left-to-right failure-atom propagation.
mutual
  def evalInterp (env : List Val) : Expr → StrictRes Val
    | .lit v => .ok v
    | .var idx => lookupEnv env idx
    | .raiseAtom a => .failAtom a
    | .addInt a b =>
        match evalInterp env a with
        | .failAtom atom => .failAtom atom
        | .staticErr err => .staticErr err
        | .ok va =>
            match evalInterp env b with
            | .failAtom atom => .failAtom atom
            | .staticErr err => .staticErr err
            | .ok vb =>
                match va, vb with
                | .scalar (.vInt x), .scalar (.vInt y) => .ok (.scalar (.vInt (x + y)))
                | _, _ => .staticErr .typeMismatch
    | .isetContains sExpr xExpr =>
        match evalInterp env sExpr with
        | .failAtom atom => .failAtom atom
        | .staticErr err => .staticErr err
        | .ok vs =>
            match evalInterp env xExpr with
            | .failAtom atom => .failAtom atom
            | .staticErr err => .staticErr err
            | .ok vx =>
                match vs, vx with
                | .iset s, .scalar (.vInt x) =>
                    if s.checkCanonical then .ok (.scalar (.vBool (s.mem x)))
                    else .staticErr .nonCanonicalIset
                | _, _ => .staticErr .typeMismatch
    | .serializeIsetExpr e =>
        match evalInterp env e with
        | .failAtom atom => .failAtom atom
        | .staticErr err => .staticErr err
        | .ok (.iset s) =>
            if s.checkCanonical then .ok (.wireOut (serializeIset s))
            else .staticErr .nonCanonicalIset
        | .ok (.closure _) => .staticErr .nonSerializableClosure
        | .ok _ => .staticErr .typeMismatch
    | .interp parts =>
        match evalInterpParts env parts with
        | .ok chunks => .ok (.interpOut chunks)
        | .failAtom atom => .failAtom atom
        | .staticErr err => .staticErr err
    | .catchAtom body target handler =>
        match evalInterp env body with
        | .ok v => .ok v
        | .staticErr err => .staticErr err
        | .failAtom a => if a == target then evalInterp env handler else .failAtom a
    | .seq e1 e2 =>
        match evalInterp env e1 with
        | .failAtom atom => .failAtom atom
        | .staticErr err => .staticErr err
        | .ok _ => evalInterp env e2
  def evalInterpParts (env : List Val) : List (InterpHoleMode × Expr) → StrictRes (List InterpChunk)
    | [] => .ok []
    | (mode, e) :: rest =>
        match evalInterp env e with
        | .failAtom atom => .failAtom atom
        | .staticErr err => .staticErr err
        | .ok v =>
            match formatInterpHole mode v with
            | .failAtom atom => .failAtom atom
            | .staticErr err => .staticErr err
            | .ok ch =>
                match evalInterpParts env rest with
                | .failAtom atom => .failAtom atom
                | .staticErr err => .staticErr err
                | .ok tailChunks => .ok (ch :: tailChunks)
end

inductive NativeInst where
  | pushVal (v : Val) | loadVar (idx : Nat) | emitFail (atom : AtomId)
  | opAddInt | opIsetContains | opSerializeIset | interpInit
  | interpAppend (mode : InterpHoleMode) | popDiscard
  | tryCatch (bodyCode : List NativeInst) (target : AtomId) (handlerCode : List NativeInst)

-- Stage 1 native codegen compiler (`compileExpr`).
mutual
  def compileExpr : Expr → List NativeInst
    | .lit v => [.pushVal v]
    | .var idx => [.loadVar idx]
    | .raiseAtom a => [.emitFail a]
    | .addInt a b => compileExpr a ++ compileExpr b ++ [.opAddInt]
    | .isetContains sExpr xExpr => compileExpr sExpr ++ compileExpr xExpr ++ [.opIsetContains]
    | .serializeIsetExpr e => compileExpr e ++ [.opSerializeIset]
    | .interp parts => .interpInit :: compileInterpParts parts
    | .catchAtom body target handler => [.tryCatch (compileExpr body) target (compileExpr handler)]
    | .seq e1 e2 => compileExpr e1 ++ [.popDiscard] ++ compileExpr e2
  def compileInterpParts : List (InterpHoleMode × Expr) → List NativeInst
    | [] => []
    | (mode, e) :: rest => compileExpr e ++ [.interpAppend mode] ++ compileInterpParts rest
end

def execNative (env : List Val) : List NativeInst → List Val → StrictRes (List Val)
  | [], stk => .ok stk
  | .pushVal v :: rest, stk => execNative env rest (v :: stk)
  | .loadVar idx :: rest, stk =>
      match lookupEnv env idx with
      | .ok v => execNative env rest (v :: stk)
      | .failAtom a => .failAtom a
      | .staticErr err => .staticErr err
  | .emitFail a :: _, _ => .failAtom a
  | .opAddInt :: rest, vb :: va :: stk =>
      match va, vb with
      | .scalar (.vInt x), .scalar (.vInt y) => execNative env rest (.scalar (.vInt (x + y)) :: stk)
      | _, _ => .staticErr .typeMismatch
  | .opAddInt :: _, _ => .staticErr .stackUnderflow
  | .opIsetContains :: rest, vx :: vs :: stk =>
      match vs, vx with
      | .iset s, .scalar (.vInt x) =>
          if s.checkCanonical then execNative env rest (.scalar (.vBool (s.mem x)) :: stk)
          else .staticErr .nonCanonicalIset
      | _, _ => .staticErr .typeMismatch
  | .opIsetContains :: _, _ => .staticErr .stackUnderflow
  | .opSerializeIset :: rest, v :: stk =>
      match v with
      | .iset s =>
          if s.checkCanonical then execNative env rest (.wireOut (serializeIset s) :: stk)
          else .staticErr .nonCanonicalIset
      | .closure _ => .staticErr .nonSerializableClosure
      | _ => .staticErr .typeMismatch
  | .opSerializeIset :: _, [] => .staticErr .stackUnderflow
  | .interpInit :: rest, stk => execNative env rest (.interpOut [] :: stk)
  | .interpAppend mode :: rest, v :: .interpOut acc :: stk =>
      match formatInterpHole mode v with
      | .ok ch => execNative env rest (.interpOut (acc ++ [ch]) :: stk)
      | .failAtom a => .failAtom a
      | .staticErr err => .staticErr err
  | .interpAppend _ :: _, _ => .staticErr .stackUnderflow
  | .popDiscard :: rest, _ :: stk => execNative env rest stk
  | .popDiscard :: _, [] => .staticErr .stackUnderflow
  | .tryCatch bodyCode target handlerCode :: rest, stk =>
      match execNative env bodyCode stk with
      | .ok stk' => execNative env rest stk'
      | .staticErr err => .staticErr err
      | .failAtom a =>
          if a == target then
            match execNative env handlerCode stk with
            | .ok stk'' => execNative env rest stk''
            | .failAtom a2 => .failAtom a2
            | .staticErr err2 => .staticErr err2
          else .failAtom a
def runNative (env : List Val) (e : Expr) : StrictRes Val :=
  match execNative env (compileExpr e) [] with
  | .ok [v] => .ok v
  | .ok _ => .staticErr .stackUnderflow
  | .failAtom a => .failAtom a
  | .staticErr err => .staticErr err

-- Master lockstep simulation theorem for `compileExpr` and `compileInterpParts`.
mutual
  /-- Theorem 21: Master lockstep simulation for `compileExpr` under arbitrary stack & continuation. -/
  theorem compileExpr_exec_sound (env : List Val) (e : Expr)
      (stk : List Val) (k : List NativeInst) :
      execNative env (compileExpr e ++ k) stk =
        match evalInterp env e with
        | .ok v => execNative env k (v :: stk)
        | .failAtom a => .failAtom a
        | .staticErr err => .staticErr err := by
    cases e with
    | lit v => simp [compileExpr, evalInterp, execNative]
    | var idx =>
        simp only [compileExpr, List.cons_append, List.nil_append, evalInterp, execNative]
    | raiseAtom a => simp [compileExpr, evalInterp, execNative]
    | addInt a b =>
        simp only [compileExpr, List.append_assoc, List.cons_append, List.nil_append, evalInterp]
        rw [compileExpr_exec_sound env a stk (compileExpr b ++ .opAddInt :: k)]
        cases evalInterp env a with
        | failAtom _ => rfl
        | staticErr _ => rfl
        | ok va =>
            dsimp only
            rw [compileExpr_exec_sound env b (va :: stk) (.opAddInt :: k)]
            cases evalInterp env b with
            | failAtom _ => rfl
            | staticErr _ => rfl
            | ok vb =>
                cases va <;> cases vb <;> simp [execNative]
                rename_i sva svb
                cases sva <;> cases svb <;> simp [execNative]
    | isetContains sExpr xExpr =>
        simp only [compileExpr, List.append_assoc, List.cons_append, List.nil_append, evalInterp]
        rw [compileExpr_exec_sound env sExpr stk (compileExpr xExpr ++ .opIsetContains :: k)]
        cases evalInterp env sExpr with
        | failAtom _ => rfl
        | staticErr _ => rfl
        | ok vs =>
            dsimp only
            rw [compileExpr_exec_sound env xExpr (vs :: stk) (.opIsetContains :: k)]
            cases evalInterp env xExpr with
            | failAtom _ => rfl
            | staticErr _ => rfl
            | ok vx =>
                cases vs <;> cases vx <;> simp [execNative]
                rename_i s svx
                cases svx <;> simp [execNative]
                cases s.checkCanonical <;> simp
    | serializeIsetExpr inner =>
        simp only [compileExpr, List.append_assoc, List.cons_append, List.nil_append, evalInterp]
        rw [compileExpr_exec_sound env inner stk (.opSerializeIset :: k)]
        cases evalInterp env inner with
        | failAtom _ => rfl
        | staticErr _ => rfl
        | ok v =>
            cases v <;> simp [execNative]
            rename_i s
            cases s.checkCanonical <;> simp
    | interp parts =>
        simp only [compileExpr, List.cons_append, evalInterp, execNative]
        have hp := compileInterpParts_exec_sound env parts [] stk k
        simp only [List.nil_append] at hp
        rw [hp]
        cases evalInterpParts env parts <;> rfl
    | catchAtom body target handler =>
        simp only [compileExpr, List.cons_append, List.nil_append, evalInterp, execNative]
        have hbody := compileExpr_exec_sound env body stk []
        simp only [List.append_nil, execNative] at hbody
        rw [hbody]
        cases evalInterp env body with
        | ok _ => rfl
        | staticErr _ => rfl
        | failAtom a =>
            cases hEq : (a == target) with
            | false => simp [hEq]
            | true =>
                simp only [hEq, ↓reduceIte]
                have hh := compileExpr_exec_sound env handler stk []
                simp only [List.append_nil, execNative] at hh
                rw [hh]
                cases evalInterp env handler <;> rfl
    | seq e1 e2 =>
        simp only [compileExpr, List.append_assoc, List.cons_append, List.nil_append, evalInterp]
        rw [compileExpr_exec_sound env e1 stk (.popDiscard :: (compileExpr e2 ++ k))]
        cases evalInterp env e1 with
        | failAtom _ => rfl
        | staticErr _ => rfl
        | ok _ =>
            simp only [execNative]
            rw [compileExpr_exec_sound env e2 stk k]
  /-- Theorem 22: Lockstep simulation for C50/C35 interpolation part lists. -/
  theorem compileInterpParts_exec_sound (env : List Val)
      (parts : List (InterpHoleMode × Expr))
      (acc : List InterpChunk) (stk : List Val) (k : List NativeInst) :
      execNative env (compileInterpParts parts ++ k) (.interpOut acc :: stk) =
        match evalInterpParts env parts with
        | .ok chunks => execNative env k (.interpOut (acc ++ chunks) :: stk)
        | .failAtom a => .failAtom a
        | .staticErr err => .staticErr err := by
    cases parts with
    | nil => simp [compileInterpParts, evalInterpParts]
    | cons hd rest =>
        cases hd with
        | mk mode e =>
            simp only [compileInterpParts, List.append_assoc, List.cons_append, List.nil_append, evalInterpParts]
            rw [compileExpr_exec_sound env e (.interpOut acc :: stk)
                (.interpAppend mode :: (compileInterpParts rest ++ k))]
            cases evalInterp env e with
            | failAtom _ => rfl
            | staticErr _ => rfl
            | ok v =>
                simp only [execNative]
                cases formatInterpHole mode v with
                | failAtom _ => rfl
                | staticErr _ => rfl
                | ok ch =>
                    dsimp only
                    rw [compileInterpParts_exec_sound env rest (acc ++ [ch]) stk k]
                    cases evalInterpParts env rest with
                    | failAtom _ => rfl
                    | staticErr _ => rfl
                    | ok _ => simp [List.append_assoc]
end

/-- Theorem 23: Top-level exact semantic equivalence between strict interpreter and native codegen. -/
theorem runNative_eq_evalInterp (env : List Val) (e : Expr) :
    runNative env e = evalInterp env e := by
  unfold runNative
  have h := compileExpr_exec_sound env e [] []
  simp only [List.append_nil, execNative] at h
  rw [h]
  cases evalInterp env e <;> rfl

/-- Theorem 24: Exact failure-atom propagation parity between strict interpreter and native codegen. -/
theorem failure_atom_propagation_parity (env : List Val) (e : Expr) (a : AtomId) :
    evalInterp env e = .failAtom a ↔ runNative env e = .failAtom a := by
  rw [runNative_eq_evalInterp]

/-- Theorem 25: Exact static-error parity between strict interpreter and native codegen. -/
theorem static_err_parity (env : List Val) (e : Expr) (err : StrictErr) :
    evalInterp env e = .staticErr err ↔ runNative env e = .staticErr err := by
  rw [runNative_eq_evalInterp]

/-- Theorem 26: Strict left-to-right short-circuiting of failure atoms in `seq` (both engines). -/
theorem seq_left_failure_short_circuit (env : List Val) (e1 e2 : Expr) (a : AtomId)
    (h1 : evalInterp env e1 = .failAtom a) :
    evalInterp env (.seq e1 e2) = .failAtom a ∧ runNative env (.seq e1 e2) = .failAtom a := by
  have hev : evalInterp env (.seq e1 e2) = .failAtom a := by simp [evalInterp, h1]
  exact ⟨hev, by rw [runNative_eq_evalInterp]; exact hev⟩

/-- Theorem 27: Strict left-to-right short-circuiting of failure atoms in `addInt` (both engines). -/
theorem addInt_left_failure_short_circuit (env : List Val) (e1 e2 : Expr) (a : AtomId)
    (h1 : evalInterp env e1 = .failAtom a) :
    evalInterp env (.addInt e1 e2) = .failAtom a ∧ runNative env (.addInt e1 e2) = .failAtom a := by
  have hev : evalInterp env (.addInt e1 e2) = .failAtom a := by simp [evalInterp, h1]
  exact ⟨hev, by rw [runNative_eq_evalInterp]; exact hev⟩

/-- Theorem 28: Strict left-to-right short-circuiting in `isetContains` (both engines). -/
theorem isetContains_left_failure_short_circuit (env : List Val) (sExpr xExpr : Expr) (a : AtomId)
    (h1 : evalInterp env sExpr = .failAtom a) :
    evalInterp env (.isetContains sExpr xExpr) = .failAtom a ∧
    runNative env (.isetContains sExpr xExpr) = .failAtom a := by
  have hev : evalInterp env (.isetContains sExpr xExpr) = .failAtom a := by simp [evalInterp, h1]
  exact ⟨hev, by rw [runNative_eq_evalInterp]; exact hev⟩
theorem evalInterpParts_append_ok (env : List Val)
    (p1 p2 : List (InterpHoleMode × Expr)) (ch1 : List InterpChunk)
    (h1 : evalInterpParts env p1 = .ok ch1) :
    evalInterpParts env (p1 ++ p2) =
      match evalInterpParts env p2 with
      | .ok ch2 => .ok (ch1 ++ ch2)
      | .failAtom a => .failAtom a
      | .staticErr err => .staticErr err := by
  induction p1 generalizing ch1 with
  | nil =>
      simp [evalInterpParts] at h1; subst h1
      simp only [List.nil_append]; cases evalInterpParts env p2 <;> simp
  | cons hd tl ih =>
      cases hd with
      | mk mode e =>
          simp only [List.cons_append, evalInterpParts] at h1 ⊢
          cases he : evalInterp env e with
          | failAtom _ => simp [he] at h1
          | staticErr _ => simp [he] at h1
          | ok v =>
              simp only [he] at h1 ⊢
              cases hf : formatInterpHole mode v with
              | failAtom _ => simp [hf] at h1
              | staticErr _ => simp [hf] at h1
              | ok ch =>
                  simp only [hf] at h1 ⊢
                  cases htl : evalInterpParts env tl with
                  | failAtom _ => simp [htl] at h1
                  | staticErr _ => simp [htl] at h1
                  | ok tailCh =>
                      simp [htl] at h1; subst h1
                      rw [ih tailCh htl]; cases evalInterpParts env p2 <;> simp

/-- Theorem 29: Interpolation first-failure precedence across arbitrary prefixes & suffixes. -/
theorem interp_first_failure_precedence (env : List Val)
    (pre suf : List (InterpHoleMode × Expr)) (chPre : List InterpChunk)
    (mode : InterpHoleMode) (eFail : Expr) (a : AtomId)
    (hPre : evalInterpParts env pre = .ok chPre) (hFail : evalInterp env eFail = .failAtom a) :
    evalInterp env (.interp (pre ++ (mode, eFail) :: suf)) = .failAtom a ∧
    runNative env (.interp (pre ++ (mode, eFail) :: suf)) = .failAtom a := by
  have hp : evalInterpParts env (pre ++ (mode, eFail) :: suf) = .failAtom a := by
    rw [evalInterpParts_append_ok env pre ((mode, eFail) :: suf) chPre hPre]
    simp [evalInterpParts, hFail]
  have hev : evalInterp env (.interp (pre ++ (mode, eFail) :: suf)) = .failAtom a := by
    simp [evalInterp, hp]
  exact ⟨hev, by rw [runNative_eq_evalInterp]; exact hev⟩

/-- Theorem 30: `catchAtom` propagates any non-matching failure atom identically in both engines. -/
theorem catchAtom_propagates_other_atom (env : List Val) (body handler : Expr)
    (a target : AtomId) (hBody : evalInterp env body = .failAtom a) (hne : a ≠ target) :
    evalInterp env (.catchAtom body target handler) = .failAtom a ∧
    runNative env (.catchAtom body target handler) = .failAtom a := by
  have hbeq : (a == target) = false := beq_false_of_ne hne
  have hev : evalInterp env (.catchAtom body target handler) = .failAtom a := by
    simp [evalInterp, hBody, hbeq]
  exact ⟨hev, by rw [runNative_eq_evalInterp]; exact hev⟩

/-- Theorem 31: `catchAtom` recovers matching failure atoms identically in both engines. -/
theorem catchAtom_handles_target_atom (env : List Val) (body handler : Expr) (target : AtomId)
    (hBody : evalInterp env body = .failAtom target) :
    evalInterp env (.catchAtom body target handler) = evalInterp env handler ∧
    runNative env (.catchAtom body target handler) = runNative env handler := by
  have hev : evalInterp env (.catchAtom body target handler) = evalInterp env handler := by
    simp [evalInterp, hBody]
  exact ⟨hev, by rw [runNative_eq_evalInterp, runNative_eq_evalInterp]; exact hev⟩

/-- Theorem 32: C50 strictness — raw scalar interpolation rejects `IntervalSet` in both engines. -/
theorem c50_rawScalar_rejects_iset_both (env : List Val) (s : IntervalSet) :
    evalInterp env (.interp [(.rawScalar, .lit (.iset s))]) = .staticErr .typeMismatch ∧
    runNative env (.interp [(.rawScalar, .lit (.iset s))]) = .staticErr .typeMismatch := by
  have hev : evalInterp env (.interp [(.rawScalar, .lit (.iset s))]) = .staticErr .typeMismatch := by
    simp [evalInterp, evalInterpParts, formatInterpHole]
  exact ⟨hev, by rw [runNative_eq_evalInterp]; exact hev⟩

/-- Theorem 33: C35 routing — `serializeIsetExpr` succeeds on canonical `IntervalSet` in both
    engines, and its emitted wire stream deserializes back to `some s`. -/
theorem c50_c35Serialize_canonical_roundtrip_both (env : List Val) (s : IntervalSet)
    (hCan : s.IsCanonical) :
    evalInterp env (.serializeIsetExpr (.lit (.iset s))) = .ok (.wireOut (serializeIset s)) ∧
    runNative env (.serializeIsetExpr (.lit (.iset s))) = .ok (.wireOut (serializeIset s)) ∧
    deserializeIset (serializeIset s) = some s := by
  have hchk : s.checkCanonical = true := (checkCanonical_eq_true_iff s).mpr hCan
  have hev : evalInterp env (.serializeIsetExpr (.lit (.iset s))) = .ok (.wireOut (serializeIset s)) := by
    simp [evalInterp, hchk]
  exact ⟨hev, by rw [runNative_eq_evalInterp]; exact hev, deserializeIset_serializeIset s hCan⟩

/-- Theorem 34: C35 routing rejects non-serializable closures in both engines. -/
theorem c50_c35Serialize_rejects_closure_both (env : List Val) (fnId : Nat) :
    evalInterp env (.interp [(.c35Serialize, .lit (.closure fnId))]) = .staticErr .nonSerializableClosure ∧
    runNative env (.interp [(.c35Serialize, .lit (.closure fnId))]) = .staticErr .nonSerializableClosure := by
  have hev : evalInterp env (.interp [(.c35Serialize, .lit (.closure fnId))]) =
      .staticErr .nonSerializableClosure := by
    simp [evalInterp, evalInterpParts, formatInterpHole]
  exact ⟨hev, by rw [runNative_eq_evalInterp]; exact hev⟩

/-- Theorem 35 (Negative): Failure-atom propagation is strictly order-sensitive (non-commutative). -/
theorem neg_failure_atom_order_noncommutative :
    let eLR := Expr.addInt (.raiseAtom 7) (.raiseAtom 42)
    let eRL := Expr.addInt (.raiseAtom 42) (.raiseAtom 7)
    evalInterp [] eLR = .failAtom 7 ∧ runNative [] eLR = .failAtom 7 ∧
    evalInterp [] eRL = .failAtom 42 ∧ runNative [] eRL = .failAtom 42 ∧
    evalInterp [] eLR ≠ evalInterp [] eRL := by
  refine ⟨rfl, ?_, rfl, ?_, ?_⟩
  · rw [runNative_eq_evalInterp]; rfl
  · rw [runNative_eq_evalInterp]; rfl
  · intro h; cases h

/-- Theorem 36 (Negative): An earlier failure atom is NOT masked by a later C50 type error. -/
theorem neg_earlier_failure_masks_later_type_error :
    let e := Expr.interp [
      (.rawScalar, .lit (.scalar (.vInt 10))),
      (.rawScalar, .raiseAtom 13),
      (.rawScalar, .lit (.iset (IntervalSet.singleton 5)))
    ]
    evalInterp [] e = .failAtom 13 ∧ runNative [] e = .failAtom 13 := by
  refine ⟨rfl, ?_⟩; rw [runNative_eq_evalInterp]; rfl

/-- Theorem 37 (Negative): Catching target atom `9` does NOT suppress failure atom `7`. -/
theorem neg_catchAtom_wrong_target_propagates :
    let e := Expr.catchAtom (.raiseAtom 7) 9 (.lit (.scalar (.vInt 0)))
    evalInterp [] e = .failAtom 7 ∧ runNative [] e = .failAtom 7 := by
  refine ⟨rfl, ?_⟩; rw [runNative_eq_evalInterp]; rfl

end ZedVerify.Stage1InterpStrictIsetBijectionSound
