/-
  Wave 44 — Stage 1 S38 Nested Binding Or-Pattern Lowering Soundness Proofs
  (`CLAUDE_AUDIT` S38: `zed/selfhost/stage1_driver/lower_pat.zed:468`).
  Formalizes checked field/set runtime semantics (`Val`, `FieldReadFault`, `evalPath`),
  nested pattern matching (`Pat`, `evalPat`), per-alternative SSA block-parameter join
  lowering (`lowerPatJoin`), fail-closed shape rejection (`lowerPatFailClosed`), and
  buggy `alts[0]` lowering (`lowerPatBuggyFirstAlt`) with soundness & negative controls.
-/

namespace ZedVerify.Stage1S38NestedOrPatternBindSound

abbrev VarId := Nat
abbrev TagId := Nat
abbrev FieldIdx := Nat

/-- Runtime values: integers, tagged unions/records/tuples, and finite integer sets. -/
inductive Val where
  | int (n : Int) | tagged (tag : TagId) (fields : List Val) | setVal (elems : List Int)

/-- Explicit runtime faults for invalid field projections or violated `in Set(..)` guards. -/
inductive FieldReadFault where
  | tagMismatch (expected actual : TagId) | fieldOob (idx len : Nat)
  | nonTaggedRead | setMembershipFail
  deriving Repr, BEq, DecidableEq

inductive ReadRes (α : Type) where
  | ok (a : α) | fault (f : FieldReadFault)
  deriving Repr, BEq

def safeFieldRead (v : Val) (expectedTag : TagId) (idx : FieldIdx) : ReadRes Val :=
  match v with
  | .tagged t fs =>
      if t == expectedTag then
        match fs[idx]? with | some fv => .ok fv | none => .fault (.fieldOob idx fs.length)
      else .fault (.tagMismatch expectedTag t)
  | _ => .fault .nonTaggedRead

def inSetCheck (allowed : List Int) (v : Val) : ReadRes Val :=
  match v with
  | .int n => if allowed.contains n then .ok (.int n) else .fault .setMembershipFail
  | _ => .fault .setMembershipFail

/-- Nested pattern AST with `x in Set(..)`, tagged constructors, and `#or(alts)`. -/
inductive Pat where
  | wild | var (v : VarId) | inSet (v : VarId) (allowed : List Int)
  | ctor (tag : TagId) (arity : Nat) (subpats : List (FieldIdx × Pat))
  | orPat (alts : List Pat)

abbrev Env := List (VarId × Val)

def envLookup : Env → VarId → Option Val
  | [], _ => none
  | (k, val) :: rest, v => if k == v then some val else envLookup rest v

mutual
  /-- Reference big-step pattern matching semantics (left-to-right first-match `#or`). -/
  def evalPat : Pat → Val → Option Env
    | .wild, _ => some []
    | .var v, val => some [(v, val)]
    | .inSet v allowed, .int n => if allowed.contains n then some [(v, .int n)] else none
    | .inSet _ _, _ => none
    | .ctor tag arity subs, .tagged t fs =>
        if t == tag && fs.length == arity then evalSubpats fs subs else none
    | .ctor _ _ _, _ => none
    | .orPat alts, val => evalOrAlts alts val

  def evalSubpats (fs : List Val) : List (FieldIdx × Pat) → Option Env
    | [] => some []
    | (idx, sp) :: rest =>
        match fs[idx]? with
        | none => none
        | some fv =>
            match evalPat sp fv, evalSubpats fs rest with
            | some e1, some e2 => some (e1 ++ e2) | _, _ => none

  def evalOrAlts : List Pat → Val → Option Env
    | [], _ => none
    | a :: rest, val => match evalPat a val with | some env => some env | none => evalOrAlts rest val
end

inductive AccessStep where
  | field (expectedTag : TagId) (idx : FieldIdx) | checkInSet (allowed : List Int)
  deriving Repr, BEq, DecidableEq

abbrev AccessPath := List AccessStep

def evalPath (v : Val) : AccessPath → ReadRes Val
  | [] => .ok v
  | .field tag idx :: rest =>
      match safeFieldRead v tag idx with | .ok fv => evalPath fv rest | .fault f => .fault f
  | .checkInSet allowed :: rest =>
      match inSetCheck allowed v with | .ok iv => evalPath iv rest | .fault f => .fault f

def evalBlockArgs (scrut : Val) : List (VarId × AccessPath) → ReadRes Env
  | [] => .ok []
  | (v, path) :: rest =>
      match evalPath scrut path with
      | .fault f => .fault f
      | .ok val =>
          match evalBlockArgs scrut rest with
          | .fault f => .fault f | .ok env => .ok ((v, val) :: env)

/-- Target SSA CFG with per-alternative branch dispatch and block-parameter joins. -/
inductive SsaJoinProg where
  | branchFail
  | jumpJoin (blockArgs : List (VarId × AccessPath))
  | brTagArity (path : AccessPath) (tag : TagId) (arity : Nat) (thenBr elseBr : SsaJoinProg)
  | brInSet (path : AccessPath) (allowed : List Int) (thenBr elseBr : SsaJoinProg)

inductive SsaResult where
  | matched (env : Env) | noMatch | fault (f : FieldReadFault)

def evalSsaJoin (scrut : Val) : SsaJoinProg → SsaResult
  | .branchFail => .noMatch
  | .jumpJoin args =>
      match evalBlockArgs scrut args with | .ok env => .matched env | .fault f => .fault f
  | .brTagArity path tag arity thenBr elseBr =>
      match evalPath scrut path with
      | .fault f => .fault f
      | .ok (.tagged t fs) =>
          if t == tag && fs.length == arity then evalSsaJoin scrut thenBr else evalSsaJoin scrut elseBr
      | .ok _ => evalSsaJoin scrut elseBr
  | .brInSet path allowed thenBr elseBr =>
      match evalPath scrut path with
      | .fault f => .fault f
      | .ok (.int n) =>
          if allowed.contains n then evalSsaJoin scrut thenBr else evalSsaJoin scrut elseBr
      | .ok _ => evalSsaJoin scrut elseBr

/-! ### 1. Sound S38 Lowering: Per-Alternative Dispatch & SSA Block-Parameter Joins -/
mutual
  def lowerPatK (path : AccessPath) (p : Pat) (acc : List (VarId × AccessPath))
      (k : List (VarId × AccessPath) → SsaJoinProg) (onFail : SsaJoinProg) : SsaJoinProg :=
    match p with
    | .wild => k acc
    | .var v => k (acc ++ [(v, path)])
    | .inSet v allowed => .brInSet path allowed (k (acc ++ [(v, path ++ [.checkInSet allowed])])) onFail
    | .ctor tag arity subs => .brTagArity path tag arity (lowerSubsK path tag arity subs acc k onFail) onFail
    | .orPat alts => lowerOrK path alts acc k onFail

  def lowerSubsK (path : AccessPath) (tag : TagId) (arity : Nat)
      (subs : List (FieldIdx × Pat)) (acc : List (VarId × AccessPath))
      (k : List (VarId × AccessPath) → SsaJoinProg) (onFail : SsaJoinProg) : SsaJoinProg :=
    match subs with
    | [] => k acc
    | (idx, sp) :: rest =>
        if idx < arity then
          lowerPatK (path ++ [.field tag idx]) sp acc
            (fun acc' => lowerSubsK path tag arity rest acc' k onFail) onFail
        else onFail

  def lowerOrK (path : AccessPath) (alts : List Pat) (acc : List (VarId × AccessPath))
      (k : List (VarId × AccessPath) → SsaJoinProg) (onFail : SsaJoinProg) : SsaJoinProg :=
    match alts with
    | [] => onFail
    | a :: rest => lowerPatK path a acc k (lowerOrK path rest acc k onFail)
end

def lowerPatJoin (p : Pat) : SsaJoinProg := lowerPatK [] p [] SsaJoinProg.jumpJoin .branchFail

/-! ### 2. Fail-Closed Rejection on Differing-Shape Nested Binding Or-Patterns -/
mutual
  def uniformBindPaths (path : AccessPath) : Pat → Option (List (VarId × AccessPath))
    | .wild => some []
    | .var v => some [(v, path)]
    | .inSet v allowed => some [(v, path ++ [.checkInSet allowed])]
    | .ctor tag _ subs => uniformSubPaths path tag subs
    | .orPat [] => some []
    | .orPat (a :: rest) =>
        match uniformBindPaths path a with
        | none => none
        | some b0 => if allMatchShape path b0 rest then some b0 else none

  def uniformSubPaths (path : AccessPath) (tag : TagId) :
      List (FieldIdx × Pat) → Option (List (VarId × AccessPath))
    | [] => some []
    | (idx, sp) :: rest =>
        match uniformBindPaths (path ++ [.field tag idx]) sp, uniformSubPaths path tag rest with
        | some b1, some b2 => some (b1 ++ b2) | _, _ => none

  def allMatchShape (path : AccessPath) (expected : List (VarId × AccessPath)) : List Pat → Bool
    | [] => true
    | a :: rest =>
        match uniformBindPaths path a with
        | none => false | some b => (b == expected) && allMatchShape path expected rest
end

def lowerPatFailClosed (p : Pat) : Option SsaJoinProg :=
  match uniformBindPaths [] p with | none => none | some _ => some (lowerPatJoin p)

/-! ### 3. Buggy S38 Variant (`alts[0]` Binding Only, modeling `lower_pat.zed:468`) -/
mutual
  def buggyFirstAltPaths (path : AccessPath) : Pat → List (VarId × AccessPath)
    | .wild => []
    | .var v => [(v, path)]
    | .inSet v allowed => [(v, path ++ [.checkInSet allowed])]
    | .ctor tag _ subs => buggyFirstAltSubPaths path tag subs
    | .orPat [] => []
    | .orPat (a :: _) => buggyFirstAltPaths path a

  def buggyFirstAltSubPaths (path : AccessPath) (tag : TagId) :
      List (FieldIdx × Pat) → List (VarId × AccessPath)
    | [] => []
    | (idx, sp) :: rest =>
        buggyFirstAltPaths (path ++ [.field tag idx]) sp ++ buggyFirstAltSubPaths path tag rest
end

def lowerPatBuggyFirstAlt (p : Pat) : SsaJoinProg :=
  lowerPatK [] p [] (fun _ => .jumpJoin (buggyFirstAltPaths [] p)) .branchFail

def evalPathUnchecked (v : Val) : AccessPath → Option Val
  | [] => some v
  | .field _ idx :: rest =>
      match v with
      | .tagged _ fs => match fs[idx]? with | some fv => evalPathUnchecked fv rest | none => none
      | _ => none
  | .checkInSet _ :: rest => evalPathUnchecked v rest

/-! ### 4. Core Lemmas & Mechanized Soundness Proofs -/
theorem evalPath_append (v : Val) (p1 p2 : AccessPath) :
    evalPath v (p1 ++ p2) =
      match evalPath v p1 with | .ok v1 => evalPath v1 p2 | .fault f => .fault f := by
  induction p1 generalizing v with
  | nil => rfl
  | cons step rest ih =>
      cases step with
      | field tag idx =>
          simp only [List.cons_append, evalPath]
          cases safeFieldRead v tag idx with | ok fv => exact ih fv | fault f => rfl
      | checkInSet allowed =>
          simp only [List.cons_append, evalPath]
          cases inSetCheck allowed v with | ok iv => exact ih iv | fault f => rfl

theorem evalBlockArgs_append (scrut : Val) (a1 a2 : List (VarId × AccessPath)) (e1 e2 : Env)
    (h1 : evalBlockArgs scrut a1 = .ok e1) (h2 : evalBlockArgs scrut a2 = .ok e2) :
    evalBlockArgs scrut (a1 ++ a2) = .ok (e1 ++ e2) := by
  induction a1 generalizing e1 with
  | nil => simp only [evalBlockArgs, ReadRes.ok.injEq] at h1; subst h1; simpa using h2
  | cons hd tl ih =>
      rcases hd with ⟨v, p⟩; simp only [evalBlockArgs] at h1
      cases hp : evalPath scrut p with
      | fault f => simp [hp] at h1
      | ok val =>
          simp only [hp] at h1
          cases htl : evalBlockArgs scrut tl with
          | fault f => simp [htl] at h1
          | ok env =>
              simp only [htl, ReadRes.ok.injEq] at h1; subst h1
              simp only [List.cons_append, evalBlockArgs, hp, ih env htl]

mutual
  theorem lowerPatK_sound (p : Pat) (scrut : Val) (path : AccessPath) (subVal : Val)
      (hpath : evalPath scrut path = .ok subVal) (acc : List (VarId × AccessPath))
      (k : List (VarId × AccessPath) → SsaJoinProg) (onFail : SsaJoinProg) :
      match evalPat p subVal with
      | some env => ∃ extra, evalBlockArgs scrut extra = .ok env ∧
          evalSsaJoin scrut (lowerPatK path p acc k onFail) = evalSsaJoin scrut (k (acc ++ extra))
      | none => evalSsaJoin scrut (lowerPatK path p acc k onFail) = evalSsaJoin scrut onFail := by
    match p with
    | .wild => exact ⟨[], rfl, by simp [lowerPatK]⟩
    | .var v => exact ⟨[(v, path)], by simp [evalBlockArgs, hpath], rfl⟩
    | .inSet v allowed =>
        cases subVal with
        | int n =>
            simp only [evalPat, lowerPatK, evalSsaJoin, hpath]
            cases hc : allowed.contains n with
            | true =>
                simp only [↓reduceIte]; refine ⟨[(v, path ++ [.checkInSet allowed])], ?_, rfl⟩
                simp only [evalBlockArgs, evalPath_append, hpath, evalPath, inSetCheck, hc, ↓reduceIte]
            | false => simp
        | tagged _ _ => simp [evalPat, lowerPatK, evalSsaJoin, hpath]
        | setVal _ => simp [evalPat, lowerPatK, evalSsaJoin, hpath]
    | .ctor tag arity subs =>
        cases subVal with
        | tagged t fs =>
            simp only [evalPat, lowerPatK, evalSsaJoin, hpath]
            cases hcond : (t == tag && fs.length == arity) with
            | true =>
                simp only [↓reduceIte]
                have hpair := Bool.and_eq_true_iff.mp hcond
                have ht : t = tag := eq_of_beq hpair.1
                have hlen : fs.length = arity := eq_of_beq hpair.2
                subst ht; exact lowerSubsK_sound subs scrut path t arity fs hpath hlen acc k onFail
            | false => simp
        | int _ => simp [evalPat, lowerPatK, evalSsaJoin, hpath]
        | setVal _ => simp [evalPat, lowerPatK, evalSsaJoin, hpath]
    | .orPat alts => exact lowerOrK_sound alts scrut path subVal hpath acc k onFail

  theorem lowerSubsK_sound (subs : List (FieldIdx × Pat)) (scrut : Val) (path : AccessPath)
      (tag : TagId) (arity : Nat) (fs : List Val)
      (hpath : evalPath scrut path = .ok (.tagged tag fs)) (hlen : fs.length = arity)
      (acc : List (VarId × AccessPath))
      (k : List (VarId × AccessPath) → SsaJoinProg) (onFail : SsaJoinProg) :
      match evalSubpats fs subs with
      | some env => ∃ extra, evalBlockArgs scrut extra = .ok env ∧
          evalSsaJoin scrut (lowerSubsK path tag arity subs acc k onFail) =
            evalSsaJoin scrut (k (acc ++ extra))
      | none =>
          evalSsaJoin scrut (lowerSubsK path tag arity subs acc k onFail) = evalSsaJoin scrut onFail := by
    match subs with
    | [] => exact ⟨[], rfl, by simp [lowerSubsK]⟩
    | (idx, sp) :: rest =>
        simp only [evalSubpats, lowerSubsK]
        by_cases hlt : idx < arity
        · simp only [hlt, ↓reduceIte]
          have hltFs : idx < fs.length := by rw [hlen]; exact hlt
          have hget : fs[idx]? = some (fs[idx]'hltFs) := List.getElem?_eq_getElem hltFs
          simp only [hget]
          have hfp : evalPath scrut (path ++ [.field tag idx]) = .ok (fs[idx]'hltFs) := by
            rw [evalPath_append, hpath]; simp [evalPath, safeFieldRead, hget]
          have ihSp := lowerPatK_sound sp scrut (path ++ [.field tag idx]) (fs[idx]'hltFs)
            hfp acc (fun acc' => lowerSubsK path tag arity rest acc' k onFail) onFail
          cases hsp : evalPat sp (fs[idx]'hltFs) with
          | none => rw [hsp] at ihSp; exact ihSp
          | some e1 =>
              rw [hsp] at ihSp; rcases ihSp with ⟨ex1, hex1, heval1⟩
              have ihRest := lowerSubsK_sound rest scrut path tag arity fs hpath hlen (acc ++ ex1) k onFail
              cases hrest : evalSubpats fs rest with
              | none => rw [hrest] at ihRest; rw [heval1, ihRest]
              | some e2 =>
                  rw [hrest] at ihRest; rcases ihRest with ⟨ex2, hex2, heval2⟩
                  refine ⟨ex1 ++ ex2, evalBlockArgs_append scrut ex1 ex2 e1 e2 hex1 hex2, ?_⟩
                  rw [heval1, heval2, List.append_assoc]
        · simp only [hlt, ↓reduceIte]
          have hnone : fs[idx]? = none := List.getElem?_eq_none (by rw [hlen]; exact Nat.le_of_not_lt hlt)
          simp [hnone]

  theorem lowerOrK_sound (alts : List Pat) (scrut : Val) (path : AccessPath) (subVal : Val)
      (hpath : evalPath scrut path = .ok subVal) (acc : List (VarId × AccessPath))
      (k : List (VarId × AccessPath) → SsaJoinProg) (onFail : SsaJoinProg) :
      match evalOrAlts alts subVal with
      | some env => ∃ extra, evalBlockArgs scrut extra = .ok env ∧
          evalSsaJoin scrut (lowerOrK path alts acc k onFail) = evalSsaJoin scrut (k (acc ++ extra))
      | none => evalSsaJoin scrut (lowerOrK path alts acc k onFail) = evalSsaJoin scrut onFail := by
    match alts with
    | [] => rfl
    | a :: rest =>
        simp only [evalOrAlts, lowerOrK]
        have ihA := lowerPatK_sound a scrut path subVal hpath acc k (lowerOrK path rest acc k onFail)
        cases ha : evalPat a subVal with
        | some env => rw [ha] at ihA; exact ihA
        | none =>
            rw [ha] at ihA
            have ihRest := lowerOrK_sound rest scrut path subVal hpath acc k onFail
            cases hrest : evalOrAlts rest subVal with
            | some env =>
                rw [hrest] at ihRest; rcases ihRest with ⟨ex, hex, heval⟩
                exact ⟨ex, hex, ihA.trans heval⟩
            | none => rw [hrest] at ihRest; exact ihA.trans ihRest
end

/-- Theorem 1 (Main S38 Soundness): Exact preservation of `evalPat` on all nested patterns. -/
theorem lowerPatJoin_sound (p : Pat) (v : Val) :
    match evalPat p v with
    | some env => evalSsaJoin v (lowerPatJoin p) = .matched env
    | none => evalSsaJoin v (lowerPatJoin p) = .noMatch := by
  have h := lowerPatK_sound p v [] v rfl [] SsaJoinProg.jumpJoin .branchFail
  cases hp : evalPat p v with
  | none => rw [hp] at h; simpa [lowerPatJoin, evalSsaJoin] using h
  | some env =>
      rw [hp] at h; rcases h with ⟨extra, hextra, heval⟩
      simp only [lowerPatJoin, heval, List.nil_append, evalSsaJoin, hextra]

/-- Theorem 2 (Zero Wrong-Field / Set-Guard Faults): `lowerPatJoin` never faults. -/
theorem lowerPatJoin_zero_wrong_field_reads (p : Pat) (v : Val) (f : FieldReadFault) :
    evalSsaJoin v (lowerPatJoin p) ≠ .fault f := by
  have h := lowerPatJoin_sound p v
  cases hp : evalPat p v with
  | none => rw [hp] at h; rw [h]; intro hc; cases hc
  | some env => rw [hp] at h; rw [h]; intro hc; cases hc

/-- Theorem 3 (Binding Preservation): Join block parameters preserve every variable lookup. -/
theorem lowerPatJoin_preserves_binding (p : Pat) (v : Val) (env : Env)
    (hmatch : evalPat p v = some env) (x : VarId) :
    ∃ joinEnv, evalSsaJoin v (lowerPatJoin p) = .matched joinEnv ∧
      envLookup joinEnv x = envLookup env x := by
  have h := lowerPatJoin_sound p v; rw [hmatch] at h; exact ⟨env, h, rfl⟩

/-- Theorem 4 (Fail-Closed Soundness): Accepted uniform-shape patterns are exact and fault-free. -/
theorem lowerPatFailClosed_sound (p : Pat) (prog : SsaJoinProg)
    (hok : lowerPatFailClosed p = some prog) (v : Val) :
    match evalPat p v with
    | some env => evalSsaJoin v prog = .matched env
    | none => evalSsaJoin v prog = .noMatch := by
  unfold lowerPatFailClosed at hok
  cases hu : uniformBindPaths [] p with
  | none => simp [hu] at hok
  | some _ => simp only [hu, Option.some.injEq] at hok; subst hok; exact lowerPatJoin_sound p v

/-- Theorem 5 (Fail-Closed Rejection): Differing-shape nested `#or` patterns are rejected. -/
theorem lowerPatFailClosed_rejects_differing_shapes (p : Pat)
    (hdiff : uniformBindPaths [] p = none) : lowerPatFailClosed p = none := by
  simp [lowerPatFailClosed, hdiff]

/-! ### 5. Positive Verification & Negative-Control Counterexamples -/
def nestedUnionInSetPat : Pat :=
  .ctor 0 1 [(0, .orPat [.ctor 1 1 [(0, .inSet 0 [1, 2])], .ctor 2 2 [(1, .inSet 0 [10, 20])]])]

/-- Theorem 6 (Positive Control): Nested tagged union + `x in Set(..)` binds accurately. -/
theorem pos_nested_union_inset_sound :
    evalSsaJoin (.tagged 0 [.tagged 1 [.int 2]]) (lowerPatJoin nestedUnionInSetPat) = .matched [(0, .int 2)] ∧
    evalSsaJoin (.tagged 0 [.tagged 2 [.int 999, .int 10]]) (lowerPatJoin nestedUnionInSetPat) = .matched [(0, .int 10)] ∧
    evalSsaJoin (.tagged 0 [.tagged 2 [.int 999, .int 3]]) (lowerPatJoin nestedUnionInSetPat) = .noMatch :=
  ⟨rfl, rfl, rfl⟩

/-- Theorem 7 (Negative Control 1): Buggy `alts[0]` faults with `tagMismatch 1 2` on `Wrap(Right(..))`. -/
theorem neg_buggy_first_alt_nested_union_tag_fault :
    evalSsaJoin (.tagged 0 [.tagged 2 [.int 999, .int 10]]) (lowerPatBuggyFirstAlt nestedUnionInSetPat) =
      .fault (.tagMismatch 1 2) ∧
    evalSsaJoin (.tagged 0 [.tagged 2 [.int 999, .int 10]]) (lowerPatJoin nestedUnionInSetPat) =
      .matched [(0, .int 10)] ∧
    lowerPatFailClosed nestedUnionInSetPat = none := ⟨rfl, rfl, rfl⟩

def nestedArityPat : Pat :=
  .ctor 0 1 [(0, .orPat [.ctor 5 2 [(1, .var 0)], .ctor 5 1 [(0, .var 0)]])]

/-- Theorem 8 (Negative Control 2): Buggy `alts[0]` faults with `fieldOob 1 1` on shorter arity. -/
theorem neg_buggy_first_alt_oob_field_fault :
    evalSsaJoin (.tagged 0 [.tagged 5 [.int 99]]) (lowerPatBuggyFirstAlt nestedArityPat) =
      .fault (.fieldOob 1 1) ∧
    evalSsaJoin (.tagged 0 [.tagged 5 [.int 99]]) (lowerPatJoin nestedArityPat) = .matched [(0, .int 99)] ∧
    lowerPatFailClosed nestedArityPat = none := ⟨rfl, rfl, rfl⟩

def swappedPairInSetPat : Pat :=
  .orPat [.ctor 7 2 [(0, .inSet 0 [1, 2])], .ctor 7 2 [(1, .inSet 0 [10, 20])]]

/-- Theorem 9 (Negative Control 3): Buggy `alts[0]` reads wrong field on `x in Set(..)` pair. -/
theorem neg_buggy_first_alt_inset_wrong_field :
    evalSsaJoin (.tagged 7 [.int 999, .int 10]) (lowerPatBuggyFirstAlt swappedPairInSetPat) =
      .fault .setMembershipFail ∧
    evalPathUnchecked (.tagged 7 [.int 999, .int 10]) [.field 7 0, .checkInSet [1, 2]] = some (.int 999) ∧
    evalSsaJoin (.tagged 7 [.int 999, .int 10]) (lowerPatJoin swappedPairInSetPat) = .matched [(0, .int 10)] ∧
    lowerPatFailClosed swappedPairInSetPat = none := ⟨rfl, rfl, rfl, rfl⟩

#print axioms lowerPatJoin_sound
#print axioms lowerPatJoin_zero_wrong_field_reads
#print axioms lowerPatJoin_preserves_binding
#print axioms lowerPatFailClosed_sound
#print axioms lowerPatFailClosed_rejects_differing_shapes
#print axioms pos_nested_union_inset_sound
#print axioms neg_buggy_first_alt_nested_union_tag_fault
#print axioms neg_buggy_first_alt_oob_field_fault
#print axioms neg_buggy_first_alt_inset_wrong_field

end ZedVerify.Stage1S38NestedOrPatternBindSound
