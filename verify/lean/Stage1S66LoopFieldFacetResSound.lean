/-
  Wave 59 — Stage 1 S66 Per-Loop-Field `FacetRes` Separation (Outer vs. Element Taint
  Across Loop Iterations Without Taint Collapse)
  (`verify/lean/Stage1S66LoopFieldFacetResSound.lean`).

  Formalizes and proves CLAUDE_AUDIT S66:
  1. Taint lattice (`clean < tainted < secret`) and per-field `FieldFacet` / `FacetRes`
     separating outer/structural taint (`valTaint`) from interior/element taint (`elemTaint`)
     alongside field metadata (`unit`, `structTy`, `elemStructTy`, `lamTaint`).
  2. Concrete loop & expression IR (`Expr`, `LoopIR`) with concrete operational semantics
     (`RtVal`, `evalExpr`, `execLoop`) tracking ground-truth outer taint and per-element taint
     across arbitrary iteration counts `n : Nat`.
  3. S66 single-pass abstract evaluator (`inferExpr`) and monotone multi-iteration loop
     fixpoint (`loopPassPrimed`, `loopApplyPrimed`, `loopFixpoint`, `finishLoopFieldsS66`,
     `inferLoopS66`) storing full per-field `FieldFacet` entries instead of collapsing
     `(valTaint, elemTaint)` into a single scalar `Taint`.
  4. Preservation, monotonicity, soundness across arbitrary concrete iterations, bounded
     fixpoint convergence (`≤ 4 * |fields| + 1` steps), non-collapse of outer vs. element
     taint, cross-field isolation, and secret loop-guard control-flow non-interference.
  5. Concrete executable counterexample & refutation theorems via `decide` contrasting S66
     against both the pre-S66 collapsed `field_taints` model (false-positive taint collapse)
     and a naive outer-only model (unsound secret leak).

  Pure Lean 4 core + `Init` (zero external imports, fully constructive proofs).
-/

namespace ZedVerify.Stage1S66LoopFieldFacetResSound

/-! ## 1. Taint Lattice & Per-Field `FacetRes` Algebra -/

inductive Taint where
  | clean
  | tainted
  | secret
  deriving DecidableEq, Repr

def Taint.rank : Taint → Nat
  | .clean   => 0
  | .tainted => 1
  | .secret  => 2

def Taint.le (a b : Taint) : Prop := a.rank ≤ b.rank

instance : LE Taint where le := Taint.le

instance (a b : Taint) : Decidable (a ≤ b) :=
  inferInstanceAs (Decidable (a.rank ≤ b.rank))

def Taint.join : Taint → Taint → Taint
  | .secret, _ | _, .secret => .secret
  | .tainted, _ | _, .tainted => .tainted
  | .clean, .clean => .clean

theorem taint_le_refl (a : Taint) : a ≤ a :=
  Nat.le_refl _

theorem taint_le_trans {a b c : Taint} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  Nat.le_trans h1 h2

theorem taint_le_antisymm {a b : Taint} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h1 h2; decide)

theorem taint_clean_le (a : Taint) : Taint.clean ≤ a := by
  cases a <;> decide

theorem taint_le_secret (a : Taint) : a ≤ Taint.secret := by
  cases a <;> decide

theorem taint_join_comm (a b : Taint) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem taint_join_assoc (a b c : Taint) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem taint_join_idemp (a : Taint) : a.join a = a := by
  cases a <;> rfl

theorem taint_join_clean_left (a : Taint) : Taint.clean.join a = a := by
  cases a <;> rfl

theorem taint_join_clean_right (a : Taint) : a.join Taint.clean = a := by
  cases a <;> rfl

theorem taint_secret_absorbing (a : Taint) :
    a.join .secret = .secret ∧ Taint.secret.join a = .secret := by
  cases a <;> exact ⟨rfl, rfl⟩

theorem taint_le_join_left (a b : Taint) : a ≤ a.join b := by
  cases a <;> cases b <;> decide

theorem taint_le_join_right (a b : Taint) : b ≤ a.join b := by
  cases a <;> cases b <;> decide

theorem taint_join_lub (a b c : Taint) : (a ≤ c ∧ b ≤ c) ↔ a.join b ≤ c := by
  cases a <;> cases b <;> cases c <;> decide

theorem taint_join_mono {a₁ a₂ b₁ b₂ : Taint} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.join b₁ ≤ a₂.join b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;>
    first | decide | (exfalso; revert ha hb; decide)

theorem taint_join_eq_left_of_le {a b : Taint} (h : b ≤ a) : a.join b = a := by
  cases a <;> cases b <;> first | rfl | (exfalso; revert h; decide)

theorem taint_rank_lt_of_le_ne {a b : Taint} (hle : a ≤ b) (hne : a ≠ b) : a.rank < b.rank := by
  cases a <;> cases b <;> first | decide | (exfalso; exact hne rfl) | (exfalso; revert hle; decide)

theorem taint_ne_of_bne {a b : Taint} (h : (a != b) = true) : a ≠ b := by
  cases a <;> cases b <;> first | decide | (intro heq; cases heq; cases h)

theorem nat_beq_refl (n : Nat) : (n == n) = true := by
  induction n with
  | zero => rfl
  | succ _ ih => exact ih

theorem nat_eq_of_beq_eq_true : ∀ {a b : Nat}, (a == b) = true → a = b
  | 0, 0, _ => rfl
  | 0, _ + 1, h => by cases h
  | _ + 1, 0, h => by cases h
  | _ + 1, _ + 1, h => congrArg Nat.succ (nat_eq_of_beq_eq_true h)

theorem nat_beq_false_of_ne {a b : Nat} (h : a ≠ b) : (a == b) = false := by
  cases hbeq : (a == b) with
  | false => rfl
  | true => exact False.elim (h (nat_eq_of_beq_eq_true hbeq))

abbrev FieldId  := Nat
abbrev UnitId   := Nat
abbrev StructId := Nat

/-- Separated per-field facet summary stored inside S66 `FacetRes.fieldFacets`.
    Crucially keeps `valTaint` (outer/structural taint) distinct from `elemTaint`
    (interior/element taint), along with unit/struct/lambda metadata. -/
structure FieldFacet where
  valTaint     : Taint
  elemTaint    : Taint
  unit         : Option UnitId   := none
  structTy     : Option StructId := none
  elemStructTy : Option StructId := none
  lamTaint     : Taint           := .clean
  deriving DecidableEq, Repr

def FieldFacet.empty : FieldFacet :=
  { valTaint := .clean, elemTaint := .clean }

def FieldFacet.le (a b : FieldFacet) : Prop :=
  a.valTaint ≤ b.valTaint ∧ a.elemTaint ≤ b.elemTaint ∧ a.lamTaint ≤ b.lamTaint

instance : LE FieldFacet where le := FieldFacet.le

def FieldFacet.rankSum (f : FieldFacet) : Nat :=
  f.valTaint.rank + f.elemTaint.rank

def FieldFacet.taintWithCond (ct : Taint) (f : FieldFacet) : FieldFacet :=
  { f with
    valTaint  := ct.join f.valTaint
    elemTaint := ct.join f.elemTaint }

theorem fieldFacet_le_refl (f : FieldFacet) : f ≤ f :=
  ⟨taint_le_refl _, taint_le_refl _, taint_le_refl _⟩

theorem fieldFacet_le_trans {a b c : FieldFacet} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c :=
  ⟨taint_le_trans h1.1 h2.1, taint_le_trans h1.2.1 h2.2.1, taint_le_trans h1.2.2 h2.2.2⟩

theorem fieldFacet_taintWithCond_mono {c₁ c₂ : Taint} {f₁ f₂ : FieldFacet}
    (hc : c₁ ≤ c₂) (hf : f₁ ≤ f₂) :
    f₁.taintWithCond c₁ ≤ f₂.taintWithCond c₂ :=
  ⟨taint_join_mono hc hf.1, taint_join_mono hc hf.2.1, hf.2.2⟩

theorem fieldFacet_rankSum_le_four (f : FieldFacet) : f.rankSum ≤ 4 := by
  cases hv : f.valTaint <;> cases he : f.elemTaint <;>
    simp [FieldFacet.rankSum, hv, he, Taint.rank]

/-- Full Stage 1 S66 `FacetRes` carrying separated `valTaint` and `elemTaint` plus a
    per-loop-field `FieldFacet` map (`fieldFacets`) replacing the pre-S66 collapsed
    `Map(Str, Str)` `field_taints`. -/
structure FacetRes where
  valTaint     : Taint
  elemTaint    : Taint
  unit         : Option UnitId   := none
  structTy     : Option StructId := none
  elemStructTy : Option StructId := none
  lamTaint     : Taint           := .clean
  fieldFacets  : List (FieldId × FieldFacet) := []
  deriving DecidableEq, Repr

def FacetRes.empty : FacetRes :=
  { valTaint := .clean, elemTaint := .clean }

def FacetRes.toFieldFacet (r : FacetRes) : FieldFacet :=
  { valTaint     := r.valTaint
    elemTaint    := r.elemTaint
    unit         := r.unit
    structTy     := r.structTy
    elemStructTy := r.elemStructTy
    lamTaint     := r.lamTaint }

def FieldFacet.toFacetRes (f : FieldFacet) : FacetRes :=
  { valTaint     := f.valTaint
    elemTaint    := f.elemTaint
    unit         := f.unit
    structTy     := f.structTy
    elemStructTy := f.elemStructTy
    lamTaint     := f.lamTaint
    fieldFacets  := [] }

def lookupFieldFacet (m : List (FieldId × FieldFacet)) (fid : FieldId) : Option FieldFacet :=
  match m with
  | [] => none
  | (k, v) :: rest => if k == fid then some v else lookupFieldFacet rest fid

/-! ## 2. Concrete Loop & Expression IR -/

/-- Expression AST modeling scalar arithmetic, array construction/push/length/indexing,
    and conditionals. -/
inductive Expr where
  | lit       (v : Nat) (t : Taint)
  | emptyArr  (t : Taint)
  | var       (x : FieldId)
  | add       (a b : Expr)
  | arrPush   (arr elem : Expr)
  | arrLen    (arr : Expr)
  | arrGet    (arr idx : Expr)
  | ifExpr    (cond thn els : Expr)
  deriving DecidableEq, Repr

/-- Post-loop projection expressions operating on the loop result record (`loopRes`). -/
inductive PostExpr where
  | loopField     (fid : FieldId)
  | loopFieldLen  (fid : FieldId)
  | loopFieldGet  (fid : FieldId) (idx : Expr)
  deriving DecidableEq, Repr

structure LoopFieldInit where
  fid      : FieldId
  initExpr : Expr
  deriving DecidableEq, Repr

structure LoopUpdate where
  fid : FieldId
  rhs : Expr
  deriving DecidableEq, Repr

/-- Structured generation loop: `initial .f = initExpr; while cond; f' = rhs;`. -/
structure LoopIR where
  fields  : List LoopFieldInit
  cond    : Expr
  updates : List LoopUpdate
  deriving DecidableEq, Repr

def LoopIR.fieldIds (lp : LoopIR) : List FieldId :=
  lp.fields.map LoopFieldInit.fid

/-! ## 3. Concrete Operational Semantics with Separated Outer vs. Element Taint -/

/-- Concrete runtime values with ground-truth separated outer taint and per-element taint. -/
inductive RtVal where
  | vNat (n : Nat) (t : Taint)
  | vArr (outer : Taint) (elems : List (Nat × Taint))
  deriving DecidableEq, Repr

def RtVal.outerTaint : RtVal → Taint
  | .vNat _ t   => t
  | .vArr o _   => o

def elemsMaxTaint : List (Nat × Taint) → Taint
  | []           => .clean
  | (_, t) :: xs => t.join (elemsMaxTaint xs)

def RtVal.maxElemTaint : RtVal → Taint
  | .vNat _ _   => .clean
  | .vArr _ es  => elemsMaxTaint es

def RtVal.liftCond (ct : Taint) : RtVal → RtVal
  | .vNat n t   => .vNat n (ct.join t)
  | .vArr o es  => .vArr (ct.join o) (es.map (fun p => (p.1, ct.join p.2)))

def RtVal.asNat : RtVal → Nat
  | .vNat n _  => n
  | .vArr _ es => es.length

theorem elemsMaxTaint_append (es : List (Nat × Taint)) (v : Nat) (t : Taint) :
    elemsMaxTaint (es ++ [(v, t)]) = (elemsMaxTaint es).join t := by
  induction es with
  | nil => simp [elemsMaxTaint, taint_join_clean_left, taint_join_clean_right]
  | cons hd tl ih =>
    rcases hd with ⟨_, th⟩
    simp [elemsMaxTaint, ih, taint_join_assoc]

theorem elemsMaxTaint_map_lift (ct : Taint) (es : List (Nat × Taint)) :
    elemsMaxTaint (es.map (fun p => (p.1, ct.join p.2))) ≤ ct.join (elemsMaxTaint es) := by
  induction es with
  | nil =>
    simp [elemsMaxTaint]
    exact taint_clean_le _
  | cons hd tl ih =>
    rcases hd with ⟨_, th⟩
    simp only [List.map, elemsMaxTaint]
    have h1 : ct.join th ≤ ct.join (th.join (elemsMaxTaint tl)) :=
      taint_join_mono (taint_le_refl ct) (taint_le_join_left th _)
    have h2 : ct.join (elemsMaxTaint tl) ≤ ct.join (th.join (elemsMaxTaint tl)) :=
      taint_join_mono (taint_le_refl ct) (taint_le_join_right th _)
    exact (taint_join_lub _ _ _).mp ⟨h1, taint_le_trans ih h2⟩

theorem rtVal_liftCond_outer (ct : Taint) (v : RtVal) :
    (v.liftCond ct).outerTaint = ct.join v.outerTaint := by
  cases v <;> rfl

theorem rtVal_liftCond_elem (ct : Taint) (v : RtVal) :
    (v.liftCond ct).maxElemTaint ≤ ct.join v.maxElemTaint := by
  cases v with
  | vNat _ _ =>
    simp [RtVal.liftCond, RtVal.maxElemTaint]
    exact taint_clean_le _
  | vArr _ es =>
    exact elemsMaxTaint_map_lift ct es

abbrev RtEnv := List (FieldId × RtVal)

def rtLookup (env : RtEnv) (fid : FieldId) : RtVal :=
  match env with
  | [] => .vNat 0 .clean
  | (k, v) :: rest => if k == fid then v else rtLookup rest fid

def rtSet (env : RtEnv) (fid : FieldId) (v : RtVal) : RtEnv :=
  (fid, v) :: env

theorem rtLookup_set_same (env : RtEnv) (fid : FieldId) (v : RtVal) :
    rtLookup (rtSet env fid v) fid = v := by
  simp only [rtLookup, rtSet, nat_beq_refl, ↓reduceIte]

theorem rtLookup_set_other (env : RtEnv) (fid k : FieldId) (v : RtVal) (h : fid ≠ k) :
    rtLookup (rtSet env fid v) k = rtLookup env k := by
  have hbeq : (fid == k) = false := nat_beq_false_of_ne h
  simp [rtLookup, rtSet, hbeq]

def rtLiftEnv (ct : Taint) (env : RtEnv) : RtEnv :=
  env.map (fun p => (p.1, p.2.liftCond ct))

theorem rtLookup_liftEnv (ct : Taint) (env : RtEnv) (fid : FieldId) :
    (rtLookup (rtLiftEnv ct env) fid).outerTaint ≤ ct.join (rtLookup env fid).outerTaint ∧
    (rtLookup (rtLiftEnv ct env) fid).maxElemTaint ≤ ct.join (rtLookup env fid).maxElemTaint := by
  induction env with
  | nil =>
    simp only [rtLiftEnv, List.map, rtLookup, RtVal.outerTaint, RtVal.maxElemTaint]
    exact ⟨taint_clean_le _, taint_clean_le _⟩
  | cons hd tl ih =>
    rcases hd with ⟨k, v⟩
    simp only [rtLiftEnv, List.map, rtLookup]
    cases hk : (k == fid) with
    | true =>
      simp only [↓reduceIte]
      exact ⟨by rw [rtVal_liftCond_outer]; exact taint_le_refl _, rtVal_liftCond_elem ct v⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ih

def listGetElem : List (Nat × Taint) → Nat → (Nat × Taint)
  | [], _             => (0, .clean)
  | x :: _, 0         => x
  | _ :: xs, n + 1    => listGetElem xs n

theorem listGetElem_taint_le (es : List (Nat × Taint)) (i : Nat) :
    (listGetElem es i).2 ≤ elemsMaxTaint es := by
  induction es generalizing i with
  | nil => exact taint_le_refl .clean
  | cons hd tl ih =>
    rcases hd with ⟨_, th⟩
    cases i with
    | zero => exact taint_le_join_left th (elemsMaxTaint tl)
    | succ k => exact taint_le_trans (ih k) (taint_le_join_right th (elemsMaxTaint tl))

/-- Concrete expression evaluation preserving separated outer vs. element taint. -/
def evalExpr (env : RtEnv) : Expr → RtVal
  | .lit v t => .vNat v t
  | .emptyArr t => .vArr t []
  | .var x => rtLookup env x
  | .add a b =>
      let va := evalExpr env a
      let vb := evalExpr env b
      .vNat (va.asNat + vb.asNat) (va.outerTaint.join vb.outerTaint)
  | .arrPush arr elem =>
      let va := evalExpr env arr
      let ve := evalExpr env elem
      match va with
      | .vArr o es =>
          .vArr o (es ++ [(ve.asNat, ve.outerTaint.join ve.maxElemTaint)])
      | .vNat _ o =>
          .vArr o [(ve.asNat, ve.outerTaint.join ve.maxElemTaint)]
  | .arrLen arr =>
      let va := evalExpr env arr
      match va with
      | .vArr o es => .vNat es.length o
      | .vNat _ o  => .vNat 0 o
  | .arrGet arr idx =>
      let va := evalExpr env arr
      let vi := evalExpr env idx
      match va with
      | .vArr o es =>
          let p := listGetElem es vi.asNat
          .vNat p.1 ((o.join p.2).join vi.outerTaint)
      | .vNat _ o =>
          .vNat 0 (o.join vi.outerTaint)
  | .ifExpr c t e =>
      let vc := evalExpr env c
      let br := if vc.asNat == 0 then evalExpr env e else evalExpr env t
      br.liftCond vc.outerTaint

/-- Concrete post-loop projection evaluation. -/
def evalPostExpr (outerEnv : RtEnv) (loopOut : RtEnv) : PostExpr → RtVal
  | .loopField fid => rtLookup loopOut fid
  | .loopFieldLen fid =>
      match rtLookup loopOut fid with
      | .vArr o es => .vNat es.length o
      | .vNat _ o  => .vNat 0 o
  | .loopFieldGet fid idx =>
      let vi := evalExpr outerEnv idx
      match rtLookup loopOut fid with
      | .vArr o es =>
          let p := listGetElem es vi.asNat
          .vNat p.1 ((o.join p.2).join vi.outerTaint)
      | .vNat _ o =>
          .vNat 0 (o.join vi.outerTaint)

/-- Concrete initialization of loop fields from `outerEnv`. -/
def initLoopRtEnv (outerEnv : RtEnv) (inits : List LoopFieldInit) : RtEnv :=
  inits.foldl (fun acc fi => rtSet acc fi.fid (evalExpr acc fi.initExpr)) outerEnv

/-- Applies primed loop updates simultaneously with respect to iteration snapshot `snap`,
    lifting every written value by the accumulated loop-condition taint `ct`. -/
def applyLoopRtUpdates (snap : RtEnv) (ct : Taint) (upds : List LoopUpdate) : RtEnv :=
  upds.foldl (fun acc u => rtSet acc u.fid ((evalExpr snap u.rhs).liftCond ct)) snap

/-- Concrete multi-iteration loop execution for up to `fuel` iterations. -/
def execLoopAux (fuel : Nat) (st : RtEnv) (accCt : Taint) (lp : LoopIR) : RtEnv :=
  match fuel with
  | 0 => rtLiftEnv accCt st
  | k + 1 =>
      let vc := evalExpr st lp.cond
      let ct' := accCt.join vc.outerTaint
      if vc.asNat == 0 then
        rtLiftEnv ct' st
      else
        let st' := applyLoopRtUpdates st ct' lp.updates
        execLoopAux k st' ct' lp

def execLoop (fuel : Nat) (outerEnv : RtEnv) (lp : LoopIR) : RtEnv :=
  execLoopAux fuel (initLoopRtEnv outerEnv lp.fields) .clean lp

/-! ## 4. S66 Abstract Semantics & Per-Field Fixed-Point Inference -/

abbrev FEnv := List (FieldId × FieldFacet)

def fenvLookup (fe : FEnv) (fid : FieldId) : FieldFacet :=
  match fe with
  | [] => FieldFacet.empty
  | (k, v) :: rest => if k == fid then v else fenvLookup rest fid

def fenvSet (fe : FEnv) (fid : FieldId) (v : FieldFacet) : FEnv :=
  (fid, v) :: fe

theorem fenvLookup_set_same (fe : FEnv) (fid : FieldId) (v : FieldFacet) :
    fenvLookup (fenvSet fe fid v) fid = v := by
  simp only [fenvLookup, fenvSet, nat_beq_refl, ↓reduceIte]

theorem fenvLookup_set_other (fe : FEnv) (fid k : FieldId) (v : FieldFacet) (h : fid ≠ k) :
    fenvLookup (fenvSet fe fid v) k = fenvLookup fe k := by
  have hbeq : (fid == k) = false := nat_beq_false_of_ne h
  simp [fenvLookup, fenvSet, hbeq]

def FEnvLe (fe₁ fe₂ : FEnv) : Prop :=
  ∀ fid, fenvLookup fe₁ fid ≤ fenvLookup fe₂ fid

theorem fenvLe_refl (fe : FEnv) : FEnvLe fe fe :=
  fun _ => fieldFacet_le_refl _

theorem fenvLe_trans {fe₁ fe₂ fe₃ : FEnv} (h1 : FEnvLe fe₁ fe₂) (h2 : FEnvLe fe₂ fe₃) :
    FEnvLe fe₁ fe₃ :=
  fun fid => fieldFacet_le_trans (h1 fid) (h2 fid)

/-- Single-pass S66 expression facet inference preserving separated `(valTaint, elemTaint)`. -/
def inferExpr (fe : FEnv) : Expr → FacetRes
  | .lit _ t => { FacetRes.empty with valTaint := t }
  | .emptyArr t => { FacetRes.empty with valTaint := t, elemTaint := .clean }
  | .var x => (fenvLookup fe x).toFacetRes
  | .add a b =>
      let ra := inferExpr fe a
      let rb := inferExpr fe b
      { FacetRes.empty with valTaint := ra.valTaint.join rb.valTaint }
  | .arrPush arr elem =>
      let ra := inferExpr fe arr
      let re := inferExpr fe elem
      { FacetRes.empty with
        valTaint  := ra.valTaint
        elemTaint := ra.elemTaint.join (re.valTaint.join re.elemTaint) }
  | .arrLen arr =>
      let ra := inferExpr fe arr
      { FacetRes.empty with valTaint := ra.valTaint }
  | .arrGet arr idx =>
      let ra := inferExpr fe arr
      let ri := inferExpr fe idx
      { FacetRes.empty with valTaint := (ra.valTaint.join ra.elemTaint).join ri.valTaint }
  | .ifExpr c t e =>
      let rc := inferExpr fe c
      let rt := inferExpr fe t
      let re := inferExpr fe e
      { FacetRes.empty with
        valTaint  := rc.valTaint.join (rt.valTaint.join re.valTaint)
        elemTaint := rc.valTaint.join (rt.elemTaint.join re.elemTaint) }

/-- S66 `combine_field_res` on a loop result `rr`: looks up full separated `FieldFacet`
    in `rr.fieldFacets` instead of collapsing `valTaint` and `elemTaint`. -/
def combineFieldResS66 (rr : FacetRes) (fid : FieldId) : FacetRes :=
  match lookupFieldFacet rr.fieldFacets fid with
  | some ff => ff.toFacetRes
  | none    => { FacetRes.empty with valTaint := rr.valTaint, elemTaint := rr.elemTaint }

/-- S66 post-loop expression inference using `combineFieldResS66`. -/
def inferPostExprS66 (outerFe : FEnv) (loopRes : FacetRes) : PostExpr → FacetRes
  | .loopField fid =>
      combineFieldResS66 loopRes fid
  | .loopFieldLen fid =>
      let rf := combineFieldResS66 loopRes fid
      { FacetRes.empty with valTaint := rf.valTaint }
  | .loopFieldGet fid idx =>
      let rf := combineFieldResS66 loopRes fid
      let ri := inferExpr outerFe idx
      { FacetRes.empty with valTaint := (rf.valTaint.join rf.elemTaint).join ri.valTaint }

/-- Primed-update map recording separated `(valTaint, elemTaint)` per updated loop field. -/
abbrev PrimedMap := List (FieldId × (Taint × Taint))

def primedLookup (pm : PrimedMap) (fid : FieldId) : Taint × Taint :=
  match pm with
  | [] => (.clean, .clean)
  | (k, v) :: rest => if k == fid then v else primedLookup rest fid

def recordPrimedUpdate (pm : PrimedMap) (fid : FieldId) (vt et : Taint) : PrimedMap :=
  let (pv, pe) := primedLookup pm fid
  (fid, (pv.join vt, pe.join et)) :: pm

theorem primedLookup_record_same (pm : PrimedMap) (fid : FieldId) (vt et : Taint) :
    primedLookup (recordPrimedUpdate pm fid vt et) fid =
      ((primedLookup pm fid).1.join vt, (primedLookup pm fid).2.join et) := by
  simp only [recordPrimedUpdate, primedLookup, nat_beq_refl, ↓reduceIte]

theorem primedLookup_record_other (pm : PrimedMap) (fid k : FieldId) (vt et : Taint)
    (h : fid ≠ k) :
    primedLookup (recordPrimedUpdate pm fid vt et) k = primedLookup pm k := by
  have hbeq : (fid == k) = false := nat_beq_false_of_ne h
  simp [recordPrimedUpdate, primedLookup, hbeq]

theorem primedLookup_record_le (pm : PrimedMap) (fid k : FieldId) (vt et : Taint) :
    (primedLookup pm k).1 ≤ (primedLookup (recordPrimedUpdate pm fid vt et) k).1 ∧
    (primedLookup pm k).2 ≤ (primedLookup (recordPrimedUpdate pm fid vt et) k).2 := by
  cases hbeq : (fid == k) with
  | true =>
    have heq : fid = k := nat_eq_of_beq_eq_true hbeq
    subst heq
    rw [primedLookup_record_same]
    exact ⟨taint_le_join_left _ _, taint_le_join_left _ _⟩
  | false =>
    have hne : fid ≠ k := fun h => by subst h; rw [nat_beq_refl] at hbeq; cases hbeq
    rw [primedLookup_record_other pm fid k vt et hne]
    exact ⟨taint_le_refl _, taint_le_refl _⟩

/-- Abstract initialization of loop fields into `FEnv`. -/
def initLoopFEnv (outerFe : FEnv) (inits : List LoopFieldInit) : FEnv :=
  inits.foldl (fun acc fi => fenvSet acc fi.fid (inferExpr acc fi.initExpr).toFieldFacet) outerFe

/-- Single abstract pass over loop condition and primed updates. -/
def loopPassPrimed (fe : FEnv) (lp : LoopIR) : PrimedMap × Taint :=
  let pct := (inferExpr fe lp.cond).valTaint
  let pm := lp.updates.foldl
    (fun acc u =>
      let ur := inferExpr fe u.rhs
      recordPrimedUpdate acc u.fid ur.valTaint ur.elemTaint)
    []
  (pm, pct)

/-- Monotone join of primed updates `pm` and condition taint `pct` into `fe` for `fids`.
    Returns `(fe', changed)`. Mirrors `loop_apply_primed` in `static_taint_infer_aux.zed`. -/
def loopApplyPrimed (fe : FEnv) (fids : List FieldId) (pm : PrimedMap) (pct : Taint) :
    FEnv × Bool :=
  fids.foldl
    (fun (st : FEnv × Bool) fid =>
      let cur := fenvLookup st.1 fid
      let pv := (primedLookup pm fid).1
      let pe := (primedLookup pm fid).2
      let nv := (cur.valTaint.join pv).join pct
      let ne := (cur.elemTaint.join pe).join pct
      if nv != cur.valTaint || ne != cur.elemTaint then
        (fenvSet st.1 fid { cur with valTaint := nv, elemTaint := ne }, true)
      else
        st)
    (fe, false)

/-- Bounded Kleene fixpoint iteration for loop fields (`loopFixpoint`). -/
def loopFixpoint (fuel : Nat) (fe : FEnv) (ct : Taint) (lp : LoopIR) : FEnv × Taint × Bool :=
  match fuel with
  | 0 => (fe, ct, false)
  | k + 1 =>
      let (pm, pct) := loopPassPrimed fe lp
      let ct' := ct.join pct
      let (fe', ch) := loopApplyPrimed fe lp.fieldIds pm ct'
      if ch then
        loopFixpoint k fe' ct' lp
      else
        (fe', ct', true)

/-- S66 `finish_loop_fields`: builds per-field separated `FieldFacet` list (tainted by `ct`
    without collapsing `valTaint` and `elemTaint`), plus overall joined taint `jt`. -/
def finishLoopFieldsS66 (fe : FEnv) (fids : List FieldId) (ct : Taint) :
    Taint × List (FieldId × FieldFacet) :=
  fids.foldl
    (fun (acc : Taint × List (FieldId × FieldFacet)) fid =>
      let r := fenvLookup fe fid
      let ff := r.taintWithCond ct
      let t := ff.valTaint.join ff.elemTaint
      (acc.1.join t, (fid, ff) :: acc.2))
    (ct, [])

/-- Complete S66 loop facet inference. Default fuel `4 * |fields| + 1` guarantees exact
    fixpoint convergence (proved in Section 7). -/
def inferLoopS66WithFuel (fuel : Nat) (outerFe : FEnv) (lp : LoopIR) : FacetRes :=
  let fe0 := initLoopFEnv outerFe lp.fields
  let (feStar, ctStar, _) := loopFixpoint fuel fe0 .clean lp
  let (jt, ffm) := finishLoopFieldsS66 feStar lp.fieldIds ctStar
  { FacetRes.empty with
    valTaint    := jt
    elemTaint   := jt
    fieldFacets := ffm }

def inferLoopS66 (outerFe : FEnv) (lp : LoopIR) : FacetRes :=
  inferLoopS66WithFuel (4 * lp.fieldIds.length + 1) outerFe lp

/-! ## 5. Legacy Pre-S66 Collapsed Model & Naive Outer-Only Model (for Refutation) -/

/-- Legacy pre-S66 `finish_loop_fields` that collapsed `valTaint` and `elemTaint` into
    a single `Taint` per field (`Map(Str, Str)`). -/
def finishLoopFieldsLegacy (fe : FEnv) (fids : List FieldId) (ct : Taint) :
    Taint × List (FieldId × Taint) :=
  fids.foldl
    (fun (acc : Taint × List (FieldId × Taint)) fid =>
      let r := fenvLookup fe fid
      let t := ct.join (r.valTaint.join r.elemTaint)
      (acc.1.join t, (fid, t) :: acc.2))
    (ct, [])

def lookupLegacyField (m : List (FieldId × Taint)) (fid : FieldId) : Option Taint :=
  match m with
  | [] => none
  | (k, v) :: rest => if k == fid then some v else lookupLegacyField rest fid

def inferPostExprLegacy (outerFe : FEnv) (lp : LoopIR) : PostExpr → FacetRes :=
  let fe0 := initLoopFEnv outerFe lp.fields
  let (feStar, ctStar, _) := loopFixpoint (4 * lp.fieldIds.length + 1) fe0 .clean lp
  let (jt, legacyMap) := finishLoopFieldsLegacy feStar lp.fieldIds ctStar
  fun pe =>
    let proj := fun fid =>
      match lookupLegacyField legacyMap fid with
      | some ft => { FacetRes.empty with valTaint := ft, elemTaint := ft }
      | none    => { FacetRes.empty with valTaint := jt, elemTaint := jt }
    match pe with
    | .loopField fid => proj fid
    | .loopFieldLen fid => { FacetRes.empty with valTaint := (proj fid).valTaint }
    | .loopFieldGet fid idx =>
        let rf := proj fid
        let ri := inferExpr outerFe idx
        { FacetRes.empty with valTaint := (rf.valTaint.join rf.elemTaint).join ri.valTaint }

/-- Naive outer-only model that drops `elemTaint` when projecting a loop field (unsound!). -/
def inferPostExprNaiveOuterOnly (outerFe : FEnv) (lp : LoopIR) : PostExpr → FacetRes :=
  let fe0 := initLoopFEnv outerFe lp.fields
  let (feStar, ctStar, _) := loopFixpoint (4 * lp.fieldIds.length + 1) fe0 .clean lp
  let (_, ffm) := finishLoopFieldsS66 feStar lp.fieldIds ctStar
  fun pe =>
    let proj := fun fid =>
      match lookupFieldFacet ffm fid with
      | some ff => { FacetRes.empty with valTaint := ff.valTaint, elemTaint := .clean }
      | none    => FacetRes.empty
    match pe with
    | .loopField fid => proj fid
    | .loopFieldLen fid => { FacetRes.empty with valTaint := (proj fid).valTaint }
    | .loopFieldGet fid idx =>
        let rf := proj fid
        let ri := inferExpr outerFe idx
        { FacetRes.empty with valTaint := (rf.valTaint.join rf.elemTaint).join ri.valTaint }

/-! ## 6. Soundness & Monotonicity of Expression Evaluation -/

/-- Soundness relation: concrete runtime value `v` is soundly over-approximated by
    separated facet `f` iff outer taint `≤ f.valTaint` and max element taint `≤ f.elemTaint`. -/
def ValApprox (v : RtVal) (f : FieldFacet) : Prop :=
  v.outerTaint ≤ f.valTaint ∧ v.maxElemTaint ≤ f.elemTaint

def EnvApprox (rt : RtEnv) (fe : FEnv) : Prop :=
  ∀ fid, ValApprox (rtLookup rt fid) (fenvLookup fe fid)

theorem valApprox_mono {v : RtVal} {f₁ f₂ : FieldFacet}
    (ha : ValApprox v f₁) (hle : f₁ ≤ f₂) : ValApprox v f₂ :=
  ⟨taint_le_trans ha.1 hle.1, taint_le_trans ha.2 hle.2.1⟩

theorem valApprox_liftCond {v : RtVal} {f : FieldFacet} {c₁ c₂ : Taint}
    (hv : ValApprox v f) (hc : c₁ ≤ c₂) :
    ValApprox (v.liftCond c₁) (f.taintWithCond c₂) := by
  constructor
  · rw [rtVal_liftCond_outer]
    exact taint_join_mono hc hv.1
  · exact taint_le_trans (rtVal_liftCond_elem c₁ v) (taint_join_mono hc hv.2)

theorem envApprox_set {rt : RtEnv} {fe : FEnv} {fid : FieldId} {v : RtVal} {f : FieldFacet}
    (he : EnvApprox rt fe) (hv : ValApprox v f) :
    EnvApprox (rtSet rt fid v) (fenvSet fe fid f) := by
  intro k
  cases hbeq : (fid == k) with
  | true =>
    have heq : fid = k := nat_eq_of_beq_eq_true hbeq
    subst heq
    rw [rtLookup_set_same, fenvLookup_set_same]
    exact hv
  | false =>
    have hne : fid ≠ k := fun h => by subst h; rw [nat_beq_refl] at hbeq; cases hbeq
    rw [rtLookup_set_other rt fid k v hne, fenvLookup_set_other fe fid k f hne]
    exact he k

/-- Expression soundness: `inferExpr` soundly over-approximates `evalExpr` while keeping
    outer (`valTaint`) and element (`elemTaint`) taint separated. -/
theorem inferExpr_sound (rt : RtEnv) (fe : FEnv) (he : EnvApprox rt fe) (e : Expr) :
    ValApprox (evalExpr rt e) (inferExpr fe e).toFieldFacet := by
  induction e with
  | lit v t =>
    exact ⟨taint_le_refl t, taint_le_refl .clean⟩
  | emptyArr t =>
    exact ⟨taint_le_refl t, taint_le_refl .clean⟩
  | var x =>
    exact he x
  | add a b iha ihb =>
    refine ⟨taint_join_mono iha.1 ihb.1, taint_le_refl .clean⟩
  | arrPush arr elem iha ihe =>
    simp only [evalExpr, inferExpr, FacetRes.toFieldFacet]
    cases hva : evalExpr rt arr with
    | vArr o es =>
      have ho : o ≤ (inferExpr fe arr).valTaint := by
        simpa [hva, RtVal.outerTaint, FacetRes.toFieldFacet] using iha.1
      have hes : elemsMaxTaint es ≤ (inferExpr fe arr).elemTaint := by
        simpa [hva, RtVal.maxElemTaint, FacetRes.toFieldFacet] using iha.2
      refine ⟨ho, ?_⟩
      simp only [RtVal.maxElemTaint, elemsMaxTaint_append]
      exact taint_join_mono hes (taint_join_mono ihe.1 ihe.2)
    | vNat n o =>
      have ho : o ≤ (inferExpr fe arr).valTaint := by
        simpa [hva, RtVal.outerTaint, FacetRes.toFieldFacet] using iha.1
      refine ⟨ho, ?_⟩
      simp only [RtVal.maxElemTaint, elemsMaxTaint, taint_join_clean_right]
      exact taint_le_trans (taint_join_mono ihe.1 ihe.2) (taint_le_join_right _ _)
  | arrLen arr iha =>
    simp only [evalExpr, inferExpr, FacetRes.toFieldFacet]
    cases hva : evalExpr rt arr with
    | vArr o es =>
      have ho : o ≤ (inferExpr fe arr).valTaint := by
        simpa [hva, RtVal.outerTaint, FacetRes.toFieldFacet] using iha.1
      exact ⟨ho, taint_le_refl .clean⟩
    | vNat n o =>
      have ho : o ≤ (inferExpr fe arr).valTaint := by
        simpa [hva, RtVal.outerTaint, FacetRes.toFieldFacet] using iha.1
      exact ⟨ho, taint_le_refl .clean⟩
  | arrGet arr idx iha ihi =>
    simp only [evalExpr, inferExpr, FacetRes.toFieldFacet]
    cases hva : evalExpr rt arr with
    | vArr o es =>
      have ho : o ≤ (inferExpr fe arr).valTaint := by
        simpa [hva, RtVal.outerTaint, FacetRes.toFieldFacet] using iha.1
      have hes : elemsMaxTaint es ≤ (inferExpr fe arr).elemTaint := by
        simpa [hva, RtVal.maxElemTaint, FacetRes.toFieldFacet] using iha.2
      have hp : (listGetElem es (evalExpr rt idx).asNat).2 ≤ elemsMaxTaint es :=
        listGetElem_taint_le es _
      refine ⟨taint_join_mono (taint_join_mono ho (taint_le_trans hp hes)) ihi.1,
              taint_le_refl .clean⟩
    | vNat n o =>
      have ho : o ≤ (inferExpr fe arr).valTaint := by
        simpa [hva, RtVal.outerTaint, FacetRes.toFieldFacet] using iha.1
      refine ⟨taint_join_mono (taint_le_trans ho (taint_le_join_left _ _)) ihi.1,
              taint_le_refl .clean⟩
  | ifExpr c t e ihc iht ihe =>
    simp only [evalExpr, inferExpr, FacetRes.toFieldFacet]
    cases hcond : ((evalExpr rt c).asNat == 0) with
    | true =>
      simp only [↓reduceIte]
      have h2 : ValApprox (evalExpr rt e)
          { valTaint := (inferExpr fe t).valTaint.join (inferExpr fe e).valTaint
            elemTaint := (inferExpr fe t).elemTaint.join (inferExpr fe e).elemTaint } :=
        ⟨taint_le_trans ihe.1 (taint_le_join_right _ _),
         taint_le_trans ihe.2 (taint_le_join_right _ _)⟩
      exact valApprox_liftCond h2 ihc.1
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h1 : ValApprox (evalExpr rt t)
          { valTaint := (inferExpr fe t).valTaint.join (inferExpr fe e).valTaint
            elemTaint := (inferExpr fe t).elemTaint.join (inferExpr fe e).elemTaint } :=
        ⟨taint_le_trans iht.1 (taint_le_join_left _ _),
         taint_le_trans iht.2 (taint_le_join_left _ _)⟩
      exact valApprox_liftCond h1 ihc.1

/-- Monotonicity of `inferExpr` with respect to `FEnvLe`. -/
theorem inferExpr_mono {fe₁ fe₂ : FEnv} (hle : FEnvLe fe₁ fe₂) (e : Expr) :
    (inferExpr fe₁ e).toFieldFacet ≤ (inferExpr fe₂ e).toFieldFacet := by
  induction e with
  | lit _ _ => exact fieldFacet_le_refl _
  | emptyArr _ => exact fieldFacet_le_refl _
  | var x => exact hle x
  | add _ _ iha ihb =>
    exact ⟨taint_join_mono iha.1 ihb.1, taint_le_refl _, taint_le_refl _⟩
  | arrPush _ _ iha ihe =>
    exact ⟨iha.1, taint_join_mono iha.2.1 (taint_join_mono ihe.1 ihe.2.1), taint_le_refl _⟩
  | arrLen _ iha =>
    exact ⟨iha.1, taint_le_refl _, taint_le_refl _⟩
  | arrGet _ _ iha ihi =>
    exact ⟨taint_join_mono (taint_join_mono iha.1 iha.2.1) ihi.1,
           taint_le_refl _, taint_le_refl _⟩
  | ifExpr _ _ _ ihc iht ihe =>
    exact ⟨taint_join_mono ihc.1 (taint_join_mono iht.1 ihe.1),
           taint_join_mono ihc.1 (taint_join_mono iht.2.1 ihe.2.1),
           taint_le_refl _⟩

theorem initLoopFEnv_sound (outerRt : RtEnv) (outerFe : FEnv)
    (he : EnvApprox outerRt outerFe) (inits : List LoopFieldInit) :
    EnvApprox (initLoopRtEnv outerRt inits) (initLoopFEnv outerFe inits) := by
  unfold initLoopRtEnv initLoopFEnv
  induction inits generalizing outerRt outerFe with
  | nil => exact he
  | cons fi rest ih =>
    simp only [List.foldl]
    apply ih
    exact envApprox_set he (inferExpr_sound outerRt outerFe he fi.initExpr)

/-! ## 7. Loop Fixpoint Convergence & Multi-Iteration Soundness -/

def envRankSum (fe : FEnv) (fids : List FieldId) : Nat :=
  fids.foldl (fun acc fid => acc + (fenvLookup fe fid).rankSum) 0

private theorem foldl_add_shift (l : List FieldId) (f : FieldId → Nat) (init : Nat) :
    l.foldl (fun acc x => acc + f x) init = init + l.foldl (fun acc x => acc + f x) 0 := by
  induction l generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl, Nat.zero_add]
    rw [ih (init + f x), ih (f x), Nat.add_assoc]

theorem envRankSum_cons (fe : FEnv) (fid : FieldId) (rest : List FieldId) :
    envRankSum fe (fid :: rest) = (fenvLookup fe fid).rankSum + envRankSum fe rest := by
  unfold envRankSum
  simp only [List.foldl, Nat.zero_add]
  exact foldl_add_shift rest (fun x => (fenvLookup fe x).rankSum) _

theorem envRankSum_le_four_mul (fe : FEnv) (fids : List FieldId) :
    envRankSum fe fids ≤ 4 * fids.length := by
  induction fids with
  | nil => simp [envRankSum]
  | cons fid rest ih =>
    rw [envRankSum_cons]
    have h4 : (fenvLookup fe fid).rankSum ≤ 4 := fieldFacet_rankSum_le_four _
    simp only [List.length]
    rw [Nat.mul_succ, Nat.add_comm (4 * rest.length) 4]
    exact Nat.add_le_add h4 ih

theorem envRankSum_mono {fe₁ fe₂ : FEnv} (hle : FEnvLe fe₁ fe₂) (fids : List FieldId) :
    envRankSum fe₁ fids ≤ envRankSum fe₂ fids := by
  induction fids with
  | nil => simp [envRankSum]
  | cons fid rest ih =>
    rw [envRankSum_cons, envRankSum_cons]
    have hf := hle fid
    have hr : (fenvLookup fe₁ fid).rankSum ≤ (fenvLookup fe₂ fid).rankSum :=
      Nat.add_le_add hf.1 hf.2.1
    exact Nat.add_le_add hr ih

theorem envRankSum_strict_lt {fe₁ fe₂ : FEnv} (hle : FEnvLe fe₁ fe₂)
    (fids : List FieldId) (fid : FieldId) (hmem : fid ∈ fids)
    (hlt : (fenvLookup fe₁ fid).rankSum < (fenvLookup fe₂ fid).rankSum) :
    envRankSum fe₁ fids < envRankSum fe₂ fids := by
  induction fids with
  | nil => cases hmem
  | cons hd tl ih =>
    rw [envRankSum_cons, envRankSum_cons]
    rcases List.mem_cons.mp hmem with rfl | htl
    · exact Nat.add_lt_add_of_lt_of_le hlt (envRankSum_mono hle tl)
    · have hf := hle hd
      have hr : (fenvLookup fe₁ hd).rankSum ≤ (fenvLookup fe₂ hd).rankSum :=
        Nat.add_le_add hf.1 hf.2.1
      exact Nat.add_lt_add_of_le_of_lt hr (ih htl)

private def loopApplyStep (pm : PrimedMap) (pct : Taint) (st : FEnv × Bool) (fid : FieldId) :
    FEnv × Bool :=
  let cur := fenvLookup st.1 fid
  let pv := (primedLookup pm fid).1
  let pe := (primedLookup pm fid).2
  let nv := (cur.valTaint.join pv).join pct
  let ne := (cur.elemTaint.join pe).join pct
  if nv != cur.valTaint || ne != cur.elemTaint then
    (fenvSet st.1 fid { cur with valTaint := nv, elemTaint := ne }, true)
  else
    st

private theorem loopApplyStep_inflates (pm : PrimedMap) (pct : Taint)
    (st : FEnv × Bool) (fid : FieldId) :
    FEnvLe st.1 (loopApplyStep pm pct st fid).1 := by
  unfold loopApplyStep
  dsimp only
  cases hcond : (((fenvLookup st.1 fid).valTaint.join (primedLookup pm fid).1).join pct != (fenvLookup st.1 fid).valTaint ||
                 ((fenvLookup st.1 fid).elemTaint.join (primedLookup pm fid).2).join pct != (fenvLookup st.1 fid).elemTaint) with
  | true =>
    simp only [↓reduceIte]
    intro k
    cases hbeq : (fid == k) with
    | true =>
      have heq : fid = k := nat_eq_of_beq_eq_true hbeq
      subst heq
      rw [fenvLookup_set_same]
      refine ⟨taint_le_trans (taint_le_join_left _ _) (taint_le_join_left _ _),
              taint_le_trans (taint_le_join_left _ _) (taint_le_join_left _ _),
              taint_le_refl _⟩
    | false =>
      have hne : fid ≠ k := fun h => by subst h; rw [nat_beq_refl] at hbeq; cases hbeq
      rw [fenvLookup_set_other _ _ _ _ hne]
      exact fieldFacet_le_refl _
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    exact fenvLe_refl _

private theorem loopApplyStep_flag_mono (pm : PrimedMap) (pct : Taint)
    (st : FEnv × Bool) (fid : FieldId) (h : st.2 = true) :
    (loopApplyStep pm pct st fid).2 = true := by
  unfold loopApplyStep
  dsimp only
  cases hcond : (((fenvLookup st.1 fid).valTaint.join (primedLookup pm fid).1).join pct != (fenvLookup st.1 fid).valTaint ||
                 ((fenvLookup st.1 fid).elemTaint.join (primedLookup pm fid).2).join pct != (fenvLookup st.1 fid).elemTaint) with
  | true => simp only [↓reduceIte]
  | false => simp only [Bool.false_eq_true, ↓reduceIte]; exact h

private theorem loopApplyStep_strict_rank (pm : PrimedMap) (pct : Taint)
    (st : FEnv × Bool) (fid : FieldId)
    (hch : st.2 = false) (hch' : (loopApplyStep pm pct st fid).2 = true) :
    (fenvLookup st.1 fid).rankSum < (fenvLookup (loopApplyStep pm pct st fid).1 fid).rankSum := by
  unfold loopApplyStep at hch' ⊢
  dsimp only at hch' ⊢
  cases hcond : (((fenvLookup st.1 fid).valTaint.join (primedLookup pm fid).1).join pct != (fenvLookup st.1 fid).valTaint ||
                 ((fenvLookup st.1 fid).elemTaint.join (primedLookup pm fid).2).join pct != (fenvLookup st.1 fid).elemTaint) with
  | true =>
    simp only [↓reduceIte, fenvLookup_set_same, FieldFacet.rankSum]
    have hlv : (fenvLookup st.1 fid).valTaint ≤
        ((fenvLookup st.1 fid).valTaint.join (primedLookup pm fid).1).join pct :=
      taint_le_trans (taint_le_join_left _ _) (taint_le_join_left _ _)
    have hle : (fenvLookup st.1 fid).elemTaint ≤
        ((fenvLookup st.1 fid).elemTaint.join (primedLookup pm fid).2).join pct :=
      taint_le_trans (taint_le_join_left _ _) (taint_le_join_left _ _)
    rcases Bool.or_eq_true_iff.mp hcond with hv | he
    · have hnev : (fenvLookup st.1 fid).valTaint ≠
          ((fenvLookup st.1 fid).valTaint.join (primedLookup pm fid).1).join pct :=
        Ne.symm (taint_ne_of_bne hv)
      exact Nat.add_lt_add_of_lt_of_le (taint_rank_lt_of_le_ne hlv hnev) hle
    · have hnee : (fenvLookup st.1 fid).elemTaint ≠
          ((fenvLookup st.1 fid).elemTaint.join (primedLookup pm fid).2).join pct :=
        Ne.symm (taint_ne_of_bne he)
      exact Nat.add_lt_add_of_le_of_lt hlv (taint_rank_lt_of_le_ne hle hnee)
  | false =>
    simp only [hcond, Bool.false_eq_true, ↓reduceIte] at hch'
    rw [hch] at hch'; cases hch'

private theorem loopApplyFold_props (pm : PrimedMap) (pct : Taint)
    (allFids fids : List FieldId) (hsub : ∀ x, x ∈ fids → x ∈ allFids)
    (st : FEnv × Bool) :
    FEnvLe st.1 (fids.foldl (loopApplyStep pm pct) st).1 ∧
    (st.2 = true → (fids.foldl (loopApplyStep pm pct) st).2 = true) ∧
    (st.2 = false → (fids.foldl (loopApplyStep pm pct) st).2 = true →
      envRankSum st.1 allFids < envRankSum (fids.foldl (loopApplyStep pm pct) st).1 allFids) := by
  induction fids generalizing st with
  | nil =>
    refine ⟨fenvLe_refl _, fun h => h, fun h0 h1 => by simp [h0] at h1⟩
  | cons fid rest ih =>
    simp only [List.foldl]
    have hsub' : ∀ x, x ∈ rest → x ∈ allFids := fun x hx => hsub x (List.mem_cons_of_mem _ hx)
    have hstep := loopApplyStep_inflates pm pct st fid
    have ⟨hrestLe, hrestFlag, hrestLt⟩ := ih hsub' (loopApplyStep pm pct st fid)
    refine ⟨fenvLe_trans hstep hrestLe,
            fun h => hrestFlag (loopApplyStep_flag_mono pm pct st fid h),
            fun h0 h1 => ?_⟩
    cases hmid : (loopApplyStep pm pct st fid).2 with
    | false =>
      have hlt := hrestLt hmid h1
      exact Nat.lt_of_le_of_lt (envRankSum_mono hstep allFids) hlt
    | true =>
      have hltStep := loopApplyStep_strict_rank pm pct st fid h0 hmid
      have hltSum := envRankSum_strict_lt hstep allFids fid (hsub fid (List.mem_cons_self ..)) hltStep
      exact Nat.lt_of_lt_of_le hltSum (envRankSum_mono hrestLe allFids)

theorem loopApplyPrimed_inflates (fe : FEnv) (fids : List FieldId) (pm : PrimedMap) (pct : Taint) :
    FEnvLe fe (loopApplyPrimed fe fids pm pct).1 :=
  (loopApplyFold_props pm pct fids fids (fun _ h => h) (fe, false)).1

theorem loopApplyPrimed_strict_rank (fe : FEnv) (fids : List FieldId) (pm : PrimedMap) (pct : Taint)
    (hch : (loopApplyPrimed fe fids pm pct).2 = true) :
    envRankSum fe fids < envRankSum (loopApplyPrimed fe fids pm pct).1 fids :=
  (loopApplyFold_props pm pct fids fids (fun _ h => h) (fe, false)).2.2 rfl hch

private theorem nat_sub_succ_le_of_lt {m a b k : Nat}
    (ha : a ≤ m) (hlt : a < b) (hfuel : m + 1 - a ≤ k + 1) :
    m + 1 - b ≤ k := by
  have h1 : m + 1 - b + 1 ≤ m + 1 - a := by
    have hbm : a + 1 ≤ b := hlt
    have hsub1 : m + 1 - b ≤ m + 1 - (a + 1) := Nat.sub_le_sub_left hbm (m + 1)
    have hsub2 : m + 1 - (a + 1) + 1 = m + 1 - a := by
      have h1le : 1 ≤ m + 1 - a :=
        Nat.le_sub_of_add_le (by rw [Nat.add_comm 1 a]; exact Nat.add_le_add_right ha 1)
      rw [Nat.sub_add_eq, Nat.sub_add_cancel h1le]
    exact Nat.le_trans (Nat.add_le_add_right hsub1 1) (Nat.le_of_eq hsub2)
  exact Nat.le_of_succ_le_succ (Nat.le_trans h1 hfuel)

/-- Bounded convergence (totality) theorem: `loopFixpoint` ALWAYS converges (`converged = true`)
    whenever `fuel ≥ 4 * |fields| + 1 - envRankSum fe fids`. -/
theorem loopFixpoint_converges_aux (fuel : Nat) (fe : FEnv) (ct : Taint) (lp : LoopIR)
    (hfuel : 4 * lp.fieldIds.length + 1 - envRankSum fe lp.fieldIds ≤ fuel) :
    (loopFixpoint fuel fe ct lp).2.2 = true := by
  induction fuel generalizing fe ct with
  | zero =>
    have hbound := envRankSum_le_four_mul fe lp.fieldIds
    have hpos : 1 ≤ 4 * lp.fieldIds.length + 1 - envRankSum fe lp.fieldIds :=
      Nat.le_sub_of_add_le (by rw [Nat.add_comm 1 _]; exact Nat.add_le_add_right hbound 1)
    have hcontra : 1 ≤ 0 := Nat.le_trans hpos hfuel
    cases hcontra
  | succ k ih =>
    unfold loopFixpoint
    dsimp only
    cases hch : (loopApplyPrimed fe lp.fieldIds (loopPassPrimed fe lp).1
                   (ct.join (loopPassPrimed fe lp).2)).2 with
    | false => rfl
    | true =>
      have hlt := loopApplyPrimed_strict_rank fe lp.fieldIds (loopPassPrimed fe lp).1
                    (ct.join (loopPassPrimed fe lp).2) hch
      have hbound := envRankSum_le_four_mul fe lp.fieldIds
      apply ih
      exact nat_sub_succ_le_of_lt hbound hlt hfuel

theorem loopFixpoint_converges (fe : FEnv) (ct : Taint) (lp : LoopIR) :
    (loopFixpoint (4 * lp.fieldIds.length + 1) fe ct lp).2.2 = true :=
  loopFixpoint_converges_aux (4 * lp.fieldIds.length + 1) fe ct lp (Nat.sub_le _ _)

/-- A pair `(feStar, ctStar)` is a sound post-fixpoint of `lp` starting from `fe0` iff it
    dominates `fe0`, its condition taint dominates `(inferExpr feStar lp.cond).valTaint`,
    and every loop update's inferred `(valTaint, elemTaint)` lifted by `ctStar` is absorbed
    by `feStar`. -/
structure IsLoopPostFixpoint (fe0 : FEnv) (lp : LoopIR) (feStar : FEnv) (ctStar : Taint) : Prop where
  domInit : FEnvLe fe0 feStar
  domCond : (inferExpr feStar lp.cond).valTaint ≤ ctStar
  domUpd  : ∀ u ∈ lp.updates,
    (inferExpr feStar u.rhs).toFieldFacet.taintWithCond ctStar ≤ fenvLookup feStar u.fid

/-- Helper: applying concrete loop updates preserves `EnvApprox` with respect to any
    post-fixpoint `(feStar, ctStar)`. -/
theorem applyLoopRtUpdates_sound (snap : RtEnv) (feStar : FEnv) (ct ctStar : Taint)
    (upds : List LoopUpdate)
    (hsnap : EnvApprox snap feStar)
    (hct : ct ≤ ctStar)
    (hdom : ∀ u ∈ upds,
      (inferExpr feStar u.rhs).toFieldFacet.taintWithCond ctStar ≤ fenvLookup feStar u.fid) :
    EnvApprox (applyLoopRtUpdates snap ct upds) feStar := by
  unfold applyLoopRtUpdates
  have hgen : ∀ (acc : RtEnv), EnvApprox acc feStar →
      EnvApprox (upds.foldl (fun a u => rtSet a u.fid ((evalExpr snap u.rhs).liftCond ct)) acc) feStar := by
    induction upds with
    | nil => intro acc hacc; exact hacc
    | cons u rest ih =>
      intro acc hacc
      simp only [List.foldl]
      apply ih (fun u' hu' => hdom u' (List.mem_cons_of_mem _ hu'))
      intro k
      cases hbeq : (u.fid == k) with
      | true =>
        have heq : u.fid = k := nat_eq_of_beq_eq_true hbeq
        subst heq
        rw [rtLookup_set_same]
        have hrhs := inferExpr_sound snap feStar hsnap u.rhs
        have hlift := valApprox_liftCond hrhs hct
        exact valApprox_mono hlift (hdom u (List.mem_cons_self ..))
      | false =>
        have hne : u.fid ≠ k := fun h => by subst h; rw [nat_beq_refl] at hbeq; cases hbeq
        rw [rtLookup_set_other _ _ _ _ hne]
        exact hacc k
  exact hgen snap hsnap

/-- Multi-iteration concrete loop soundness: for ANY iteration bound `n : Nat`, concrete
    execution `execLoopAux n st accCt lp` is soundly over-approximated by
    `(fenvLookup feStar fid).taintWithCond ctStar` for EVERY field `fid`! -/
theorem execLoopAux_sound (n : Nat) (st : RtEnv) (accCt : Taint) (lp : LoopIR)
    (fe0 feStar : FEnv) (ctStar : Taint)
    (hpf : IsLoopPostFixpoint fe0 lp feStar ctStar)
    (hst : EnvApprox st feStar)
    (hct : accCt ≤ ctStar) :
    ∀ fid, ValApprox (rtLookup (execLoopAux n st accCt lp) fid)
             ((fenvLookup feStar fid).taintWithCond ctStar) := by
  induction n generalizing st accCt with
  | zero =>
    intro fid
    simp only [execLoopAux]
    have hlift := rtLookup_liftEnv accCt st fid
    have hcur := hst fid
    exact ⟨taint_le_trans hlift.1 (taint_join_mono hct hcur.1),
           taint_le_trans hlift.2 (taint_join_mono hct hcur.2)⟩
  | succ k ih =>
    simp only [execLoopAux]
    have hcond : (evalExpr st lp.cond).outerTaint ≤ ctStar :=
      taint_le_trans (inferExpr_sound st feStar hst lp.cond).1 hpf.domCond
    have hct' : accCt.join (evalExpr st lp.cond).outerTaint ≤ ctStar :=
      (taint_join_lub _ _ _).mp ⟨hct, hcond⟩
    cases hzero : ((evalExpr st lp.cond).asNat == 0) with
    | true =>
      simp only [↓reduceIte]
      intro fid
      have hlift := rtLookup_liftEnv (accCt.join (evalExpr st lp.cond).outerTaint) st fid
      have hcur := hst fid
      exact ⟨taint_le_trans hlift.1 (taint_join_mono hct' hcur.1),
             taint_le_trans hlift.2 (taint_join_mono hct' hcur.2)⟩
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      apply ih
      · exact applyLoopRtUpdates_sound st feStar _ ctStar lp.updates hst hct' hpf.domUpd
      · exact hct'

private def memDecNat (x : Nat) : List Nat → Bool
  | []      => false
  | y :: ys => if y == x then true else memDecNat x ys

private theorem memDecNat_true_iff (x : Nat) (l : List Nat) :
    memDecNat x l = true ↔ x ∈ l := by
  induction l with
  | nil =>
    simp [memDecNat]
  | cons y ys ih =>
    simp only [memDecNat]
    cases hy : (y == x) with
    | true =>
      have heq : y = x := nat_eq_of_beq_eq_true hy
      subst heq
      simp
    | false =>
      have hne : x ≠ y := fun h => by
        subst h
        rw [nat_beq_refl] at hy; cases hy
      simp [ih, hne]

/-- Lookup lemma for `finishLoopFieldsS66`: for any `fid ∈ fids`, `lookupFieldFacet`
    returns the exact separated `(fenvLookup fe fid).taintWithCond ct`! -/
theorem lookupFieldFacet_finishLoopFieldsS66 (fe : FEnv) (fids : List FieldId) (ct : Taint)
    (fid : FieldId) (hmem : fid ∈ fids) :
    lookupFieldFacet (finishLoopFieldsS66 fe fids ct).2 fid =
      some ((fenvLookup fe fid).taintWithCond ct) := by
  unfold finishLoopFieldsS66
  have hgen : ∀ (l : List FieldId) (acc : Taint × List (FieldId × FieldFacet)),
      (fid ∈ l → lookupFieldFacet
        (l.foldl (fun a k =>
          let ff := (fenvLookup fe k).taintWithCond ct
          (a.1.join (ff.valTaint.join ff.elemTaint), (k, ff) :: a.2)) acc).2 fid =
        some ((fenvLookup fe fid).taintWithCond ct)) ∧
      (fid ∉ l → lookupFieldFacet
        (l.foldl (fun a k =>
          let ff := (fenvLookup fe k).taintWithCond ct
          (a.1.join (ff.valTaint.join ff.elemTaint), (k, ff) :: a.2)) acc).2 fid =
        lookupFieldFacet acc.2 fid) := by
    intro l
    induction l with
    | nil =>
      intro acc
      exact ⟨fun h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
    | cons hd tl ih =>
      intro acc
      simp only [List.foldl]
      have htl := ih (acc.1.join (((fenvLookup fe hd).taintWithCond ct).valTaint.join
                                  ((fenvLookup fe hd).taintWithCond ct).elemTaint),
                      (hd, (fenvLookup fe hd).taintWithCond ct) :: acc.2)
      constructor
      · intro hm
        cases hdec : memDecNat fid tl with
        | true =>
          exact htl.1 ((memDecNat_true_iff fid tl).mp hdec)
        | false =>
          have hnt : fid ∉ tl := fun h => by
            have ht := (memDecNat_true_iff fid tl).mpr h
            rw [hdec] at ht; cases ht
          rcases List.mem_cons.mp hm with rfl | hmem_tl
          · rw [htl.2 hnt]
            simp only [lookupFieldFacet, nat_beq_refl, ↓reduceIte]
          · exact False.elim (hnt hmem_tl)
      · intro hnm
        have hne : hd ≠ fid := fun heq => hnm (heq ▸ List.mem_cons_self ..)
        have hnt : fid ∉ tl := fun h => hnm (List.mem_cons_of_mem _ h)
        rw [htl.2 hnt]
        have hbeq : (hd == fid) = false := nat_beq_false_of_ne hne
        simp [lookupFieldFacet, hbeq]
  exact (hgen fids (ct, [])).1 hmem

/-- End-to-end S66 soundness for post-loop field projection, `.len`, and indexing `[idx]`
    across arbitrary concrete loop iteration counts `n : Nat`. -/
theorem s66_postExpr_sound (n : Nat) (outerRt : RtEnv) (outerFe : FEnv) (lp : LoopIR)
    (feStar : FEnv) (ctStar : Taint)
    (houter : EnvApprox outerRt outerFe)
    (hpf : IsLoopPostFixpoint (initLoopFEnv outerFe lp.fields) lp feStar ctStar)
    (pe : PostExpr)
    (hvalid : match pe with
      | .loopField fid | .loopFieldLen fid | .loopFieldGet fid _ => fid ∈ lp.fieldIds) :
    let (jt, ffm) := finishLoopFieldsS66 feStar lp.fieldIds ctStar
    let loopRes : FacetRes := { FacetRes.empty with valTaint := jt, elemTaint := jt, fieldFacets := ffm }
    ValApprox (evalPostExpr outerRt (execLoop n outerRt lp) pe)
      (inferPostExprS66 outerFe loopRes pe).toFieldFacet := by
  dsimp only
  have hinitRt : EnvApprox (initLoopRtEnv outerRt lp.fields) (initLoopFEnv outerFe lp.fields) :=
    initLoopFEnv_sound outerRt outerFe houter lp.fields
  have hinitStar : EnvApprox (initLoopRtEnv outerRt lp.fields) feStar :=
    fun fid => valApprox_mono (hinitRt fid) (hpf.domInit fid)
  have hloop : ∀ fid, ValApprox (rtLookup (execLoop n outerRt lp) fid)
                        ((fenvLookup feStar fid).taintWithCond ctStar) :=
    execLoopAux_sound n (initLoopRtEnv outerRt lp.fields) .clean lp
      (initLoopFEnv outerFe lp.fields) feStar ctStar hpf hinitStar (taint_clean_le _)
  cases pe with
  | loopField fid =>
    simp only [evalPostExpr, inferPostExprS66, combineFieldResS66,
               lookupFieldFacet_finishLoopFieldsS66 feStar lp.fieldIds ctStar fid hvalid]
    exact hloop fid
  | loopFieldLen fid =>
    simp only [evalPostExpr, inferPostExprS66, combineFieldResS66,
               lookupFieldFacet_finishLoopFieldsS66 feStar lp.fieldIds ctStar fid hvalid,
               FieldFacet.toFacetRes, FacetRes.toFieldFacet]
    have hf := hloop fid
    cases hrt : rtLookup (execLoop n outerRt lp) fid with
    | vArr o es =>
      exact ⟨by simpa [hrt, RtVal.outerTaint] using hf.1, taint_le_refl .clean⟩
    | vNat v o =>
      exact ⟨by simpa [hrt, RtVal.outerTaint] using hf.1, taint_le_refl .clean⟩
  | loopFieldGet fid idx =>
    simp only [evalPostExpr, inferPostExprS66, combineFieldResS66,
               lookupFieldFacet_finishLoopFieldsS66 feStar lp.fieldIds ctStar fid hvalid,
               FieldFacet.toFacetRes, FacetRes.toFieldFacet]
    have hf := hloop fid
    have hi := inferExpr_sound outerRt outerFe houter idx
    cases hrt : rtLookup (execLoop n outerRt lp) fid with
    | vArr o es =>
      have ho : o ≤ ((fenvLookup feStar fid).taintWithCond ctStar).valTaint := by
        simpa [hrt, RtVal.outerTaint] using hf.1
      have he : elemsMaxTaint es ≤ ((fenvLookup feStar fid).taintWithCond ctStar).elemTaint := by
        simpa [hrt, RtVal.maxElemTaint] using hf.2
      have hp := listGetElem_taint_le es (evalExpr outerRt idx).asNat
      exact ⟨taint_join_mono (taint_join_mono ho (taint_le_trans hp he)) hi.1,
             taint_le_refl .clean⟩
    | vNat v o =>
      have ho : o ≤ ((fenvLookup feStar fid).taintWithCond ctStar).valTaint := by
        simpa [hrt, RtVal.outerTaint] using hf.1
      exact ⟨taint_join_mono (taint_le_trans ho (taint_le_join_left _ _)) hi.1,
             taint_le_refl .clean⟩

/-! ## 8. Non-Collapse, Cross-Field Isolation & Control-Flow Non-Interference -/

/-- Zero outer-vs-element taint collapse: if field `fid` has clean outer taint and secret
    element taint under a clean loop guard, `lp.fid.len` stays `.clean` while `lp.fid[idx]`
    remains `.secret`. -/
theorem s66_outer_taint_no_collapse (outerFe : FEnv) (feStar : FEnv) (fids : List FieldId)
    (fid : FieldId) (idx : Expr)
    (hmem : fid ∈ fids)
    (hval : (fenvLookup feStar fid).valTaint = .clean)
    (helem : (fenvLookup feStar fid).elemTaint = .secret) :
    let (jt, ffm) := finishLoopFieldsS66 feStar fids .clean
    let loopRes : FacetRes := { FacetRes.empty with valTaint := jt, elemTaint := jt, fieldFacets := ffm }
    (inferPostExprS66 outerFe loopRes (.loopField fid)).valTaint = .clean ∧
    (inferPostExprS66 outerFe loopRes (.loopField fid)).elemTaint = .secret ∧
    (inferPostExprS66 outerFe loopRes (.loopFieldLen fid)).valTaint = .clean ∧
    (inferPostExprS66 outerFe loopRes (.loopFieldGet fid idx)).valTaint = .secret := by
  dsimp only
  simp only [inferPostExprS66, combineFieldResS66,
             lookupFieldFacet_finishLoopFieldsS66 feStar fids .clean fid hmem,
             FieldFacet.toFacetRes, FieldFacet.taintWithCond, hval, helem,
             Taint.join]
  exact ⟨trivial, trivial, trivial, trivial⟩

/-- Cross-field isolation: a clean loop field `fClean` in the same loop as an arbitrary
    secret field retains `(clean, clean)` when the loop condition is clean. -/
theorem s66_cross_field_isolation (outerFe : FEnv) (feStar : FEnv) (fids : List FieldId)
    (fClean : FieldId)
    (hmem : fClean ∈ fids)
    (hval : (fenvLookup feStar fClean).valTaint = .clean)
    (helem : (fenvLookup feStar fClean).elemTaint = .clean) :
    let (jt, ffm) := finishLoopFieldsS66 feStar fids .clean
    let loopRes : FacetRes := { FacetRes.empty with valTaint := jt, elemTaint := jt, fieldFacets := ffm }
    (inferPostExprS66 outerFe loopRes (.loopField fClean)).valTaint = .clean ∧
    (inferPostExprS66 outerFe loopRes (.loopField fClean)).elemTaint = .clean := by
  dsimp only
  simp only [inferPostExprS66, combineFieldResS66,
             lookupFieldFacet_finishLoopFieldsS66 feStar fids .clean fClean hmem,
             FieldFacet.toFacetRes, FieldFacet.taintWithCond, hval, helem,
             taint_join_clean_left]
  exact ⟨trivial, trivial⟩

/-- Control-flow non-interference: when the loop guard is `.secret`, EVERY loop field's
    `valTaint`, `elemTaint`, and `.len` become `.secret`. -/
theorem s66_secret_cond_taints_both (outerFe : FEnv) (feStar : FEnv) (fids : List FieldId)
    (fid : FieldId) (hmem : fid ∈ fids) :
    let (jt, ffm) := finishLoopFieldsS66 feStar fids .secret
    let loopRes : FacetRes := { FacetRes.empty with valTaint := jt, elemTaint := jt, fieldFacets := ffm }
    (inferPostExprS66 outerFe loopRes (.loopField fid)).valTaint = .secret ∧
    (inferPostExprS66 outerFe loopRes (.loopField fid)).elemTaint = .secret ∧
    (inferPostExprS66 outerFe loopRes (.loopFieldLen fid)).valTaint = .secret := by
  dsimp only
  simp only [inferPostExprS66, combineFieldResS66,
             lookupFieldFacet_finishLoopFieldsS66 feStar fids .secret fid hmem,
             FieldFacet.toFacetRes, FieldFacet.taintWithCond]
  exact ⟨(taint_secret_absorbing _).2, (taint_secret_absorbing _).2, (taint_secret_absorbing _).2⟩

/-! ## 9. Executable Counterexamples & Refutations via `decide` -/

private def fidArr : FieldId := 0
private def fidCnt : FieldId := 1
private def fidBuf : FieldId := 2
private def fidOut : FieldId := 3

/-- Example 1: Public-length array accumulating secret elements alongside a clean counter.
    `initial .arr = []; initial .cnt = 0; while 1; arr' = arr.push(secret(42)); cnt' = cnt + 1;` -/
private def loopSecretElemsPublicLen : LoopIR :=
  { fields  := [⟨fidArr, .emptyArr .clean⟩, ⟨fidCnt, .lit 0 .clean⟩]
    cond    := .lit 1 .clean
    updates := [⟨fidArr, .arrPush (.var fidArr) (.lit 42 .secret)⟩,
                ⟨fidCnt, .add (.var fidCnt) (.lit 1 .clean)⟩] }

/-- Refutation 1a: Legacy pre-S66 `finish_loop_fields` falsely collapses `arr.len` to `.secret`! -/
theorem refutation_legacy_collapses_public_array_len :
    (inferPostExprLegacy [] loopSecretElemsPublicLen (.loopFieldLen fidArr)).valTaint = .secret := by
  decide

/-- Positive S66 witness 1b: S66 keeps `arr.len` `.clean`, `arr[0]` `.secret`, and `cnt` `.clean`. -/
theorem s66_preserves_public_len_and_secret_elem :
    let res := inferLoopS66 [] loopSecretElemsPublicLen
    (inferPostExprS66 [] res (.loopField fidArr)).valTaint = .clean ∧
    (inferPostExprS66 [] res (.loopField fidArr)).elemTaint = .secret ∧
    (inferPostExprS66 [] res (.loopFieldLen fidArr)).valTaint = .clean ∧
    (inferPostExprS66 [] res (.loopFieldGet fidArr (.lit 0 .clean))).valTaint = .secret ∧
    (inferPostExprS66 [] res (.loopField fidCnt)).valTaint = .clean := by
  decide

/-- Refutation 2: Naive outer-only projection is UNSOUND — it infers `arr[0]` as `.clean`
    while 2 concrete loop iterations produce `RtVal.vNat 42 .secret`! -/
theorem refutation_naive_outer_only_unsound_secret_leak :
    (inferPostExprNaiveOuterOnly [] loopSecretElemsPublicLen
      (.loopFieldGet fidArr (.lit 0 .clean))).valTaint = .clean ∧
    (evalPostExpr [] (execLoop 2 [] loopSecretElemsPublicLen)
      (.loopFieldGet fidArr (.lit 0 .clean))).outerTaint = .secret := by
  decide

/-- Example 3: Multi-iteration cross-field propagation:
    Iter 1: `arr` gets secret element;
    Iter 2: `buf` copies `arr` (keeps `buf.valTaint = clean`, `buf.elemTaint = secret`);
    Iter 3: `out` reads `buf[0]` (`out.valTaint = secret`). -/
private def loopMultiIterChain : LoopIR :=
  { fields  := [⟨fidArr, .emptyArr .clean⟩,
                ⟨fidBuf, .emptyArr .clean⟩,
                ⟨fidOut, .lit 0 .clean⟩]
    cond    := .lit 1 .clean
    updates := [⟨fidArr, .arrPush (.var fidArr) (.lit 99 .secret)⟩,
                ⟨fidBuf, .var fidArr⟩,
                ⟨fidOut, .arrGet (.var fidBuf) (.lit 0 .clean)⟩] }

/-- Refutation 3a: Single-pass (fuel = 1) misses transitive multi-iteration flow into `out`! -/
theorem refutation_single_pass_misses_multi_iter_taint :
    let res1 := inferLoopS66WithFuel 1 [] loopMultiIterChain
    (inferPostExprS66 [] res1 (.loopField fidOut)).valTaint = .clean ∧
    (evalPostExpr [] (execLoop 4 [] loopMultiIterChain) (.loopField fidOut)).outerTaint = .secret := by
  decide

/-- Positive S66 witness 3b: S66 fixpoint converges across all 3 hops without taint collapse:
    `arr.len = clean`, `buf.len = clean`, `buf[0] = secret`, `out = secret`. -/
theorem s66_multi_iter_chain_exact_separation :
    let res := inferLoopS66 [] loopMultiIterChain
    (inferPostExprS66 [] res (.loopFieldLen fidArr)).valTaint = .clean ∧
    (inferPostExprS66 [] res (.loopFieldLen fidBuf)).valTaint = .clean ∧
    (inferPostExprS66 [] res (.loopFieldGet fidBuf (.lit 0 .clean))).valTaint = .secret ∧
    (inferPostExprS66 [] res (.loopField fidOut)).valTaint = .secret ∧
    (evalPostExpr [] (execLoop 4 [] loopMultiIterChain) (.loopFieldLen fidBuf)).outerTaint = .clean ∧
    (evalPostExpr [] (execLoop 4 [] loopMultiIterChain) (.loopField fidOut)).outerTaint = .secret := by
  decide

/-- Example 4: Secret loop guard (`while secret(1)`) pushing clean elements. -/
private def loopSecretGuard : LoopIR :=
  { fields  := [⟨fidArr, .emptyArr .clean⟩]
    cond    := .lit 1 .secret
    updates := [⟨fidArr, .arrPush (.var fidArr) (.lit 7 .clean)⟩] }

/-- Positive S66 witness 4: Secret loop guard taints `arr.len` as `.secret` (non-interference). -/
theorem s66_secret_guard_taints_len :
    let res := inferLoopS66 [] loopSecretGuard
    (inferPostExprS66 [] res (.loopFieldLen fidArr)).valTaint = .secret ∧
    (evalPostExpr [] (execLoop 2 [] loopSecretGuard) (.loopFieldLen fidArr)).outerTaint = .secret := by
  decide

/-! ## 10. Master S66 Soundness & Non-Collapse Theorem -/

/-- Master CLAUDE_AUDIT S66 theorem bundling:
    (1) Expression soundness preserving outer vs. element taint separation,
    (2) Bounded fixpoint convergence in `≤ 4 * |fields| + 1` steps,
    (3) Arbitrary-iteration concrete soundness for post-loop `.f`, `.f.len`, and `.f[i]`,
    (4) Zero outer-vs-element taint collapse for clean-spine secret-element loop fields,
    (5) Cross-field isolation for clean sibling fields, and
    (6) Secret loop-guard control-flow non-interference. -/
theorem s66_loop_field_facet_res_sound :
    (∀ (rt : RtEnv) (fe : FEnv) (e : Expr),
      EnvApprox rt fe → ValApprox (evalExpr rt e) (inferExpr fe e).toFieldFacet) ∧
    (∀ (fe : FEnv) (ct : Taint) (lp : LoopIR),
      (loopFixpoint (4 * lp.fieldIds.length + 1) fe ct lp).2.2 = true) ∧
    (∀ (n : Nat) (outerRt : RtEnv) (outerFe : FEnv) (lp : LoopIR)
       (feStar : FEnv) (ctStar : Taint) (pe : PostExpr),
      EnvApprox outerRt outerFe →
      IsLoopPostFixpoint (initLoopFEnv outerFe lp.fields) lp feStar ctStar →
      (match pe with
        | .loopField fid | .loopFieldLen fid | .loopFieldGet fid _ => fid ∈ lp.fieldIds) →
      let (jt, ffm) := finishLoopFieldsS66 feStar lp.fieldIds ctStar
      let loopRes : FacetRes := { FacetRes.empty with valTaint := jt, elemTaint := jt, fieldFacets := ffm }
      ValApprox (evalPostExpr outerRt (execLoop n outerRt lp) pe)
        (inferPostExprS66 outerFe loopRes pe).toFieldFacet) ∧
    (∀ (outerFe feStar : FEnv) (fids : List FieldId) (fid : FieldId) (idx : Expr),
      fid ∈ fids →
      (fenvLookup feStar fid).valTaint = .clean →
      (fenvLookup feStar fid).elemTaint = .secret →
      let (jt, ffm) := finishLoopFieldsS66 feStar fids .clean
      let loopRes : FacetRes := { FacetRes.empty with valTaint := jt, elemTaint := jt, fieldFacets := ffm }
      (inferPostExprS66 outerFe loopRes (.loopFieldLen fid)).valTaint = .clean ∧
      (inferPostExprS66 outerFe loopRes (.loopFieldGet fid idx)).valTaint = .secret) ∧
    (∀ (outerFe feStar : FEnv) (fids : List FieldId) (fid : FieldId),
      fid ∈ fids →
      let (jt, ffm) := finishLoopFieldsS66 feStar fids .secret
      let loopRes : FacetRes := { FacetRes.empty with valTaint := jt, elemTaint := jt, fieldFacets := ffm }
      (inferPostExprS66 outerFe loopRes (.loopFieldLen fid)).valTaint = .secret) :=
  ⟨fun rt fe e h => inferExpr_sound rt fe h e,
   fun fe ct lp => loopFixpoint_converges fe ct lp,
   fun n outerRt outerFe lp feStar ctStar pe houter hpf hvalid =>
     s66_postExpr_sound n outerRt outerFe lp feStar ctStar houter hpf pe hvalid,
   fun outerFe feStar fids fid idx hmem hv he =>
     let h := s66_outer_taint_no_collapse outerFe feStar fids fid idx hmem hv he
     ⟨h.2.2.1, h.2.2.2⟩,
   fun outerFe feStar fids fid hmem =>
     (s66_secret_cond_taints_both outerFe feStar fids fid hmem).2.2⟩

end ZedVerify.Stage1S66LoopFieldFacetResSound
