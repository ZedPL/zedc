/-
  Stage1S23S11SinglePassMemoTaintSound.lean — Zero-trust Lean 4.36.0 soundness proof for:
  1. S23 O(n) Single-Pass Memoized `(val_taint, elem_taint)` Evaluation & Concrete
     Receiver-Typed Struct Field Taint Lookup (`ExprNode`, `DagWf`, `specPair`, `memoEval`,
     `O(|AST|)` bound eliminating `2^n` nested-block blowup, concrete vs. wildcard lookup).
  2. S11 `@pure` Effect Soundness across Local Pure Lambdas, Arity-Keyed Overloads (`FnKey`),
     and Loop-Carried Callables (`loopCarry` 1-step Kleene fixpoint, `checkPureProgram_sound`).
  Pure Lean 4 core + `Init` (zero external imports, fully constructive zero-trust proofs).
-/

namespace ZedVerify.Stage1S23S11SinglePassMemoTaintSound

/-! === PART 1: TAINT LATTICE & `(val_taint, elem_taint)` PAIR ALGEBRA === -/
inductive Taint where
  | clean | tainted | secret
  deriving DecidableEq, Repr
def Taint.rank : Taint → Nat | .clean => 0 | .tainted => 1 | .secret => 2
def Taint.le (a b : Taint) : Prop := a.rank ≤ b.rank
instance : LE Taint where le := Taint.le
instance (a b : Taint) : Decidable (a ≤ b) := inferInstanceAs (Decidable (a.rank ≤ b.rank))
def Taint.join : Taint → Taint → Taint
  | .secret, _ | _, .secret => .secret
  | .tainted, _ | _, .tainted => .tainted
  | .clean, .clean => .clean
structure TaintPair where
  val  : Taint
  elem : Taint
  deriving DecidableEq, Repr
def TaintPair.le (p q : TaintPair) : Prop := p.val ≤ q.val ∧ p.elem ≤ q.elem
instance : LE TaintPair where le := TaintPair.le
def TaintPair.clean : TaintPair := ⟨.clean, .clean⟩
def TaintPair.join (p q : TaintPair) : TaintPair := ⟨p.val.join q.val, p.elem.join q.elem⟩
theorem taint_join_comm (a b : Taint) : a.join b = b.join a := by cases a <;> cases b <;> rfl
theorem taint_join_assoc (a b c : Taint) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem taint_join_lub (a b c : Taint) : (a ≤ c ∧ b ≤ c) ↔ a.join b ≤ c := by
  cases a <;> cases b <;> cases c <;> decide
theorem taint_join_mono {a₁ a₂ b₁ b₂ : Taint} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.join b₁ ≤ a₂.join b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> first | decide | (exfalso; revert ha hb; decide)
theorem taint_secret_absorbing (t : Taint) :
    t.join .secret = .secret ∧ Taint.secret.join t = .secret := by cases t <;> exact ⟨rfl, rfl⟩
theorem taintPair_le_refl (p : TaintPair) : p ≤ p := ⟨Nat.le_refl _, Nat.le_refl _⟩
theorem taintPair_le_trans {p q r : TaintPair} (h1 : p ≤ q) (h2 : q ≤ r) : p ≤ r :=
  ⟨Nat.le_trans h1.1 h2.1, Nat.le_trans h1.2 h2.2⟩
theorem taintPair_join_mono {p₁ p₂ q₁ q₂ : TaintPair} (hp : p₁ ≤ p₂) (hq : q₁ ≤ q₂) :
    p₁.join q₁ ≤ p₂.join q₂ := ⟨taint_join_mono hp.1 hq.1, taint_join_mono hp.2 hq.2⟩
theorem taintPair_join_lub (p q r : TaintPair) : (p ≤ r ∧ q ≤ r) ↔ p.join q ≤ r := by
  cases p with | mk pv pe => cases q with | mk qv qe => cases r with | mk rv re =>
  simp only [LE.le, TaintPair.le, TaintPair.join]
  exact ⟨fun ⟨⟨hv1, he1⟩, ⟨hv2, he2⟩⟩ =>
           ⟨(taint_join_lub pv qv rv).mp ⟨hv1, hv2⟩, (taint_join_lub pe qe re).mp ⟨he1, he2⟩⟩,
         fun ⟨hv, he⟩ =>
           ⟨⟨((taint_join_lub pv qv rv).mpr hv).1, ((taint_join_lub pe qe re).mpr he).1⟩,
            ⟨((taint_join_lub pv qv rv).mpr hv).2, ((taint_join_lub pe qe re).mpr he).2⟩⟩⟩

/-! === PART 2: CONCRETE RECEIVER-TYPED STRUCT FIELD TAINT LOOKUP === -/
abbrev StructId := Nat
abbrev FieldId  := Nat
structure FieldDecl where
  sid      : StructId
  fid      : FieldId
  isArray  : Bool
  metaPair : TaintPair
  deriving DecidableEq, Repr
/-- Exact field contribution matching Stage 1 `sfield_taint_scan`. -/
def fieldContrib (d : FieldDecl) : TaintPair :=
  ⟨if d.isArray then .clean else d.metaPair.val, d.metaPair.elem.join d.metaPair.val⟩
def lookupFieldConcrete (tbl : List FieldDecl) (sid : StructId) (fid : FieldId) : TaintPair :=
  match tbl with
  | [] => .clean
  | d :: rest =>
    let tail := lookupFieldConcrete rest sid fid
    if d.sid == sid && d.fid == fid then (fieldContrib d).join tail else tail
def lookupFieldWildcard (tbl : List FieldDecl) (fid : FieldId) : TaintPair :=
  match tbl with
  | [] => .clean
  | d :: rest =>
    let tail := lookupFieldWildcard rest fid
    if d.fid == fid then (fieldContrib d).join tail else tail
def resolveFieldTaint (tbl : List FieldDecl) (recvTy : Option StructId) (fid : FieldId) : TaintPair :=
  match recvTy with | some sid => lookupFieldConcrete tbl sid fid | none => lookupFieldWildcard tbl fid
theorem lookupFieldConcrete_le_wildcard (tbl : List FieldDecl) (sid : StructId) (fid : FieldId) :
    lookupFieldConcrete tbl sid fid ≤ lookupFieldWildcard tbl fid := by
  induction tbl with
  | nil => exact taintPair_le_refl .clean
  | cons d rest ih =>
    simp only [lookupFieldConcrete, lookupFieldWildcard]
    by_cases hf : (d.fid == fid) = true
    · simp only [hf, Bool.and_true, ite_true]
      by_cases hs : (d.sid == sid) = true
      · simp only [hs, ite_true]; exact taintPair_join_mono (taintPair_le_refl _) ih
      · simp [hs]; exact taintPair_le_trans ih (((taintPair_join_lub _ _ _).mpr (taintPair_le_refl _)).2)
    · have hff : (d.fid == fid) = false := Bool.eq_false_iff.mpr hf
      simp only [hff, Bool.and_false, Bool.false_eq_true, ite_false]; exact ih
theorem lookupFieldConcrete_sound (tbl : List FieldDecl) (d : FieldDecl) (hmem : d ∈ tbl) :
    fieldContrib d ≤ lookupFieldConcrete tbl d.sid d.fid := by
  induction tbl with
  | nil => cases hmem
  | cons h rest ih =>
    simp only [lookupFieldConcrete]
    cases hmem with
    | head =>
      simp only [beq_self_eq_true, Bool.and_self, ite_true]
      exact ((taintPair_join_lub _ _ _).mpr (taintPair_le_refl _)).1
    | tail _ htl =>
      have hrec := ih htl
      by_cases hm : (h.sid == d.sid && h.fid == d.fid) = true
      · simp only [hm, ite_true]; exact taintPair_le_trans hrec (((taintPair_join_lub _ _ _).mpr (taintPair_le_refl _)).2)
      · simp [hm]; exact hrec
theorem lookupFieldConcrete_no_cross_struct_bleed (tbl : List FieldDecl)
    (sid : StructId) (fid : FieldId)
    (hclean : ∀ d ∈ tbl, d.sid = sid → d.fid = fid → fieldContrib d = .clean) :
    lookupFieldConcrete tbl sid fid = .clean := by
  induction tbl with
  | nil => rfl
  | cons d rest ih =>
    simp only [lookupFieldConcrete, ih (fun x hx => hclean x (List.Mem.tail _ hx))]
    by_cases hm : (d.sid == sid && d.fid == fid) = true
    · simp only [hm, ite_true]
      have hp := Bool.and_eq_true_iff.mp hm
      rw [hclean d (List.Mem.head _) (eq_of_beq hp.1) (eq_of_beq hp.2)]; rfl
    · simp [hm]
theorem lookupFieldConcrete_array_secret_preserves_elem (sid : StructId) (fid : FieldId) :
    lookupFieldConcrete [⟨sid, fid, true, ⟨.clean, .secret⟩⟩] sid fid = ⟨.clean, .secret⟩ := by
  simp [lookupFieldConcrete, fieldContrib, TaintPair.join, TaintPair.clean, Taint.join]
theorem concrete_lookup_strictly_avoids_wildcard_bleed :
    let tbl : List FieldDecl := [⟨0, 7, false, ⟨.clean, .clean⟩⟩, ⟨1, 7, false, ⟨.secret, .secret⟩⟩]
    resolveFieldTaint tbl (some 0) 7 = ⟨.clean, .clean⟩ ∧
    resolveFieldTaint tbl none 7 = ⟨.secret, .secret⟩ := by decide

/-! === PART 3: AST EXPRESSION DAG — TWO-PASS SPEC VS. O(n) SINGLE-PASS MEMOIZATION === -/
inductive ExprNode where
  | lit     : TaintPair → ExprNode
  | var     : Nat → ExprNode
  | binOp   : Nat → Nat → ExprNode
  | index   : Nat → ExprNode
  | field   : Nat → Option StructId → FieldId → ExprNode
  | push    : Nat → Nat → ExprNode
  | block   : Nat → Nat → ExprNode
  | declass : Nat → ExprNode
  | ite     : Nat → Nat → Nat → ExprNode
  deriving DecidableEq, Repr
/-- Topological DAG well-formedness: every child edge points strictly downward (`child < id`). -/
def NodeWf (id : Nat) : ExprNode → Prop
  | .lit _ | .var _  => True
  | .binOp a b       => a < id ∧ b < id
  | .index r         => r < id
  | .field r _ _     => r < id
  | .push r v        => r < id ∧ v < id
  | .block bval body => bval < id ∧ body < id
  | .declass e       => e < id
  | .ite c t fl      => c < id ∧ t < id ∧ fl < id
def DagWf (dag : Nat → ExprNode) : Prop := ∀ id : Nat, NodeWf id (dag id)
abbrev TaintEnv := Nat → TaintPair
def varElemTaint (p : TaintPair) : Taint := if p.elem == .clean then p.val else p.elem
private theorem lt_of_lt_succ {a b c : Nat} (h1 : a < b) (h2 : b < c + 1) : a < c :=
  Nat.lt_of_lt_of_le h1 (Nat.le_of_lt_succ h2)
mutual
  def specValFuel (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) : Nat → Nat → Taint
    | 0, _ => .clean
    | f + 1, id => match dag id with
      | .lit p           => p.val
      | .var x           => (env x).val
      | .binOp a b       => (specValFuel env tbl dag f a).join (specValFuel env tbl dag f b)
      | .index r         => specElemFuel env tbl dag f r
      | .field r ty fid  => (specValFuel env tbl dag f r).join (resolveFieldTaint tbl ty fid).val
      | .push r v        => (specValFuel env tbl dag f r).join (specValFuel env tbl dag f v)
      | .block bval body =>
        ((specValFuel env tbl dag f bval).join (specElemFuel env tbl dag f bval)).join
          (specValFuel env tbl dag f body)
      | .declass _       => .clean
      | .ite c t fl      =>
        (specValFuel env tbl dag f c).join ((specValFuel env tbl dag f t).join (specValFuel env tbl dag f fl))
  def specElemFuel (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) : Nat → Nat → Taint
    | 0, _ => .clean
    | f + 1, id => match dag id with
      | .lit p           => p.elem
      | .var x           => varElemTaint (env x)
      | .binOp a b       => (specValFuel env tbl dag f a).join (specValFuel env tbl dag f b)
      | .index r         => specElemFuel env tbl dag f r
      | .field r ty fid  => (specValFuel env tbl dag f r).join (resolveFieldTaint tbl ty fid).elem
      | .push r v        => (specElemFuel env tbl dag f r).join (specValFuel env tbl dag f v)
      | .block bval body =>
        ((specValFuel env tbl dag f bval).join (specElemFuel env tbl dag f bval)).join
          (specElemFuel env tbl dag f body)
      | .declass _       => .clean
      | .ite c t fl      =>
        (specValFuel env tbl dag f c).join ((specElemFuel env tbl dag f t).join (specElemFuel env tbl dag f fl))
end

def specPairFuel (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) (f id : Nat) :
    TaintPair := ⟨specValFuel env tbl dag f id, specElemFuel env tbl dag f id⟩
/-- Fuel-invariance: any two fuels strictly exceeding `id` compute identical `(val, elem)`. -/
theorem specPairFuel_eq_of_lt (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode)
    (hwf : DagWf dag) :
    ∀ f₁ f₂ id, id < f₁ → id < f₂ →
      specValFuel env tbl dag f₁ id = specValFuel env tbl dag f₂ id ∧
      specElemFuel env tbl dag f₁ id = specElemFuel env tbl dag f₂ id := by
  intro f₁; induction f₁ with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ k₁ ih =>
    intro f₂ id h1 h2; cases f₂ with
    | zero => exact absurd h2 (Nat.not_lt_zero _)
    | succ k₂ =>
      have hnode := hwf id
      cases hdag : dag id <;> rw [hdag] at hnode <;> simp only [specValFuel, specElemFuel, hdag]
      · exact ⟨trivial, trivial⟩
      · exact ⟨trivial, trivial⟩
      · rename_i a b
        have ha' := ih k₂ a (lt_of_lt_succ hnode.1 h1) (lt_of_lt_succ hnode.1 h2)
        have hb' := ih k₂ b (lt_of_lt_succ hnode.2 h1) (lt_of_lt_succ hnode.2 h2)
        rw [ha'.1, hb'.1]; exact ⟨rfl, rfl⟩
      · rename_i r
        have hr' := ih k₂ r (lt_of_lt_succ hnode h1) (lt_of_lt_succ hnode h2)
        rw [hr'.2]; exact ⟨rfl, rfl⟩
      · rename_i r _ _
        have hr' := ih k₂ r (lt_of_lt_succ hnode h1) (lt_of_lt_succ hnode h2)
        rw [hr'.1]; exact ⟨rfl, rfl⟩
      · rename_i r v
        have hr' := ih k₂ r (lt_of_lt_succ hnode.1 h1) (lt_of_lt_succ hnode.1 h2)
        have hv' := ih k₂ v (lt_of_lt_succ hnode.2 h1) (lt_of_lt_succ hnode.2 h2)
        rw [hr'.1, hr'.2, hv'.1]; exact ⟨rfl, rfl⟩
      · rename_i bv bd
        have hbv' := ih k₂ bv (lt_of_lt_succ hnode.1 h1) (lt_of_lt_succ hnode.1 h2)
        have hbd' := ih k₂ bd (lt_of_lt_succ hnode.2 h1) (lt_of_lt_succ hnode.2 h2)
        rw [hbv'.1, hbv'.2, hbd'.1, hbd'.2]; exact ⟨rfl, rfl⟩
      · exact ⟨trivial, trivial⟩
      · rename_i c t fl
        have hc' := ih k₂ c (lt_of_lt_succ hnode.1 h1) (lt_of_lt_succ hnode.1 h2)
        have ht' := ih k₂ t (lt_of_lt_succ hnode.2.1 h1) (lt_of_lt_succ hnode.2.1 h2)
        have hfl' := ih k₂ fl (lt_of_lt_succ hnode.2.2 h1) (lt_of_lt_succ hnode.2.2 h2)
        rw [hc'.1, ht'.1, ht'.2, hfl'.1, hfl'.2]; exact ⟨rfl, rfl⟩
def specPair (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) (id : Nat) :
    TaintPair := specPairFuel env tbl dag (id + 1) id
theorem specPairFuel_eq_specPair (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode)
    (hwf : DagWf dag) {f id : Nat} (h : id < f) :
    specPairFuel env tbl dag f id = specPair env tbl dag id := by
  have heq := specPairFuel_eq_of_lt env tbl dag hwf f (id + 1) id h (Nat.lt_succ_self id)
  simp only [specPair, specPairFuel, heq.1, heq.2]
mutual
  def twoPassValCalls (dag : Nat → ExprNode) : Nat → Nat → Nat
    | 0, _ => 1
    | f + 1, id => match dag id with
      | .lit _ | .var _ | .declass _ => 1
      | .binOp a b | .push a b => 1 + twoPassValCalls dag f a + twoPassValCalls dag f b
      | .index r => 1 + twoPassElemCalls dag f r
      | .field r _ _ => 1 + twoPassValCalls dag f r
      | .block bv bd => 1 + twoPassValCalls dag f bv + twoPassElemCalls dag f bv + twoPassValCalls dag f bd
      | .ite c t fl => 1 + twoPassValCalls dag f c + twoPassValCalls dag f t + twoPassValCalls dag f fl
  def twoPassElemCalls (dag : Nat → ExprNode) : Nat → Nat → Nat
    | 0, _ => 1
    | f + 1, id => match dag id with
      | .lit _ | .var _ | .declass _ => 1
      | .binOp a b => 1 + twoPassValCalls dag f a + twoPassValCalls dag f b
      | .index r => 1 + twoPassElemCalls dag f r
      | .field r _ _ => 1 + twoPassValCalls dag f r
      | .push r v => 1 + twoPassElemCalls dag f r + twoPassValCalls dag f v
      | .block bv bd => 1 + twoPassValCalls dag f bv + twoPassElemCalls dag f bv + twoPassElemCalls dag f bd
      | .ite c t fl => 1 + twoPassValCalls dag f c + twoPassElemCalls dag f t + twoPassElemCalls dag f fl
end

def nestedBlockDag : Nat → ExprNode
  | 0 => .lit ⟨.secret, .secret⟩ | k + 1 => .block k k
theorem nestedBlockDag_wf : DagWf nestedBlockDag := by
  intro id; cases id with | zero => trivial | succ k => exact ⟨Nat.lt_succ_self k, Nat.lt_succ_self k⟩
theorem nestedBlockDag_twoPass_exp :
    ∀ k f, k < f →
      2 ^ k ≤ twoPassValCalls nestedBlockDag f k ∧ 2 ^ k ≤ twoPassElemCalls nestedBlockDag f k := by
  intro k; induction k with
  | zero =>
    intro f hf; cases f with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ _ => simp only [twoPassValCalls, twoPassElemCalls, nestedBlockDag, Nat.pow_zero]; exact ⟨Nat.le_refl 1, Nat.le_refl 1⟩
  | succ m ih =>
    intro f hf; cases f with
    | zero => exact absurd hf (Nat.not_lt_zero _)
    | succ f' =>
      have ⟨hv, he⟩ := ih f' (Nat.lt_of_succ_lt_succ hf)
      simp only [twoPassValCalls, twoPassElemCalls, nestedBlockDag, Nat.pow_succ]; omega
abbrev MemoCache := Nat → Option TaintPair
def emptyCache : MemoCache := fun _ => none
def cacheSet (c : MemoCache) (k : Nat) (v : TaintPair) : MemoCache := fun i => if i == k then some v else c i
structure MemoResult where
  pair   : TaintPair
  cache  : MemoCache
  misses : Nat
  calls  : Nat
def memoEvalFuel (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) :
    Nat → Nat → MemoCache → MemoResult
  | 0, _, c => ⟨.clean, c, 0, 1⟩
  | f + 1, id, c => match c id with
    | some p => ⟨p, c, 0, 1⟩
    | none => match dag id with
      | .lit p => ⟨p, cacheSet c id p, 1, 1⟩
      | .var x => let p : TaintPair := ⟨(env x).val, varElemTaint (env x)⟩; ⟨p, cacheSet c id p, 1, 1⟩
      | .binOp a b =>
        let r1 := memoEvalFuel env tbl dag f a c; let r2 := memoEvalFuel env tbl dag f b r1.cache
        let v := r1.pair.val.join r2.pair.val; let p : TaintPair := ⟨v, v⟩
        ⟨p, cacheSet r2.cache id p, 1 + r1.misses + r2.misses, 1 + r1.calls + r2.calls⟩
      | .index r =>
        let r1 := memoEvalFuel env tbl dag f r c; let p : TaintPair := ⟨r1.pair.elem, r1.pair.elem⟩
        ⟨p, cacheSet r1.cache id p, 1 + r1.misses, 1 + r1.calls⟩
      | .field r ty fid =>
        let r1 := memoEvalFuel env tbl dag f r c; let ft := resolveFieldTaint tbl ty fid
        let p : TaintPair := ⟨r1.pair.val.join ft.val, r1.pair.val.join ft.elem⟩
        ⟨p, cacheSet r1.cache id p, 1 + r1.misses, 1 + r1.calls⟩
      | .push r v =>
        let r1 := memoEvalFuel env tbl dag f r c; let r2 := memoEvalFuel env tbl dag f v r1.cache
        let p : TaintPair := ⟨r1.pair.val.join r2.pair.val, r1.pair.elem.join r2.pair.val⟩
        ⟨p, cacheSet r2.cache id p, 1 + r1.misses + r2.misses, 1 + r1.calls + r2.calls⟩
      | .block bval body =>
        let r1 := memoEvalFuel env tbl dag f bval c; let r2 := memoEvalFuel env tbl dag f body r1.cache
        let bv := r1.pair.val.join r1.pair.elem
        let p : TaintPair := ⟨bv.join r2.pair.val, bv.join r2.pair.elem⟩
        ⟨p, cacheSet r2.cache id p, 1 + r1.misses + r2.misses, 1 + r1.calls + r2.calls⟩
      | .declass _ => ⟨.clean, cacheSet c id .clean, 1, 1⟩
      | .ite cond th el =>
        let r1 := memoEvalFuel env tbl dag f cond c; let r2 := memoEvalFuel env tbl dag f th r1.cache
        let r3 := memoEvalFuel env tbl dag f el r2.cache
        let p : TaintPair :=
          ⟨r1.pair.val.join (r2.pair.val.join r3.pair.val), r1.pair.val.join (r2.pair.elem.join r3.pair.elem)⟩
        ⟨p, cacheSet r3.cache id p, 1 + r1.misses + r2.misses + r3.misses, 1 + r1.calls + r2.calls + r3.calls⟩
def CacheSound (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) (c : MemoCache) : Prop :=
  ∀ k p, c k = some p → p = specPair env tbl dag k
def CacheMono (c₁ c₂ : MemoCache) : Prop := ∀ k p, c₁ k = some p → c₂ k = some p
def uncachedCount (c : MemoCache) : Nat → Nat
  | 0 => 0 | n + 1 => uncachedCount c n + (if (c n).isNone then 1 else 0)
def MemoInv (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) (n id : Nat)
    (c : MemoCache) (r : MemoResult) : Prop :=
  r.pair = specPair env tbl dag id ∧ CacheSound env tbl dag r.cache ∧ CacheMono c r.cache ∧
  (∀ j, id < j → r.cache j = c j) ∧ r.misses + uncachedCount r.cache n = uncachedCount c n ∧
  r.calls ≤ 1 + 3 * r.misses
theorem emptyCache_sound (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) :
    CacheSound env tbl dag emptyCache := by intro _ _ h; cases h
theorem uncachedCount_empty (n : Nat) : uncachedCount emptyCache n = n := by
  induction n with | zero => rfl | succ k ih => simp [uncachedCount, emptyCache, ih]
theorem cacheSet_sound {env tbl dag c k p} (hc : CacheSound env tbl dag c)
    (hp : p = specPair env tbl dag k) : CacheSound env tbl dag (cacheSet c k p) := by
  intro j q hq; simp only [cacheSet] at hq
  by_cases hjk : (j == k) = true
  · simp only [hjk, ite_true] at hq; cases hq; rw [eq_of_beq hjk, hp]
  · simp [hjk] at hq; exact hc j q hq
theorem cacheSet_mono {c k p} (hnone : c k = none) : CacheMono c (cacheSet c k p) := by
  intro j q hq; simp only [cacheSet]
  by_cases hjk : (j == k) = true
  · have : j = k := eq_of_beq hjk; subst this; rw [hnone] at hq; cases hq
  · simp [hjk]; exact hq
theorem cacheMono_trans {c₁ c₂ c₃ : MemoCache} (h1 : CacheMono c₁ c₂) (h2 : CacheMono c₂ c₃) :
    CacheMono c₁ c₃ := fun k p hp => h2 k p (h1 k p hp)
theorem cacheSet_frame {c : MemoCache} {id j : Nat} {p : TaintPair} (h : id < j) :
    cacheSet c id p j = c j := by
  simp only [cacheSet, beq_false_of_ne (Nat.ne_of_gt h), Bool.false_eq_true, ite_false]
theorem uncachedCount_cacheSet_of_none {c : MemoCache} {id n : Nat} {p : TaintPair}
    (hid : id < n) (hnone : c id = none) :
    uncachedCount (cacheSet c id p) n + 1 = uncachedCount c n := by
  induction n with
  | zero => exact absurd hid (Nat.not_lt_zero _)
  | succ m ih =>
    simp only [uncachedCount, cacheSet]
    by_cases heq : (m == id) = true
    · have hmid : m = id := eq_of_beq heq; subst hmid
      have hrest : uncachedCount (cacheSet c m p) m = uncachedCount c m := by
        clear ih hid hnone heq
        suffices ∀ k, k ≤ m → uncachedCount (cacheSet c m p) k = uncachedCount c k from this m (Nat.le_refl m)
        intro k hk; induction k with
        | zero => rfl
        | succ j ihj =>
          simp only [uncachedCount, cacheSet, beq_false_of_ne (Nat.ne_of_lt hk), Bool.false_eq_true, ite_false]
          rw [ihj (Nat.le_of_lt hk)]
      simp only [beq_self_eq_true, ite_true, Option.isNone_some, Bool.false_eq_true, ite_false,
        hnone, Option.isNone_none, hrest, Nat.add_zero]
    · have hlt : id < m := Nat.lt_of_le_of_ne (Nat.le_of_lt_succ hid) (Ne.symm (fun h => heq (beq_iff_eq.mpr h)))
      simp [heq]; have hsub := ih hlt; omega
private theorem memoStep0 {env tbl dag n id c p} (hidn : id < n)
    (hcs : CacheSound env tbl dag c) (hcid : c id = none) (hp : p = specPair env tbl dag id) :
    MemoInv env tbl dag n id c ⟨p, cacheSet c id p, 1, 1⟩ := by
  simp only [MemoInv]; have hu := uncachedCount_cacheSet_of_none (p := p) hidn hcid
  exact ⟨hp, cacheSet_sound hcs hp, cacheSet_mono hcid, fun _ hj => cacheSet_frame hj, by omega, by omega⟩
private theorem memoStep1 {env tbl dag n id a c p} {r1 : MemoResult}
    (ha : a < id) (hidn : id < n) (hcid : c id = none)
    (h1 : MemoInv env tbl dag n a c r1) (hp : p = specPair env tbl dag id) :
    MemoInv env tbl dag n id c ⟨p, cacheSet r1.cache id p, 1 + r1.misses, 1 + r1.calls⟩ := by
  simp only [MemoInv]; have hnone1 : r1.cache id = none := by rw [h1.2.2.2.1 id ha, hcid]
  have hu := uncachedCount_cacheSet_of_none (p := p) hidn hnone1
  have hm1 := h1.2.2.2.2.1; have hc1 := h1.2.2.2.2.2
  exact ⟨hp, cacheSet_sound h1.2.1 hp, cacheMono_trans h1.2.2.1 (cacheSet_mono hnone1),
         fun j hj => by rw [cacheSet_frame hj, h1.2.2.2.1 j (Nat.lt_trans ha hj)], by omega, by omega⟩
private theorem memoStep2 {env tbl dag n id a b c p} {r1 r2 : MemoResult}
    (ha : a < id) (hb : b < id) (hidn : id < n) (hcid : c id = none)
    (h1 : MemoInv env tbl dag n a c r1) (h2 : MemoInv env tbl dag n b r1.cache r2)
    (hp : p = specPair env tbl dag id) :
    MemoInv env tbl dag n id c
      ⟨p, cacheSet r2.cache id p, 1 + r1.misses + r2.misses, 1 + r1.calls + r2.calls⟩ := by
  simp only [MemoInv]; have hnone2 : r2.cache id = none := by rw [h2.2.2.2.1 id hb, h1.2.2.2.1 id ha, hcid]
  have hu := uncachedCount_cacheSet_of_none (p := p) hidn hnone2
  have hm1 := h1.2.2.2.2.1; have hm2 := h2.2.2.2.2.1; have hc1 := h1.2.2.2.2.2; have hc2 := h2.2.2.2.2.2
  exact ⟨hp, cacheSet_sound h2.2.1 hp,
         cacheMono_trans h1.2.2.1 (cacheMono_trans h2.2.2.1 (cacheSet_mono hnone2)),
         fun j hj => by rw [cacheSet_frame hj, h2.2.2.2.1 j (Nat.lt_trans hb hj),
                            h1.2.2.2.1 j (Nat.lt_trans ha hj)], by omega, by omega⟩
private theorem memoStep3 {env tbl dag n id a b d c p} {r1 r2 r3 : MemoResult}
    (ha : a < id) (hb : b < id) (hd : d < id) (hidn : id < n) (hcid : c id = none)
    (h1 : MemoInv env tbl dag n a c r1) (h2 : MemoInv env tbl dag n b r1.cache r2)
    (h3 : MemoInv env tbl dag n d r2.cache r3) (hp : p = specPair env tbl dag id) :
    MemoInv env tbl dag n id c
      ⟨p, cacheSet r3.cache id p, 1 + r1.misses + r2.misses + r3.misses, 1 + r1.calls + r2.calls + r3.calls⟩ := by
  simp only [MemoInv]
  have hnone3 : r3.cache id = none := by rw [h3.2.2.2.1 id hd, h2.2.2.2.1 id hb, h1.2.2.2.1 id ha, hcid]
  have hu := uncachedCount_cacheSet_of_none (p := p) hidn hnone3
  have hm1 := h1.2.2.2.2.1; have hm2 := h2.2.2.2.2.1; have hm3 := h3.2.2.2.2.1
  have hc1 := h1.2.2.2.2.2; have hc2 := h2.2.2.2.2.2; have hc3 := h3.2.2.2.2.2
  exact ⟨hp, cacheSet_sound h3.2.1 hp,
         cacheMono_trans h1.2.2.1 (cacheMono_trans h2.2.2.1 (cacheMono_trans h3.2.2.1 (cacheSet_mono hnone3))),
         fun j hj => by rw [cacheSet_frame hj, h3.2.2.2.1 j (Nat.lt_trans hd hj),
                            h2.2.2.2.1 j (Nat.lt_trans hb hj), h1.2.2.2.1 j (Nat.lt_trans ha hj)], by omega, by omega⟩
/-- Master memoization invariant across all AST node kinds. -/
theorem memoEvalFuel_invariant (env : TaintEnv) (tbl : List FieldDecl)
    (dag : Nat → ExprNode) (hwf : DagWf dag) (n : Nat) :
    ∀ f id c, id < f → id < n → CacheSound env tbl dag c →
      MemoInv env tbl dag n id c (memoEvalFuel env tbl dag f id c) := by
  intro f; induction f with
  | zero => intro _ _ h; exact absurd h (Nat.not_lt_zero _)
  | succ f' ih =>
    intro id c hidf hidn hcs; have hnode := hwf id
    cases hcid : c id with
    | some p =>
      simp only [memoEvalFuel, hcid, MemoInv]
      exact ⟨hcs id p hcid, hcs, fun _ _ h => h, fun _ _ => trivial, by omega, by omega⟩
    | none =>
      have hspec : specPair env tbl dag id = specPairFuel env tbl dag (f' + 1) id :=
        (specPairFuel_eq_specPair env tbl dag hwf hidf).symm
      cases hdag : dag id <;> rw [hdag] at hnode <;> simp only [memoEvalFuel, hcid, hdag]
      · exact memoStep0 hidn hcs hcid (by rw [hspec]; simp [specPairFuel, specValFuel, specElemFuel, hdag])
      · exact memoStep0 hidn hcs hcid (by rw [hspec]; simp [specPairFuel, specValFuel, specElemFuel, hdag])
      · rename_i a b
        have haf := lt_of_lt_succ hnode.1 hidf; have hbf := lt_of_lt_succ hnode.2 hidf
        have h1 := ih a c haf (Nat.lt_trans hnode.1 hidn) hcs
        have h2 := ih b (memoEvalFuel env tbl dag f' a c).cache hbf (Nat.lt_trans hnode.2 hidn) h1.2.1
        refine memoStep2 hnode.1 hnode.2 hidn hcid h1 h2 ?_
        rw [hspec, h1.1, h2.1, ← specPairFuel_eq_specPair env tbl dag hwf haf,
            ← specPairFuel_eq_specPair env tbl dag hwf hbf]; simp [specPairFuel, specValFuel, specElemFuel, hdag]
      · rename_i r
        have hrf := lt_of_lt_succ hnode hidf; have h1 := ih r c hrf (Nat.lt_trans hnode hidn) hcs
        refine memoStep1 hnode hidn hcid h1 ?_
        rw [hspec, h1.1, ← specPairFuel_eq_specPair env tbl dag hwf hrf]; simp [specPairFuel, specValFuel, specElemFuel, hdag]
      · rename_i r _ _
        have hrf := lt_of_lt_succ hnode hidf; have h1 := ih r c hrf (Nat.lt_trans hnode hidn) hcs
        refine memoStep1 hnode hidn hcid h1 ?_
        rw [hspec, h1.1, ← specPairFuel_eq_specPair env tbl dag hwf hrf]; simp [specPairFuel, specValFuel, specElemFuel, hdag]
      · rename_i r v
        have hrf := lt_of_lt_succ hnode.1 hidf; have hvf := lt_of_lt_succ hnode.2 hidf
        have h1 := ih r c hrf (Nat.lt_trans hnode.1 hidn) hcs
        have h2 := ih v (memoEvalFuel env tbl dag f' r c).cache hvf (Nat.lt_trans hnode.2 hidn) h1.2.1
        refine memoStep2 hnode.1 hnode.2 hidn hcid h1 h2 ?_
        rw [hspec, h1.1, h2.1, ← specPairFuel_eq_specPair env tbl dag hwf hrf,
            ← specPairFuel_eq_specPair env tbl dag hwf hvf]; simp [specPairFuel, specValFuel, specElemFuel, hdag]
      · rename_i bv bd
        have hbvf := lt_of_lt_succ hnode.1 hidf; have hbdf := lt_of_lt_succ hnode.2 hidf
        have h1 := ih bv c hbvf (Nat.lt_trans hnode.1 hidn) hcs
        have h2 := ih bd (memoEvalFuel env tbl dag f' bv c).cache hbdf (Nat.lt_trans hnode.2 hidn) h1.2.1
        refine memoStep2 hnode.1 hnode.2 hidn hcid h1 h2 ?_
        rw [hspec, h1.1, h2.1, ← specPairFuel_eq_specPair env tbl dag hwf hbvf,
            ← specPairFuel_eq_specPair env tbl dag hwf hbdf]; simp [specPairFuel, specValFuel, specElemFuel, hdag]
      · exact memoStep0 hidn hcs hcid (by rw [hspec]; simp [specPairFuel, specValFuel, specElemFuel, TaintPair.clean, hdag])
      · rename_i cond th el
        have hcf := lt_of_lt_succ hnode.1 hidf; have htf := lt_of_lt_succ hnode.2.1 hidf; have hef := lt_of_lt_succ hnode.2.2 hidf
        have h1 := ih cond c hcf (Nat.lt_trans hnode.1 hidn) hcs
        have h2 := ih th (memoEvalFuel env tbl dag f' cond c).cache htf (Nat.lt_trans hnode.2.1 hidn) h1.2.1
        have h3 := ih el (memoEvalFuel env tbl dag f' th (memoEvalFuel env tbl dag f' cond c).cache).cache
          hef (Nat.lt_trans hnode.2.2 hidn) h2.2.1
        refine memoStep3 hnode.1 hnode.2.1 hnode.2.2 hidn hcid h1 h2 h3 ?_
        rw [hspec, h1.1, h2.1, h3.1, ← specPairFuel_eq_specPair env tbl dag hwf hcf,
            ← specPairFuel_eq_specPair env tbl dag hwf htf,
            ← specPairFuel_eq_specPair env tbl dag hwf hef]; simp [specPairFuel, specValFuel, specElemFuel, hdag]
def memoEval (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) (id : Nat) : MemoResult :=
  memoEvalFuel env tbl dag (id + 1) id emptyCache
theorem memoEval_eq_specPair (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode)
    (hwf : DagWf dag) (id : Nat) : (memoEval env tbl dag id).pair = specPair env tbl dag id :=
  (memoEvalFuel_invariant env tbl dag hwf (id + 1) (id + 1) id emptyCache
    (Nat.lt_succ_self id) (Nat.lt_succ_self id) (emptyCache_sound env tbl dag)).1
theorem memoEval_linear_bound (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode)
    (hwf : DagWf dag) {id n : Nat} (hid : id < n) :
    (memoEval env tbl dag id).misses ≤ n ∧ (memoEval env tbl dag id).calls ≤ 3 * n + 1 := by
  have hinv := memoEvalFuel_invariant env tbl dag hwf n (id + 1) id emptyCache
    (Nat.lt_succ_self id) hid (emptyCache_sound env tbl dag)
  have hempty := uncachedCount_empty n; have h1 := hinv.2.2.2.2.1; have h2 := hinv.2.2.2.2.2
  simp only [memoEval]; omega
theorem nestedBlockDag_exp_to_linear (env : TaintEnv) (tbl : List FieldDecl) (n : Nat) :
    2 ^ n ≤ twoPassValCalls nestedBlockDag (n + 1) n ∧
    (memoEval env tbl nestedBlockDag n).calls ≤ 3 * (n + 1) + 1 ∧
    (memoEval env tbl nestedBlockDag n).pair = specPair env tbl nestedBlockDag n :=
  ⟨(nestedBlockDag_twoPass_exp n (n + 1) (Nat.lt_succ_self n)).1,
   (memoEval_linear_bound env tbl nestedBlockDag nestedBlockDag_wf (Nat.lt_succ_self n)).2,
   memoEval_eq_specPair env tbl nestedBlockDag nestedBlockDag_wf n⟩

/-! === PART 4: S11 `@pure` EFFECT SOUNDNESS — LAMBDAS, OVERLOADS, LOOP-CARRIED CALLABLES === -/
inductive Effect where | pure | impure deriving DecidableEq, Repr
def Effect.le : Effect → Effect → Prop | .pure, _ | .impure, .impure => True | .impure, .pure => False
instance : LE Effect where le := Effect.le
def Effect.join : Effect → Effect → Effect | .pure, e => e | .impure, _ => .impure
theorem effect_le_refl (e : Effect) : e ≤ e := by cases e <;> trivial
theorem effect_le_impure (e : Effect) : e ≤ .impure := by cases e <;> trivial
theorem effect_le_trans {a b c : Effect} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> first | trivial | exact absurd h1 id | exact absurd h2 id
theorem effect_join_mono {a₁ a₂ b₁ b₂ : Effect} (ha : a₁ ≤ a₂) (hb : b₁ ≤ b₂) :
    a₁.join b₁ ≤ a₂.join b₂ := by
  cases a₁ <;> cases a₂ <;> cases b₁ <;> cases b₂ <;> first | trivial | exact absurd ha id | exact absurd hb id
theorem effect_le_pure_iff (e : Effect) : e ≤ .pure ↔ e = .pure := by cases e <;> simp [LE.le, Effect.le]
abbrev FnName := Nat
abbrev Arity  := Nat
abbrev VarId  := Nat
structure FnKey where
  name  : FnName
  arity : Arity
  deriving DecidableEq, Repr
inductive PureExpr where
  | lit       : PureExpr
  | var       : VarId → PureExpr
  | impureOp  : PureExpr
  | seq       : PureExpr → PureExpr → PureExpr
  | call      : FnName → Arity → PureExpr → PureExpr
  | callLocal : VarId → PureExpr → PureExpr
  | hofCall   : PureExpr → PureExpr → PureExpr
  | lam       : PureExpr → PureExpr
  | letBind   : VarId → PureExpr → PureExpr → PureExpr
  | loopCarry : VarId → PureExpr → PureExpr → PureExpr → PureExpr
  deriving DecidableEq, Repr
structure FnDecl where
  isPure : Bool
  body   : PureExpr
  deriving DecidableEq, Repr
abbrev LocalEffEnv := VarId → Effect
def envUpdate (env : LocalEffEnv) (x : VarId) (e : Effect) : LocalEffEnv := fun v => if v == x then e else env v
def paramUnknownEnv : LocalEffEnv := fun _ => .impure
def EnvLe (e₁ e₂ : LocalEffEnv) : Prop := ∀ v, e₁ v ≤ e₂ v
def ImpLe (f₁ f₂ : FnKey → Bool) : Prop := ∀ k, f₁ k = true → f₂ k = true
theorem envUpdate_mono {e₁ e₂ : LocalEffEnv} {x : VarId} {a b : Effect}
    (he : EnvLe e₁ e₂) (hab : a ≤ b) : EnvLe (envUpdate e₁ x a) (envUpdate e₂ x b) := by
  intro v; simp only [envUpdate]
  by_cases hv : (v == x) = true
  · simp only [hv, ite_true]; exact hab
  · simp [hv]; exact he v
mutual
  def staticCallableEff (fnImp : FnKey → Bool) (env : LocalEffEnv) : PureExpr → Effect
    | .lam body => staticExprEff fnImp env body
    | .var v    => env v
    | _         => .impure
  def staticExprEff (fnImp : FnKey → Bool) (env : LocalEffEnv) : PureExpr → Effect
    | .lit | .var _ | .lam _ => .pure
    | .impureOp              => .impure
    | .seq e1 e2             => (staticExprEff fnImp env e1).join (staticExprEff fnImp env e2)
    | .call fn ar arg        => (if fnImp ⟨fn, ar⟩ then Effect.impure else Effect.pure).join (staticExprEff fnImp env arg)
    | .callLocal v arg       => (env v).join (staticExprEff fnImp env arg)
    | .hofCall cb coll       => (staticExprEff fnImp env coll).join
                                  ((staticExprEff fnImp env cb).join (staticCallableEff fnImp env cb))
    | .letBind x rhs body    => (staticExprEff fnImp env rhs).join
                                  (staticExprEff fnImp (envUpdate env x (staticCallableEff fnImp env rhs)) body)
    | .loopCarry x init step body =>
      let initCal := staticCallableEff fnImp env init
      let loopCal := initCal.join (staticCallableEff fnImp (envUpdate env x initCal) step)
      let envLoop := envUpdate env x loopCal
      (staticExprEff fnImp env init).join ((staticExprEff fnImp envLoop step).join (staticExprEff fnImp envLoop body))
end

theorem staticEff_mono {f₁ f₂ : FnKey → Bool} (hf : ImpLe f₁ f₂) :
    ∀ e, (∀ env₁ env₂, EnvLe env₁ env₂ → staticExprEff f₁ env₁ e ≤ staticExprEff f₂ env₂ e) ∧
         (∀ env₁ env₂, EnvLe env₁ env₂ → staticCallableEff f₁ env₁ e ≤ staticCallableEff f₂ env₂ e) := by
  intro e; induction e with
  | lit => exact ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  | var v => exact ⟨fun _ _ _ => trivial, fun _ _ henv => henv v⟩
  | impureOp => exact ⟨fun _ _ _ => trivial, fun _ _ _ => trivial⟩
  | lam _ ihb => exact ⟨fun _ _ _ => trivial, fun env₁ env₂ henv => ihb.1 env₁ env₂ henv⟩
  | seq _ _ ih1 ih2 =>
    exact ⟨fun env₁ env₂ henv => effect_join_mono (ih1.1 env₁ env₂ henv) (ih2.1 env₁ env₂ henv), fun _ _ _ => trivial⟩
  | call fn ar _ iha =>
    refine ⟨fun env₁ env₂ henv => ?_, fun _ _ _ => trivial⟩
    simp only [staticExprEff]
    have hfn : (if f₁ ⟨fn, ar⟩ then Effect.impure else Effect.pure) ≤
        (if f₂ ⟨fn, ar⟩ then Effect.impure else Effect.pure) := by
      cases h1 : f₁ ⟨fn, ar⟩
      · simp [LE.le, Effect.le]
      · rw [hf _ h1]; simp [LE.le, Effect.le]
    exact effect_join_mono hfn (iha.1 env₁ env₂ henv)
  | callLocal v _ iha =>
    exact ⟨fun env₁ env₂ henv => effect_join_mono (henv v) (iha.1 env₁ env₂ henv), fun _ _ _ => trivial⟩
  | hofCall _ _ ihcb ihcoll =>
    exact ⟨fun env₁ env₂ henv => effect_join_mono (ihcoll.1 env₁ env₂ henv)
             (effect_join_mono (ihcb.1 env₁ env₂ henv) (ihcb.2 env₁ env₂ henv)), fun _ _ _ => trivial⟩
  | letBind x _ _ ihr ihb =>
    exact ⟨fun env₁ env₂ henv => effect_join_mono (ihr.1 env₁ env₂ henv)
             (ihb.1 _ _ (envUpdate_mono (x := x) henv (ihr.2 env₁ env₂ henv))), fun _ _ _ => trivial⟩
  | loopCarry x _ _ _ ihi ihs ihb =>
    refine ⟨fun env₁ env₂ henv => ?_, fun _ _ _ => trivial⟩
    have hi := ihi.2 env₁ env₂ henv; have hs := ihs.2 _ _ (envUpdate_mono (x := x) henv hi)
    have hupd := envUpdate_mono (x := x) henv (effect_join_mono hi hs)
    exact effect_join_mono (ihi.1 env₁ env₂ henv) (effect_join_mono (ihs.1 _ _ hupd) (ihb.1 _ _ hupd))
abbrev Program := FnKey → Option FnDecl
def execLoopStep (evalC : LocalEffEnv → PureExpr → Effect)
    (env : LocalEffEnv) (x : VarId) (init step : PureExpr) : Nat → Effect
  | 0 => evalC env init | k + 1 => evalC (envUpdate env x (execLoopStep evalC env x init step k)) step
def execLoopBody (evalE evalC : LocalEffEnv → PureExpr → Effect)
    (env : LocalEffEnv) (x : VarId) (init step body : PureExpr) : Nat → Effect
  | 0 => .pure
  | k + 1 =>
    let envK := envUpdate env x (execLoopStep evalC env x init step k)
    (execLoopBody evalE evalC env x init step body k).join ((evalE envK step).join (evalE envK body))
mutual
  def execCallableEff (prog : Program) : Nat → LocalEffEnv → PureExpr → Nat → Effect
    | 0, _, _, _ => .pure | f + 1, env, .lam body, iters => execEff prog f env body iters
    | _ + 1, env, .var v, _ => env v | _ + 1, _, _, _ => .impure
  def execEff (prog : Program) : Nat → LocalEffEnv → PureExpr → Nat → Effect
    | 0, _, _, _ | _ + 1, _, .lit, _ | _ + 1, _, .var _, _ | _ + 1, _, .lam _, _ => .pure
    | _ + 1, _, .impureOp, _ => .impure
    | f + 1, env, .seq e1 e2, iters => (execEff prog f env e1 iters).join (execEff prog f env e2 iters)
    | f + 1, env, .call fn ar arg, iters =>
      match prog ⟨fn, ar⟩ with
      | none => .impure | some d => (execEff prog f paramUnknownEnv d.body iters).join (execEff prog f env arg iters)
    | f + 1, env, .callLocal v arg, iters => (env v).join (execEff prog f env arg iters)
    | f + 1, env, .hofCall cb coll, iters =>
      (execEff prog f env coll iters).join ((execEff prog f env cb iters).join (execCallableEff prog f env cb iters))
    | f + 1, env, .letBind x rhs body, iters =>
      (execEff prog f env rhs iters).join (execEff prog f (envUpdate env x (execCallableEff prog f env rhs iters)) body iters)
    | f + 1, env, .loopCarry x init step body, iters =>
      (execEff prog f env init iters).join
        (execLoopBody (fun e p => execEff prog f e p iters) (fun e p => execCallableEff prog f e p iters)
          env x init step body iters)
end

theorem local_pure_lambda_accepted (fnImp : FnKey → Bool) (env : LocalEffEnv) (x : VarId) :
    staticExprEff fnImp env (.letBind x (.lam .lit) (.callLocal x .lit)) = .pure := by
  simp [staticExprEff, staticCallableEff, envUpdate, Effect.join]
theorem hof_local_pure_lambda_accepted (fnImp : FnKey → Bool) (env : LocalEffEnv) (x : VarId) :
    staticExprEff fnImp env (.letBind x (.lam .lit) (.hofCall (.var x) .lit)) = .pure := by
  simp [staticExprEff, staticCallableEff, envUpdate, Effect.join]
theorem local_impure_lambda_rejected (fnImp : FnKey → Bool) (env : LocalEffEnv) (x : VarId) :
    staticExprEff fnImp env (.letBind x (.lam .impureOp) (.callLocal x .lit)) = .impure := by
  simp [staticExprEff, staticCallableEff, envUpdate, Effect.join]
theorem unknown_param_callable_rejected (fnImp : FnKey → Bool) (v : VarId) :
    staticExprEff fnImp paramUnknownEnv (.callLocal v .lit) = .impure := by
  simp [staticExprEff, paramUnknownEnv, Effect.join]
theorem arity_overload_no_false_bleed (fn : FnName) :
    let fnImp : FnKey → Bool := fun k => k == ⟨fn, 2⟩
    staticExprEff fnImp paramUnknownEnv (.call fn 1 .lit) = .pure ∧
    staticExprEff fnImp paramUnknownEnv (.call fn 2 (.seq .lit .lit)) = .impure := by
  simp [staticExprEff, Effect.join]
theorem loopCarry_impure_step_rejected (fnImp : FnKey → Bool) (env : LocalEffEnv) (x : VarId) :
    staticExprEff fnImp env (.loopCarry x (.lam .lit) (.lam .impureOp) (.callLocal x .lit)) = .impure := by
  simp [staticExprEff, staticCallableEff, envUpdate, Effect.join]
theorem loopCarry_pure_step_accepted (fnImp : FnKey → Bool) (env : LocalEffEnv) (x : VarId) :
    staticExprEff fnImp env (.loopCarry x (.lam .lit) (.var x) (.callLocal x .lit)) = .pure := by
  simp [staticExprEff, staticCallableEff, envUpdate, Effect.join]
theorem effect_one_step_kleene_fixpoint (initCal : Effect) (stepFn : Effect → Effect) :
    let loopCal := initCal.join (stepFn initCal)
    initCal ≤ loopCal ∧ stepFn loopCal ≤ loopCal := by
  cases initCal with
  | impure => simp only [Effect.join]; exact ⟨trivial, effect_le_impure _⟩
  | pure =>
    simp only [Effect.join]
    cases hs : stepFn .pure with
    | pure => rw [hs]; exact ⟨trivial, trivial⟩
    | impure => exact ⟨trivial, effect_le_impure _⟩

/-! === PART 5: CLOSED CALL-GRAPH FIXPOINT & END-TO-END `@pure` DYNAMIC SOUNDNESS === -/
def ImpureClosed (prog : Program) (fnImp : FnKey → Bool) : Prop :=
  ∀ k : FnKey, fnImp k = false →
    ∃ d : FnDecl, prog k = some d ∧ staticExprEff fnImp paramUnknownEnv d.body = .pure
theorem execEff_le_staticExprEff (prog : Program) (fnImp : FnKey → Bool)
    (hclosed : ImpureClosed prog fnImp) :
    ∀ fuel iters,
      (∀ e envD envS, EnvLe envD envS → execEff prog fuel envD e iters ≤ staticExprEff fnImp envS e) ∧
      (∀ e envD envS, EnvLe envD envS → execCallableEff prog fuel envD e iters ≤ staticCallableEff fnImp envS e) := by
  intro fuel; induction fuel with
  | zero =>
    intro iters
    exact ⟨fun _ _ _ _ => by simp [execEff, LE.le, Effect.le],
           fun _ _ _ _ => by simp [execCallableEff, LE.le, Effect.le]⟩
  | succ f ih =>
    intro iters; have ⟨ihE, ihC⟩ := ih iters
    constructor
    · intro e envD envS henv
      cases e with
      | lit | var _ | impureOp | lam _ => simp [execEff, staticExprEff, LE.le, Effect.le]
      | seq e1 e2 => exact effect_join_mono (ihE e1 envD envS henv) (ihE e2 envD envS henv)
      | call fn ar arg =>
        simp only [execEff, staticExprEff]
        have harg := ihE arg envD envS henv
        cases hfk : fnImp ⟨fn, ar⟩ with
        | true => simp only [ite_true, Effect.join]; exact effect_le_impure _
        | false =>
          simp only [Bool.false_eq_true, ite_false, Effect.join]
          have ⟨d, hprog, hbody⟩ := hclosed ⟨fn, ar⟩ hfk
          rw [hprog]; simp only []
          have hdyn := ihE d.body paramUnknownEnv paramUnknownEnv (fun _ => effect_le_refl _)
          rw [hbody] at hdyn; rw [(effect_le_pure_iff _).mp hdyn]; exact harg
      | callLocal v arg => exact effect_join_mono (henv v) (ihE arg envD envS henv)
      | hofCall cb coll =>
        exact effect_join_mono (ihE coll envD envS henv)
          (effect_join_mono (ihE cb envD envS henv) (ihC cb envD envS henv))
      | letBind x rhs body =>
        exact effect_join_mono (ihE rhs envD envS henv)
          (ihE body _ _ (envUpdate_mono (x := x) henv (ihC rhs envD envS henv)))
      | loopCarry x init step body =>
        simp only [execEff, staticExprEff]
        let initCal := staticCallableEff fnImp envS init
        let loopCal := initCal.join (staticCallableEff fnImp (envUpdate envS x initCal) step)
        let envLoop := envUpdate envS x loopCal
        have hstepBound : ∀ k,
            execLoopStep (fun e p => execCallableEff prog f e p iters) envD x init step k ≤ loopCal := by
          intro k; induction k with
          | zero =>
            simp only [execLoopStep]
            have hle : initCal ≤ loopCal := by
              change initCal ≤ initCal.join _
              cases initCal <;> simp [Effect.join, LE.le, Effect.le]
            exact effect_le_trans (ihC init envD envS henv) hle
          | succ m ihm =>
            simp only [execLoopStep]
            have hstepM := ihC step
              (envUpdate envD x (execLoopStep (fun e p => execCallableEff prog f e p iters) envD x init step m))
              envLoop (envUpdate_mono (x := x) henv ihm)
            cases hloopCases : loopCal with
            | impure => exact effect_le_impure _
            | pure =>
              have hinitP : initCal = .pure := by
                cases h1 : initCal <;> simp [loopCal, h1, Effect.join] at hloopCases; rfl
              have hstepP : staticCallableEff fnImp (envUpdate envS x initCal) step = .pure := by
                rw [hinitP]; simp [loopCal, hinitP, Effect.join] at hloopCases; exact hloopCases
              have henvEq : envLoop = envUpdate envS x initCal := by simp only [envLoop, hloopCases, hinitP]
              rw [henvEq, hstepP] at hstepM; exact hstepM
        have hbodyBound : ∀ k,
            execLoopBody (fun e p => execEff prog f e p iters)
              (fun e p => execCallableEff prog f e p iters) envD x init step body k ≤
            (staticExprEff fnImp envLoop step).join (staticExprEff fnImp envLoop body) := by
          intro k; induction k with
          | zero => simp [execLoopBody, LE.le, Effect.le]
          | succ m ihm =>
            simp only [execLoopBody]
            have henvM : EnvLe
                (envUpdate envD x (execLoopStep (fun e p => execCallableEff prog f e p iters) envD x init step m))
                envLoop := envUpdate_mono (x := x) henv (hstepBound m)
            have hcur := effect_join_mono (ihE step _ _ henvM) (ihE body _ _ henvM)
            cases hm : execLoopBody (fun e p => execEff prog f e p iters)
                (fun e p => execCallableEff prog f e p iters) envD x init step body m <;>
              cases hst : (staticExprEff fnImp envLoop step).join (staticExprEff fnImp envLoop body) <;>
              simp [Effect.join] <;>
              first | trivial | (rw [hm, hst] at ihm; exact absurd ihm id) | (rw [hst] at hcur; exact hcur)
        exact effect_join_mono (ihE init envD envS henv) (hbodyBound iters)
    · intro e envD envS henv
      cases e with
      | lam body => exact ihE body envD envS henv
      | var v    => exact henv v
      | _        => simp [execCallableEff, staticCallableEff, LE.le, Effect.le]
def refineImpure (prog : Program) (s : FnKey → Bool) : FnKey → Bool :=
  fun k => if s k then true else match prog k with
    | none => true | some d => staticExprEff s paramUnknownEnv d.body == .impure
def checkPureProgram (prog : Program) (fnImp : FnKey → Bool) : Prop :=
  ImpureClosed prog fnImp ∧ ∀ k d, prog k = some d → d.isPure = true → fnImp k = false
theorem checkPureProgram_sound (prog : Program) (fnImp : FnKey → Bool)
    (hchk : checkPureProgram prog fnImp) (k : FnKey) (d : FnDecl)
    (hprog : prog k = some d) (hpure : d.isPure = true) (fuel iters : Nat) :
    execEff prog fuel paramUnknownEnv d.body iters = .pure := by
  have ⟨d', hprog', hstat⟩ := hchk.1 k (hchk.2 k d hprog hpure)
  rw [hprog] at hprog'; cases hprog'
  have hle := (execEff_le_staticExprEff prog fnImp hchk.1 fuel iters).1
    d.body paramUnknownEnv paramUnknownEnv (fun _ => effect_le_refl _)
  rw [hstat] at hle; exact (effect_le_pure_iff _).mp hle
theorem refineImpure_fixpoint_is_closed (prog : Program) (s : FnKey → Bool)
    (hfix : ∀ k, refineImpure prog s k = s k) : ImpureClosed prog s := by
  intro k hk; have hstep := hfix k
  simp only [refineImpure, hk, Bool.false_eq_true, ite_false] at hstep
  cases hp : prog k with
  | none => rw [hp] at hstep; cases hstep
  | some d =>
    rw [hp] at hstep; simp only [] at hstep; refine ⟨d, rfl, ?_⟩
    cases he : staticExprEff s paramUnknownEnv d.body with
    | pure => rfl | impure => rw [he] at hstep; cases hstep
theorem s11_combined_witness_sound :
    let fn1Pure : FnDecl := ⟨true, .letBind 0 (.lam .lit) (.loopCarry 1 (.var 0) (.var 1) (.callLocal 1 .lit))⟩
    let fn1ImpureOverload : FnDecl := ⟨false, .impureOp⟩
    let prog : Program := fun k =>
      if k == ⟨1, 1⟩ then some fn1Pure else if k == ⟨1, 2⟩ then some fn1ImpureOverload else none
    let fnImp : FnKey → Bool := fun k => !(k == ⟨1, 1⟩)
    checkPureProgram prog fnImp ∧
    ∀ fuel iters, execEff prog fuel paramUnknownEnv fn1Pure.body iters = .pure := by
  intro fn1Pure fn1ImpureOverload prog fnImp
  have hclosed : ImpureClosed prog fnImp := by
    intro k hk
    have hkeq : k = ⟨1, 1⟩ := by simp only [fnImp, Bool.not_eq_false'] at hk; exact eq_of_beq hk
    subst hkeq; refine ⟨fn1Pure, by simp [prog], ?_⟩
    simp [fn1Pure, staticExprEff, staticCallableEff, envUpdate, Effect.join]
  have hchk : checkPureProgram prog fnImp := by
    refine ⟨hclosed, fun k d hprog hpure => ?_⟩
    by_cases h1 : k = ⟨1, 1⟩
    · subst h1; rfl
    · by_cases h2 : k = ⟨1, 2⟩
      · subst h2; simp [prog] at hprog; rw [← hprog] at hpure; cases hpure
      · simp [prog, h1, h2] at hprog
  exact ⟨hchk, fun fuel iters =>
    checkPureProgram_sound prog fnImp hchk ⟨1, 1⟩ fn1Pure (by simp [prog]) rfl fuel iters⟩
theorem stage1_s23_s11_master_sound
    (env : TaintEnv) (tbl : List FieldDecl) (dag : Nat → ExprNode) (hwf : DagWf dag)
    {id n : Nat} (hid : id < n) (sid : StructId) (fid : FieldId)
    (prog : Program) (fnImp : FnKey → Bool) (hchk : checkPureProgram prog fnImp)
    (k : FnKey) (d : FnDecl) (hprog : prog k = some d) (hpure : d.isPure = true)
    (fuel iters : Nat) :
    (memoEval env tbl dag id).pair = specPair env tbl dag id ∧
    (memoEval env tbl dag id).misses ≤ n ∧
    (memoEval env tbl dag id).calls ≤ 3 * n + 1 ∧
    lookupFieldConcrete tbl sid fid ≤ lookupFieldWildcard tbl fid ∧
    execEff prog fuel paramUnknownEnv d.body iters = .pure :=
  ⟨memoEval_eq_specPair env tbl dag hwf id, (memoEval_linear_bound env tbl dag hwf hid).1,
   (memoEval_linear_bound env tbl dag hwf hid).2, lookupFieldConcrete_le_wildcard tbl sid fid,
   checkPureProgram_sound prog fnImp hchk k d hprog hpure fuel iters⟩

end ZedVerify.Stage1S23S11SinglePassMemoTaintSound
