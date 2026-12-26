/-
  Wave 65 — FTLC A5 Sliding-Window Load Reuse & A6 Height-Minimizing Associative Reassociation
  Part I (A5): Zero-aliasing heap, 3-point stencil loop, `#outOfBounds` traps, fail-closed
    `a5Guard`, zero-trip guard, lockstep bisimulation, heap/trap equivalence, `3n → n + 2` loads.
  Part II (A6): Wrapping `BitVec 64` (`add/mul/and/or/xor`) & exact `Int` (`add/mul`) balanced
    reassociation, fail-closed `sub`/`checkedAdd`/`ieeeFAdd`, `leafCount ≤ 2^h` & `⌈log₂ n⌉` height.
  Part III: Combined A5+A6 pipeline soundness + 8 executable `decide`/`rfl` counterexamples.
  Pure Lean 4 `Init`; zero `sorry`/`admit`/`axiom`/`unsafe`/`partial`/`native_decide`.
-/
namespace ZedVerify.FtlcA5A6SlidingWindowHeightMinReassocSound

/-! ## 1. Core Types & Pure-Value Zero-Aliasing Heap -/
abbrev Word := BitVec 64
abbrev ArrayId := Nat
abbrev VarId := Nat
abbrev ArrayData := List Word
abbrev ArrayHeap := ArrayId → ArrayData
def I64_MIN : Int := -9223372036854775808
def I64_MAX : Int := 9223372036854775807
def fitsI64 (x : Int) : Bool := decide (I64_MIN ≤ x) && decide (x ≤ I64_MAX)
def arrRead (a : ArrayData) (idx : Nat) : Option Word := a[idx]?
def listSet : List Word → Nat → Word → List Word
  | [], _, _ => [] | _ :: tl, 0, v => v :: tl | hd :: tl, n + 1, v => hd :: listSet tl n v
def arrWrite (a : ArrayData) (idx : Nat) (v : Word) : Option ArrayData :=
  if idx < a.length then some (listSet a idx v) else none
def heapSet (h : ArrayHeap) (aid : ArrayId) (a : ArrayData) : ArrayHeap :=
  fun k => if k = aid then a else h k
theorem heapSet_frame (h : ArrayHeap) (dst src : ArrayId) (a : ArrayData) (hne : src ≠ dst) :
    heapSet h dst a src = h src := by simp [heapSet, hne]
inductive BodyEffect where | pure | readOnly | mayMutate (target : ArrayId)
  deriving DecidableEq, Repr
def effectSafe (eff : BodyEffect) (src : ArrayId) : Bool :=
  match eff with | .pure | .readOnly => true | .mayMutate t => decide (t ≠ src)
def applyEffect (eff : BodyEffect) (h : ArrayHeap) (marker : Word) : ArrayHeap :=
  match eff with
  | .pure | .readOnly => h
  | .mayMutate t => match arrWrite (h t) 0 marker with | some a' => heapSet h t a' | none => h
theorem applyEffect_preserves_src (eff : BodyEffect) (h : ArrayHeap) (src : ArrayId)
    (marker : Word) (hsafe : effectSafe eff src = true) :
    applyEffect eff h marker src = h src := by
  cases eff with
  | pure | readOnly => rfl
  | mayMutate t =>
    simp only [effectSafe, decide_eq_true_eq] at hsafe; simp only [applyEffect]
    cases arrWrite (h t) 0 marker with
    | none => rfl | some a' => exact heapSet_frame h t src a' (Ne.symm hsafe)

/-! ## 2. Part I (FTLC A5): Loop-Carried Sliding-Window Load Reuse -/
inductive LoopOutcome where | ok (heap : ArrayHeap) (loads : Nat) | trapOob
def outcomeArr (aid : ArrayId) : LoopOutcome → Option ArrayData
  | .ok h _ => some (h aid) | .trapOob => none
structure StencilLoop where
  src : ArrayId
  dst : ArrayId
  lo : Nat
  hi : Nat
  stride : Nat
  eff : BodyEffect
  marker : Word
  combine : Word → Word → Word → Word
def stepOrig (lp : StencilLoop) (h : ArrayHeap) (i : Nat) : Option ArrayHeap :=
  if i = 0 then none
  else let h1 := applyEffect lp.eff h lp.marker
    match arrRead (h1 lp.src) (i - 1), arrRead (h1 lp.src) i, arrRead (h1 lp.src) (i + 1) with
    | some w0, some w1, some w2 => match arrWrite (h1 lp.dst) i (lp.combine w0 w1 w2) with
      | some d' => some (heapSet h1 lp.dst d') | none => none
    | _, _, _ => none
def execOrigAux (lp : StencilLoop) : Nat → Nat → ArrayHeap → Nat → LoopOutcome
  | 0, _, h, l => .ok h l
  | fuel + 1, i, h, l => if i < lp.hi then match stepOrig lp h i with
      | some h' => execOrigAux lp fuel (i + lp.stride) h' (l + 3) | none => .trapOob
    else .ok h l
def execOrig (lp : StencilLoop) (h : ArrayHeap) : LoopOutcome :=
  execOrigAux lp (lp.hi - lp.lo + 1) lp.lo h 0
def a5Guard (lp : StencilLoop) : Bool :=
  decide (lp.stride = 1) && decide (lp.dst ≠ lp.src) && decide (1 ≤ lp.lo) && effectSafe lp.eff lp.src
theorem a5Guard_iff (lp : StencilLoop) : a5Guard lp = true ↔
    lp.stride = 1 ∧ lp.dst ≠ lp.src ∧ 1 ≤ lp.lo ∧ effectSafe lp.eff lp.src = true := by
  simp [a5Guard, Bool.and_eq_true, and_assoc]
def stepA5 (lp : StencilLoop) (h : ArrayHeap) (i : Nat) (wP wC : Word) :
    Option (ArrayHeap × Word × Word) :=
  let h1 := applyEffect lp.eff h lp.marker
  match arrRead (h1 lp.src) (i + 1) with
  | some wN => match arrWrite (h1 lp.dst) i (lp.combine wP wC wN) with
    | some d' => some (heapSet h1 lp.dst d', wC, wN) | none => none
  | none => none
def execA5Loop (lp : StencilLoop) : Nat → Nat → ArrayHeap → Word → Word → Nat → LoopOutcome
  | 0, _, h, _, _, l => .ok h l
  | fuel + 1, i, h, wP, wC, l => if i < lp.hi then match stepA5 lp h i wP wC with
      | some (h', wP', wC') => execA5Loop lp fuel (i + 1) h' wP' wC' (l + 1) | none => .trapOob
    else .ok h l
def execA5Guarded (lp : StencilLoop) (h : ArrayHeap) : LoopOutcome :=
  if lp.lo < lp.hi then
    if lp.lo = 0 then .trapOob
    else match arrRead (h lp.src) (lp.lo - 1), arrRead (h lp.src) lp.lo with
      | some wP0, some wC0 => execA5Loop lp (lp.hi - lp.lo + 1) lp.lo h wP0 wC0 2 | _, _ => .trapOob
  else .ok h 0
def execA5UnguardedBuggy (lp : StencilLoop) (h : ArrayHeap) : LoopOutcome :=
  if lp.lo = 0 then .trapOob
  else match arrRead (h lp.src) (lp.lo - 1), arrRead (h lp.src) lp.lo with
    | some wP0, some wC0 => execA5Loop lp (lp.hi - lp.lo + 1) lp.lo h wP0 wC0 2 | _, _ => .trapOob
def runA5Pass (lp : StencilLoop) (h : ArrayHeap) : LoopOutcome :=
  if a5Guard lp then execA5Guarded lp h else execOrig lp h
def WindowInv (h : ArrayHeap) (src : ArrayId) (i : Nat) (wP wC : Word) : Prop :=
  1 ≤ i ∧ arrRead (h src) (i - 1) = some wP ∧ arrRead (h src) i = some wC
theorem stepA5_bisim (lp : StencilLoop) (h : ArrayHeap) (i : Nat) (wP wC : Word)
    (hg : a5Guard lp = true) (hinv : WindowInv h lp.src i wP wC) :
    (∀ h' wP' wC', stepA5 lp h i wP wC = some (h', wP', wC') →
      stepOrig lp h i = some h' ∧ WindowInv h' lp.src (i + 1) wP' wC') ∧
    (stepA5 lp h i wP wC = none → stepOrig lp h i = none) := by
  rcases (a5Guard_iff lp).1 hg with ⟨_, hneDst, _, hsafe⟩
  rcases hinv with ⟨hi1, hrP, hrC⟩; have hi0 : i ≠ 0 := by omega
  have heff := applyEffect_preserves_src lp.eff h lp.src lp.marker hsafe
  constructor
  · intro h' wP' wC' hs
    unfold stepA5 at hs; dsimp only at hs; rw [heff] at hs
    unfold stepOrig; simp only [hi0, ↓reduceIte, heff, hrP, hrC]
    cases hrN : arrRead (h lp.src) (i + 1) with
    | none => simp [hrN] at hs
    | some wN =>
      simp only [hrN] at hs ⊢
      cases hw : arrWrite (applyEffect lp.eff h lp.marker lp.dst) i (lp.combine wP wC wN) with
      | none => simp [hw] at hs
      | some d' =>
        simp only [hw] at hs ⊢; injection hs with hp; cases hp
        refine ⟨rfl, by omega, ?_, ?_⟩
        · rw [heapSet_frame _ lp.dst lp.src d' (Ne.symm hneDst), heff]; simpa using hrC
        · rw [heapSet_frame _ lp.dst lp.src d' (Ne.symm hneDst), heff]; exact hrN
  · intro hn
    unfold stepA5 at hn; dsimp only at hn; rw [heff] at hn
    unfold stepOrig; simp only [hi0, ↓reduceIte, heff, hrP, hrC]
    cases hrN : arrRead (h lp.src) (i + 1) with
    | none => simp
    | some wN =>
      simp only [hrN] at hn ⊢
      cases hw : arrWrite (applyEffect lp.eff h lp.marker lp.dst) i (lp.combine wP wC wN) with
      | none => simp | some d' => simp [hw] at hn
theorem loopA5_bisim_aux (lp : StencilLoop) (fuel : Nat) :
    ∀ i h wP wC lO lA, a5Guard lp = true → WindowInv h lp.src i wP wC →
      match execOrigAux lp fuel i h lO, execA5Loop lp fuel i h wP wC lA with
      | .ok hO nO, .ok hA nA =>
        hO = hA ∧ ∃ k, nO = lO + 3 * k ∧ nA = lA + k ∧ (fuel ≥ lp.hi - i + 1 → k = lp.hi - i)
      | .trapOob, .trapOob => True | _, _ => False := by
  induction fuel with
  | zero => intro i h wP wC lO lA _ _; exact ⟨rfl, 0, by omega, by omega, by omega⟩
  | succ fuel ih =>
    intro i h wP wC lO lA hg hinv
    have hstride : lp.stride = 1 := ((a5Guard_iff lp).1 hg).1
    simp only [execOrigAux, execA5Loop]
    by_cases hlt : i < lp.hi
    · simp only [hlt, ↓reduceIte]; have hbis := stepA5_bisim lp h i wP wC hg hinv
      cases hs : stepA5 lp h i wP wC with
      | none => simp only [hbis.2 hs]
      | some r =>
        rcases r with ⟨h', wP', wC'⟩; rcases hbis.1 h' wP' wC' hs with ⟨hso, hinv'⟩
        simp only [hso, hstride]
        have hrec := ih (i + 1) h' wP' wC' (lO + 3) (lA + 1) hg hinv'
        cases hO : execOrigAux lp fuel (i + 1) h' (lO + 3) <;>
        cases hA : execA5Loop lp fuel (i + 1) h' wP' wC' (lA + 1) <;> simp only [hO, hA] at hrec
        · rcases hrec with ⟨heq, k, hnO, hnA, hk⟩
          exact ⟨heq, k + 1, by omega, by omega, fun hf => by have := hk (by omega); omega⟩
        all_goals exact hrec
    · simp only [hlt, ↓reduceIte]; exact ⟨trivial, 0, by omega, by omega, fun _ => by omega⟩
theorem ftlc_a5_guarded_sound (lp : StencilLoop) (h : ArrayHeap) (hg : a5Guard lp = true) :
    match execOrig lp h, execA5Guarded lp h with
    | .ok hO nO, .ok hA nA =>
      hO = hA ∧ (lp.lo < lp.hi → nO = 3 * (lp.hi - lp.lo) ∧ nA = (lp.hi - lp.lo) + 2) ∧
      (lp.hi ≤ lp.lo → nO = 0 ∧ nA = 0)
    | .trapOob, .trapOob => True | _, _ => False := by
  rcases (a5Guard_iff lp).1 hg with ⟨_, _, hlo1, hsafe⟩
  have heff := applyEffect_preserves_src lp.eff h lp.src lp.marker hsafe
  unfold execOrig execA5Guarded
  by_cases hlt : lp.lo < lp.hi
  · have hlo0 : lp.lo ≠ 0 := by omega
    simp only [hlt, ↓reduceIte, hlo0]
    cases hr0 : arrRead (h lp.src) (lp.lo - 1) with
    | none =>
      have hso : stepOrig lp h lp.lo = none := by unfold stepOrig; simp [hlo0, heff, hr0]
      simp [execOrigAux, hlt, hso]
    | some wP0 =>
      cases hr1 : arrRead (h lp.src) lp.lo with
      | none =>
        have hso : stepOrig lp h lp.lo = none := by unfold stepOrig; simp [hlo0, heff, hr0, hr1]
        simp [execOrigAux, hlt, hso]
      | some wC0 =>
        simp only []
        have hbis := loopA5_bisim_aux lp (lp.hi - lp.lo + 1) lp.lo h wP0 wC0 0 2 hg ⟨hlo1, hr0, hr1⟩
        cases hO : execOrigAux lp (lp.hi - lp.lo + 1) lp.lo h 0 <;>
        cases hA : execA5Loop lp (lp.hi - lp.lo + 1) lp.lo h wP0 wC0 2 <;> simp only [hO, hA] at hbis
        · rcases hbis with ⟨heq, k, hnO, hnA, hk⟩; have hk' := hk (Nat.le_refl _)
          exact ⟨heq, fun _ => by omega, fun hge => by omega⟩
        all_goals exact hbis
  · have hd : lp.hi - lp.lo = 0 := Nat.sub_eq_zero_of_le (Nat.le_of_not_lt hlt)
    simp only [hlt, ↓reduceIte, hd, execOrigAux]
    exact ⟨trivial, fun hc => False.elim hc, fun _ => ⟨trivial, trivial⟩⟩
theorem ftlc_a5_pass_sound (lp : StencilLoop) (h : ArrayHeap) :
    match execOrig lp h, runA5Pass lp h with
    | .ok hO _, .ok hA _ => hO = hA | .trapOob, .trapOob => True | _, _ => False := by
  unfold runA5Pass
  cases hg : a5Guard lp with
  | false => cases execOrig lp h <;> trivial
  | true =>
    have ht := ftlc_a5_guarded_sound lp h hg
    cases hO : execOrig lp h <;> cases hA : execA5Guarded lp h <;> simp only [hO, hA] at ht
    · exact ht.1
    all_goals exact ht
theorem ftlc_a5_strict_load_reduction (lp : StencilLoop) (h hO hA : ArrayHeap) (nO nA : Nat)
    (hg : a5Guard lp = true) (hge2 : lp.lo + 2 ≤ lp.hi)
    (hOrig : execOrig lp h = .ok hO nO) (hA5 : execA5Guarded lp h = .ok hA nA) :
    hO = hA ∧ nA < nO ∧ nO - nA = 2 * (lp.hi - lp.lo) - 2 := by
  have ht := ftlc_a5_guarded_sound lp h hg; rw [hOrig, hA5] at ht
  rcases ht with ⟨heq, hpos, _⟩; rcases hpos (by omega) with ⟨hnO, hnA⟩
  exact ⟨heq, by omega, by omega⟩

/-! ## 3. Part II (FTLC A6): Height-Minimizing Associative Integer Reassociation -/
inductive AssocOp where | add | mul | bitAnd | bitOr | bitXor deriving DecidableEq, Repr
inductive UnsafeOp where | sub | checkedAdd | ieeeFAdd deriving DecidableEq, Repr
inductive Expr where
  | var (v : VarId) | lit (w : Word)
  | bin (op : AssocOp) (l r : Expr) | unsafeBin (op : UnsafeOp) (l r : Expr)
  deriving DecidableEq, Repr
def optBind2 {α : Type} (f : α → α → Option α) : Option α → Option α → Option α
  | some a, some b => f a b | _, _ => none
structure EvalSem (α : Type) where
  ofWord : Word → α
  assocOp : AssocOp → α → α → Option α
  unsafeOp : UnsafeOp → α → α → Option α
  assoc_law : ∀ op a b c, optBind2 (assocOp op) (assocOp op a b) (some c) =
    optBind2 (assocOp op) (some a) (assocOp op b c)
theorem optBind2_assoc {α : Type} (S : EvalSem α) (op : AssocOp) (x y z : Option α) :
    optBind2 (S.assocOp op) (optBind2 (S.assocOp op) x y) z =
    optBind2 (S.assocOp op) x (optBind2 (S.assocOp op) y z) := by
  cases x <;> cases y <;> cases z <;> try rfl
  · simp only [optBind2]; cases S.assocOp op _ _ <;> rfl
  · exact S.assoc_law op _ _ _
def evalExpr {α : Type} (S : EvalSem α) (env : VarId → α) : Expr → Option α
  | .var v => some (env v) | .lit w => some (S.ofWord w)
  | .bin op l r => optBind2 (S.assocOp op) (evalExpr S env l) (evalExpr S env r)
  | .unsafeBin op l r => optBind2 (S.unsafeOp op) (evalExpr S env l) (evalExpr S env r)
def f64AddModel (a b : Int) : Int :=
  let s := a + b; if s ≥ 9007199254740992 || s ≤ -9007199254740992 then (s / 2) * 2 else s
def wrapSem : EvalSem Word where
  ofWord := id
  assocOp
    | .add, a, b => some (a + b) | .mul, a, b => some (a * b)
    | .bitAnd, a, b => some (a &&& b) | .bitOr, a, b => some (a ||| b)
    | .bitXor, a, b => some (a ^^^ b)
  unsafeOp
    | .sub, a, b => some (a - b)
    | .checkedAdd, a, b =>
      let s := a.toInt + b.toInt; if fitsI64 s then some (BitVec.ofInt 64 s) else none
    | .ieeeFAdd, a, b => some (BitVec.ofInt 64 (f64AddModel a.toInt b.toInt))
  assoc_law op a b c := by
    cases op <;> simp [optBind2, BitVec.add_assoc, BitVec.mul_assoc, BitVec.and_assoc,
      BitVec.or_assoc, BitVec.xor_assoc]
def exactSem : EvalSem Int where
  ofWord := BitVec.toInt
  assocOp | .add, a, b => some (a + b) | .mul, a, b => some (a * b) | _, _, _ => none
  unsafeOp | .sub, a, b => some (a - b) | _, _, _ => none
  assoc_law op a b c := by cases op <;> simp [optBind2, Int.add_assoc, Int.mul_assoc]
abbrev evalWrap (env : VarId → Word) (e : Expr) : Option Word := evalExpr wrapSem env e
abbrev evalExact (env : VarId → Int) (e : Expr) : Option Int := evalExpr exactSem env e
def exprHeight : Expr → Nat
  | .var _ | .lit _ => 0 | .bin _ l r | .unsafeBin _ l r => 1 + max (exprHeight l) (exprHeight r)
def leafCount : Expr → Nat
  | .var _ | .lit _ => 1 | .bin _ l r | .unsafeBin _ l r => leafCount l + leafCount r
theorem leafCount_le_two_pow_height (e : Expr) : leafCount e ≤ 2 ^ exprHeight e := by
  induction e with
  | var _ | lit _ => simp [leafCount, exprHeight]
  | bin _ l r ihl ihr | unsafeBin _ l r ihl ihr =>
    simp only [leafCount, exprHeight]
    have hl := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_max_left (exprHeight l) (exprHeight r))
    have hr := Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.le_max_right (exprHeight l) (exprHeight r))
    rw [Nat.add_comm 1, Nat.pow_succ']; omega
def flattenOp (op : AssocOp) : Expr → List Expr
  | .bin op' l r => if op' = op then flattenOp op l ++ flattenOp op r else [.bin op' l r]
  | e => [e]
def pairMerge (op : AssocOp) : List Expr → List Expr
  | a :: b :: rest => .bin op a b :: pairMerge op rest | xs => xs
def buildBalancedAux (op : AssocOp) : Nat → List Expr → Expr
  | _, [] => .lit 0#64 | _, [x] => x | 0, x :: _ => x
  | fuel + 1, xs => buildBalancedAux op fuel (pairMerge op xs)
def buildBalanced (op : AssocOp) (xs : List Expr) : Expr := buildBalancedAux op xs.length xs
def reassocA6 : Expr → Expr
  | .var v => .var v | .lit w => .lit w
  | .unsafeBin op l r => .unsafeBin op (reassocA6 l) (reassocA6 r)
  | .bin op l r => buildBalanced op (flattenOp op (reassocA6 l) ++ flattenOp op (reassocA6 r))
def evalList {α : Type} (S : EvalSem α) (env : VarId → α) (op : AssocOp) : List Expr → Option α
  | [] => none | [x] => evalExpr S env x
  | x :: y :: rest => optBind2 (S.assocOp op) (evalExpr S env x) (evalList S env op (y :: rest))
theorem flattenOp_ne_nil (op : AssocOp) (e : Expr) : flattenOp op e ≠ [] := by
  induction e with
  | var _ | lit _ | unsafeBin _ _ _ => simp [flattenOp]
  | bin op' l r ihl _ =>
    simp only [flattenOp]; split
    · exact fun h => ihl (List.append_eq_nil_iff.1 h).1
    · simp
theorem evalList_append {α : Type} (S : EvalSem α) (env : VarId → α) (op : AssocOp)
    (xs ys : List Expr) (hx : xs ≠ []) (hy : ys ≠ []) : evalList S env op (xs ++ ys) =
      optBind2 (S.assocOp op) (evalList S env op xs) (evalList S env op ys) := by
  induction xs with
  | nil => exact False.elim (hx rfl)
  | cons x tl ih => cases tl with
    | nil => cases ys with | nil => exact False.elim (hy rfl) | cons y ytl => simp [evalList]
    | cons x2 tl2 =>
      have hrec := ih (by simp); simp only [List.cons_append, evalList] at hrec ⊢; rw [hrec]
      exact (optBind2_assoc S op _ _ _).symm
theorem evalList_flatten {α : Type} (S : EvalSem α) (env : VarId → α) (op : AssocOp) (e : Expr) :
    evalList S env op (flattenOp op e) = evalExpr S env e := by
  induction e with
  | var _ | lit _ | unsafeBin _ _ _ => rfl
  | bin op' l r ihl ihr =>
    simp only [flattenOp]; split
    · rename_i heq; subst heq
      rw [evalList_append S env op' _ _ (flattenOp_ne_nil _ _) (flattenOp_ne_nil _ _), ihl, ihr]; rfl
    · rfl
theorem evalList_pairMerge {α : Type} (S : EvalSem α) (env : VarId → α) (op : AssocOp)
    (xs : List Expr) : evalList S env op (pairMerge op xs) = evalList S env op xs := by
  match xs with
  | [] | [_] => rfl
  | [a, b] => simp [pairMerge, evalList, evalExpr]
  | a :: b :: c :: rest =>
    have ih := evalList_pairMerge S env op (c :: rest)
    have hne : pairMerge op (c :: rest) ≠ [] := by cases rest <;> simp [pairMerge]
    cases hm : pairMerge op (c :: rest) with
    | nil => exact False.elim (hne hm)
    | cons m mtl =>
      rw [hm] at ih; simp only [pairMerge, hm, evalList, evalExpr, ih]; exact optBind2_assoc S op _ _ _
theorem pairMerge_length_le (op : AssocOp) (xs : List Expr) :
    (pairMerge op xs).length ≤ (xs.length + 1) / 2 := by
  match xs with
  | [] | [_] => simp [pairMerge]
  | _ :: _ :: rest =>
    have ih := pairMerge_length_le op rest; simp only [pairMerge, List.length_cons] at ih ⊢; omega
theorem pairMerge_length_lt (op : AssocOp) (a b : Expr) (rest : List Expr) :
    (pairMerge op (a :: b :: rest)).length < (a :: b :: rest).length := by
  have := pairMerge_length_le op (a :: b :: rest); simp only [List.length_cons] at this ⊢; omega
theorem evalExpr_buildBalancedAux {α : Type} (S : EvalSem α) (env : VarId → α) (op : AssocOp) :
    ∀ fuel xs, xs ≠ [] → xs.length ≤ fuel + 1 →
      evalExpr S env (buildBalancedAux op fuel xs) = evalList S env op xs
  | _, [], hne, _ => False.elim (hne rfl)
  | 0, [_], _, _ | _ + 1, [_], _, _ => rfl
  | 0, _ :: _ :: _, _, hle => by simp at hle
  | fuel + 1, a :: b :: rest, _, hle => by
    have hlt := pairMerge_length_lt op a b rest; simp only [buildBalancedAux]
    rw [evalExpr_buildBalancedAux S env op fuel _ (by simp [pairMerge]) (by omega)]
    exact evalList_pairMerge S env op (a :: b :: rest)
theorem evalExpr_reassocA6 {α : Type} (S : EvalSem α) (env : VarId → α) (e : Expr) :
    evalExpr S env (reassocA6 e) = evalExpr S env e := by
  induction e with
  | var _ | lit _ => rfl
  | unsafeBin op l r ihl ihr => simp [reassocA6, evalExpr, ihl, ihr]
  | bin op l r ihl ihr =>
    simp only [reassocA6, buildBalanced]
    have hne : flattenOp op (reassocA6 l) ++ flattenOp op (reassocA6 r) ≠ [] :=
      fun h => flattenOp_ne_nil op (reassocA6 l) (List.append_eq_nil_iff.1 h).1
    rw [evalExpr_buildBalancedAux S env op _ _ hne (by omega)]
    rw [evalList_append S env op _ _ (flattenOp_ne_nil _ _) (flattenOp_ne_nil _ _)]
    rw [evalList_flatten, evalList_flatten, ihl, ihr]; rfl
theorem evalWrap_reassocA6 (env : VarId → Word) (e : Expr) :
    evalWrap env (reassocA6 e) = evalWrap env e := evalExpr_reassocA6 wrapSem env e
theorem evalExact_reassocA6 (env : VarId → Int) (e : Expr) :
    evalExact env (reassocA6 e) = evalExact env e := evalExpr_reassocA6 exactSem env e
def maxHeight : List Expr → Nat | [] => 0 | x :: xs => max (exprHeight x) (maxHeight xs)
theorem pairMerge_maxHeight (op : AssocOp) (xs : List Expr) :
    maxHeight (pairMerge op xs) ≤ maxHeight xs + 1 := by
  match xs with
  | [] | [_] => simp [pairMerge, maxHeight]
  | a :: b :: rest =>
    have ih := pairMerge_maxHeight op rest; simp only [pairMerge, maxHeight, exprHeight] at ih ⊢; omega
theorem buildBalancedAux_height_bound (op : AssocOp) :
    ∀ fuel k xs, xs ≠ [] → xs.length ≤ fuel + 1 → xs.length ≤ 2 ^ k →
      exprHeight (buildBalancedAux op fuel xs) ≤ maxHeight xs + k
  | _, _, [], hne, _, _ => False.elim (hne rfl)
  | 0, _, [x], _, _, _ | _ + 1, _, [x], _, _, _ => by simp [buildBalancedAux, maxHeight]
  | 0, _, _ :: _ :: _, _, hle, _ => by simp at hle
  | fuel + 1, 0, _ :: _ :: _, _, _, hpow => by simp at hpow
  | fuel + 1, k + 1, a :: b :: rest, _, hle, hpow => by
    have hlt := pairMerge_length_lt op a b rest; have hlen := pairMerge_length_le op (a :: b :: rest)
    have hpow' : (pairMerge op (a :: b :: rest)).length ≤ 2 ^ k := by rw [Nat.pow_succ'] at hpow; omega
    have hrec := buildBalancedAux_height_bound op fuel k _ (by simp [pairMerge]) (by omega) hpow'
    have hmh := pairMerge_maxHeight op (a :: b :: rest); simp only [buildBalancedAux]; omega
theorem buildBalanced_height_le_log2 (op : AssocOp) (xs : List Expr) (k : Nat)
    (hne : xs ≠ []) (hpow : xs.length ≤ 2 ^ k) :
    exprHeight (buildBalanced op xs) ≤ maxHeight xs + k :=
  buildBalancedAux_height_bound op xs.length k xs hne (by omega) hpow

/-! ## 4. End-to-End Combined FTLC A5 + A6 Pipeline Soundness -/
def stencilFromExpr (src dst lo hi stride : Nat) (eff : BodyEffect) (marker : Word)
    (combExpr : Expr) : StencilLoop where
  src := src; dst := dst; lo := lo; hi := hi; stride := stride; eff := eff; marker := marker
  combine := fun w0 w1 w2 =>
    (evalWrap (fun v => if v = 0 then w0 else if v = 1 then w1 else w2) combExpr).getD 0#64
theorem ftlc_a5_a6_pipeline_sound (src dst lo hi stride : Nat) (eff : BodyEffect)
    (marker : Word) (combExpr : Expr) (h : ArrayHeap) :
    let lpOrig := stencilFromExpr src dst lo hi stride eff marker combExpr
    let lpOpt  := stencilFromExpr src dst lo hi stride eff marker (reassocA6 combExpr)
    match execOrig lpOrig h, runA5Pass lpOpt h with
    | .ok hO _, .ok hA _ => hO = hA | .trapOob, .trapOob => True | _, _ => False := by
  have hcomb : stencilFromExpr src dst lo hi stride eff marker (reassocA6 combExpr) =
      stencilFromExpr src dst lo hi stride eff marker combExpr := by
    simp only [stencilFromExpr]; congr 1; funext w0 w1 w2; rw [evalWrap_reassocA6]
  simp only [hcomb]; exact ftlc_a5_pass_sound _ h

/-! ## 5. Concrete Executable Counterexamples & Refutations (`decide` / `rfl`) -/
private def sum3 (a b c : Word) : Word := a + b + c
private def mkHeap (a0 a1 : ArrayData) : ArrayHeap := fun k => if k = 0 then a0 else a1
theorem ce1_a5_aliasing_dst_eq_src_diverges :
    let lp : StencilLoop := ⟨0, 0, 1, 3, 1, .pure, 0#64, sum3⟩
    let h := mkHeap [1#64, 2#64, 3#64, 4#64] []
    a5Guard lp = false ∧ outcomeArr 0 (execOrig lp h) ≠ outcomeArr 0 (execA5Guarded lp h) :=
  ⟨rfl, by decide⟩
theorem ce2_a5_missing_zero_trip_guard_traps :
    let lp : StencilLoop := ⟨0, 1, 1, 1, 1, .pure, 0#64, sum3⟩; let h := mkHeap [] []
    outcomeArr 1 (execOrig lp h) = some [] ∧ outcomeArr 1 (execA5Guarded lp h) = some [] ∧
    outcomeArr 1 (execA5UnguardedBuggy lp h) = none := ⟨rfl, rfl, rfl⟩
theorem ce3_a5_non_unit_stride_diverges :
    let lp : StencilLoop := ⟨0, 1, 1, 4, 2, .pure, 0#64, sum3⟩
    let h := mkHeap [1#64, 2#64, 3#64, 4#64, 5#64] [0#64, 0#64, 0#64, 0#64, 0#64]
    a5Guard lp = false ∧ outcomeArr 1 (execOrig lp h) ≠ outcomeArr 1 (execA5Guarded lp h) :=
  ⟨rfl, by decide⟩
theorem ce4_a5_lo_zero_underflow_rejected :
    let lp : StencilLoop := ⟨0, 1, 0, 2, 1, .pure, 0#64, sum3⟩
    let h := mkHeap [1#64, 2#64, 3#64] [0#64, 0#64, 0#64]
    a5Guard lp = false ∧ outcomeArr 1 (execOrig lp h) = none := ⟨rfl, rfl⟩
theorem ce5_a5_mutating_body_call_diverges :
    let lp : StencilLoop := ⟨0, 1, 1, 2, 1, .mayMutate 0, 99#64, sum3⟩
    let h := mkHeap [1#64, 2#64, 3#64] [0#64, 0#64, 0#64]
    a5Guard lp = false ∧ outcomeArr 1 (execOrig lp h) ≠ outcomeArr 1 (execA5Guarded lp h) :=
  ⟨rfl, by decide⟩
theorem ce6_a6_sub_non_associative :
    ((10#64 - 3#64) - 2#64) ≠ (10#64 - (3#64 - 2#64)) ∧ ((10 : Int) - 3) - 2 ≠ 10 - (3 - 2) :=
  ⟨by decide, by decide⟩
theorem ce7_a6_checked_add_overflow_non_associative :
    let eL := Expr.unsafeBin .checkedAdd
      (Expr.unsafeBin .checkedAdd (.lit (BitVec.ofInt 64 I64_MAX)) (.lit 1#64))
      (.lit (BitVec.ofInt 64 (-1)))
    let eR := Expr.unsafeBin .checkedAdd (.lit (BitVec.ofInt 64 I64_MAX))
      (Expr.unsafeBin .checkedAdd (.lit 1#64) (.lit (BitVec.ofInt 64 (-1))))
    evalWrap (fun _ => 0#64) eL = none ∧ evalWrap (fun _ => 0#64) eR = some (BitVec.ofInt 64 I64_MAX) :=
  ⟨by decide, by decide⟩
theorem ce8_a6_f64_non_assoc_and_skewed_height_drop :
    let big : Int := 9007199254740992
    let chain8 : Expr := .bin .add (.bin .add (.bin .add (.bin .add (.bin .add (.bin .add (.bin .add
      (.var 0) (.var 1)) (.var 2)) (.var 3)) (.var 4)) (.var 5)) (.var 6)) (.var 7)
    f64AddModel (f64AddModel 1 big) (-big) ≠ f64AddModel 1 (f64AddModel big (-big)) ∧
    exprHeight chain8 = 7 ∧ exprHeight (reassocA6 chain8) = 3 := ⟨by decide, rfl, rfl⟩
end ZedVerify.FtlcA5A6SlidingWindowHeightMinReassocSound
