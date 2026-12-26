/-
  Wave 70 — S81: Nested Element-Range Preservation for Accumulator Loops and
  Collection Combinators (`.map`, `.where`, `.sort`, `.zip`, `++`) to Arbitrary Depth.

  Formalizes:
  1. Signed integer intervals `IntRange` and arbitrary-depth nested range types `RangeTy`
     (`int[lo..=hi]`, `[T]`, `(T1, T2)`), structural subtyping, and hull join.
  2. Concrete operational semantics of `.push`, `++`, `.where`, `.map`, `.sort` (total
     insertion sort with membership preservation), `.zip`, and arbitrary-depth `nestArr`.
  3. Typed collection & nested accumulator loop language `ColExpr` (`initial .acc: [T] = [];
     acc' = acc.push(v);` nested inside arbitrary pipelines) with static checker `checkCol`.
  4. Master soundness theorem `checkCol_sound` and leaf-range corollary `checkCol_nested_leaf_sound`.
  5. Negative-control counterexamples NC1–NC6 proving each precondition is necessary, plus
     end-to-end positive witness PW1.

  Zero-trust pure Lean 4 (`Init` only; zero `sorry`, `axiom`, `admit`, `unsafe`, `partial`).
-/
namespace ZedVerify.ClaudeS81NestedRangeLoopAccumSound

/-! ## 1. Signed Integer Ranges and Arbitrary-Depth Nested Range Types -/

structure IntRange where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

def IntRange.valid (r : IntRange) : Bool := decide (r.lo ≤ r.hi)
def IntRange.contains (r : IntRange) (v : Int) : Bool := decide (r.lo ≤ v ∧ v ≤ r.hi)
def IntRange.subset (a b : IntRange) : Bool := decide (b.lo ≤ a.lo ∧ a.hi ≤ b.hi)
def IntRange.join (a b : IntRange) : IntRange := ⟨min a.lo b.lo, max a.hi b.hi⟩
def IntRange.add (a b : IntRange) : IntRange := ⟨a.lo + b.lo, a.hi + b.hi⟩
def IntRange.shift (a : IntRange) (c : Int) : IntRange := ⟨a.lo + c, a.hi + c⟩

theorem IntRange.contains_iff (r : IntRange) (v : Int) :
    r.contains v = true ↔ r.lo ≤ v ∧ v ≤ r.hi := by simp [IntRange.contains]

theorem IntRange.subset_sound {a b : IntRange} {v : Int}
    (hsub : a.subset b = true) (hmem : a.contains v = true) : b.contains v = true := by
  simp only [IntRange.subset, IntRange.contains, decide_eq_true_eq] at *; omega

theorem IntRange.join_left {a b : IntRange} {v : Int}
    (h : a.contains v = true) : (a.join b).contains v = true := by
  rw [IntRange.contains_iff] at h ⊢; simp only [IntRange.join]
  exact ⟨Int.le_trans (Int.min_le_left a.lo b.lo) h.1, Int.le_trans h.2 (Int.le_max_left a.hi b.hi)⟩

theorem IntRange.join_right {a b : IntRange} {v : Int}
    (h : b.contains v = true) : (a.join b).contains v = true := by
  rw [IntRange.contains_iff] at h ⊢; simp only [IntRange.join]
  exact ⟨Int.le_trans (Int.min_le_right a.lo b.lo) h.1, Int.le_trans h.2 (Int.le_max_right a.hi b.hi)⟩

theorem IntRange.add_sound {a b : IntRange} {x y : Int}
    (hx : a.contains x = true) (hy : b.contains y = true) :
    (a.add b).contains (x + y) = true := by
  rw [IntRange.contains_iff] at hx hy ⊢; simp only [IntRange.add]; omega

theorem IntRange.shift_sound {a : IntRange} {x c : Int}
    (hx : a.contains x = true) : (a.shift c).contains (x + c) = true := by
  rw [IntRange.contains_iff] at hx ⊢; simp only [IntRange.shift]; omega

inductive RangeTy where
  | int (r : IntRange)
  | arr (elem : RangeTy)
  | pair (fst snd : RangeTy)
  deriving DecidableEq, Repr

def RangeTy.valid : RangeTy → Bool
  | .int r => r.valid | .arr t => t.valid | .pair a b => a.valid && b.valid

def RangeTy.sub : RangeTy → RangeTy → Bool
  | .int a, .int b => a.subset b
  | .arr a, .arr b => a.sub b
  | .pair a1 a2, .pair b1 b2 => a1.sub b1 && a2.sub b2
  | _, _ => false

def RangeTy.join : RangeTy → RangeTy → Option RangeTy
  | .int a, .int b => some (.int (a.join b))
  | .arr a, .arr b => (a.join b).map .arr
  | .pair a1 a2, .pair b1 b2 =>
      match a1.join b1, a2.join b2 with
      | some j1, some j2 => some (.pair j1 j2)
      | _, _ => none
  | _, _ => none

def nestArr : Nat → RangeTy → RangeTy
  | 0, t => t | d + 1, t => .arr (nestArr d t)

inductive Val where
  | int (n : Int)
  | arr (xs : List Val)
  | pair (a b : Val)
  deriving Repr

def ValInTy : RangeTy → Val → Prop
  | .int r, .int n => r.contains n = true
  | .arr t, .arr xs => ∀ x, x ∈ xs → ValInTy t x
  | .pair t1 t2, .pair a b => ValInTy t1 a ∧ ValInTy t2 b
  | _, _ => False

theorem valInTy_sub {t1 t2 : RangeTy} {v : Val}
    (hsub : t1.sub t2 = true) (hv : ValInTy t1 v) : ValInTy t2 v := by
  induction t1 generalizing t2 v with
  | int r1 =>
      cases t2 with
      | int r2 => cases v with | int n => exact IntRange.subset_sound hsub hv | _ => exact False.elim hv
      | _ => simp [RangeTy.sub] at hsub
  | arr e1 ihe =>
      cases t2 with
      | arr e2 => cases v with | arr xs => exact fun x hx => ihe hsub (hv x hx) | _ => exact False.elim hv
      | _ => simp [RangeTy.sub] at hsub
  | pair a1 b1 iha ihb =>
      cases t2 with
      | pair a2 b2 =>
          simp only [RangeTy.sub, Bool.and_eq_true] at hsub
          cases v with | pair va vb => exact ⟨iha hsub.1 hv.1, ihb hsub.2 hv.2⟩ | _ => exact False.elim hv
      | _ => simp [RangeTy.sub] at hsub

theorem valInTy_join_both {t1 t2 tj : RangeTy} (hj : t1.join t2 = some tj) :
    (∀ v, ValInTy t1 v → ValInTy tj v) ∧ (∀ v, ValInTy t2 v → ValInTy tj v) := by
  induction t1 generalizing t2 tj with
  | int r1 =>
      cases t2 with
      | int r2 =>
          simp only [RangeTy.join, Option.some.injEq] at hj; subst hj
          exact ⟨fun v hv => by cases v with | int n => exact IntRange.join_left hv | _ => exact False.elim hv,
                 fun v hv => by cases v with | int n => exact IntRange.join_right hv | _ => exact False.elim hv⟩
      | _ => simp [RangeTy.join] at hj
  | arr e1 ihe =>
      cases t2 with
      | arr e2 =>
          simp only [RangeTy.join] at hj
          cases hje : e1.join e2 with
          | none => simp [hje] at hj
          | some je =>
              simp only [hje, Option.map_some, Option.some.injEq] at hj; subst hj
              have ⟨hl, hr⟩ := ihe hje
              exact ⟨fun v hv => by cases v with | arr xs => exact fun x hx => hl x (hv x hx) | _ => exact False.elim hv,
                     fun v hv => by cases v with | arr xs => exact fun x hx => hr x (hv x hx) | _ => exact False.elim hv⟩
      | _ => simp [RangeTy.join] at hj
  | pair a1 b1 iha ihb =>
      cases t2 with
      | pair a2 b2 =>
          simp only [RangeTy.join] at hj
          cases hja : a1.join a2 <;> cases hjb : b1.join b2 <;> simp [hja, hjb] at hj
          subst hj
          have ⟨hal, har⟩ := iha hja; have ⟨hbl, hbr⟩ := ihb hjb
          exact ⟨fun v hv => by cases v with | pair va vb => exact ⟨hal va hv.1, hbl vb hv.2⟩ | _ => exact False.elim hv,
                 fun v hv => by cases v with | pair va vb => exact ⟨har va hv.1, hbr vb hv.2⟩ | _ => exact False.elim hv⟩
      | _ => simp [RangeTy.join] at hj

/-! ## 2. Collection Combinators (`.push`, `++`, `.where`, `.map`, `.sort`, `.zip`) -/

def valPush (xs : List Val) (v : Val) : List Val := xs ++ [v]
def valConcat (xs ys : List Val) : List Val := xs ++ ys
def valWhere (p : Val → Bool) (xs : List Val) : List Val := xs.filter p
def valMap (f : Val → Val) (xs : List Val) : List Val := xs.map f

def valZip : List Val → List Val → List Val
  | x :: xs, y :: ys => .pair x y :: valZip xs ys
  | _, _ => []

def insertSorted (le : Val → Val → Bool) (x : Val) : List Val → List Val
  | [] => [x]
  | y :: ys => if le x y then x :: y :: ys else y :: insertSorted le x ys

def valSort (le : Val → Val → Bool) : List Val → List Val
  | [] => []
  | x :: xs => insertSorted le x (valSort le xs)

def valKey : Val → Int
  | .int n => n | .arr xs => Int.ofNat xs.length | .pair a _ => valKey a

def valLe (a b : Val) : Bool := decide (valKey a ≤ valKey b)

theorem insertSorted_mem {le : Val → Val → Bool} {x z : Val} {ys : List Val}
    (h : z ∈ insertSorted le x ys) : z = x ∨ z ∈ ys := by
  induction ys with
  | nil => simp only [insertSorted, List.mem_singleton] at h; exact Or.inl h
  | cons y rest ih =>
      simp only [insertSorted] at h; split at h
      · simp only [List.mem_cons] at h
        rcases h with rfl | rfl | hr
        · exact Or.inl rfl
        · exact Or.inr List.mem_cons_self
        · exact Or.inr (List.mem_cons_of_mem y hr)
      · simp only [List.mem_cons] at h
        rcases h with rfl | hr
        · exact Or.inr List.mem_cons_self
        · rcases ih hr with rfl | hrest
          · exact Or.inl rfl
          · exact Or.inr (List.mem_cons_of_mem y hrest)

theorem valSort_mem_subset {le : Val → Val → Bool} {xs : List Val} {z : Val}
    (h : z ∈ valSort le xs) : z ∈ xs := by
  induction xs with
  | nil => simp [valSort] at h
  | cons x rest ih =>
      simp only [valSort] at h
      rcases insertSorted_mem h with rfl | hr
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem x (ih hr)

theorem valPush_preserves {t : RangeTy} {xs : List Val} {v : Val}
    (hxs : ValInTy (.arr t) (.arr xs)) (hv : ValInTy t v) :
    ValInTy (.arr t) (.arr (valPush xs v)) := by
  intro x hx; simp only [valPush, List.mem_append, List.mem_singleton] at hx
  rcases hx with h | rfl; exact hxs x h; exact hv

theorem valConcat_join_preserves {t1 t2 tj : RangeTy} {xs ys : List Val}
    (hj : t1.join t2 = some tj)
    (hxs : ValInTy (.arr t1) (.arr xs)) (hys : ValInTy (.arr t2) (.arr ys)) :
    ValInTy (.arr tj) (.arr (valConcat xs ys)) := by
  have ⟨hl, hr⟩ := valInTy_join_both hj
  intro x hx; simp only [valConcat, List.mem_append] at hx
  rcases hx with h | h; exact hl x (hxs x h); exact hr x (hys x h)

theorem valWhere_preserves {t : RangeTy} {p : Val → Bool} {xs : List Val}
    (hxs : ValInTy (.arr t) (.arr xs)) : ValInTy (.arr t) (.arr (valWhere p xs)) := by
  intro x hx; simp only [valWhere, List.mem_filter] at hx; exact hxs x hx.1

theorem valMap_preserves {t1 t2 : RangeTy} {f : Val → Val} {xs : List Val}
    (hf : ∀ x, ValInTy t1 x → ValInTy t2 (f x)) (hxs : ValInTy (.arr t1) (.arr xs)) :
    ValInTy (.arr t2) (.arr (valMap f xs)) := by
  intro y hy; simp only [valMap, List.mem_map] at hy
  rcases hy with ⟨x, hx, rfl⟩; exact hf x (hxs x hx)

theorem valSort_preserves {t : RangeTy} {le : Val → Val → Bool} {xs : List Val}
    (hxs : ValInTy (.arr t) (.arr xs)) : ValInTy (.arr t) (.arr (valSort le xs)) :=
  fun _ hx => hxs _ (valSort_mem_subset hx)

theorem valZip_preserves {t1 t2 : RangeTy} {xs ys : List Val}
    (hxs : ValInTy (.arr t1) (.arr xs)) (hys : ValInTy (.arr t2) (.arr ys)) :
    ValInTy (.arr (.pair t1 t2)) (.arr (valZip xs ys)) := by
  induction xs generalizing ys with
  | nil => intro z hz; simp [valZip] at hz
  | cons x xrest ih =>
      cases ys with
      | nil => intro z hz; simp [valZip] at hz
      | cons y yrest =>
          intro z hz; simp only [valZip, List.mem_cons] at hz
          rcases hz with rfl | htail
          · exact ⟨hxs x List.mem_cons_self, hys y List.mem_cons_self⟩
          · exact ih (fun a ha => hxs a (List.mem_cons_of_mem x ha))
              (fun b hb => hys b (List.mem_cons_of_mem y hb)) z htail

/-! ## 3. Typed Element Transforms, Predicates, and Nested Accumulator Loop AST -/

inductive ValFn where
  | id | addConst (c : Int) | clamp (lo hi : Int) | fst | snd | addPair | mapElem (inner : ValFn)
  deriving DecidableEq, Repr

def evalFn : ValFn → Val → Val
  | .id, v => v
  | .addConst c, .int n => .int (n + c)
  | .clamp lo hi, .int n => .int (if n < lo then lo else if hi < n then hi else n)
  | .fst, .pair a _ => a
  | .snd, .pair _ b => b
  | .addPair, .pair (.int a) (.int b) => .int (a + b)
  | .mapElem inner, .arr xs => .arr (xs.map (evalFn inner))
  | _, v => v

def inferFnTy : RangeTy → ValFn → Option RangeTy
  | t, .id => some t
  | .int r, .addConst c => some (.int (r.shift c))
  | .int _, .clamp lo hi => if decide (lo ≤ hi) then some (.int ⟨lo, hi⟩) else none
  | .pair a _, .fst => some a
  | .pair _ b, .snd => some b
  | .pair (.int a) (.int b), .addPair => some (.int (a.add b))
  | .arr elem, .mapElem inner => (inferFnTy elem inner).map .arr
  | _, _ => none

theorem inferFnTy_sound {t t' : RangeTy} {f : ValFn} {v : Val}
    (hv : ValInTy t v) (hinf : inferFnTy t f = some t') : ValInTy t' (evalFn f v) := by
  induction f generalizing t t' v with
  | id => simp only [inferFnTy, Option.some.injEq] at hinf; subst hinf; exact hv
  | addConst c =>
      cases t with
      | int r =>
          simp only [inferFnTy, Option.some.injEq] at hinf; subst hinf
          cases v with | int n => exact IntRange.shift_sound hv | _ => exact False.elim hv
      | _ => simp [inferFnTy] at hinf
  | clamp lo hi =>
      cases t with
      | int r =>
          simp only [inferFnTy] at hinf
          by_cases hle : lo ≤ hi
          · simp only [decide_eq_true hle, ↓reduceIte, Option.some.injEq] at hinf; subst hinf
            cases v with
            | int n =>
                simp only [evalFn, ValInTy, IntRange.contains, decide_eq_true_eq]
                split <;> (try split) <;> omega
            | _ => exact False.elim hv
          · simp [decide_eq_false hle] at hinf
      | _ => simp [inferFnTy] at hinf
  | fst =>
      cases t with
      | pair a b =>
          simp only [inferFnTy, Option.some.injEq] at hinf; subst hinf
          cases v with | pair _ _ => exact hv.1 | _ => exact False.elim hv
      | _ => simp [inferFnTy] at hinf
  | snd =>
      cases t with
      | pair a b =>
          simp only [inferFnTy, Option.some.injEq] at hinf; subst hinf
          cases v with | pair _ _ => exact hv.2 | _ => exact False.elim hv
      | _ => simp [inferFnTy] at hinf
  | addPair =>
      cases t with
      | pair a b =>
          cases a with
          | int ra =>
              cases b with
              | int rb =>
                  simp only [inferFnTy, Option.some.injEq] at hinf; subst hinf
                  cases v with
                  | pair va vb =>
                      cases va with
                      | int na => cases vb with | int nb => exact IntRange.add_sound hv.1 hv.2 | _ => exact False.elim hv.2
                      | _ => exact False.elim hv.1
                  | _ => exact False.elim hv
              | _ => simp [inferFnTy] at hinf
          | _ => simp [inferFnTy] at hinf
      | _ => simp [inferFnTy] at hinf
  | mapElem inner ih =>
      cases t with
      | arr elem =>
          simp only [inferFnTy] at hinf
          cases hsub : inferFnTy elem inner with
          | none => simp [hsub] at hinf
          | some elem' =>
              simp only [hsub, Option.map_some, Option.some.injEq] at hinf; subst hinf
              cases v with
              | arr xs =>
                  intro y hy; simp only [List.mem_map] at hy
                  rcases hy with ⟨x, hx, rfl⟩; exact ih (hv x hx) hsub
              | _ => exact False.elim hv
      | _ => simp [inferFnTy] at hinf

inductive ValPred where
  | alwaysTrue | keyGe (k : Int) | keyLe (k : Int)
  deriving DecidableEq, Repr

def evalPred : ValPred → Val → Bool
  | .alwaysTrue, _ => true | .keyGe k, v => decide (k ≤ valKey v) | .keyLe k, v => decide (valKey v ≤ k)

inductive ColExpr where
  | var (x : Nat) | litInt (n : Int) | emptyArr (elemTy : RangeTy)
  | applyFn (f : ValFn) (arg : ColExpr)
  | push (arrExpr elemExpr : ColExpr) | concat (lhs rhs : ColExpr)
  | whereF (arrExpr : ColExpr) (pred : ValPred) | mapF (arrExpr : ColExpr) (f : ValFn)
  | sortF (arrExpr : ColExpr) | zipF (lhs rhs : ColExpr)
  | accumLoop (accVar elemVar : Nat) (declElemTy : RangeTy) (srcExpr bodyElemExpr : ColExpr)
  deriving DecidableEq, Repr

abbrev TyEnv := List (Nat × RangeTy)
abbrev ValEnv := Nat → Val

def lookupTy : TyEnv → Nat → Option RangeTy
  | [], _ => none | (k, t) :: rest, x => if k == x then some t else lookupTy rest x

def setTy (env : TyEnv) (x : Nat) (t : RangeTy) : TyEnv := (x, t) :: env
def updVal (σ : ValEnv) (x : Nat) (v : Val) : ValEnv := fun y => if y == x then v else σ y
def TyEnvHolds (env : TyEnv) (σ : ValEnv) : Prop := ∀ x t, lookupTy env x = some t → ValInTy t (σ x)

theorem tyEnvHolds_setTy {env : TyEnv} {σ : ValEnv} (x : Nat) {t : RangeTy} {v : Val}
    (hEnv : TyEnvHolds env σ) (hv : ValInTy t v) : TyEnvHolds (setTy env x t) (updVal σ x v) := by
  intro y ty hLook; simp only [setTy, lookupTy] at hLook
  by_cases hEq : x = y
  · subst hEq; simp only [beq_self_eq_true, ↓reduceIte, Option.some.injEq] at hLook
    subst hLook; simpa [updVal] using hv
  · simp only [beq_false_of_ne hEq, Bool.false_eq_true, ↓reduceIte] at hLook
    simpa [updVal, beq_false_of_ne (Ne.symm hEq)] using hEnv y ty hLook

def evalCol (σ : ValEnv) : ColExpr → Val
  | .var x => σ x
  | .litInt n => .int n
  | .emptyArr _ => .arr []
  | .applyFn f arg => evalFn f (evalCol σ arg)
  | .push a e => match evalCol σ a with | .arr xs => .arr (valPush xs (evalCol σ e)) | _ => .arr []
  | .concat a b => match evalCol σ a, evalCol σ b with | .arr xs, .arr ys => .arr (valConcat xs ys) | _, _ => .arr []
  | .whereF a p => match evalCol σ a with | .arr xs => .arr (valWhere (evalPred p) xs) | _ => .arr []
  | .mapF a f => match evalCol σ a with | .arr xs => .arr (valMap (evalFn f) xs) | _ => .arr []
  | .sortF a => match evalCol σ a with | .arr xs => .arr (valSort valLe xs) | _ => .arr []
  | .zipF a b => match evalCol σ a, evalCol σ b with | .arr xs, .arr ys => .arr (valZip xs ys) | _, _ => .arr []
  | .accumLoop accVar elemVar _ srcExpr bodyElemExpr =>
      match evalCol σ srcExpr with
      | .arr elems =>
          .arr (elems.foldl (fun acc x =>
            valPush acc (evalCol (updVal (updVal σ accVar (.arr acc)) elemVar x) bodyElemExpr)) [])
      | _ => .arr []

def checkCol (env : TyEnv) : ColExpr → Option RangeTy
  | .var x => lookupTy env x
  | .litInt n => some (.int ⟨n, n⟩)
  | .emptyArr t => if t.valid then some (.arr t) else none
  | .applyFn f arg => match checkCol env arg with | some targ => inferFnTy targ f | none => none
  | .push a e =>
      match checkCol env a, checkCol env e with
      | some (.arr ta), some te => if te.sub ta then some (.arr ta) else none
      | _, _ => none
  | .concat a b =>
      match checkCol env a, checkCol env b with
      | some (.arr ta), some (.arr tb) => (ta.join tb).map .arr
      | _, _ => none
  | .whereF a _ => match checkCol env a with | some (.arr ta) => some (.arr ta) | _ => none
  | .mapF a f => match checkCol env a with | some (.arr ta) => (inferFnTy ta f).map .arr | _ => none
  | .sortF a => match checkCol env a with | some (.arr ta) => some (.arr ta) | _ => none
  | .zipF a b =>
      match checkCol env a, checkCol env b with
      | some (.arr ta), some (.arr tb) => some (.arr (.pair ta tb))
      | _, _ => none
  | .accumLoop accVar elemVar declElemTy srcExpr bodyElemExpr =>
      if declElemTy.valid then
        match checkCol env srcExpr with
        | some (.arr srcElemTy) =>
            match checkCol (setTy (setTy env accVar (.arr declElemTy)) elemVar srcElemTy) bodyElemExpr with
            | some bodyTy => if bodyTy.sub declElemTy then some (.arr declElemTy) else none
            | none => none
        | _ => none
      else none

/-! ## 4. Master Soundness Theorem & Arbitrary-Depth Leaf Range Preservation -/

theorem foldl_accum_preserves {srcTy declTy : RangeTy} {step : List Val → Val → Val}
    (hstep : ∀ acc x, ValInTy (.arr declTy) (.arr acc) → ValInTy srcTy x → ValInTy declTy (step acc x))
    {elems : List Val} (helems : ∀ x, x ∈ elems → ValInTy srcTy x)
    {initAcc : List Val} (hinit : ValInTy (.arr declTy) (.arr initAcc)) :
    ValInTy (.arr declTy) (.arr (elems.foldl (fun acc x => valPush acc (step acc x)) initAcc)) := by
  induction elems generalizing initAcc with
  | nil => exact hinit
  | cons x rest ih =>
      simp only [List.foldl_cons]
      exact ih (fun y hy => helems y (List.mem_cons_of_mem x hy))
        (valPush_preserves hinit (hstep initAcc x hinit (helems x List.mem_cons_self)))

/-- Master Soundness: Any expression (including arbitrarily nested accumulator loops and
    `.map`/`.where`/`.sort`/`.zip`/`++` pipelines) accepted by `checkCol` evaluates to a
    value satisfying its declared nested `RangeTy` at every level. -/
theorem checkCol_sound {env : TyEnv} {σ : ValEnv} {e : ColExpr} {t : RangeTy}
    (hEnv : TyEnvHolds env σ) (hChk : checkCol env e = some t) : ValInTy t (evalCol σ e) := by
  induction e generalizing env σ t with
  | var x => exact hEnv x t hChk
  | litInt n => simp only [checkCol, Option.some.injEq] at hChk; subst hChk; simp [evalCol, ValInTy, IntRange.contains]
  | emptyArr elemTy =>
      simp only [checkCol] at hChk; split at hChk
      · simp only [Option.some.injEq] at hChk; subst hChk; exact fun _ hx => by simp at hx
      · simp at hChk
  | applyFn f arg ih =>
      simp only [checkCol] at hChk; split at hChk
      · rename_i targ ha; exact inferFnTy_sound (ih hEnv ha) hChk
      · simp at hChk
  | push a e iha ihe =>
      simp only [checkCol] at hChk; split at hChk
      · rename_i ta te ha he; split at hChk
        · rename_i hsub; simp only [Option.some.injEq] at hChk; subst hChk
          have hva := iha hEnv ha; have hve := valInTy_sub hsub (ihe hEnv he)
          cases hval : evalCol σ a with
          | arr xs => rw [hval] at hva; simp only [evalCol, hval]; exact valPush_preserves hva hve
          | _ => rw [hval] at hva; exact False.elim hva
        · simp at hChk
      · simp at hChk
  | concat a b iha ihb =>
      simp only [checkCol] at hChk; split at hChk
      · rename_i ea eb ha hb; cases hj : ea.join eb with
        | none => simp [hj] at hChk
        | some ej =>
            simp only [hj, Option.map_some, Option.some.injEq] at hChk; subst hChk
            have hva := iha hEnv ha; have hvb := ihb hEnv hb
            cases hvaEq : evalCol σ a with
            | arr xs =>
                cases hvbEq : evalCol σ b with
                | arr ys => rw [hvaEq] at hva; rw [hvbEq] at hvb; simp only [evalCol, hvaEq, hvbEq]; exact valConcat_join_preserves hj hva hvb
                | _ => rw [hvbEq] at hvb; exact False.elim hvb
            | _ => rw [hvaEq] at hva; exact False.elim hva
      · simp at hChk
  | whereF a p iha =>
      simp only [checkCol] at hChk; split at hChk
      · rename_i ea ha; simp only [Option.some.injEq] at hChk; subst hChk; have hva := iha hEnv ha
        cases hvaEq : evalCol σ a with
        | arr xs => rw [hvaEq] at hva; simp only [evalCol, hvaEq]; exact valWhere_preserves hva
        | _ => rw [hvaEq] at hva; exact False.elim hva
      · simp at hChk
  | mapF a f iha =>
      simp only [checkCol] at hChk; split at hChk
      · rename_i ea ha; cases hf : inferFnTy ea f with
        | none => simp [hf] at hChk
        | some eb =>
            simp only [hf, Option.map_some, Option.some.injEq] at hChk; subst hChk; have hva := iha hEnv ha
            cases hvaEq : evalCol σ a with
            | arr xs => rw [hvaEq] at hva; simp only [evalCol, hvaEq]; exact valMap_preserves (fun _ hx => inferFnTy_sound hx hf) hva
            | _ => rw [hvaEq] at hva; exact False.elim hva
      · simp at hChk
  | sortF a iha =>
      simp only [checkCol] at hChk; split at hChk
      · rename_i ea ha; simp only [Option.some.injEq] at hChk; subst hChk; have hva := iha hEnv ha
        cases hvaEq : evalCol σ a with
        | arr xs => rw [hvaEq] at hva; simp only [evalCol, hvaEq]; exact valSort_preserves hva
        | _ => rw [hvaEq] at hva; exact False.elim hva
      · simp at hChk
  | zipF a b iha ihb =>
      simp only [checkCol] at hChk; split at hChk
      · rename_i ea eb ha hb; simp only [Option.some.injEq] at hChk; subst hChk
        have hva := iha hEnv ha; have hvb := ihb hEnv hb
        cases hvaEq : evalCol σ a with
        | arr xs =>
            cases hvbEq : evalCol σ b with
            | arr ys => rw [hvaEq] at hva; rw [hvbEq] at hvb; simp only [evalCol, hvaEq, hvbEq]; exact valZip_preserves hva hvb
            | _ => rw [hvbEq] at hvb; exact False.elim hvb
        | _ => rw [hvaEq] at hva; exact False.elim hva
      · simp at hChk
  | accumLoop accVar elemVar declElemTy srcExpr bodyElemExpr ihSrc ihBody =>
      simp only [checkCol] at hChk; split at hChk
      · split at hChk
        · rename_i srcElemTy hsrc; split at hChk
          · rename_i bodyTy hbody; split at hChk
            · rename_i hsub; simp only [Option.some.injEq] at hChk; subst hChk
              have hvSrc := ihSrc hEnv hsrc
              cases hsrcEq : evalCol σ srcExpr with
              | arr elems =>
                  rw [hsrcEq] at hvSrc; simp only [evalCol, hsrcEq]
                  have hinit : ValInTy (.arr declElemTy) (.arr []) := fun _ hx => by simp at hx
                  have hstep : ∀ acc x, ValInTy (.arr declElemTy) (.arr acc) → ValInTy srcElemTy x →
                      ValInTy declElemTy (evalCol (updVal (updVal σ accVar (.arr acc)) elemVar x) bodyElemExpr) :=
                    fun _ _ hacc hx => valInTy_sub hsub (ihBody (tyEnvHolds_setTy elemVar (tyEnvHolds_setTy accVar hEnv hacc) hx) hbody)
                  exact foldl_accum_preserves hstep hvSrc hinit
              | _ => rw [hsrcEq] at hvSrc; exact False.elim hvSrc
            · simp at hChk
          · simp at hChk
        · simp at hChk
      · simp at hChk

def LeafAtDepth : Nat → Int → Val → Prop
  | 0, n, .int m => n = m
  | d + 1, n, .arr xs => ∃ x, x ∈ xs ∧ LeafAtDepth d n x
  | _, _, _ => False

theorem nested_leaf_in_range {d : Nat} {r : IntRange} {v : Val} {n : Int}
    (hv : ValInTy (nestArr d (.int r)) v) (hleaf : LeafAtDepth d n v) : r.lo ≤ n ∧ n ≤ r.hi := by
  induction d generalizing v with
  | zero => cases v with | int m => simp only [LeafAtDepth] at hleaf; subst hleaf; exact (IntRange.contains_iff r n).1 hv | _ => exact False.elim hleaf
  | succ d ih => cases v with | arr xs => rcases hleaf with ⟨x, hx, hsub⟩; exact ih (hv x hx) hsub | _ => exact False.elim hleaf

theorem checkCol_nested_leaf_sound {env : TyEnv} {σ : ValEnv} {e : ColExpr} {d : Nat} {r : IntRange} {n : Int}
    (hEnv : TyEnvHolds env σ) (hChk : checkCol env e = some (nestArr d (.int r)))
    (hleaf : LeafAtDepth d n (evalCol σ e)) : r.lo ≤ n ∧ n ≤ r.hi :=
  nested_leaf_in_range (checkCol_sound hEnv hChk) hleaf

/-! ## 5. Negative-Control Counterexamples & Positive Witnesses -/

section Witnesses

/-- NC1: Accumulator pushing `x + 1` where `x ∈ [0..=10]` into `[int[0..=10]]` is rejected;
    runtime produces `11 ∉ [0..=10]`. -/
theorem nc1_accum_push_overflow_rejected :
    let env : TyEnv := [(0, .arr (.int ⟨0, 10⟩))]
    let e : ColExpr := .accumLoop 1 2 (.int ⟨0, 10⟩) (.var 0) (.applyFn (.addConst 1) (.var 2))
    let σ : ValEnv := fun x => if x == 0 then .arr [.int 10] else .int 0
    checkCol env e = none ∧ evalCol σ e = .arr [.int 11] ∧ IntRange.contains ⟨0, 10⟩ 11 = false :=
  ⟨by decide, rfl, by decide⟩

/-- NC2: 2D nested accumulator whose inner loop yields `[int[0..=6]]` into outer `[[int[0..=5]]]`
    is rejected; runtime produces nested `6 ∉ [0..=5]`. -/
theorem nc2_nested_2d_accum_range_violation_rejected :
    let env : TyEnv := [(0, .arr (.arr (.int ⟨0, 5⟩)))]
    let inner : ColExpr := .accumLoop 3 4 (.int ⟨0, 6⟩) (.var 2) (.applyFn (.addConst 1) (.var 4))
    let outer : ColExpr := .accumLoop 1 2 (.arr (.int ⟨0, 5⟩)) (.var 0) inner
    let σ : ValEnv := fun x => if x == 0 then .arr [.arr [.int 5]] else .int 0
    checkCol env outer = none ∧ evalCol σ outer = .arr [.arr [.int 6]] ∧ IntRange.contains ⟨0, 5⟩ 6 = false :=
  ⟨by decide, rfl, by decide⟩

/-- NC3: Concat `++` of `[int[0..=5]]` and `[int[6..=10]]` requires hull widening to `[int[0..=10]]`;
    keeping `[0..=5]` fails on runtime element `6`. -/
theorem nc3_concat_requires_hull_widening :
    let env : TyEnv := [(0, .arr (.int ⟨0, 5⟩)), (1, .arr (.int ⟨6, 10⟩))]
    let e : ColExpr := .concat (.var 0) (.var 1)
    let σ : ValEnv := fun x => if x == 0 then .arr [.int 2] else if x == 1 then .arr [.int 6] else .int 0
    checkCol env e = some (.arr (.int ⟨0, 10⟩)) ∧
    RangeTy.sub (.arr (.int ⟨0, 10⟩)) (.arr (.int ⟨0, 5⟩)) = false ∧
    evalCol σ e = .arr [.int 2, .int 6] ∧ IntRange.contains ⟨0, 5⟩ 6 = false :=
  ⟨by decide, by decide, rfl, by decide⟩

/-- NC4: `.map` with inverted clamp bounds `[10..=5]` is rejected (`none`). -/
theorem nc4_map_inverted_clamp_rejected :
    checkCol [(0, .arr (.int ⟨0, 10⟩))] (.mapF (.var 0) (.clamp 10 5)) = none := by decide

/-- NC5: `.zip` followed by `.map(addPair)` on `[0..=5]` and `[0..=5]` yields `[0..=10]`,
    not `[0..=9]`; runtime element `10 ∉ [0..=9]`. -/
theorem nc5_zip_addPair_range_tightness :
    let env : TyEnv := [(0, .arr (.int ⟨0, 5⟩)), (1, .arr (.int ⟨0, 5⟩))]
    let e : ColExpr := .mapF (.zipF (.var 0) (.var 1)) .addPair
    let σ : ValEnv := fun x => if x == 0 then .arr [.int 5] else if x == 1 then .arr [.int 5] else .int 0
    checkCol env e = some (.arr (.int ⟨0, 10⟩)) ∧
    RangeTy.sub (.arr (.int ⟨0, 10⟩)) (.arr (.int ⟨0, 9⟩)) = false ∧
    evalCol σ e = .arr [.int 10] ∧ IntRange.contains ⟨0, 9⟩ 10 = false :=
  ⟨by decide, by decide, rfl, by decide⟩

/-- NC6: Declaring an empty-range accumulator `initial .acc: [int[5..=2]] = []` is rejected. -/
theorem nc6_invalid_empty_range_decl_rejected :
    checkCol [(0, .arr (.int ⟨0, 1⟩))] (.accumLoop 1 2 (.int ⟨5, 2⟩) (.var 0) (.var 2)) = none := by decide

/-- PW1: Positive 2D nested accumulator + `.zip` + `.map(addPair)` + `.where` + `.sort` + `++`
    passes `checkCol` with exact inferred type `[[int[0..=20]]]` and verified runtime output. -/
theorem pw1_nested_accum_full_pipeline :
    let env : TyEnv := [(0, .arr (.arr (.int ⟨0, 8⟩))), (1, .arr (.int ⟨0, 4⟩))]
    let zippedAdded : ColExpr := .mapF (.zipF (.var 2) (.var 1)) .addPair
    let filteredSorted : ColExpr := .sortF (.whereF zippedAdded (.keyGe 3))
    let innerAccum : ColExpr := .accumLoop 3 4 (.int ⟨0, 20⟩) filteredSorted (.applyFn (.addConst 2) (.var 4))
    let outerAccum : ColExpr := .accumLoop 5 2 (.arr (.int ⟨0, 20⟩)) (.var 0) innerAccum
    let combined : ColExpr := .concat outerAccum (.emptyArr (.arr (.int ⟨0, 20⟩)))
    let σ : ValEnv := fun x =>
      if x == 0 then .arr [.arr [.int 7, .int 1, .int 5]]
      else if x == 1 then .arr [.int 4, .int 1, .int 3] else .int 0
    checkCol env combined = some (.arr (.arr (.int ⟨0, 20⟩))) ∧
    evalCol σ combined = .arr [.arr [.int 10, .int 13]] :=
  ⟨by decide, rfl⟩

end Witnesses

end ZedVerify.ClaudeS81NestedRangeLoopAccumSound

/-! ## 6. Zero-Trust Axiom Guards -/

/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.valInTy_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.valInTy_sub
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.valInTy_join_both' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.valInTy_join_both
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.valSort_preserves' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.valSort_preserves
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.inferFnTy_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.inferFnTy_sound
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.checkCol_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.checkCol_sound
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.checkCol_nested_leaf_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.checkCol_nested_leaf_sound
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc1_accum_push_overflow_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc1_accum_push_overflow_rejected
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc2_nested_2d_accum_range_violation_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc2_nested_2d_accum_range_violation_rejected
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc3_concat_requires_hull_widening' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc3_concat_requires_hull_widening
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc4_map_inverted_clamp_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc4_map_inverted_clamp_rejected
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc5_zip_addPair_range_tightness' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc5_zip_addPair_range_tightness
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc6_invalid_empty_range_decl_rejected' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.nc6_invalid_empty_range_decl_rejected
/-- info: 'ZedVerify.ClaudeS81NestedRangeLoopAccumSound.pw1_nested_accum_full_pipeline' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.ClaudeS81NestedRangeLoopAccumSound.pw1_nested_accum_full_pipeline
