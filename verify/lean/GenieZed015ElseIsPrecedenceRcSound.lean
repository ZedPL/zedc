/-
  Wave 66 — Zero-Trust Soundness of ZED-015:
  Precedence Soundness and Perceus Zero-Leak Reference-Count Preservation when Chaining
  Postfix `else` Failure Handlers into `is #Variant` Checks Inside Loops
  (`verify/lean/GenieZed015ElseIsPrecedenceRcSound.lean`).

  Proves:
  (1) Surface PEG precedence (`zed/grammar/syntax.peg` `Expr12`/`ElseTail` vs `Relation`/`IsTest`):
      unparenthesized `a else #e -> b is #v` binds `is #v` inside `else`, whereas parenthesized
      `(a else #e -> b) is #v` parses uniquely as `IsTest(Else(a, #e, b), #v)` and always returns
      a `Bool` matching `if a == #e then b == #v else a == #v`;
  (2) Perceus ownership-normalized lowering (`owned` + `borrowed` scrutinee/fallback) preserves
      exact `liveRcMass`, `liveObjCount`, and every pre-existing slot while deallocating 100% of
      newly allocated temporaries (`rc = 0`) with zero UAF/double-free;
  (3) Inductive $N$-iteration loop preservation (including early `break`) and linear leak growth
      when post-`is` `rc_dec` is omitted;
  (4) Executable counterexamples (`CE1`–`CE5`), positive witness, and `#guard_msgs` axiom audit.

  Pure Lean 4 `Init`; zero `sorry`/`admit`/`axiom`/`unsafe`/`implemented_by`/`partial`/`native_decide`.
-/
namespace Zed015

/-! ## 1. Surface Grammar Tokens, AST & Precedence-Stratified PEG Parser (ZED-015) -/
inductive Tag where | ok | stop | alt | err deriving DecidableEq, Repr
inductive Tok where | ident (id : Nat) | lparen | rparen | kwElse | kwIs | arrow | atom (t : Tag)
  deriving DecidableEq, Repr
inductive Expr where
  | var (id : Nat) | mkTag (t : Tag)
  | elseH (scrut : Expr) (pat : Tag) (fallback : Expr)
  | isTest (scrut : Expr) (target : Tag)
  deriving DecidableEq, Repr

mutual
  def parsePrimary : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | _ + 1, .ident id :: rest => some (.var id, rest)
    | _ + 1, .atom t :: rest => some (.mkTag t, rest)
    | f + 1, .lparen :: rest =>
      match parseExpr12 f rest with
      | some (e, .rparen :: rest') => some (e, rest')
      | _ => none
    | _ + 1, _ => none
  /-- `IsTest = Reduce 'is' TypeUnion` (strictly tighter than `ElseTail`). -/
  def parseIsTest : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | f + 1, toks =>
      match parsePrimary f toks with
      | some (lhs, .kwIs :: .atom v :: rest) => some (.isTest lhs v, rest)
      | res => res
  /-- `Expr12 = Or ('else' Atom '->' Or)?` (`ElseTail` is lowest expression precedence). -/
  def parseExpr12 : Nat → List Tok → Option (Expr × List Tok)
    | 0, _ => none
    | f + 1, toks =>
      match parseIsTest f toks with
      | some (scrut, .kwElse :: .atom pat :: .arrow :: rest) =>
        match parseIsTest f rest with
        | some (fb, rest') => some (.elseH scrut pat fb, rest')
        | none => none
      | res => res
end

def parenChainToks (a b : Nat) (e v : Tag) : List Tok :=
  [.lparen, .ident a, .kwElse, .atom e, .arrow, .ident b, .rparen, .kwIs, .atom v]
def unparenChainToks (a b : Nat) (e v : Tag) : List Tok :=
  [.ident a, .kwElse, .atom e, .arrow, .ident b, .kwIs, .atom v]

theorem parse_paren_else_into_is (a b : Nat) (e v : Tag) :
    parseExpr12 8 (parenChainToks a b e v) =
      some (.isTest (.elseH (.var a) e (.var b)) v, []) := rfl
theorem parse_unparen_else_captures_is (a b : Nat) (e v : Tag) :
    parseExpr12 8 (unparenChainToks a b e v) =
      some (.elseH (.var a) e (.isTest (.var b) v), []) := rfl
theorem parse_paren_vs_unparen_distinct (a b : Nat) (e v : Tag) :
    parseExpr12 8 (parenChainToks a b e v) ≠ parseExpr12 8 (unparenChainToks a b e v) := by
  rw [parse_paren_else_into_is, parse_unparen_else_captures_is]; intro h; cases h

inductive PureVal where | tag (t : Tag) | bool (b : Bool) deriving DecidableEq, Repr
def evalPure (env : Nat → Tag) : Expr → PureVal
  | .var id => .tag (env id)
  | .mkTag t => .tag t
  | .elseH scrut pat fb =>
    match evalPure env scrut with
    | .tag t => if t == pat then evalPure env fb else .tag t
    | .bool b => .bool b
  | .isTest scrut target =>
    match evalPure env scrut with
    | .tag t => .bool (t == target)
    | .bool _ => .bool false
def expectedElseIsBool (scrutTag errTag fbTag targetTag : Tag) : Bool :=
  if scrutTag == errTag then fbTag == targetTag else scrutTag == targetTag

theorem evalPure_paren_chain_sound (env : Nat → Tag) (a b : Nat) (e v : Tag) :
    evalPure env (.isTest (.elseH (.var a) e (.var b)) v) =
      .bool (expectedElseIsBool (env a) e (env b) v) := by
  by_cases h : (env a == e) = true <;> simp [evalPure, expectedElseIsBool, h]
theorem evalPure_unparen_non_err_returns_tag (env : Nat → Tag) (a b : Nat) (e v : Tag)
    (hne : env a ≠ e) :
    evalPure env (.elseH (.var a) e (.isTest (.var b) v)) = .tag (env a) := by
  simp [evalPure, beq_false_of_ne hne]

/-! ## 2. Perceus Reference-Counted Heap & Structural Preservation Lemmas -/
abbrev Ptr := Nat
structure HeapObj where
  tag : Tag
  rc : Nat
  deriving DecidableEq, Repr
structure Heap where slots : List HeapObj deriving DecidableEq, Repr
def Heap.empty : Heap := ⟨[]⟩
def modifySlot : List HeapObj → Ptr → (HeapObj → HeapObj) → List HeapObj
  | [], _, _ => []
  | o :: os, 0, f => f o :: os
  | o :: os, p + 1, f => o :: modifySlot os p f
def liveRcMassList : List HeapObj → Nat | [] => 0 | o :: os => o.rc + liveRcMassList os
def liveObjCountList : List HeapObj → Nat
  | [] => 0 | o :: os => (if o.rc > 0 then 1 else 0) + liveObjCountList os
def Heap.liveRcMass (h : Heap) : Nat := liveRcMassList h.slots
def Heap.liveObjCount (h : Heap) : Nat := liveObjCountList h.slots
def Heap.getRc (h : Heap) (p : Ptr) : Nat := match h.slots[p]? with | some o => o.rc | none => 0
def Heap.IsLive (h : Heap) (p : Ptr) : Prop := ∃ o, h.slots[p]? = some o ∧ 0 < o.rc
def Heap.alloc (h : Heap) (t : Tag) : Ptr × Heap := (h.slots.length, ⟨h.slots ++ [⟨t, 1⟩]⟩)
/-- Fail-closed `rc_inc`: faults (`none`) on OOB or freed (`rc = 0`) pointer (UAF). -/
def Heap.inc (h : Heap) (p : Ptr) : Option Heap :=
  match h.slots[p]? with
  | some o => if o.rc > 0 then some ⟨modifySlot h.slots p (fun x => ⟨x.tag, x.rc + 1⟩)⟩ else none
  | none => none
/-- Fail-closed `rc_dec`: faults (`none`) on OOB or freed (`rc = 0`) pointer (double-free). -/
def Heap.dec (h : Heap) (p : Ptr) : Option Heap :=
  match h.slots[p]? with
  | some o => if o.rc > 0 then some ⟨modifySlot h.slots p (fun x => ⟨x.tag, x.rc - 1⟩)⟩ else none
  | none => none

private theorem modifySlot_getElem?_eq (xs : List HeapObj) (p : Ptr) (f : HeapObj → HeapObj)
    (o : HeapObj) (h : xs[p]? = some o) : (modifySlot xs p f)[p]? = some (f o) := by
  induction xs generalizing p with
  | nil => simp at h
  | cons x os ih =>
    cases p with
    | zero => simp at h; subst h; rfl
    | succ p' => simp only [List.getElem?_cons_succ] at h ⊢; exact ih p' h
private theorem modifySlot_append_last (xs : List HeapObj) (o : HeapObj) (f : HeapObj → HeapObj) :
    modifySlot (xs ++ [o]) xs.length f = xs ++ [f o] := by
  induction xs with | nil => rfl | cons x os ih => simp [modifySlot, ih]
private theorem modifySlot_comp (xs : List HeapObj) (p : Ptr) (f g : HeapObj → HeapObj) :
    modifySlot (modifySlot xs p f) p g = modifySlot xs p (fun o => g (f o)) := by
  induction xs generalizing p with
  | nil => rfl | cons x os ih => cases p with | zero => rfl | succ p' => simp [modifySlot, ih]
private theorem modifySlot_id_of_eq (xs : List HeapObj) (p : Ptr) (f : HeapObj → HeapObj)
    (o : HeapObj) (h : xs[p]? = some o) (hf : f o = o) : modifySlot xs p f = xs := by
  induction xs generalizing p with
  | nil => simp at h
  | cons x os ih =>
    cases p with
    | zero => simp at h; subst h; simp [modifySlot, hf]
    | succ p' => simp only [List.getElem?_cons_succ] at h; simp [modifySlot, ih p' h]
private theorem liveRcMassList_append (xs ys : List HeapObj) :
    liveRcMassList (xs ++ ys) = liveRcMassList xs + liveRcMassList ys := by
  induction xs with | nil => simp [liveRcMassList] | cons x os ih => simp [liveRcMassList, ih, Nat.add_assoc]
private theorem liveObjCountList_append (xs ys : List HeapObj) :
    liveObjCountList (xs ++ ys) = liveObjCountList xs + liveObjCountList ys := by
  induction xs with
  | nil => simp [liveObjCountList] | cons x os ih => simp [liveObjCountList, ih, Nat.add_assoc]
private theorem lt_len_of_getElem?_some {xs : List HeapObj} {p : Ptr} {o : HeapObj}
    (ho : xs[p]? = some o) : p < xs.length :=
  Nat.lt_of_not_ge fun hge => by rw [List.getElem?_eq_none hge] at ho; cases ho
private theorem heap_inc_dec_id (h : Heap) (p : Ptr) (hlive : h.IsLive p) :
    ∃ h1, h.inc p = some h1 ∧ h1.dec p = some h := by
  rcases hlive with ⟨o, ho, hpos⟩
  have hinc : h.inc p = some ⟨modifySlot h.slots p (fun x => ⟨x.tag, x.rc + 1⟩)⟩ := by
    simp [Heap.inc, ho, hpos]
  refine ⟨⟨modifySlot h.slots p (fun x => ⟨x.tag, x.rc + 1⟩)⟩, hinc, ?_⟩
  have hget := modifySlot_getElem?_eq h.slots p (fun x => ⟨x.tag, x.rc + 1⟩) o ho
  simp only [Heap.dec, hget, Nat.succ_pos, ↓reduceIte, modifySlot_comp, Option.some.injEq]
  cases h with
  | mk slots =>
    congr 1; exact modifySlot_id_of_eq slots p (fun x => ⟨x.tag, x.rc + 1 - 1⟩) o ho (by cases o; simp)

/-- Heap preservation invariant: identical `liveRcMass` and `liveObjCount`, every pre-existing slot
    bit-for-bit preserved, and every newly allocated slot deallocated (`rc = 0`). -/
def HeapPreserved (h h' : Heap) : Prop :=
  h.slots.length ≤ h'.slots.length ∧ h'.liveRcMass = h.liveRcMass ∧
  h'.liveObjCount = h.liveObjCount ∧
  (∀ q, q < h.slots.length → h'.slots[q]? = h.slots[q]?) ∧
  (∀ q, h.slots.length ≤ q → q < h'.slots.length → h'.getRc q = 0)
theorem HeapPreserved.refl (h : Heap) : HeapPreserved h h :=
  ⟨Nat.le_refl _, rfl, rfl, fun _ _ => rfl, fun _ h1 h2 => absurd h1 (Nat.not_le_of_gt h2)⟩
theorem HeapPreserved.trans {h1 h2 h3 : Heap}
    (h12 : HeapPreserved h1 h2) (h23 : HeapPreserved h2 h3) : HeapPreserved h1 h3 := by
  rcases h12 with ⟨hlen12, hm12, hc12, hold12, hnew12⟩
  rcases h23 with ⟨hlen23, hm23, hc23, hold23, hnew23⟩
  refine ⟨Nat.le_trans hlen12 hlen23, hm23.trans hm12, hc23.trans hc12, ?_, ?_⟩
  · intro q hq; rw [hold23 q (Nat.lt_of_lt_of_le hq hlen12), hold12 q hq]
  · intro q hlo hhi
    by_cases hlt : q < h2.slots.length
    · have hrc : h3.getRc q = h2.getRc q := by simp [Heap.getRc, hold23 q hlt]
      rw [hrc]; exact hnew12 q hlo hlt
    · exact hnew23 q (Nat.le_of_not_lt hlt) hhi
theorem HeapPreserved.preserves_live {h h' : Heap} (hp : HeapPreserved h h') {p : Ptr}
    (hlive : h.IsLive p) : h'.IsLive p := by
  rcases hlive with ⟨o, ho, hpos⟩
  exact ⟨o, by rw [hp.2.2.2.1 p (lt_len_of_getElem?_some ho), ho], hpos⟩
private theorem heap_alloc_dec_preserved (h : Heap) (t : Tag) :
    let (p, h1) := h.alloc t; ∃ h2, h1.dec p = some h2 ∧ HeapPreserved h h2 := by
  dsimp only [Heap.alloc]
  have hdec : (Heap.mk (h.slots ++ [⟨t, 1⟩])).dec h.slots.length =
      some ⟨h.slots ++ [⟨t, 0⟩]⟩ := by
    simp [Heap.dec, modifySlot_append_last]
  refine ⟨⟨h.slots ++ [⟨t, 0⟩]⟩, hdec, by simp, ?_, ?_, ?_, ?_⟩
  · simp [Heap.liveRcMass, liveRcMassList_append, liveRcMassList]
  · simp [Heap.liveObjCount, liveObjCountList_append, liveObjCountList]
  · intro q hq; simp [List.getElem?_append_left hq]
  · intro q hlo hhi; have hq : q = h.slots.length := by simp at hhi; omega
    subst hq; simp [Heap.getRc]

/-! ## 3. Perceus Lowering of `(scrut else #err -> fb) is #Target` & Buggy Negative Controls -/
inductive OperandSrc where | freshAlloc (t : Tag) | borrowedRef (p : Ptr) deriving DecidableEq, Repr
def OperandSrc.Valid (h : Heap) : OperandSrc → Prop
  | .freshAlloc _ => True | .borrowedRef p => h.IsLive p
def OperandSrc.tagOf (h : Heap) : OperandSrc → Option Tag
  | .freshAlloc t => some t | .borrowedRef p => (h.slots[p]?).map HeapObj.tag
/-- Acquire owned handle at Perceus join point (`freshAlloc` -> `rc=1`; `borrowedRef` -> `rc_inc`). -/
def acquireOwned (h : Heap) : OperandSrc → Option (Ptr × Tag × Heap)
  | .freshAlloc t => let (p, h1) := h.alloc t; some (p, t, h1)
  | .borrowedRef p =>
    match h.slots[p]? with
    | some o => (h.inc p).map fun h1 => (p, o.tag, h1)
    | none => none
/-- Perceus-sound lowering of `(scrut else #errTag -> fb) is #targetTag`. -/
def evalElseIsPerceus (h : Heap) (scrut fb : OperandSrc) (errTag targetTag : Tag) :
    Option (Bool × Heap) :=
  match acquireOwned h scrut with
  | none => none
  | some (p1, t1, h1) =>
    if t1 == errTag then
      match h1.dec p1 with
      | none => none
      | some h2 =>
        match acquireOwned h2 fb with
        | none => none
        | some (p2, t2, h3) => (h3.dec p2).map fun h4 => (t2 == targetTag, h4)
    else (h1.dec p1).map fun h2 => (t1 == targetTag, h2)
/-- Buggy Control 1: omits post-`is` `rc_dec` on resolved temporary (leaks per iteration). -/
def evalElseIsBuggyNoDropTemp (h : Heap) (scrut fb : OperandSrc) (errTag targetTag : Tag) :
    Option (Bool × Heap) :=
  match acquireOwned h scrut with
  | none => none
  | some (p1, t1, h1) =>
    if t1 == errTag then
      match h1.dec p1 with
      | none => none
      | some h2 => (acquireOwned h2 fb).map fun (_, t2, h3) => (t2 == targetTag, h3)
    else some (t1 == targetTag, h1)
/-- Buggy Control 2: omits `rc_dec` on caught `#err` payload before evaluating `fb`. -/
def evalElseIsBuggyNoDropErr (h : Heap) (scrut fb : OperandSrc) (errTag targetTag : Tag) :
    Option (Bool × Heap) :=
  match acquireOwned h scrut with
  | none => none
  | some (p1, t1, h1) =>
    if t1 == errTag then
      match acquireOwned h1 fb with
      | none => none
      | some (p2, t2, h2) => (h2.dec p2).map fun h3 => (t2 == targetTag, h3)
    else (h1.dec p1).map fun h2 => (t1 == targetTag, h2)
/-- Buggy Control 3: omits join-point `rc_inc` on borrowed fallback before post-`is` `rc_dec`. -/
def evalElseIsBuggyDropBorrowed (h : Heap) (scrut fb : OperandSrc) (errTag targetTag : Tag) :
    Option (Bool × Heap) :=
  match acquireOwned h scrut with
  | none => none
  | some (p1, t1, h1) =>
    if t1 == errTag then
      match h1.dec p1 with
      | none => none
      | some h2 =>
        match fb with
        | .freshAlloc t2 => let (p2, h3) := h2.alloc t2; (h3.dec p2).map fun h4 => (t2 == targetTag, h4)
        | .borrowedRef p2 =>
          match h2.slots[p2]? with
          | none => none
          | some o2 => (h2.dec p2).map fun h3 => (o2.tag == targetTag, h3)
    else (h1.dec p1).map fun h2 => (t1 == targetTag, h2)

private theorem acquireOwned_dec_preserved (h : Heap) (src : OperandSrc) (hv : src.Valid h) :
    ∃ p t h1 h2, acquireOwned h src = some (p, t, h1) ∧ src.tagOf h = some t ∧
      h1.dec p = some h2 ∧ HeapPreserved h h2 := by
  cases src with
  | freshAlloc t =>
    rcases heap_alloc_dec_preserved h t with ⟨h2, hdec, hpres⟩
    exact ⟨h.slots.length, t, ⟨h.slots ++ [⟨t, 1⟩]⟩, h2, rfl, rfl, hdec, hpres⟩
  | borrowedRef p =>
    rcases hv with ⟨o, ho, hpos⟩
    rcases heap_inc_dec_id h p ⟨o, ho, hpos⟩ with ⟨h1, hinc, hdec⟩
    exact ⟨p, o.tag, h1, h, by simp [acquireOwned, ho, hinc], by simp [OperandSrc.tagOf, ho],
      hdec, HeapPreserved.refl h⟩

theorem evalElseIsPerceus_sound (h : Heap) (scrut fb : OperandSrc) (errTag targetTag : Tag)
    (hs : scrut.Valid h) (hf : fb.Valid h) :
    ∃ b h' t1 t2, scrut.tagOf h = some t1 ∧ fb.tagOf h = some t2 ∧
      evalElseIsPerceus h scrut fb errTag targetTag = some (b, h') ∧
      b = expectedElseIsBool t1 errTag t2 targetTag ∧ HeapPreserved h h' := by
  rcases acquireOwned_dec_preserved h scrut hs with ⟨p1, t1, h1, h2, hacq1, htag1, hdec1, hpres1⟩
  have hfb_tag : ∃ t2, fb.tagOf h = some t2 := by
    cases fb with
    | freshAlloc t => exact ⟨t, rfl⟩
    | borrowedRef p => rcases hf with ⟨o, ho, _⟩; exact ⟨o.tag, by simp [OperandSrc.tagOf, ho]⟩
  rcases hfb_tag with ⟨t2, htag2⟩
  by_cases herr : (t1 == errTag) = true
  · have hf2 : fb.Valid h2 := by
      cases fb with | freshAlloc _ => trivial | borrowedRef _ => exact hpres1.preserves_live hf
    rcases acquireOwned_dec_preserved h2 fb hf2 with ⟨p2, t2', h3, h4, hacq2, htag2', hdec2, hpres2⟩
    have ht2eq : t2' = t2 := by
      cases fb with
      | freshAlloc _ => simp [OperandSrc.tagOf] at htag2 htag2'; rw [← htag2', htag2]
      | borrowedRef p =>
        rcases hf with ⟨o, ho, _⟩
        have hslot := hpres1.2.2.2.1 p (lt_len_of_getElem?_some ho)
        simp [OperandSrc.tagOf, hslot, ho] at htag2 htag2'; rw [← htag2', htag2]
    subst ht2eq
    exact ⟨t2' == targetTag, h4, t1, t2', htag1, htag2,
      by simp [evalElseIsPerceus, hacq1, herr, hdec1, hacq2, hdec2],
      by simp [expectedElseIsBool, herr], hpres1.trans hpres2⟩
  · exact ⟨t1 == targetTag, h2, t1, t2, htag1, htag2,
      by simp [evalElseIsPerceus, hacq1, herr, hdec1],
      by simp [expectedElseIsBool, herr], hpres1⟩

/-! ## 4. Inductive Loop Preservation (Including Early `break`) & Buggy Linear Leak Growth -/
structure LoopResult where
  itersRun : Nat
  matchCount : Nat
  exitedEarly : Bool
  deriving DecidableEq, Repr

def runLoopPerceus (step : Nat → OperandSrc) (fb : OperandSrc) (errTag targetTag : Tag)
    (breakOnMatch : Bool) : Nat → Nat → Nat → Heap → Option (LoopResult × Heap)
  | 0, iter, matchesAcc, h => some (⟨iter, matchesAcc, false⟩, h)
  | fuel + 1, iter, matchesAcc, h =>
    match evalElseIsPerceus h (step iter) fb errTag targetTag with
    | none => none
    | some (matched, h') =>
      let matches' := if matched then matchesAcc + 1 else matchesAcc
      if breakOnMatch && matched then some (⟨iter + 1, matches', true⟩, h')
      else runLoopPerceus step fb errTag targetTag breakOnMatch fuel (iter + 1) matches' h'

theorem runLoopPerceus_zero_leak (step : Nat → OperandSrc) (fb : OperandSrc)
    (errTag targetTag : Tag) (breakOnMatch : Bool) (fuel iter matchesAcc : Nat) (h : Heap)
    (hstep : ∀ i, (step i).Valid h) (hfb : fb.Valid h) :
    ∃ res h', runLoopPerceus step fb errTag targetTag breakOnMatch fuel iter matchesAcc h =
      some (res, h') ∧ HeapPreserved h h' := by
  induction fuel generalizing iter matchesAcc h with
  | zero => exact ⟨⟨iter, matchesAcc, false⟩, h, rfl, HeapPreserved.refl h⟩
  | succ f ih =>
    rcases evalElseIsPerceus_sound h (step iter) fb errTag targetTag (hstep iter) hfb with
      ⟨b, h1, _, _, _, _, heval, _, hpres1⟩
    simp only [runLoopPerceus, heval]
    by_cases hbrk : breakOnMatch && b
    · simp only [hbrk, ↓reduceIte]
      exact ⟨⟨iter + 1, if b then matchesAcc + 1 else matchesAcc, true⟩, h1, rfl, hpres1⟩
    · simp only [hbrk, Bool.false_eq_true, ↓reduceIte]
      have hstep1 : ∀ i, (step i).Valid h1 := fun i => by
        cases hs : step i with
        | freshAlloc _ => trivial
        | borrowedRef _ => have hi := hstep i; rw [hs] at hi; exact hpres1.preserves_live hi
      have hfb1 : fb.Valid h1 := by
        cases fb with | freshAlloc _ => trivial | borrowedRef _ => exact hpres1.preserves_live hfb
      rcases ih (iter + 1) (if b then matchesAcc + 1 else matchesAcc) h1 hstep1 hfb1 with
        ⟨res, h2, hrun, hpres2⟩
      exact ⟨res, h2, hrun, hpres1.trans hpres2⟩

def runLoopBuggy (evalStep : Heap → OperandSrc → OperandSrc → Tag → Tag → Option (Bool × Heap))
    (step : Nat → OperandSrc) (fb : OperandSrc) (errTag targetTag : Tag) :
    Nat → Nat → Heap → Option Heap
  | 0, _, h => some h
  | fuel + 1, iter, h =>
    match evalStep h (step iter) fb errTag targetTag with
    | none => none
    | some (_, h') => runLoopBuggy evalStep step fb errTag targetTag fuel (iter + 1) h'

theorem buggy_no_drop_leaks_linearly (t errTag targetTag : Tag) (hne : t ≠ errTag)
    (fb : OperandSrc) (fuel iter : Nat) (h : Heap) :
    ∃ h', runLoopBuggy evalElseIsBuggyNoDropTemp (fun _ => .freshAlloc t) fb errTag targetTag
      fuel iter h = some h' ∧ h'.liveObjCount = h.liveObjCount + fuel := by
  induction fuel generalizing iter h with
  | zero => exact ⟨h, rfl, by omega⟩
  | succ f ih =>
    have hstep : evalElseIsBuggyNoDropTemp h (.freshAlloc t) fb errTag targetTag =
        some (t == targetTag, ⟨h.slots ++ [⟨t, 1⟩]⟩) := by
      simp [evalElseIsBuggyNoDropTemp, acquireOwned, Heap.alloc, beq_false_of_ne hne]
    simp only [runLoopBuggy, hstep]
    rcases ih (iter + 1) ⟨h.slots ++ [⟨t, 1⟩]⟩ with ⟨h', hrun, hcnt⟩
    have hinc : (Heap.mk (h.slots ++ [⟨t, 1⟩])).liveObjCount = h.liveObjCount + 1 := by
      simp [Heap.liveObjCount, liveObjCountList_append, liveObjCountList]
    exact ⟨h', hrun, by omega⟩

/-! ## 5. Executable Counterexample Refutations (`CE1`–`CE5`), Witness & Axiom Audit -/
theorem ce1_unparen_precedence_captures_is :
    parseExpr12 8 (unparenChainToks 0 1 .err .ok) ≠
      some (.isTest (.elseH (.var 0) .err (.var 1)) .ok, []) := by decide
theorem ce2_unparen_returns_non_bool_on_ok :
    let env : Nat → Tag := fun i => if i == 0 then .ok else .alt
    evalPure env (.elseH (.var 0) .err (.isTest (.var 1) .ok)) = .tag .ok ∧
    evalPure env (.isTest (.elseH (.var 0) .err (.var 1)) .ok) = .bool true := by decide
theorem ce3_buggy_no_drop_temp_leaks_5 :
    (runLoopBuggy evalElseIsBuggyNoDropTemp (fun _ => .freshAlloc .ok)
      (.freshAlloc .alt) .err .ok 5 0 Heap.empty).map Heap.liveObjCount = some 5 := by decide
theorem ce4_buggy_no_drop_err_leaks_3 :
    (runLoopBuggy evalElseIsBuggyNoDropErr (fun _ => .freshAlloc .err)
      (.freshAlloc .alt) .err .ok 3 0 Heap.empty).map Heap.liveObjCount = some 3 := by decide
theorem ce5_buggy_drop_borrowed_faults_iter2 :
    let h0 : Heap := ⟨[⟨.alt, 1⟩]⟩
    runLoopBuggy evalElseIsBuggyDropBorrowed (fun _ => .freshAlloc .err)
      (.borrowedRef 0) .err .ok 2 0 h0 = none := by decide
theorem witness_perceus_loop_early_break_zero_leak :
    let h0 : Heap := ⟨[⟨.alt, 1⟩]⟩
    let step : Nat → OperandSrc := fun i =>
      if i == 1 then .freshAlloc .err else if i == 3 then .freshAlloc .stop else .freshAlloc .ok
    (runLoopPerceus step (.borrowedRef 0) .err .stop true 10 0 0 h0).map
      (fun (res, h') => (res, h'.liveObjCount, h'.liveRcMass, h'.getRc 0)) =
      some (⟨4, 1, true⟩, 1, 1, 1) := by decide

/-! ## 6. Zero-Trust Kernel Axiom Audit (`#guard_msgs in #print axioms`) -/
/--
info: 'Zed015.parse_paren_else_into_is' depends on axioms: [propext]
-/
#guard_msgs in #print axioms parse_paren_else_into_is
/--
info: 'Zed015.parse_unparen_else_captures_is' depends on axioms: [propext]
-/
#guard_msgs in #print axioms parse_unparen_else_captures_is
/--
info: 'Zed015.evalPure_paren_chain_sound' depends on axioms: [propext]
-/
#guard_msgs in #print axioms evalPure_paren_chain_sound
/--
info: 'Zed015.evalElseIsPerceus_sound' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms evalElseIsPerceus_sound
/--
info: 'Zed015.runLoopPerceus_zero_leak' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms runLoopPerceus_zero_leak
/--
info: 'Zed015.buggy_no_drop_leaks_linearly' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in #print axioms buggy_no_drop_leaks_linearly
end Zed015
