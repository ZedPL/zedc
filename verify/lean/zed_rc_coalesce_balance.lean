/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Perceus Reference-Count Coalescing & Net-Balance Preservation
  Repository: ZedPL/zedc
  Module:     verify/lean/zed_rc_coalesce_balance.lean
  Task:       w97_lean_13_rc_coalesce_net0
  Proves that fusing adjacent `+k` / `-m` Perceus RC updates on a live (or
  immortal) handle preserves exact net reference count, heap state, and drop
  counts, and never prematurely drops while net `rc > 0`:
    1. Pairwise `+k`/`-m` coalescing (`exec_inc_dec_coalesce`), immortal handle
       invariance (`exec_inc_dec_immortal`), and zero premature drops while net
       `rc > 0` (`inc_dec_no_premature_drop`).
    2. Adjacent `+k1`/`+k2` and positive `-m1`/`-m2` fusion
       (`exec_inc_inc_coalesce`, `exec_dec_dec_coalesce`).
    3. Guarded `-m`/`+k` coalescing under `rc > m` (`exec_dec_inc_coalesce_guarded`)
       and arbitrary-length single-handle run collapse (`exec_run_collapse`).
    4. Whole-program coalescing (`coalesceAdj`, `coalesceIter`) preserving net
       delta (`netDelta_coalesceAdj`, `netDelta_coalesceIter`) and exact
       non-faulting semantics (`exec_coalesceAdj_sound`, `exec_coalesceIter_sound`).
    5. Necessity counterexamples (`dec_inc_zero_boundary_unsound`,
       `inc_dec_freed_unsound`), positive witnesses, and `#guard_msgs` axiom checks.
-/

namespace ZedRcCoalesceBalance
abbrev Handle := Nat
inductive ObjState where | live (rc : Nat) | freed | immortal deriving DecidableEq, Repr
structure HeapState where
  objs  : Handle → ObjState
  drops : Handle → Nat
def HeapState.setObj (st : HeapState) (h : Handle) (s : ObjState) : HeapState :=
  { st with objs := fun h' => if h' = h then s else st.objs h' }
def HeapState.dropObj (st : HeapState) (h : Handle) : HeapState :=
  { objs  := fun h' => if h' = h then .freed else st.objs h'
    drops := fun h' => if h' = h then st.drops h + 1 else st.drops h' }
theorem HeapState.ext {s1 s2 : HeapState} (ho : s1.objs = s2.objs) (hd : s1.drops = s2.drops) :
    s1 = s2 := by cases s1; cases s2; cases ho; cases hd; rfl
@[simp] theorem HeapState.setObj_same (st : HeapState) (h : Handle) (s : ObjState) :
    (st.setObj h s).objs h = s := by simp [HeapState.setObj]
@[simp] theorem HeapState.setObj_other (st : HeapState) (h h' : Handle) (s : ObjState)
    (hne : h' ≠ h) : (st.setObj h s).objs h' = st.objs h' := by simp [HeapState.setObj, hne]
@[simp] theorem HeapState.setObj_drops (st : HeapState) (h : Handle) (s : ObjState) :
    (st.setObj h s).drops = st.drops := rfl
@[simp] theorem HeapState.setObj_setObj_same (st : HeapState) (h : Handle) (s1 s2 : ObjState) :
    (st.setObj h s1).setObj h s2 = st.setObj h s2 :=
  HeapState.ext (funext fun h' => by by_cases hEq : h' = h <;> simp [HeapState.setObj, hEq]) rfl
theorem HeapState.setObj_eq_self (st : HeapState) (h : Handle) (s : ObjState)
    (hs : st.objs h = s) : st.setObj h s = st :=
  HeapState.ext (funext fun h' => by by_cases hEq : h' = h <;> simp [HeapState.setObj, hEq, hs]) rfl
@[simp] theorem HeapState.dropObj_setObj_same (st : HeapState) (h : Handle) (s : ObjState) :
    (st.setObj h s).dropObj h = st.dropObj h :=
  HeapState.ext (funext fun h' => by
    by_cases hEq : h' = h <;> simp [HeapState.dropObj, HeapState.setObj, hEq]) rfl
inductive RcOp where
  | inc (h : Handle) (k : Nat) | dec (h : Handle) (m : Nat) | use (h : Handle)
  deriving DecidableEq, Repr
def stepOp (st : HeapState) : RcOp → Option HeapState
  | .inc h k => match st.objs h with
      | .live rc => if rc > 0 then some (st.setObj h (.live (rc + k))) else none
      | .immortal => some st | .freed => none
  | .dec h m => match st.objs h with
      | .live rc =>
          if m = 0 then (if rc > 0 then some st else none)
          else if rc > m then some (st.setObj h (.live (rc - m)))
          else if rc = m then some (st.dropObj h) else none
      | .immortal => some st | .freed => none
  | .use h => match st.objs h with
      | .live rc => if rc > 0 then some st else none
      | .immortal => some st | .freed => none
def execOps : List RcOp → HeapState → Option HeapState
  | [], st => some st
  | op :: ops, st => match stepOp st op with | some st' => execOps ops st' | none => none
@[simp] theorem execOps_nil (st : HeapState) : execOps [] st = some st := rfl
@[simp] theorem execOps_cons (op : RcOp) (ops : List RcOp) (st : HeapState) :
    execOps (op :: ops) st =
      match stepOp st op with | some st' => execOps ops st' | none => none := rfl
theorem execOps_append (xs ys : List RcOp) (st : HeapState) :
    execOps (xs ++ ys) st =
      match execOps xs st with | some st' => execOps ys st' | none => none := by
  induction xs generalizing st with
  | nil => rfl
  | cons op rest ih =>
      simp only [List.cons_append, execOps_cons]
      cases stepOp st op with | none => rfl | some st' => exact ih st'
private theorem step_preserve {op : RcOp} {rest rest' : List RcOp} {st st' : HeapState}
    (hExec : execOps (op :: rest) st = some st')
    (hSub : ∀ st1, execOps rest st1 = some st' → execOps rest' st1 = some st') :
    execOps (op :: rest') st = some st' := by
  simp only [execOps_cons] at hExec ⊢
  cases hS : stepOp st op with
  | none => rw [hS] at hExec; cases hExec
  | some st1 => rw [hS] at hExec; exact hSub st1 hExec

/-! ### Net Reference-Count Delta & Fusion Primitives -/
def opDelta (h : Handle) : RcOp → Int
  | .inc h' k => if h' = h then (k : Int) else 0
  | .dec h' m => if h' = h then -(m : Int) else 0
  | .use _ => 0
def netDelta (h : Handle) : List RcOp → Int
  | [] => 0 | op :: ops => opDelta h op + netDelta h ops
@[simp] theorem netDelta_nil (h : Handle) : netDelta h [] = 0 := rfl
@[simp] theorem netDelta_cons (h : Handle) (op : RcOp) (ops : List RcOp) :
    netDelta h (op :: ops) = opDelta h op + netDelta h ops := rfl
theorem netDelta_append (h : Handle) (xs ys : List RcOp) :
    netDelta h (xs ++ ys) = netDelta h xs + netDelta h ys := by
  induction xs with | nil => simp | cons op rest ih => simp [ih]; omega
def fuseIncDec (h : Handle) (k m : Nat) : List RcOp :=
  if k = m then [] else if k > m then [.inc h (k - m)] else [.dec h (m - k)]
def emitNet (h : Handle) (d : Int) : List RcOp :=
  if d = 0 then [] else if d > 0 then [.inc h d.toNat] else [.dec h (-d).toNat]
theorem netDelta_fuseIncDec (h h' : Handle) (k m : Nat) :
    netDelta h' (fuseIncDec h k m) = netDelta h' [.inc h k, .dec h m] := by
  unfold fuseIncDec; by_cases hEq : k = m
  · subst hEq; simp [opDelta]; split <;> omega
  · by_cases hGt : k > m <;>
      (simp only [hEq, ↓reduceIte, hGt, netDelta_cons, netDelta_nil, opDelta]; split <;> omega)
theorem netDelta_emitNet (h h' : Handle) (d : Int) :
    netDelta h' (emitNet h d) = if h = h' then d else 0 := by
  unfold emitNet; by_cases h0 : d = 0
  · subst h0; simp
  · by_cases hPos : d > 0 <;>
      (simp only [h0, ↓reduceIte, hPos, netDelta_cons, netDelta_nil, opDelta]; split <;> omega)

/-! ### Pairwise Fusion Soundness & Non-Premature-Drop Theorems -/

/-- Core Perceus `+k` / `-m` coalescing equivalence on any live handle (`rc > 0`). -/
theorem exec_inc_dec_coalesce (st : HeapState) (h : Handle) (rc k m : Nat)
    (hlive : st.objs h = .live rc) (hpos : rc > 0) :
    execOps [.inc h k, .dec h m] st = execOps (fuseIncDec h k m) st := by
  unfold fuseIncDec; by_cases hEq : k = m
  · subst hEq; by_cases hk : k = 0
    · subst hk; simp [execOps, stepOp, hlive, hpos, HeapState.setObj_eq_self st h _ hlive]
    · have hgt : rc + k > k := by omega
      simp [execOps, stepOp, hlive, hpos, hk, hgt, HeapState.setObj_eq_self st h _ hlive]
  · by_cases hGt : k > m
    · by_cases hm : m = 0
      · subst hm; have hpos' : rc + k > 0 := by omega
        simp [execOps, stepOp, hlive, hpos, hpos', hEq, hGt]
      · have hgt : rc + k > m := by omega
        have harith : rc + k - m = rc + (k - m) := by omega
        simp [execOps, stepOp, hlive, hpos, hEq, hGt, hm, hgt, harith]
    · have hmnz : m ≠ 0 := by omega
      have hsubnz : m - k ≠ 0 := by omega
      simp only [hEq, ↓reduceIte, hGt, execOps, stepOp, hlive, hpos, hmnz, hsubnz,
        HeapState.setObj_same, HeapState.setObj_setObj_same, HeapState.dropObj_setObj_same]
      by_cases h1 : rc + k > m
      · have h1' : rc > m - k := by omega
        have harith : rc + k - m = rc - (m - k) := by omega
        simp only [h1, h1', ↓reduceIte, harith]
      · by_cases h2 : rc + k = m
        · have h2' : rc = m - k := by omega
          simp [h2]; simp [h2']
        · have h1' : ¬(rc > m - k) := by omega
          have h2' : ¬(rc = m - k) := by omega
          simp only [h1, h2, ↓reduceIte]; simp only [h1', h2', ↓reduceIte]

/-- Immortal handles (`.rodata`, RC = -1) are invariant under `+k` / `-m` coalescing. -/
theorem exec_inc_dec_immortal (st : HeapState) (h : Handle) (k m : Nat)
    (himm : st.objs h = .immortal) :
    execOps [.inc h k, .dec h m] st = execOps (fuseIncDec h k m) st ∧
    execOps (fuseIncDec h k m) st = some st := by
  unfold fuseIncDec; by_cases hEq : k = m
  · simp [hEq, execOps, stepOp, himm]
  · by_cases hGt : k > m <;> simp [hEq, hGt, execOps, stepOp, himm]

/-- Fusing `+k` / `-m` on a live handle preserves net RC and never prematurely drops
    whenever net `rc = rc + k - m > 0`, leaving all other handles untouched. -/
theorem inc_dec_no_premature_drop (st : HeapState) (h : Handle) (rc k m : Nat)
    (hlive : st.objs h = .live rc) (hpos : rc > 0)
    (hnet : (rc : Int) + (k : Int) - (m : Int) > 0) :
    ∃ st',
      execOps [.inc h k, .dec h m] st = some st' ∧
      execOps (fuseIncDec h k m) st = some st' ∧
      st'.objs h = .live (rc + k - m) ∧ rc + k - m > 0 ∧ st'.drops h = st.drops h ∧
      (∀ h', h' ≠ h → st'.objs h' = st.objs h' ∧ st'.drops h' = st.drops h') := by
  have hOrig : execOps [.inc h k, .dec h m] st = some (st.setObj h (.live (rc + k - m))) := by
    by_cases hm : m = 0
    · subst hm; have hpos' : rc + k > 0 := by omega
      simp [execOps, stepOp, hlive, hpos, hpos']
    · have hgt : rc + k > m := by omega
      simp [execOps, stepOp, hlive, hpos, hm, hgt]
  refine ⟨st.setObj h (.live (rc + k - m)), hOrig, ?_, by simp, by omega, rfl,
    fun h' hne => by simp [hne]⟩
  rw [← exec_inc_dec_coalesce st h rc k m hlive hpos]; exact hOrig

/-- Adjacent increments `+k1`, `+k2` fuse unconditionally for all heap states. -/
theorem exec_inc_inc_coalesce (st : HeapState) (h : Handle) (k1 k2 : Nat) :
    execOps [.inc h k1, .inc h k2] st = execOps [.inc h (k1 + k2)] st := by
  cases hobj : st.objs h with
  | freed | immortal => simp [execOps, stepOp, hobj]
  | live rc =>
      by_cases hpos : rc > 0
      · have hpos' : rc + k1 > 0 := by omega
        have harith : rc + k1 + k2 = rc + (k1 + k2) := by omega
        simp [execOps, stepOp, hobj, hpos, hpos', harith]
      · simp [execOps, stepOp, hobj, hpos]

/-- Adjacent positive decrements `-m1`, `-m2` (`m1 > 0`, `m2 > 0`) fuse unconditionally. -/
theorem exec_dec_dec_coalesce (st : HeapState) (h : Handle) (m1 m2 : Nat)
    (hm1 : m1 > 0) (hm2 : m2 > 0) :
    execOps [.dec h m1, .dec h m2] st = execOps [.dec h (m1 + m2)] st := by
  have hm1nz : m1 ≠ 0 := by omega
  have hm2nz : m2 ≠ 0 := by omega
  have hsum : m1 + m2 ≠ 0 := by omega
  cases hobj : st.objs h with
  | freed | immortal => simp [execOps, stepOp, hobj]
  | live rc =>
      simp only [execOps, stepOp, hobj, hm1nz, hm2nz, hsum, ↓reduceIte]
      by_cases h1 : rc > m1
      · simp only [h1, ↓reduceIte, HeapState.setObj_same,
          HeapState.setObj_setObj_same, HeapState.dropObj_setObj_same]
        by_cases h2 : rc - m1 > m2
        · have h2' : rc > m1 + m2 := by omega
          have harith : rc - m1 - m2 = rc - (m1 + m2) := by omega
          simp only [h2, h2', ↓reduceIte, harith]
        · by_cases h3 : rc - m1 = m2
          · have h3' : rc = m1 + m2 := by omega
            simp [h3']
          · have h2' : ¬(rc > m1 + m2) := by omega
            have h3' : ¬(rc = m1 + m2) := by omega
            simp only [h2, h3, ↓reduceIte]; simp only [h2', h3', ↓reduceIte]
      · by_cases h2 : rc = m1
        · subst h2
          have hlt : ¬(rc > rc + m2) := by omega
          simp [hlt, hm2nz, HeapState.dropObj]
        · have h1' : ¬(rc > m1 + m2) := by omega
          have h2' : ¬(rc = m1 + m2) := by omega
          simp only [h1, h2, ↓reduceIte]; simp only [h1', h2', ↓reduceIte]

/-- Guarded reverse-order `-m` / `+k` coalescing: sound whenever `rc > m`. -/
theorem exec_dec_inc_coalesce_guarded (st : HeapState) (h : Handle) (rc m k : Nat)
    (hlive : st.objs h = .live rc) (hgt : rc > m) :
    execOps [.dec h m, .inc h k] st = execOps (fuseIncDec h k m) st ∧
    execOps (fuseIncDec h k m) st = some (st.setObj h (.live (rc + k - m))) ∧
    (st.setObj h (.live (rc + k - m))).drops h = st.drops h := by
  have hpos : rc > 0 := by omega
  have hFused : execOps (fuseIncDec h k m) st = some (st.setObj h (.live (rc + k - m))) := by
    rw [← exec_inc_dec_coalesce st h rc k m hlive hpos]
    by_cases hm : m = 0
    · subst hm; have hpos' : rc + k > 0 := by omega
      simp [execOps, stepOp, hlive, hpos, hpos']
    · have hgt' : rc + k > m := by omega
      simp [execOps, stepOp, hlive, hpos, hm, hgt']
  have hDecInc : execOps [.dec h m, .inc h k] st = some (st.setObj h (.live (rc + k - m))) := by
    by_cases hm : m = 0
    · subst hm; simp [execOps, stepOp, hlive, hpos]
    · have hsubpos : rc - m > 0 := by omega
      have harith : rc - m + k = rc + k - m := by omega
      simp [execOps, stepOp, hlive, hm, hgt, hsubpos, harith]
  exact ⟨hDecInc.trans hFused.symm, hFused, rfl⟩

/-! ### Arbitrary-Length Single-Handle Run Collapse -/
def PrefixLive (rc : Nat) (h : Handle) : List RcOp → Prop
  | [] => rc > 0
  | .inc h' k :: rest => h = h' ∧ rc > 0 ∧ PrefixLive (rc + k) h rest
  | .dec h' m :: rest => h = h' ∧ rc > 0 ∧ rc > m ∧ PrefixLive (rc - m) h rest
  | .use h' :: rest => h = h' ∧ rc > 0 ∧ PrefixLive rc h rest
theorem prefixLive_net_pos {rc : Nat} {h : Handle} {ops : List RcOp}
    (hp : PrefixLive rc h ops) : (rc : Int) + netDelta h ops > 0 := by
  induction ops generalizing rc with
  | nil => simp only [PrefixLive] at hp; simp only [netDelta_nil]; omega
  | cons op rest ih => cases op with
      | inc h' k => rcases hp with ⟨rfl, _, hr⟩; have := ih hr; simp [opDelta]; omega
      | dec h' m => rcases hp with ⟨rfl, _, _, hr⟩; have := ih hr; simp [opDelta]; omega
      | use h' => rcases hp with ⟨rfl, _, hr⟩; have := ih hr; simp [opDelta]; omega

/-- Any single-handle RC run satisfying `PrefixLive` collapses to `emitNet h (netDelta h ops)`
    with exact final RC `(rc + netDelta h ops).toNat > 0` and zero premature drops. -/
theorem exec_run_collapse (st : HeapState) (h : Handle) (rc : Nat) (ops : List RcOp)
    (hlive : st.objs h = .live rc) (hp : PrefixLive rc h ops) :
    execOps ops st = some (st.setObj h (.live ((rc : Int) + netDelta h ops).toNat)) ∧
    execOps (emitNet h (netDelta h ops)) st =
      some (st.setObj h (.live ((rc : Int) + netDelta h ops).toNat)) ∧
    ((rc : Int) + netDelta h ops).toNat > 0 ∧
    (st.setObj h (.live ((rc : Int) + netDelta h ops).toNat)).drops h = st.drops h := by
  have hRun : execOps ops st = some (st.setObj h (.live ((rc : Int) + netDelta h ops).toNat)) := by
    induction ops generalizing st rc with
    | nil => simp [HeapState.setObj_eq_self st h _ hlive]
    | cons op rest ih => cases op with
        | inc h' k =>
            rcases hp with ⟨rfl, hpos, hr⟩
            have hstep : stepOp st (.inc h k) = some (st.setObj h (.live (rc + k))) := by simp [stepOp, hlive, hpos]
            have hih := ih (st.setObj h (.live (rc + k))) (rc + k) (by simp) hr
            simp only [execOps_cons, hstep, hih, HeapState.setObj_setObj_same, netDelta_cons, opDelta, ↓reduceIte]; congr 3; omega
        | dec h' m =>
            rcases hp with ⟨rfl, hpos, hgt, hr⟩; by_cases hm : m = 0
            · subst hm; have hstep : stepOp st (.dec h 0) = some st := by simp [stepOp, hlive, hpos]
              simp only [execOps_cons, hstep, ih st rc hlive (by simpa using hr), netDelta_cons, opDelta, ↓reduceIte]; congr 3; omega
            · have hstep : stepOp st (.dec h m) = some (st.setObj h (.live (rc - m))) := by simp [stepOp, hlive, hm, hgt]
              have hih := ih (st.setObj h (.live (rc - m))) (rc - m) (by simp) hr
              simp only [execOps_cons, hstep, hih, HeapState.setObj_setObj_same, netDelta_cons, opDelta, ↓reduceIte]; congr 3; omega
        | use h' =>
            rcases hp with ⟨rfl, hpos, hr⟩
            have hstep : stepOp st (.use h) = some st := by simp [stepOp, hlive, hpos]
            simp only [execOps_cons, hstep, ih st rc hlive hr, netDelta_cons, opDelta]; congr 3; omega
  have hNetPos := prefixLive_net_pos hp
  have hPos : rc > 0 := by cases ops with | nil => exact hp | cons op _ => cases op <;> exact hp.2.1
  have hEmit : execOps (emitNet h (netDelta h ops)) st =
      some (st.setObj h (.live ((rc : Int) + netDelta h ops).toNat)) := by
    unfold emitNet; generalize netDelta h ops = d at hNetPos ⊢
    by_cases h0 : d = 0
    · subst h0; simp [HeapState.setObj_eq_self st h _ hlive]
    · by_cases hGt : d > 0
      · have harith : rc + d.toNat = ((rc : Int) + d).toNat := by omega
        simp [h0, hGt, execOps, stepOp, hlive, hPos, harith]
      · have hnz : (-d).toNat ≠ 0 := by omega
        have hgt' : rc > (-d).toNat := by omega
        have harith : rc - (-d).toNat = ((rc : Int) + d).toNat := by omega
        simp [h0, hGt, execOps, stepOp, hlive, hnz, hgt', harith]
  exact ⟨hRun, hEmit, by omega, rfl⟩

/-! ### Whole-Program Coalescing Pass & Iterated Fixed Point -/
def coalesceAdj : List RcOp → List RcOp
  | .inc h1 k1 :: .inc h2 k2 :: rest =>
      if h1 = h2 then .inc h1 (k1 + k2) :: coalesceAdj rest else .inc h1 k1 :: coalesceAdj (.inc h2 k2 :: rest)
  | .inc h1 k :: .dec h2 m :: rest =>
      if h1 = h2 then fuseIncDec h1 k m ++ coalesceAdj rest else .inc h1 k :: coalesceAdj (.dec h2 m :: rest)
  | .dec h1 m1 :: .dec h2 m2 :: rest =>
      if h1 = h2 ∧ m1 > 0 ∧ m2 > 0 then .dec h1 (m1 + m2) :: coalesceAdj rest else .dec h1 m1 :: coalesceAdj (.dec h2 m2 :: rest)
  | op :: rest => op :: coalesceAdj rest
  | [] => []
def coalesceIter : Nat → List RcOp → List RcOp
  | 0, ops => ops | n + 1, ops => coalesceIter n (coalesceAdj ops)
theorem netDelta_coalesceAdj (h : Handle) (ops : List RcOp) :
    netDelta h (coalesceAdj ops) = netDelta h ops := by
  match ops with
  | [] => rfl | [op] => cases op <;> rfl
  | .use _ :: op2 :: rest => simp [coalesceAdj, netDelta_coalesceAdj h (op2 :: rest)]
  | .inc h1 k1 :: .inc h2 k2 :: rest =>
      simp only [coalesceAdj]; by_cases hEq : h1 = h2
      · subst hEq; simp only [↓reduceIte, netDelta_cons, netDelta_coalesceAdj h rest, opDelta]; split <;> omega
      · simp only [hEq, ↓reduceIte, netDelta_cons, netDelta_coalesceAdj h (.inc h2 k2 :: rest)]
  | .inc h1 k :: .dec h2 m :: rest =>
      simp only [coalesceAdj]; by_cases hEq : h1 = h2
      · subst hEq; simp only [↓reduceIte, netDelta_append, netDelta_fuseIncDec h1 h k m,
          netDelta_coalesceAdj h rest, netDelta_cons, netDelta_nil]; omega
      · simp only [hEq, ↓reduceIte, netDelta_cons, netDelta_coalesceAdj h (.dec h2 m :: rest)]
  | .inc _ _ :: .use _ :: rest => simp only [coalesceAdj, netDelta_cons, netDelta_coalesceAdj h rest]
  | .dec h1 m1 :: .dec h2 m2 :: rest =>
      simp only [coalesceAdj]; by_cases hC : h1 = h2 ∧ m1 > 0 ∧ m2 > 0
      · rcases hC with ⟨rfl, hm1, hm2⟩
        simp only [hm1, hm2, and_self, ↓reduceIte, netDelta_cons, netDelta_coalesceAdj h rest, opDelta]; split <;> omega
      · simp only [hC, ↓reduceIte, netDelta_cons, netDelta_coalesceAdj h (.dec h2 m2 :: rest)]
  | .dec _ _ :: .inc h2 k :: rest => simp only [coalesceAdj, netDelta_cons, netDelta_coalesceAdj h (.inc h2 k :: rest)]
  | .dec _ _ :: .use _ :: rest => simp only [coalesceAdj, netDelta_cons, netDelta_coalesceAdj h rest]
theorem netDelta_coalesceIter (n : Nat) (h : Handle) (ops : List RcOp) :
    netDelta h (coalesceIter n ops) = netDelta h ops := by
  induction n generalizing ops with | zero => rfl | succ n ih => simp only [coalesceIter, ih, netDelta_coalesceAdj]

/-- Whole-program semantic soundness of `coalesceAdj`: every non-faulting execution
    produces the exact same final `HeapState` (identical RCs and drop counts). -/
theorem exec_coalesceAdj_sound (ops : List RcOp) (st st' : HeapState)
    (hExec : execOps ops st = some st') : execOps (coalesceAdj ops) st = some st' := by
  match ops with
  | [] => exact hExec | [op] => cases op <;> exact hExec
  | .use _ :: op2 :: rest => exact step_preserve hExec (fun st1 h1 => exec_coalesceAdj_sound (op2 :: rest) st1 st' h1)
  | .inc h1 k1 :: .inc h2 k2 :: rest =>
      simp only [coalesceAdj]; by_cases hEq : h1 = h2
      · subst hEq; simp only [↓reduceIte]
        have hP : execOps ([.inc h1 k1, .inc h1 k2] ++ rest) st = some st' := hExec
        rw [execOps_append, exec_inc_inc_coalesce] at hP
        cases hS : stepOp st (.inc h1 (k1 + k2)) with
        | none => simp [execOps, hS] at hP
        | some st1 => simp only [execOps, hS] at hP ⊢; exact exec_coalesceAdj_sound rest st1 st' hP
      · simp only [hEq, ↓reduceIte]; exact step_preserve hExec (fun st1 h1 => exec_coalesceAdj_sound (.inc h2 k2 :: rest) st1 st' h1)
  | .inc h1 k :: .dec h2 m :: rest =>
      simp only [coalesceAdj]; by_cases hEq : h1 = h2
      · subst hEq; simp only [↓reduceIte, execOps_append]
        have hP : execOps ([.inc h1 k, .dec h1 m] ++ rest) st = some st' := hExec
        rw [execOps_append] at hP
        cases hObj : st.objs h1 with
        | freed => simp [execOps, stepOp, hObj] at hP
        | immortal =>
            rw [(exec_inc_dec_immortal st h1 k m hObj).1] at hP
            cases hM : execOps (fuseIncDec h1 k m) st with
            | none => rw [hM] at hP; cases hP
            | some st1 => rw [hM] at hP; exact exec_coalesceAdj_sound rest st1 st' hP
        | live rc =>
            by_cases hPos : rc > 0
            · rw [exec_inc_dec_coalesce st h1 rc k m hObj hPos] at hP
              cases hM : execOps (fuseIncDec h1 k m) st with
              | none => rw [hM] at hP; cases hP
              | some st1 => rw [hM] at hP; exact exec_coalesceAdj_sound rest st1 st' hP
            · simp [execOps, stepOp, hObj, hPos] at hP
      · simp only [hEq, ↓reduceIte]; exact step_preserve hExec (fun st1 h1 => exec_coalesceAdj_sound (.dec h2 m :: rest) st1 st' h1)
  | .inc _ _ :: .use h2 :: rest => exact step_preserve hExec (fun st1 h1 => exec_coalesceAdj_sound (.use h2 :: rest) st1 st' h1)
  | .dec h1 m1 :: .dec h2 m2 :: rest =>
      simp only [coalesceAdj]; by_cases hC : h1 = h2 ∧ m1 > 0 ∧ m2 > 0
      · rcases hC with ⟨rfl, hm1, hm2⟩; simp only [hm1, hm2, and_self, ↓reduceIte]
        have hP : execOps ([.dec h1 m1, .dec h1 m2] ++ rest) st = some st' := hExec
        rw [execOps_append, exec_dec_dec_coalesce st h1 m1 m2 hm1 hm2] at hP
        cases hS : stepOp st (.dec h1 (m1 + m2)) with
        | none => simp [execOps, hS] at hP
        | some st1 => simp only [execOps, hS] at hP ⊢; exact exec_coalesceAdj_sound rest st1 st' hP
      · simp only [hC, ↓reduceIte]; exact step_preserve hExec (fun st1 h1 => exec_coalesceAdj_sound (.dec h2 m2 :: rest) st1 st' h1)
  | .dec _ _ :: .inc h2 k :: rest => exact step_preserve hExec (fun st1 h1 => exec_coalesceAdj_sound (.inc h2 k :: rest) st1 st' h1)
  | .dec _ _ :: .use h2 :: rest => exact step_preserve hExec (fun st1 h1 => exec_coalesceAdj_sound (.use h2 :: rest) st1 st' h1)
theorem exec_coalesceIter_sound (n : Nat) (ops : List RcOp) (st st' : HeapState)
    (hExec : execOps ops st = some st') : execOps (coalesceIter n ops) st = some st' := by
  induction n generalizing ops with
  | zero => exact hExec | succ n ih => exact ih (coalesceAdj ops) (exec_coalesceAdj_sound ops st st' hExec)

/-! ### Necessity Counterexamples & Positive Witnesses -/
def mkState (s0 : ObjState) : HeapState :=
  { objs := fun h => if h = 0 then s0 else .freed, drops := fun _ => 0 }
theorem dec_inc_zero_boundary_unsound :
    execOps [.dec 0 1, .inc 0 1] (mkState (.live 1)) = none ∧
    (execOps (fuseIncDec 0 1 1) (mkState (.live 1))).isSome = true := by decide
theorem inc_dec_freed_unsound :
    execOps [.inc 0 1, .dec 0 1] (mkState .freed) = none ∧
    (execOps (fuseIncDec 0 1 1) (mkState .freed)).isSome = true := by decide
theorem multi_op_net0_witness :
    coalesceIter 2 [.inc 0 2, .dec 0 1, .inc 0 3, .dec 0 4] = [] ∧
    netDelta 0 [.inc 0 2, .dec 0 1, .inc 0 3, .dec 0 4] = 0 ∧
    (match execOps [.inc 0 2, .dec 0 1, .inc 0 3, .dec 0 4] (mkState (.live 1)) with
     | some st' => st'.objs 0 == .live 1 && st'.drops 0 == 0 | none => false) = true := by decide

end ZedRcCoalesceBalance

/-! ### Zero-Trust Axiom Audit -/
/-- info: 'ZedRcCoalesceBalance.exec_inc_dec_coalesce' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedRcCoalesceBalance.exec_inc_dec_coalesce
/-- info: 'ZedRcCoalesceBalance.inc_dec_no_premature_drop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedRcCoalesceBalance.inc_dec_no_premature_drop
/-- info: 'ZedRcCoalesceBalance.exec_dec_inc_coalesce_guarded' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedRcCoalesceBalance.exec_dec_inc_coalesce_guarded
/-- info: 'ZedRcCoalesceBalance.exec_run_collapse' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedRcCoalesceBalance.exec_run_collapse
/-- info: 'ZedRcCoalesceBalance.netDelta_coalesceIter' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedRcCoalesceBalance.netDelta_coalesceIter
/-- info: 'ZedRcCoalesceBalance.exec_coalesceIter_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedRcCoalesceBalance.exec_coalesceIter_sound
/-- info: 'ZedRcCoalesceBalance.dec_inc_zero_boundary_unsound' does not depend on any axioms -/
#guard_msgs in #print axioms ZedRcCoalesceBalance.dec_inc_zero_boundary_unsound
