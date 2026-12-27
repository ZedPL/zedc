/-
  Wave 65 — Stage 1 `CLAUDE_AUDIT S74`: List Pattern 1-Word `emit_rt_call` ABI,
  `[a, ..r]` Rest-Slice Length Bounds, and Union-of-Arrays Element Typing Soundness
  (`verify/lean/Stage1S74ListPatArityRestSliceSound.lean`).

  Aligned with `zed/selfhost/stage1_driver/{lower_pat_list,lower_pat_deep,lower_box}.zed`.
  Zero external dependencies (pure Lean 4 `Init` only); zero `sorry`, `admit`, `axiom`,
  `unsafe`, `implemented_by`, `partial`, `native_decide`.
-/

namespace ZedVerify.Stage1S74ListPatArityRestSliceSound

/-! ## 1. Runtime Call Return-Arity ABI (`emit_rt_call` vs `emit_rt_call_word`) -/

inductive RtRetArity where | oneWord | twoWord deriving DecidableEq, Repr
inductive RtFunc where | arrGetUnchecked | arrSlice | arrGetChecked | boxGetRcWord
  deriving DecidableEq, Repr
def RtFunc.abiArity : RtFunc → RtRetArity
  | .arrGetUnchecked | .arrSlice     => .oneWord
  | .arrGetChecked   | .boxGetRcWord => .twoWord

inductive CallEmitKind where | emitRtCall | emitRtCallWord deriving DecidableEq, Repr
def CallEmitKind.expectedArity : CallEmitKind → RtRetArity
  | .emitRtCall     => .oneWord
  | .emitRtCallWord => .twoWord
def abiWellTyped (fn : RtFunc) (emitKind : CallEmitKind) : Bool :=
  fn.abiArity == emitKind.expectedArity

structure CpuRetRegs where
  rax : Int
  rdx : Int
  deriving DecidableEq, Repr

inductive AbiCallRes where | ok (word : Int) | oobTrap deriving DecidableEq, Repr

/-- Models 1-word `s1_arr_get_unchecked(arr, k)` returning `arr[k]` in `rax` while `rdx`
    holds caller-clobbered garbage `rdxGarbage` (`lower_pat_list.zed:40`). -/
def execArrGetCall (emitKind : CallEmitKind) (arr : List Int) (k : Nat)
    (rdxGarbage : Int) : AbiCallRes :=
  if h : k < arr.length then
    let regs : CpuRetRegs := { rax := arr[k], rdx := rdxGarbage }
    match emitKind with | .emitRtCall => .ok regs.rax | .emitRtCallWord => .ok regs.rdx
  else .oobTrap

theorem abiWellTyped_arrGet_iff (k : CallEmitKind) :
    abiWellTyped .arrGetUnchecked k = true ↔ k = .emitRtCall := by cases k <;> decide
theorem abiWellTyped_arrSlice_iff (k : CallEmitKind) :
    abiWellTyped .arrSlice k = true ↔ k = .emitRtCall := by cases k <;> decide

theorem execArrGetCall_sound {emitKind : CallEmitKind} {arr : List Int} {k : Nat}
    (habi : abiWellTyped .arrGetUnchecked emitKind = true)
    (hk : k < arr.length) (rdxGarbage : Int) :
    execArrGetCall emitKind arr k rdxGarbage = .ok arr[k] := by
  have heq : emitKind = .emitRtCall := (abiWellTyped_arrGet_iff emitKind).mp habi
  subst heq; simp [execArrGetCall, hk]

theorem execArrGetCall_rdx_independent (arr : List Int) (k : Nat) (g1 g2 : Int) :
    execArrGetCall .emitRtCall arr k g1 = execArrGetCall .emitRtCall arr k g2 := by
  by_cases hk : k < arr.length <;> simp [execArrGetCall, hk]

/-! ## 2. List Pattern Length Guards (`CC_E` vs `CC_GE`) & Rest-Slice Bounds -/

inductive SubPat where | wild | bind (id : Nat) | litInt (v : Int) deriving DecidableEq, Repr
structure ListPat where
  items : List SubPat
  rest  : Option Nat
  deriving DecidableEq, Repr
inductive LenCmp where | eq | ge deriving DecidableEq, Repr

/-- Mirrors `cc = if pl.rest is #none then CC_E else CC_GE` (`lower_pat_deep.zed:352`). -/
def selectLenCmp (pl : ListPat) : LenCmp :=
  match pl.rest with | none => .eq | some _ => .ge
def evalLenGuard (cc : LenCmp) (arrLen patLen : Nat) : Bool :=
  match cc with | .eq => decide (arrLen = patLen) | .ge => decide (patLen ≤ arrLen)
def listPatGuard (pl : ListPat) (arrLen : Nat) : Bool :=
  evalLenGuard (selectLenCmp pl) arrLen pl.items.length

inductive SliceRes (α : Type) where | ok (slice : List α) | boundsTrap deriving DecidableEq, Repr

/-- Models `s1_arr_slice(arr, start, stop)` enforcing `start ≤ stop ≤ arr.length`. -/
def execArrSlice {α : Type} (arr : List α) (start stop : Nat) : SliceRes α :=
  if start ≤ stop ∧ stop ≤ arr.length then .ok ((arr.drop start).take (stop - start))
  else .boundsTrap

theorem listPatGuard_exact_iff {pl : ListPat} (h : pl.rest = none) (n : Nat) :
    listPatGuard pl n = true ↔ n = pl.items.length := by
  simp [listPatGuard, selectLenCmp, h, evalLenGuard]
theorem listPatGuard_rest_iff {pl : ListPat} {rid : Nat} (h : pl.rest = some rid) (n : Nat) :
    listPatGuard pl n = true ↔ pl.items.length ≤ n := by
  simp [listPatGuard, selectLenCmp, h, evalLenGuard]

theorem listPatGuard_implies_ge {pl : ListPat} {n : Nat} (hg : listPatGuard pl n = true) :
    pl.items.length ≤ n := by
  cases hr : pl.rest with
  | none => have heq := (listPatGuard_exact_iff hr n).mp hg; omega
  | some rid => exact (listPatGuard_rest_iff hr n).mp hg

theorem listPatGuard_elem_in_bounds {α : Type} {pl : ListPat} {arr : List α} {k : Nat}
    (hg : listPatGuard pl arr.length = true) (hk : k < pl.items.length) :
    k < arr.length :=
  Nat.lt_of_lt_of_le hk (listPatGuard_implies_ge hg)

theorem listPatGuard_rest_slice_safe {α : Type} {pl : ListPat} {rid : Nat} {arr : List α}
    (hr : pl.rest = some rid) (hg : listPatGuard pl arr.length = true) :
    execArrSlice arr pl.items.length arr.length = .ok (arr.drop pl.items.length) ∧
    (arr.drop pl.items.length).length = arr.length - pl.items.length ∧
    arr.take pl.items.length ++ arr.drop pl.items.length = arr := by
  have hle : pl.items.length ≤ arr.length := (listPatGuard_rest_iff hr arr.length).mp hg
  refine ⟨?_, List.length_drop, List.take_append_drop pl.items.length arr⟩
  have htake : (arr.drop pl.items.length).take (arr.length - pl.items.length) =
      arr.drop pl.items.length := by apply List.take_of_length_le; simp [List.length_drop]
  simp [execArrSlice, hle, htake]

/-! ## 3. Union-of-Arrays Element Typing & Fail-Closed Unboxing -/

inductive ScalarTy where | int | f64 | str | bool | atom (tag : Nat) deriving DecidableEq, Repr

inductive S1Type where
  | scalar (s : ScalarTy) | array (elem : S1Type) | union (lhs rhs : S1Type) | any
  deriving DecidableEq, Repr

inductive RtVal where
  | vInt (n : Int) | vF64 (bits : Int) | vStr (id : Nat)
  | vBool (b : Bool) | vAtom (tag : Nat) | vArr (elems : List RtVal)

mutual
def RtVal.beq : RtVal → RtVal → Bool
  | .vInt a, .vInt b => a == b
  | .vF64 a, .vF64 b => a == b
  | .vStr a, .vStr b => a == b
  | .vBool a, .vBool b => a == b
  | .vAtom a, .vAtom b => a == b
  | .vArr a, .vArr b => RtVal.beqList a b
  | _, _ => false

def RtVal.beqList : List RtVal → List RtVal → Bool
  | [], [] => true
  | x :: xs, y :: ys => RtVal.beq x y && RtVal.beqList xs ys
  | _, _ => false
end

instance : BEq RtVal := ⟨RtVal.beq⟩

def valHasType (v : RtVal) : S1Type → Bool
  | .any              => true
  | .scalar .int      => match v with | .vInt _ => true | _ => false
  | .scalar .f64      => match v with | .vF64 _ => true | _ => false
  | .scalar .str      => match v with | .vStr _ => true | _ => false
  | .scalar .bool     => match v with | .vBool _ => true | _ => false
  | .scalar (.atom u) => match v with | .vAtom t => decide (t = u) | _ => false
  | .array ety        => match v with | .vArr xs => xs.all (fun x => valHasType x ety) | _ => false
  | .union a b        => valHasType v a || valHasType v b
def flattenUnion : S1Type → List S1Type
  | .union a b => flattenUnion a ++ flattenUnion b
  | t          => [t]
def anyMemberHasType (v : RtVal) : List S1Type → Bool
  | []      => false
  | m :: ms => valHasType v m || anyMemberHasType v ms

theorem anyMemberHasType_iff (v : RtVal) (ms : List S1Type) :
    anyMemberHasType v ms = true ↔ ∃ m ∈ ms, valHasType v m = true := by
  induction ms with
  | nil => simp [anyMemberHasType]
  | cons m ms ih => simp [anyMemberHasType, Bool.or_eq_true, ih]
theorem anyMemberHasType_append (v : RtVal) (a b : List S1Type) :
    anyMemberHasType v (a ++ b) = (anyMemberHasType v a || anyMemberHasType v b) := by
  induction a with
  | nil => simp [anyMemberHasType]
  | cons m ms ih => simp [anyMemberHasType, ih, Bool.or_assoc]

theorem valHasType_flattenUnion (v : RtVal) (t : S1Type) :
    valHasType v t = anyMemberHasType v (flattenUnion t) := by
  induction t with
  | scalar _ | array _ | any => simp [flattenUnion, anyMemberHasType]
  | union a b iha ihb => simp only [valHasType, flattenUnion, anyMemberHasType_append, iha, ihb]

theorem flattenUnion_no_union (t : S1Type) :
    ∀ m ∈ flattenUnion t, ∀ a b, m ≠ .union a b := by
  induction t with
  | scalar _ | array _ | any => intro m hm a b h; simp [flattenUnion] at hm; subst hm; cases h
  | union x y ihx ihy =>
    intro m hm a b h; simp only [flattenUnion, List.mem_append] at hm
    rcases hm with h1 | h2
    · exact ihx m h1 a b h
    · exact ihy m h2 a b h
def collectArrayElems : List S1Type → List S1Type
  | []             => []
  | .array e :: ms => e :: collectArrayElems ms
  | _ :: ms        => collectArrayElems ms
def mergeTypes : List S1Type → S1Type
  | []      => .any
  | [t]     => t
  | t :: ts => .union t (mergeTypes ts)

/-- Sound S74 union-of-arrays element typing: merges ALL `#array(e)` members. -/
def soundUnionArrayElemTy (scrutTy : S1Type) : Option S1Type :=
  match collectArrayElems (flattenUnion scrutTy) with | [] => none | es => some (mergeTypes es)

/-- Pre-S74 buggy typing (`lower_pat_list.zed:23-27`): stops at the FIRST `#array(e)`. -/
def buggyFirstArrayElemTy (scrutTy : S1Type) : Option S1Type :=
  (collectArrayElems (flattenUnion scrutTy)).head?

/-- Fail-closed monomorphic unboxing gate: succeeds iff all array members agree on `e`. -/
def canUnboxMonomorphic (scrutTy : S1Type) : Option S1Type :=
  match collectArrayElems (flattenUnion scrutTy) with
  | []      => none
  | e :: es => if es.all (· == e) then some e else none

theorem mem_collectArrayElems_of_mem {ms : List S1Type} {e : S1Type}
    (h : S1Type.array e ∈ ms) : e ∈ collectArrayElems ms := by
  induction ms with
  | nil => cases h
  | cons m ms ih =>
    rcases List.mem_cons.mp h with rfl | htail
    · simp [collectArrayElems]
    · cases m <;> simp [collectArrayElems, ih htail]

theorem valHasType_mergeTypes {v : RtVal} {e : S1Type} {es : List S1Type}
    (hmem : e ∈ es) (ht : valHasType v e = true) :
    valHasType v (mergeTypes es) = true := by
  induction es with
  | nil => cases hmem
  | cons e0 rest ih =>
    cases rest with
    | nil =>
      have heq : e = e0 := by simpa using hmem
      subst heq; simpa [mergeTypes] using ht
    | cons e1 rest2 =>
      rcases List.mem_cons.mp hmem with rfl | htail
      · simp [mergeTypes, valHasType, ht]
      · simp [mergeTypes, valHasType, ih htail]

theorem array_member_of_valHasType_vArr {xs : List RtVal} {scrutTy : S1Type}
    (hNoAny : S1Type.any ∉ flattenUnion scrutTy)
    (ht : valHasType (.vArr xs) scrutTy = true) :
    ∃ e ∈ collectArrayElems (flattenUnion scrutTy), ∀ x ∈ xs, valHasType x e = true := by
  rw [valHasType_flattenUnion] at ht
  rcases (anyMemberHasType_iff (.vArr xs) (flattenUnion scrutTy)).mp ht with ⟨m, hm, hvm⟩
  cases m with
  | scalar s => cases s <;> simp [valHasType] at hvm
  | any => exact False.elim (hNoAny hm)
  | union a b => exact False.elim (flattenUnion_no_union scrutTy (.union a b) hm a b rfl)
  | array e =>
    simp only [valHasType] at hvm
    exact ⟨e, mem_collectArrayElems_of_mem hm, List.all_eq_true.mp hvm⟩

theorem soundUnionArrayElemTy_complete {xs : List RtVal} {scrutTy : S1Type}
    (hNoAny : S1Type.any ∉ flattenUnion scrutTy)
    (ht : valHasType (.vArr xs) scrutTy = true) :
    ∃ elemTy, soundUnionArrayElemTy scrutTy = some elemTy ∧
      ∀ x ∈ xs, valHasType x elemTy = true := by
  rcases array_member_of_valHasType_vArr hNoAny ht with ⟨e, he, hxs⟩
  cases hcol : collectArrayElems (flattenUnion scrutTy) with
  | nil => rw [hcol] at he; cases he
  | cons e0 es =>
    refine ⟨mergeTypes (e0 :: es), by simp [soundUnionArrayElemTy, hcol], ?_⟩
    intro x hx; rw [hcol] at he; exact valHasType_mergeTypes he (hxs x hx)

theorem soundUnionArrayElemTy_rest_slice_typed {xs : List RtVal} {scrutTy elemTy : S1Type}
    (hNoAny : S1Type.any ∉ flattenUnion scrutTy)
    (ht : valHasType (.vArr xs) scrutTy = true)
    (hsound : soundUnionArrayElemTy scrutTy = some elemTy) (n : Nat) :
    valHasType (.vArr (xs.drop n)) (.array elemTy) = true := by
  rcases soundUnionArrayElemTy_complete hNoAny ht with ⟨e', he', hall⟩
  rw [hsound] at he'; injection he' with hEq; subst hEq
  simp only [valHasType]
  exact List.all_eq_true.mpr (fun x hx => hall x (List.mem_of_mem_drop hx))

theorem canUnboxMonomorphic_sound {xs : List RtVal} {scrutTy e : S1Type}
    (hNoAny : S1Type.any ∉ flattenUnion scrutTy)
    (ht : valHasType (.vArr xs) scrutTy = true)
    (hmono : canUnboxMonomorphic scrutTy = some e) :
    ∀ x ∈ xs, valHasType x e = true := by
  rcases array_member_of_valHasType_vArr hNoAny ht with ⟨e', he', hxs⟩
  unfold canUnboxMonomorphic at hmono
  cases hcol : collectArrayElems (flattenUnion scrutTy) with
  | nil => simp [hcol] at hmono
  | cons e0 es =>
    simp only [hcol] at hmono he'
    by_cases hall : es.all (· == e0) = true
    · simp only [hall, ite_true, Option.some.injEq] at hmono
      subst hmono
      rcases List.mem_cons.mp he' with rfl | htail
      · exact hxs
      · have heq : e' = e0 := beq_iff_eq.mp ((List.all_eq_true.mp hall) e' htail)
        subst heq; exact hxs
    · simp [hall] at hmono

/-! ## 4. End-to-End S74 List Pattern Lowering & Execution Soundness -/

inductive ExtractRes where
  | matched (binds : List (Nat × RtVal)) (restSlice : Option (Nat × List RtVal))
  | noMatch | runtimeFault
  deriving BEq

def extractElemUnderAbi (emitKind : CallEmitKind) (xs : List RtVal) (k : Nat)
    (rdxGarbage : Int) : Option RtVal :=
  if h : k < xs.length then
    match emitKind with
    | .emitRtCall     => some xs[k]
    | .emitRtCallWord => some (.vInt rdxGarbage)
  else none

def stepItems (emitKind : CallEmitKind) (xs : List RtVal) (rdxGarbage : Int)
    (k : Nat) : List SubPat → Option (List (Nat × RtVal))
  | [] => some []
  | p :: ps =>
    match extractElemUnderAbi emitKind xs k rdxGarbage with
    | none => none
    | some v =>
      match p with
      | .wild => stepItems emitKind xs rdxGarbage (k + 1) ps
      | .bind id =>
        match stepItems emitKind xs rdxGarbage (k + 1) ps with
        | none => none | some bs => some ((id, v) :: bs)
      | .litInt want =>
        if v == .vInt want then stepItems emitKind xs rdxGarbage (k + 1) ps else some []

def prefixLitsMatch (xs : List RtVal) (k : Nat) : List SubPat → Bool
  | [] => true
  | .litInt want :: ps =>
    match xs[k]? with
    | some v => (v == .vInt want) && prefixLitsMatch xs (k + 1) ps
    | none   => false
  | _ :: ps => prefixLitsMatch xs (k + 1) ps

def lowerAndExecListPat (emitKind : CallEmitKind) (lenCmp : LenCmp) (scrutTy : S1Type)
    (pl : ListPat) (v : RtVal) (rdxGarbage : Int) : ExtractRes :=
  match soundUnionArrayElemTy scrutTy, v with
  | none, _ => .runtimeFault
  | some _, .vArr xs =>
    if !evalLenGuard lenCmp xs.length pl.items.length then .noMatch
    else if !prefixLitsMatch xs 0 pl.items then .noMatch
    else
      match stepItems emitKind xs rdxGarbage 0 pl.items with
      | none => .runtimeFault
      | some bs =>
        match pl.rest with
        | none => .matched bs none
        | some rid =>
          match execArrSlice xs pl.items.length xs.length with
          | .boundsTrap => .runtimeFault
          | .ok sl      => .matched bs (some (rid, sl))
  | some _, _ => .noMatch

theorem stepItems_emitRtCall_sound (xs : List RtVal) (rdxGarbage : Int)
    (elemTy : S1Type) (hall : ∀ x ∈ xs, valHasType x elemTy = true) :
    ∀ (k : Nat) (ps : List SubPat), k + ps.length ≤ xs.length →
      ∃ bs, stepItems .emitRtCall xs rdxGarbage k ps = some bs ∧
        ∀ p ∈ bs, valHasType p.2 elemTy = true := by
  intro k ps
  induction ps generalizing k with
  | nil => intro _; exact ⟨[], rfl, by simp⟩
  | cons p ps ih =>
    intro hle
    have hk : k < xs.length := by simp at hle; omega
    have hnext : (k + 1) + ps.length ≤ xs.length := by simp at hle; omega
    rcases ih (k + 1) hnext with ⟨bs, hbs, hty⟩
    have hex : extractElemUnderAbi .emitRtCall xs k rdxGarbage = some xs[k] := by
      simp [extractElemUnderAbi, hk]
    cases p with
    | wild => exact ⟨bs, by simp [stepItems, hex, hbs], hty⟩
    | bind id =>
      refine ⟨(id, xs[k]) :: bs, by simp [stepItems, hex, hbs], ?_⟩
      intro q hq
      rcases List.mem_cons.mp hq with rfl | htail
      · exact hall xs[k] (List.getElem_mem hk)
      · exact hty q htail
    | litInt want =>
      by_cases hlit : (xs[k] == .vInt want) = true
      · exact ⟨bs, by simp [stepItems, hex, hlit, hbs], hty⟩
      · exact ⟨[], by simp [stepItems, hex, hlit], by simp⟩

/-- End-to-End S74 Soundness Theorem. -/
theorem s74_list_pat_end_to_end_sound {xs : List RtVal} {scrutTy elemTy : S1Type}
    {pl : ListPat} {emitKind : CallEmitKind} (rdxGarbage : Int)
    (hNoAny : S1Type.any ∉ flattenUnion scrutTy)
    (ht : valHasType (.vArr xs) scrutTy = true)
    (habi : abiWellTyped .arrGetUnchecked emitKind = true)
    (hsound : soundUnionArrayElemTy scrutTy = some elemTy)
    (hguard : listPatGuard pl xs.length = true)
    (hlits : prefixLitsMatch xs 0 pl.items = true) :
    ∃ bs rslice,
      lowerAndExecListPat emitKind (selectLenCmp pl) scrutTy pl (.vArr xs) rdxGarbage =
        .matched bs rslice ∧
      (∀ p ∈ bs, valHasType p.2 elemTy = true) ∧
      (∀ rid sl, rslice = some (rid, sl) →
        sl = xs.drop pl.items.length ∧
        sl.length = xs.length - pl.items.length ∧
        valHasType (.vArr sl) (.array elemTy) = true) := by
  have heq : emitKind = .emitRtCall := (abiWellTyped_arrGet_iff emitKind).mp habi
  subst heq
  rcases soundUnionArrayElemTy_complete hNoAny ht with ⟨e', he', hall⟩
  rw [hsound] at he'; injection he' with hEqTy; subst hEqTy
  have hle : 0 + pl.items.length ≤ xs.length := by simpa using listPatGuard_implies_ge hguard
  rcases stepItems_emitRtCall_sound xs rdxGarbage elemTy hall 0 pl.items hle with ⟨bs, hbs, hbsty⟩
  cases hr : pl.rest with
  | none =>
    refine ⟨bs, none, ?_, hbsty, by intro _ _ h; cases h⟩
    simp [lowerAndExecListPat, hsound, listPatGuard] at hguard ⊢
    simp [hguard, hlits, hbs, hr]
  | some rid =>
    rcases listPatGuard_rest_slice_safe hr hguard with ⟨hsl, hslen, _⟩
    refine ⟨bs, some (rid, xs.drop pl.items.length), ?_, hbsty, ?_⟩
    · simp [lowerAndExecListPat, hsound, listPatGuard] at hguard ⊢
      simp [hguard, hlits, hbs, hr, hsl]
    · intro rid' sl' hsome
      injection hsome with hpair
      have hslEq : sl' = xs.drop pl.items.length := (congrArg Prod.snd hpair).symm
      subst hslEq
      exact ⟨rfl, hslen, soundUnionArrayElemTy_rest_slice_typed hNoAny ht hsound pl.items.length⟩

/-! ## 5. Executable Counterexample & Negative-Control Refutation Theorems -/

/-- CEX 1: 2-word `emit_rt_call_word` on 1-word `s1_arr_get_unchecked` reads garbage `rdx`. -/
theorem cex1_emit_rt_call_word_reads_rdx_garbage :
    abiWellTyped .arrGetUnchecked .emitRtCallWord = false ∧
    execArrGetCall .emitRtCallWord [42, 99] 0 (-1337) = .ok (-1337) ∧
    execArrGetCall .emitRtCall [42, 99] 0 (-1337) = .ok 42 := by decide

/-- CEX 2: `CC_E` (`.eq`) for `[a, ..r]` rejects `[10, 20, 30]`; S74 `.ge` slices `[20, 30]`. -/
theorem cex2_rest_pat_with_eq_rejects_longer_array :
    let pl : ListPat := { items := [.bind 1], rest := some 2 }
    evalLenGuard .eq 3 pl.items.length = false ∧
    listPatGuard pl 3 = true ∧
    execArrSlice [10, 20, 30] pl.items.length 3 = .ok [20, 30] := by decide

/-- CEX 3: Omitting `len ≥ items.len` on `[a, b, ..r]` with `[7]` traps both get and slice. -/
theorem cex3_missing_len_guard_causes_oob_and_slice_trap :
    let pl : ListPat := { items := [.bind 1, .bind 2], rest := some 3 }
    listPatGuard pl 1 = false ∧
    execArrGetCall .emitRtCall [7] 1 0 = .oobTrap ∧
    execArrSlice [7] 2 1 = .boundsTrap := by decide

/-- CEX 4: First-member-only `buggyFirstArrayElemTy` confuses `[int] | [str]` elements;
    S74 `soundUnionArrayElemTy` merges `int | str` and `canUnboxMonomorphic` fails closed. -/
theorem cex4_buggy_first_array_member_unsound_on_union_of_arrays :
    let scrutTy : S1Type := .union (.array (.scalar .int)) (.array (.scalar .str))
    let elem : RtVal := .vStr 5
    valHasType (.vArr [elem]) scrutTy = true ∧
    buggyFirstArrayElemTy scrutTy = some (.scalar .int) ∧
    valHasType elem (.scalar .int) = false ∧
    soundUnionArrayElemTy scrutTy = some (.union (.scalar .int) (.scalar .str)) ∧
    valHasType elem (.union (.scalar .int) (.scalar .str)) = true ∧
    canUnboxMonomorphic scrutTy = none := by decide

/-- CEX 5: End-to-end `[x, ..r]` on `[42, 99]` under buggy `emitRtCallWord` binds corrupted
    `rdxGarbage = -999`; S74 `emitRtCall` binds `42` and rest slice `[99]`. -/
theorem cex5_end_to_end_negative_controls_corrupt_or_trap :
    let pl : ListPat := { items := [.bind 1], rest := some 2 }
    let ty : S1Type := .array (.scalar .int)
    let v : RtVal := .vArr [.vInt 42, .vInt 99]
    lowerAndExecListPat .emitRtCallWord (selectLenCmp pl) ty pl v (-999) =
      .matched [(1, .vInt (-999))] (some (2, [.vInt 99])) ∧
    lowerAndExecListPat .emitRtCall (selectLenCmp pl) ty pl v (-999) =
      .matched [(1, .vInt 42)] (some (2, [.vInt 99])) := ⟨rfl, rfl⟩

end ZedVerify.Stage1S74ListPatArityRestSliceSound
