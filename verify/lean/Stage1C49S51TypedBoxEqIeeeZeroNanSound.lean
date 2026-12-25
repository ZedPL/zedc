/-
  C49/S51 Header-Guided Box Equality & IEEE-754 -0.0 == +0.0 / NaN != NaN Soundness
  (`verify/lean/Stage1C49S51TypedBoxEqIeeeZeroNanSound.lean`).
  Formally models and machine-checks the Stage 1 runtime equality semantics from
  `zed/selfhost/stage1_driver/rt_shim.c` and `zed/selfhost/stage1_driver/lower_iset_ctor.zed`:
  1. IEEE-754 binary64 bit triples `(sign, exp, frac)` with 64-bit pack/unpack roundtrip,
     `-0.0 == +0.0`, `NaN != NaN`, symmetry, non-NaN reflexivity, and transitivity.
  2. Perceus `S1RcHdr.meta` bit-packing (`kind : 3`, `aux : 12`, `hi48 : 48`),
     `S1_KIND_BOX` (5) / `S1_KIND_PAIR` (6), all 9 `PairRcMode` policies (`S1_PAIR_NONE`..
     `S1_PAIR_TAG_NOTIN`, including `S1_PAIR_W1_RC`), and refutation of legacy pointer sniffing.
  3. Unified recursive header-guided equality (`s1ValEqWithFmask`, `s1ValEq`, `s1BoxEqFmask`,
     `s1ArrEqF64`, `s1ArrEqTyped`) with 48-bit `fmask` float-slot bitmasks:
     - Zero invalid pointer dereference on non-RC integer payloads and valid acyclic heaps.
     - Unconditional symmetry across scalars, `S1_KIND_BOX`, `S1_KIND_PAIR`, and typed arrays.
     - Reflexivity on all NaN-free composites (boxes, pairs, `f64` arrays, composite arrays).
     - `-0.0 == +0.0` across `f64` arrays, tuples/structs, tagged unions, and arrays of structs.
     - `NaN != NaN` propagation across `f64` arrays, tuples/structs, tagged unions, and arrays.
  Pure Lean 4 core + `Init` (zero external imports).
-/

namespace ZedVerify.Stage1C49S51TypedBoxEqIeeeZeroNanSound
private theorem natBeq_comm (a b : Nat) : (a == b) = (b == a) := by
  by_cases h : a = b
  · subst h; rfl
  · rw [beq_false_of_ne h, beq_false_of_ne (Ne.symm h)]
private theorem boolBeq_comm (a b : Bool) : (a == b) = (b == a) := by cases a <;> cases b <;> rfl

/-! ===     PART 1: IEEE-754 BINARY64 & SIGNED ZERO / NAN EQUALITY SEMANTICS === -/
def F64_EXP_MAX : Nat := 2047
def F64_EXP_MOD : Nat := 2048
def F64_FRAC_MOD : Nat := 4503599627370496
def F64_SIGN_MUL : Nat := 9223372036854775808
structure F64Bits where
  sign : Bool
  exp : Nat
  frac : Nat
deriving DecidableEq, Repr
def F64Bits.valid (x : F64Bits) : Prop := x.exp < F64_EXP_MOD ∧ x.frac < F64_FRAC_MOD
def F64Bits.isNaN (x : F64Bits) : Bool := x.exp == F64_EXP_MAX && x.frac != 0
def F64Bits.isZero (x : F64Bits) : Bool := x.exp == 0 && x.frac == 0
def posZero : F64Bits := ⟨false, 0, 0⟩
def negZero : F64Bits := ⟨true, 0, 0⟩
def qNaN : F64Bits := ⟨false, F64_EXP_MAX, 1⟩
def negNaN : F64Bits := ⟨true, F64_EXP_MAX, 42⟩
def F64Bits.pack64 (x : F64Bits) : Nat :=
  (if x.sign then 1 else 0) * F64_SIGN_MUL +
    (x.exp % F64_EXP_MOD) * F64_FRAC_MOD + (x.frac % F64_FRAC_MOD)
def unpack64 (w : Nat) : F64Bits :=
  ⟨(w / F64_SIGN_MUL) % 2 == 1, (w / F64_FRAC_MOD) % F64_EXP_MOD, w % F64_FRAC_MOD⟩
/-- Exact IEEE-754 `==` comparison (`s1_f64_bits_eq` in `rt_shim.c`). -/
def ieeeEq (a b : F64Bits) : Bool :=
  if a.isNaN || b.isNaN then false
  else if a.isZero && b.isZero then true
  else a.sign == b.sign && a.exp == b.exp && a.frac == b.frac
def f64WordEq (a b : Nat) : Bool := ieeeEq (unpack64 a) (unpack64 b)
/-- Theorem 1: `unpack64 ∘ pack64` is the identity on all valid binary64 triples. -/
theorem unpack64_pack64 (x : F64Bits) (hv : x.valid) : unpack64 x.pack64 = x := by
  rcases x with ⟨s, e, f⟩; rcases hv with ⟨he, hf⟩; simp only at he hf
  unfold unpack64 F64Bits.pack64 F64_SIGN_MUL F64_FRAC_MOD F64_EXP_MOD at *
  cases s <;> simp [Nat.mod_eq_of_lt he, Nat.mod_eq_of_lt hf] <;> omega
/-- Theorem 2: IEEE-754 signed zeros compare equal (`-0.0 == +0.0`). -/
theorem ieeeEq_negZero_posZero : ieeeEq negZero posZero = true := rfl
/-- Theorem 3: IEEE-754 signed zeros compare equal symmetrically (`+0.0 == -0.0`). -/
theorem ieeeEq_posZero_negZero : ieeeEq posZero negZero = true := rfl
/-- Theorem 4: `-0.0` and `+0.0` have distinct raw 64-bit encodings (refuting `memcmp`). -/
theorem negZero_ne_posZero_raw_bits : negZero.pack64 ≠ posZero.pack64 := by decide
/-- Theorem 5: Word-level `f64WordEq` equates packed `-0.0` and `+0.0`. -/
theorem f64WordEq_negZero_posZero : f64WordEq negZero.pack64 posZero.pack64 = true := by decide
/-- Theorem 6: Any NaN on the left makes `ieeeEq` return `false`. -/
theorem ieeeEq_nan_left (a b : F64Bits) (ha : a.isNaN = true) : ieeeEq a b = false := by simp [ieeeEq, ha]
/-- Theorem 7: Any NaN on the right makes `ieeeEq` return `false`. -/
theorem ieeeEq_nan_right (a b : F64Bits) (hb : b.isNaN = true) : ieeeEq a b = false := by simp [ieeeEq, hb]
/-- Theorem 8: Every NaN is unequal to itself (`NaN != NaN`). -/
theorem ieeeEq_nan_self (a : F64Bits) (ha : a.isNaN = true) : ieeeEq a a = false := ieeeEq_nan_left a a ha
/-- Theorem 9: Word-level `f64WordEq` returns `false` on identical packed NaN words. -/
theorem f64WordEq_nan_self (a : F64Bits) (hv : a.valid) (ha : a.isNaN = true) :
    f64WordEq a.pack64 a.pack64 = false := by simp [f64WordEq, unpack64_pack64 a hv, ieeeEq_nan_self a ha]
/-- Theorem 10: `ieeeEq` is reflexive on all non-NaN binary64 values. -/
theorem ieeeEq_refl_of_not_nan (a : F64Bits) (ha : a.isNaN = false) : ieeeEq a a = true := by simp [ieeeEq, ha]
/-- Theorem 11: `ieeeEq` is unconditionally symmetric (including zeros and NaNs). -/
theorem ieeeEq_symm (a b : F64Bits) : ieeeEq a b = ieeeEq b a := by
  unfold ieeeEq
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> simp
  cases za : a.isZero <;> cases zb : b.isZero <;>
    simp [boolBeq_comm a.sign b.sign, natBeq_comm a.exp b.exp, natBeq_comm a.frac b.frac]
/-- Theorem 12: Word-level `f64WordEq` is unconditionally symmetric. -/
theorem f64WordEq_symm (a b : Nat) : f64WordEq a b = f64WordEq b a := ieeeEq_symm (unpack64 a) (unpack64 b)
/-- Theorem 13: `ieeeEq` is transitive. -/
theorem ieeeEq_trans (a b c : F64Bits)
    (hab : ieeeEq a b = true) (hbc : ieeeEq b c = true) : ieeeEq a c = true := by
  unfold ieeeEq at hab hbc ⊢
  cases ha : a.isNaN <;> cases hb : b.isNaN <;> cases hc : c.isNaN <;>
    simp [ha, hb, hc] at hab hbc ⊢
  by_cases hza : a.isZero = true
  · by_cases hzb : b.isZero = true
    · by_cases hzc : c.isZero = true
      · simp [hza, hzc]
      · simp [hzb, hzc] at hbc
        have hb0 : b.exp = 0 ∧ b.frac = 0 := by simpa [F64Bits.isZero] using hzb
        exact False.elim (hzc (by simp [F64Bits.isZero, ← hbc.1.2, ← hbc.2, hb0.1, hb0.2]))
    · simp [hza, hzb] at hab
      have ha0 : a.exp = 0 ∧ a.frac = 0 := by simpa [F64Bits.isZero] using hza
      exact False.elim (hzb (by simp [F64Bits.isZero, ← hab.1.2, ← hab.2, ha0.1, ha0.2]))
  · simp [hza] at hab ⊢
    by_cases hzb : b.isZero = true
    · have hb0 : b.exp = 0 ∧ b.frac = 0 := by simpa [F64Bits.isZero] using hzb
      exact False.elim (hza (by simp [F64Bits.isZero, hab.1.2, hab.2, hb0.1, hb0.2]))
    · simp [hzb] at hbc
      exact ⟨⟨hab.1.1.trans hbc.1.1, hab.1.2.trans hbc.1.2⟩, hab.2.trans hbc.2⟩

/-! ===     PART 2: C49 `S1RcHdr` META PACKING, `S1_KIND_PAIR`, `S1_PAIR_W1_RC` & SNIFFER === -/
def S1_KIND_BOX : Nat := 5
def S1_KIND_PAIR : Nat := 6
def S1_PAIR_NONE : Nat := 0
def S1_PAIR_W0_RC : Nat := 1
def S1_PAIR_W1_RC : Nat := 2
def S1_PAIR_BOTH_RC : Nat := 3
def S1_PAIR_TAG_ZERO : Nat := 4
def S1_PAIR_TAG_NZ : Nat := 5
def S1_PAIR_TAG_EQ : Nat := 6
def S1_PAIR_TAG_IN : Nat := 7
def S1_PAIR_TAG_NOTIN : Nat := 8
def s1MetaPack (kind aux12 hi48 : Nat) : Nat := (kind % 8) + ((aux12 % 4096) * 8) + (hi48 * 65536)
def s1HdrKind (m : Nat) : Nat := m % 8
def s1HdrAux (m : Nat) : Nat := (m / 8) % 4096
def s1HdrHi48 (m : Nat) : Nat := m / 65536
/-- Theorem 14: `s1HdrKind`, `s1HdrAux`, and `s1HdrHi48` invert `s1MetaPack` exactly. -/
theorem s1MetaPack_roundtrip (kind aux12 hi48 : Nat) (hk : kind < 8) (ha : aux12 < 4096) :
    s1HdrKind (s1MetaPack kind aux12 hi48) = kind ∧
    s1HdrAux (s1MetaPack kind aux12 hi48) = aux12 ∧
    s1HdrHi48 (s1MetaPack kind aux12 hi48) = hi48 := by
  unfold s1MetaPack s1HdrKind s1HdrAux s1HdrHi48; refine ⟨?_, ?_, ?_⟩ <;> omega
inductive PairRcMode where | none | w0Rc | w1Rc | bothRc | tagZero | tagNz | tagEq | tagIn | tagNotIn deriving DecidableEq, Repr
def PairRcMode.toAux : PairRcMode → Nat
  | .none => S1_PAIR_NONE | .w0Rc => S1_PAIR_W0_RC | .w1Rc => S1_PAIR_W1_RC
  | .bothRc => S1_PAIR_BOTH_RC | .tagZero => S1_PAIR_TAG_ZERO | .tagNz => S1_PAIR_TAG_NZ
  | .tagEq => S1_PAIR_TAG_EQ | .tagIn => S1_PAIR_TAG_IN | .tagNotIn => S1_PAIR_TAG_NOTIN
def pairW0IsRc : PairRcMode → Bool
  | .w0Rc | .bothRc => true | _ => false
def pairW1IsRc (mode : PairRcMode) (hi48 : Nat) (tagSet : List Nat) (w0 : Nat) : Bool :=
  match mode with
  | .none | .w0Rc => false | .w1Rc | .bothRc => true
  | .tagZero => w0 == 0 | .tagNz => w0 != 0 | .tagEq => w0 == hi48
  | .tagIn => tagSet.contains w0 | .tagNotIn => !tagSet.contains w0
/-- Theorem 15: `S1_PAIR_W1_RC` marks slot 1 as RC and slot 0 as non-RC for every `w0`. -/
theorem pair_w1Rc_discrimination (hi48 : Nat) (tagSet : List Nat) (w0 : Nat) :
    pairW0IsRc .w1Rc = false ∧ pairW1IsRc .w1Rc hi48 tagSet w0 = true := ⟨rfl, rfl⟩
/-- Theorem 16: `S1_PAIR_NONE` marks both slots non-RC for every payload. -/
theorem pair_none_discrimination (hi48 : Nat) (tagSet : List Nat) (w0 : Nat) :
    pairW0IsRc .none = false ∧ pairW1IsRc .none hi48 tagSet w0 = false := ⟨rfl, rfl⟩
/-- Theorem 17: Tag-conditional `S1_PAIR_TAG_ZERO`, `TAG_NZ`, and `TAG_EQ` laws. -/
theorem pair_tag_conditional_discrimination (hi48 : Nat) (tagSet : List Nat) (w0 : Nat) :
    (pairW1IsRc .tagZero hi48 tagSet w0 = true ↔ w0 = 0) ∧
    (pairW1IsRc .tagNz hi48 tagSet w0 = true ↔ w0 ≠ 0) ∧
    (pairW1IsRc .tagEq hi48 tagSet w0 = true ↔ w0 = hi48) := by simp [pairW1IsRc]
def HEAP_MIN : Nat := 65536
def HEAP_MAX : Nat := 140737488355328
def legacyIsHeapPtr (w : Nat) : Bool := decide (HEAP_MIN ≤ w) && decide (w < HEAP_MAX) && (w % 8 == 0)
/-- Theorem 18: Every 8-byte-aligned scalar `8 * k` (`8192 <= k < 2^44`, including `65536` and `100000`) falsely triggers the legacy pointer sniffer. -/
theorem legacy_sniffer_false_positive_family (k : Nat)
    (hlo : 8192 ≤ k) (hhi : k < 17592186044416) : legacyIsHeapPtr (8 * k) = true := by
  unfold legacyIsHeapPtr HEAP_MIN HEAP_MAX
  have h1 : 65536 ≤ 8 * k := by omega
  have h2 : 8 * k < 140737488355328 := by omega
  have h3 : (8 * k) % 8 = 0 := by omega
  simp [h1, h2, h3]
def packBoxFmaskMode (fmask : Nat) : Nat := 5 + fmask * 16
/-- Theorem 19: Mode packing `(mode & 15) == 5` and `fmask = mode >> 4` roundtrips cleanly. -/
theorem packBoxFmaskMode_roundtrip (fmask : Nat) :
    packBoxFmaskMode fmask % 16 = 5 ∧ packBoxFmaskMode fmask / 16 = fmask := by
  unfold packBoxFmaskMode; omega

/-! ===     PART 3: HEAP MODEL, BITMASK SLOTS & UNIFIED HEADER-GUIDED EQUALITY === -/
inductive EqOutcome where | ok (eq : Bool) | segfault deriving DecidableEq, Repr
def bitAt (mask idx : Nat) : Bool := (mask / (2 ^ idx)) % 2 == 1
def boxSlotIsRc (rcMask idx : Nat) : Bool := decide (idx < 48) && bitAt rcMask idx
def slotIsF64 (fmask idx : Nat) : Bool := decide (idx < 48) && bitAt fmask idx
inductive HeapObj where
  | box (rcMask : Nat) (slots : List Nat)
  | pair (mode : PairRcMode) (hi48 : Nat) (tagSet : List Nat) (w0 w1 : Nat)
  | arr (elemRc : Bool) (elems : List Nat)
deriving DecidableEq, Repr
structure Heap where objs : Nat → Option HeapObj
def ValidRcWord (H : Heap) (p : Nat) : Prop := p = 0 ∨ ∃ obj, H.objs p = some obj
/-- Acyclic heap invariant: RC-marked slots point to `0` or an allocated lower-rank object;
    non-RC integer and float slots are completely unconstrained. -/
def HeapValid (H : Heap) (rank : Nat → Nat) : Prop :=
  H.objs 0 = none ∧
  ∀ p obj, H.objs p = some obj →
    match obj with
    | .box rcMask slots =>
      ∀ i w, slots[i]? = some w → boxSlotIsRc rcMask i = true →
        w = 0 ∨ (∃ cobj, H.objs w = some cobj ∧ rank w < rank p)
    | .pair mode hi48 tagSet w0 w1 =>
      (pairW0IsRc mode = true → w0 = 0 ∨ (∃ cobj, H.objs w0 = some cobj ∧ rank w0 < rank p)) ∧
      (pairW1IsRc mode hi48 tagSet w0 = true →
        w1 = 0 ∨ (∃ cobj, H.objs w1 = some cobj ∧ rank w1 < rank p))
    | .arr elemRc elems =>
      elemRc = true → ∀ e, e ∈ elems → e = 0 ∨ (∃ cobj, H.objs e = some cobj ∧ rank e < rank p)
def outcomeAnd (x y : EqOutcome) : EqOutcome :=
  match x with | .segfault => .segfault | .ok false => .ok false | .ok true => y
def eqSlotWord (valEq : Nat → Nat → EqOutcome) (isF64 rcA rcB : Bool) (wa wb : Nat) : EqOutcome :=
  if isF64 then .ok (f64WordEq wa wb)
  else match rcA, rcB with
    | true, true => valEq wa wb | false, false => .ok (wa == wb) | _, _ => .ok false
def eqBoxSlots (valEq : Nat → Nat → EqOutcome) (fmask rca rcb : Nat) :
    Nat → List Nat → List Nat → EqOutcome
  | _, [], [] => .ok true | _, [], _ :: _ => .ok false | _, _ :: _, [] => .ok false
  | i, wa :: as, wb :: bs =>
    outcomeAnd
      (eqSlotWord valEq (slotIsF64 fmask i) (boxSlotIsRc rca i) (boxSlotIsRc rcb i) wa wb)
      (eqBoxSlots valEq fmask rca rcb (i + 1) as bs)
def eqArrElemsRc (valEq : Nat → Nat → EqOutcome) (ercA ercB : Bool) :
    List Nat → List Nat → EqOutcome
  | [], [] => .ok true | [], _ :: _ => .ok false | _ :: _, [] => .ok false
  | wa :: as, wb :: bs =>
    outcomeAnd (eqSlotWord valEq false ercA ercB wa wb) (eqArrElemsRc valEq ercA ercB as bs)
def eqPairSlots (valEq : Nat → Nat → EqOutcome) (fmask : Nat)
    (w0RcA w0RcB w1RcA w1RcB : Bool) (wa0 wa1 wb0 wb1 : Nat) : EqOutcome :=
  outcomeAnd
    (eqSlotWord valEq (slotIsF64 fmask 0) w0RcA w0RcB wa0 wb0)
    (eqSlotWord valEq (slotIsF64 fmask 1) w1RcA w1RcB wa1 wb1)
def s1ValEqWithFmask (H : Heap) : Nat → Nat → Nat → Nat → EqOutcome
  | 0, _, a, b => if a == 0 || b == 0 then .ok (a == b) else .segfault
  | fuel + 1, fmask, a, b =>
    if a == 0 || b == 0 then .ok (a == b)
    else
      match H.objs a, H.objs b with
      | some (.box rca sa), some (.box rcb sb) =>
        eqBoxSlots (s1ValEqWithFmask H fuel 0) fmask rca rcb 0 sa sb
      | some (.pair ma ha ta wa0 wa1), some (.pair mb hb tb wb0 wb1) =>
        eqPairSlots (s1ValEqWithFmask H fuel 0) fmask
          (pairW0IsRc ma) (pairW0IsRc mb)
          (pairW1IsRc ma ha ta wa0) (pairW1IsRc mb hb tb wb0) wa0 wa1 wb0 wb1
      | some (.arr ercA ea), some (.arr ercB eb) =>
        eqArrElemsRc (s1ValEqWithFmask H fuel 0) ercA ercB ea eb
      | some _, some _ => .ok false
      | _, _ => .segfault
def s1ValEq (H : Heap) (fuel a b : Nat) : EqOutcome := s1ValEqWithFmask H fuel 0 a b
def s1BoxEqFmask (H : Heap) (fuel fmask a b : Nat) : EqOutcome := s1ValEqWithFmask H (fuel + 1) fmask a b
def eqListF64 : List Nat → List Nat → Bool
  | [], [] => true | [], _ :: _ => false | _ :: _, [] => false
  | a :: as, b :: bs => f64WordEq a b && eqListF64 as bs
def s1ArrEqF64 (H : Heap) (a b : Nat) : EqOutcome :=
  match H.objs a, H.objs b with
  | some (.arr false ea), some (.arr false eb) => .ok (eqListF64 ea eb)
  | _, _ => .segfault
inductive EqMode where | scalarInt | float64 | valRc | arrF64 | boxFmask (fmask : Nat) deriving DecidableEq, Repr
def s1ElemEqTyped (H : Heap) (fuel : Nat) (mode : EqMode) (a b : Nat) : EqOutcome :=
  match mode with
  | .scalarInt => .ok (a == b) | .float64 => .ok (f64WordEq a b)
  | .valRc => s1ValEq H fuel a b | .arrF64 => s1ArrEqF64 H a b
  | .boxFmask fmask => s1BoxEqFmask H fuel fmask a b
def eqListBy (cmp : Nat → Nat → EqOutcome) : List Nat → List Nat → EqOutcome
  | [], [] => .ok true | [], _ :: _ => .ok false | _ :: _, [] => .ok false
  | a :: as, b :: bs => outcomeAnd (cmp a b) (eqListBy cmp as bs)
def s1ArrEqTyped (H : Heap) (fuel : Nat) (mode : EqMode) (a b : Nat) : EqOutcome :=
  match H.objs a, H.objs b with
  | some (.arr _ ea), some (.arr _ eb) => eqListBy (s1ElemEqTyped H fuel mode) ea eb
  | _, _ => .segfault
def legacySnifferPairEq (H : Heap) (wa0 wa1 wb0 wb1 : Nat) : EqOutcome :=
  if wa0 != wb0 then .ok false
  else if legacyIsHeapPtr wa1 && legacyIsHeapPtr wb1 then
    match H.objs wa1, H.objs wb1 with | some _, some _ => .ok (wa1 == wb1) | _, _ => .segfault
  else .ok (wa1 == wb1)

/-! ===     PART 4: ZERO INVALID POINTER DEREFERENCE (PROGRESS & NON-RC SAFETY) === -/
/-- Theorem 20: Counterexample — legacy pointer sniffing segfaults on an `S1_KIND_PAIR`
    (`S1_PAIR_NONE`) holding integer payload `65536`, whereas header-guided `s1ValEq`
    returns `.ok true` without dereferencing `65536`. -/
theorem legacy_sniffer_segfaults_while_header_guided_succeeds :
    let H : Heap := {
      objs := fun p =>
        if p == 1000 then some (.pair .none 0 [] 7 65536)
        else if p == 2000 then some (.pair .none 0 [] 7 65536) else none }
    legacySnifferPairEq H 7 65536 7 65536 = .segfault ∧ s1ValEq H 2 1000 2000 = .ok true := by
  decide
private theorem outcomeAnd_no_segfault {x y : EqOutcome}
    (hx : x ≠ .segfault) (hy : y ≠ .segfault) : outcomeAnd x y ≠ .segfault := by
  cases x with | segfault => exact False.elim (hx rfl) | ok b => cases b <;> simp [outcomeAnd, hy]
private theorem eqSlotWord_no_segfault (valEq : Nat → Nat → EqOutcome)
    (isF64 rcA rcB : Bool) (wa wb : Nat)
    (h : isF64 = false → rcA = true → rcB = true → valEq wa wb ≠ .segfault) :
    eqSlotWord valEq isF64 rcA rcB wa wb ≠ .segfault := by
  unfold eqSlotWord
  cases isF64 with | false => cases rcA <;> cases rcB <;> simp [h] | true => simp
private theorem eqBoxSlots_no_segfault (valEq : Nat → Nat → EqOutcome) (fmask rca rcb : Nat) :
    ∀ (i : Nat) (sa sb : List Nat),
      (∀ k wa wb, sa[k]? = some wa → sb[k]? = some wb →
        slotIsF64 fmask (i + k) = false → boxSlotIsRc rca (i + k) = true →
        boxSlotIsRc rcb (i + k) = true → valEq wa wb ≠ .segfault) →
      eqBoxSlots valEq fmask rca rcb i sa sb ≠ .segfault
  | _, [], [], _ | _, [], _ :: _, _ | _, _ :: _, [], _ => by simp [eqBoxSlots]
  | i, wa :: as, wb :: bs, hsafe => by
    unfold eqBoxSlots
    apply outcomeAnd_no_segfault
    · apply eqSlotWord_no_segfault; intro hf hra hrb
      simpa using hsafe 0 wa wb rfl rfl (by simpa using hf) (by simpa using hra) (by simpa using hrb)
    · apply eqBoxSlots_no_segfault valEq fmask rca rcb (i + 1) as bs
      intro k x y hx hy hf hra hrb
      have hidx : i + 1 + k = i + (k + 1) := by omega
      rw [hidx] at hf hra hrb; exact hsafe (k + 1) x y hx hy hf hra hrb
private theorem eqArrElemsRc_no_segfault (valEq : Nat → Nat → EqOutcome) (ercA ercB : Bool) :
    ∀ (ea eb : List Nat),
      (ercA = true → ercB = true → ∀ wa wb, wa ∈ ea → wb ∈ eb → valEq wa wb ≠ .segfault) →
      eqArrElemsRc valEq ercA ercB ea eb ≠ .segfault
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by simp [eqArrElemsRc]
  | wa :: as, wb :: bs, hsafe => by
    unfold eqArrElemsRc
    apply outcomeAnd_no_segfault
    · apply eqSlotWord_no_segfault; intro _ ha hb
      exact hsafe ha hb wa wb List.mem_cons_self List.mem_cons_self
    · apply eqArrElemsRc_no_segfault valEq ercA ercB as bs
      intro ha hb x y hx hy
      exact hsafe ha hb x y (List.mem_cons_of_mem _ hx) (List.mem_cons_of_mem _ hy)
private theorem s1ValEqWithFmask_zero_left (H : Heap) (fuel fmask b : Nat) :
    s1ValEqWithFmask H fuel fmask 0 b = .ok (0 == b) := by cases fuel <;> simp [s1ValEqWithFmask]
private theorem s1ValEqWithFmask_zero_right (H : Heap) (fuel fmask a : Nat) :
    s1ValEqWithFmask H fuel fmask a 0 = .ok (a == 0) := by cases fuel <;> simp [s1ValEqWithFmask]
/-- Theorem 21: Unified progress — `s1ValEqWithFmask` NEVER segfaults on any valid acyclic heap for ANY `fmask` and valid RC roots with `max (rank a) (rank b) < fuel`. -/
theorem s1ValEqWithFmask_no_segfault (H : Heap) (rank : Nat → Nat) (hv : HeapValid H rank) :
    ∀ (fuel fmask a b : Nat), ValidRcWord H a → ValidRcWord H b →
      rank a < fuel → rank b < fuel → s1ValEqWithFmask H fuel fmask a b ≠ .segfault
  | 0, _, _, _, _, _, ha, _ => by omega
  | fuel + 1, fmask, a, b, hva, hvb, hra, hrb => by
    have step : ∀ wa wb,
        (wa = 0 ∨ ∃ c, H.objs wa = some c ∧ rank wa < rank a) →
        (wb = 0 ∨ ∃ c, H.objs wb = some c ∧ rank wb < rank b) →
        s1ValEqWithFmask H fuel 0 wa wb ≠ .segfault := by
      intro wa wb hwa hwb
      rcases hwa with rfl | ⟨ca, hca, hrwa⟩
      · simp [s1ValEqWithFmask_zero_left]
      · rcases hwb with rfl | ⟨cb, hcb, hrwb⟩
        · simp [s1ValEqWithFmask_zero_right]
        · exact s1ValEqWithFmask_no_segfault H rank hv fuel 0 wa wb
            (Or.inr ⟨ca, hca⟩) (Or.inr ⟨cb, hcb⟩) (by omega) (by omega)
    unfold s1ValEqWithFmask
    by_cases hzero : (a == 0 || b == 0) = true
    · simp [hzero]
    · simp only [hzero, Bool.false_eq_true, ↓reduceIte]
      have ha0 : a ≠ 0 := fun h => by subst h; simp at hzero
      have hb0 : b ≠ 0 := fun h => by subst h; simp at hzero
      rcases hva with rfl | ⟨oa, hoa⟩; · exact False.elim (ha0 rfl)
      rcases hvb with rfl | ⟨ob, hob⟩; · exact False.elim (hb0 rfl)
      rw [hoa, hob]
      cases oa with
      | box rca sa =>
        cases ob with
        | box rcb sb =>
          apply eqBoxSlots_no_segfault; intro k wa wb hwa hwb _ hrca hrcb
          simp only [Nat.zero_add] at hrca hrcb
          exact step wa wb (hv.2 a _ hoa k wa hwa hrca) (hv.2 b _ hob k wb hwb hrcb)
        | pair _ _ _ _ _ | arr _ _ => simp
      | pair ma ha ta wa0 wa1 =>
        cases ob with
        | box _ _ | arr _ _ => simp
        | pair mb hb tb wb0 wb1 =>
          have hA := hv.2 a _ hoa; have hB := hv.2 b _ hob
          apply outcomeAnd_no_segfault
          · exact eqSlotWord_no_segfault _ _ _ _ _ _ fun _ h0a h0b => step wa0 wb0 (hA.1 h0a) (hB.1 h0b)
          · exact eqSlotWord_no_segfault _ _ _ _ _ _ fun _ h1a h1b => step wa1 wb1 (hA.2 h1a) (hB.2 h1b)
      | arr ercA ea =>
        cases ob with
        | box _ _ | pair _ _ _ _ _ => simp
        | arr ercB eb =>
          apply eqArrElemsRc_no_segfault; intro hEa hEb wa wb hwa hwb
          exact step wa wb (hv.2 a _ hoa hEa wa hwa) (hv.2 b _ hob hEb wb hwb)
/-- Theorem 22: Progress for `s1BoxEqFmask` — zero invalid pointer dereferences for ANY `fmask` even when non-RC slots hold heap-like integers (`65536`, `100000`). -/
theorem s1BoxEqFmask_no_segfault (H : Heap) (rank : Nat → Nat) (hv : HeapValid H rank)
    (fuel fmask a b : Nat) (hva : ValidRcWord H a) (hvb : ValidRcWord H b)
    (hra : rank a < fuel + 1) (hrb : rank b < fuel + 1) :
    s1BoxEqFmask H fuel fmask a b ≠ .segfault :=
  s1ValEqWithFmask_no_segfault H rank hv (fuel + 1) fmask a b hva hvb hra hrb
/-- Theorem 23: Non-RC `S1_KIND_PAIR(S1_PAIR_NONE)` compares arbitrary integer payloads purely by scalar equality with zero pointer dereference. -/
theorem non_rc_pair_int_payload_never_dereferenced (H : Heap) (fuel a b : Nat)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha hb : Nat) (ta tb : List Nat) (wa0 wa1 wb0 wb1 : Nat)
    (hA : H.objs a = some (.pair .none ha ta wa0 wa1))
    (hB : H.objs b = some (.pair .none hb tb wb0 wb1)) :
    s1BoxEqFmask H fuel 0 a b = .ok (wa0 == wb0 && wa1 == wb1) := by
  have hz : (a == 0 || b == 0) = false := by simp [ha0, hb0]
  unfold s1BoxEqFmask s1ValEqWithFmask
  simp only [hz, Bool.false_eq_true, ↓reduceIte, hA, hB, eqPairSlots, eqSlotWord,
    slotIsF64, bitAt, pairW0IsRc, pairW1IsRc]
  cases (wa0 == wb0) <;> cases (wa1 == wb1) <;> rfl
/-- Theorem 24: `S1_KIND_PAIR(S1_PAIR_W1_RC)` compares slot 0 as a non-RC integer and recurses via `s1ValEq` strictly on slot 1 (`w1`). -/
theorem pair_w1_rc_dereferences_only_w1 (H : Heap) (fuel a b : Nat)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha hb : Nat) (ta tb : List Nat) (wa0 wa1 wb0 wb1 : Nat)
    (hA : H.objs a = some (.pair .w1Rc ha ta wa0 wa1))
    (hB : H.objs b = some (.pair .w1Rc hb tb wb0 wb1)) :
    s1BoxEqFmask H fuel 0 a b = if wa0 == wb0 then s1ValEq H fuel wa1 wb1 else .ok false := by
  have hz : (a == 0 || b == 0) = false := by simp [ha0, hb0]
  have hf0 : slotIsF64 0 0 = false := by decide
  have hf1 : slotIsF64 0 1 = false := by decide
  unfold s1BoxEqFmask s1ValEqWithFmask
  simp only [hz, Bool.false_eq_true, ↓reduceIte, hA, hB, eqPairSlots, eqSlotWord,
    hf0, hf1, pairW0IsRc, pairW1IsRc]
  cases (wa0 == wb0) <;> rfl
private theorem eqListBy_no_segfault (cmp : Nat → Nat → EqOutcome) :
    ∀ (ea eb : List Nat),
      (∀ x y, x ∈ ea → y ∈ eb → cmp x y ≠ .segfault) → eqListBy cmp ea eb ≠ .segfault
  | [], [], _ | [], _ :: _, _ | _ :: _, [], _ => by simp [eqListBy]
  | x :: xs, y :: ys, hs =>
    outcomeAnd_no_segfault (hs x y List.mem_cons_self List.mem_cons_self)
      (eqListBy_no_segfault cmp xs ys fun u v hu hv =>
        hs u v (List.mem_cons_of_mem _ hu) (List.mem_cons_of_mem _ hv))
/-- Theorem 25: Progress for `s1ArrEqTyped` across all `EqMode` values (zero segfaults). -/
theorem s1ArrEqTyped_no_segfault (H : Heap) (rank : Nat → Nat) (hv : HeapValid H rank)
    (fuel a b : Nat) (mode : EqMode) (ercA ercB : Bool) (ea eb : List Nat)
    (hA : H.objs a = some (.arr ercA ea)) (hB : H.objs b = some (.arr ercB eb))
    (hmode : match mode with
      | .scalarInt | .float64 => True
      | .valRc => ercA = true ∧ ercB = true ∧ rank a ≤ fuel ∧ rank b ≤ fuel
      | .boxFmask _ => ercA = true ∧ ercB = true ∧ rank a ≤ fuel + 1 ∧ rank b ≤ fuel + 1
      | .arrF64 => ∀ x, (x ∈ ea ∨ x ∈ eb) → ∃ elems, H.objs x = some (.arr false elems)) :
    s1ArrEqTyped H fuel mode a b ≠ .segfault := by
  unfold s1ArrEqTyped; rw [hA, hB]
  apply eqListBy_no_segfault; intro x y hx hy
  cases mode with
  | scalarInt | float64 => simp [s1ElemEqTyped]
  | valRc =>
    rcases hmode with ⟨hEa, hEb, hra, hrb⟩
    rcases hv.2 a _ hA hEa x hx with rfl | ⟨cx, hcx, hrx⟩
    · simp [s1ElemEqTyped, s1ValEq, s1ValEqWithFmask_zero_left]
    · rcases hv.2 b _ hB hEb y hy with rfl | ⟨cy, hcy, hry⟩
      · simp [s1ElemEqTyped, s1ValEq, s1ValEqWithFmask_zero_right]
      · exact s1ValEqWithFmask_no_segfault H rank hv fuel 0 x y (Or.inr ⟨cx, hcx⟩) (Or.inr ⟨cy, hcy⟩) (by omega) (by omega)
  | arrF64 =>
    rcases hmode x (Or.inl hx) with ⟨ex, hex⟩; rcases hmode y (Or.inr hy) with ⟨ey, hey⟩
    simp [s1ElemEqTyped, s1ArrEqF64, hex, hey]
  | boxFmask fmask =>
    rcases hmode with ⟨hEa, hEb, hra, hrb⟩
    rcases hv.2 a _ hA hEa x hx with rfl | ⟨cx, hcx, hrx⟩
    · simp [s1ElemEqTyped, s1BoxEqFmask, s1ValEqWithFmask_zero_left]
    · rcases hv.2 b _ hB hEb y hy with rfl | ⟨cy, hcy, hry⟩
      · simp [s1ElemEqTyped, s1BoxEqFmask, s1ValEqWithFmask_zero_right]
      · exact s1BoxEqFmask_no_segfault H rank hv fuel fmask x y (Or.inr ⟨cx, hcx⟩) (Or.inr ⟨cy, hcy⟩) (by omega) (by omega)

/-! ===     PART 5: SYMMETRY & NON-NAN REFLEXIVITY ACROSS COMPOSITES === -/
private theorem eqSlotWord_symm (valEq : Nat → Nat → EqOutcome)
    (hsym : ∀ x y, valEq x y = valEq y x) (isF64 rcA rcB : Bool) (wa wb : Nat) :
    eqSlotWord valEq isF64 rcA rcB wa wb = eqSlotWord valEq isF64 rcB rcA wb wa := by
  unfold eqSlotWord; cases isF64
  · cases rcA <;> cases rcB <;> simp [hsym wa wb, natBeq_comm wa wb]
  · simp [f64WordEq_symm wa wb]
private theorem eqBoxSlots_symm (valEq : Nat → Nat → EqOutcome)
    (hsym : ∀ x y, valEq x y = valEq y x) (fmask : Nat) :
    ∀ (rca rcb i : Nat) (sa sb : List Nat),
      eqBoxSlots valEq fmask rca rcb i sa sb = eqBoxSlots valEq fmask rcb rca i sb sa
  | _, _, _, [], [] | _, _, _, [], _ :: _ | _, _, _, _ :: _, [] => rfl
  | rca, rcb, i, wa :: as, wb :: bs => by
    unfold eqBoxSlots
    rw [eqSlotWord_symm valEq hsym, eqBoxSlots_symm valEq hsym fmask rca rcb (i + 1) as bs]
private theorem eqArrElemsRc_symm (valEq : Nat → Nat → EqOutcome)
    (hsym : ∀ x y, valEq x y = valEq y x) :
    ∀ (ercA ercB : Bool) (ea eb : List Nat),
      eqArrElemsRc valEq ercA ercB ea eb = eqArrElemsRc valEq ercB ercA eb ea
  | _, _, [], [] | _, _, [], _ :: _ | _, _, _ :: _, [] => rfl
  | ercA, ercB, wa :: as, wb :: bs => by
    unfold eqArrElemsRc
    rw [eqSlotWord_symm valEq hsym, eqArrElemsRc_symm valEq hsym ercA ercB as bs]
/-- Theorem 26: `s1ValEqWithFmask` is unconditionally symmetric for all `fmask`, fuel, and roots. -/
theorem s1ValEqWithFmask_symm (H : Heap) :
    ∀ (fuel fmask a b : Nat), s1ValEqWithFmask H fuel fmask a b = s1ValEqWithFmask H fuel fmask b a
  | 0, _, a, b => by unfold s1ValEqWithFmask; rw [Bool.or_comm (a == 0) (b == 0), natBeq_comm a b]
  | fuel + 1, fmask, a, b => by
    unfold s1ValEqWithFmask; rw [Bool.or_comm (a == 0) (b == 0)]
    by_cases hz : (b == 0 || a == 0) = true
    · simp [hz, natBeq_comm a b]
    · simp only [hz, Bool.false_eq_true, ↓reduceIte]
      cases ha : H.objs a with | none => cases hb : H.objs b <;> simp | some oa =>
      cases hb : H.objs b with | none => simp | some ob =>
          cases oa <;> cases ob <;> simp
          · exact eqBoxSlots_symm (s1ValEqWithFmask H fuel 0) (s1ValEqWithFmask_symm H fuel 0) fmask _ _ 0 _ _
          · unfold eqPairSlots; congr 1
            · exact eqSlotWord_symm (s1ValEqWithFmask H fuel 0) (s1ValEqWithFmask_symm H fuel 0) _ _ _ _ _
            · exact eqSlotWord_symm (s1ValEqWithFmask H fuel 0) (s1ValEqWithFmask_symm H fuel 0) _ _ _ _ _
          · exact eqArrElemsRc_symm (s1ValEqWithFmask H fuel 0) (s1ValEqWithFmask_symm H fuel 0) _ _ _ _
/-- Theorem 27: `s1ValEq` and `s1BoxEqFmask` are unconditionally symmetric. -/
theorem s1BoxEqFmask_symm (H : Heap) (fuel fmask a b : Nat) :
    s1ValEq H fuel a b = s1ValEq H fuel b a ∧
    s1BoxEqFmask H fuel fmask a b = s1BoxEqFmask H fuel fmask b a :=
  ⟨s1ValEqWithFmask_symm H fuel 0 a b, s1ValEqWithFmask_symm H (fuel + 1) fmask a b⟩
private theorem eqListF64_symm : ∀ (ea eb : List Nat), eqListF64 ea eb = eqListF64 eb ea
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | a :: as, b :: bs => by simp [eqListF64, f64WordEq_symm a b, eqListF64_symm as bs]
/-- Theorem 28: `s1ArrEqF64` is unconditionally symmetric. -/
theorem s1ArrEqF64_symm (H : Heap) (a b : Nat) : s1ArrEqF64 H a b = s1ArrEqF64 H b a := by
  unfold s1ArrEqF64
  cases ha : H.objs a with | none => cases hb : H.objs b <;> simp | some oa =>
  cases hb : H.objs b with | none => simp | some ob =>
      cases oa <;> cases ob <;> try simp
      rename_i eaA la eaB lb
      cases eaA <;> cases eaB <;> simp [eqListF64_symm]
private theorem eqListBy_symm (cmp : Nat → Nat → EqOutcome) (hsym : ∀ x y, cmp x y = cmp y x) :
    ∀ (ea eb : List Nat), eqListBy cmp ea eb = eqListBy cmp eb ea
  | [], [] | [], _ :: _ | _ :: _, [] => rfl
  | x :: xs, y :: ys => by simp [eqListBy, hsym x y, eqListBy_symm cmp hsym xs ys]
/-- Theorem 29: `s1ArrEqTyped` is unconditionally symmetric for all `EqMode` values. -/
theorem s1ArrEqTyped_symm (H : Heap) (fuel : Nat) (mode : EqMode) (a b : Nat) :
    s1ArrEqTyped H fuel mode a b = s1ArrEqTyped H fuel mode b a := by
  unfold s1ArrEqTyped
  cases ha : H.objs a with | none => cases hb : H.objs b <;> simp | some oa =>
  cases hb : H.objs b with | none => simp | some ob =>
      cases oa <;> cases ob <;> simp
      apply eqListBy_symm; intro x y
      cases mode with
      | scalarInt => simp [s1ElemEqTyped, natBeq_comm x y]
      | float64 => exact congrArg EqOutcome.ok (f64WordEq_symm x y)
      | valRc => exact s1ValEqWithFmask_symm H fuel 0 x y
      | arrF64 => exact s1ArrEqF64_symm H x y
      | boxFmask fmask => exact s1ValEqWithFmask_symm H (fuel + 1) fmask x y
def BoxNanFree (H : Heap) (fmask a : Nat) : Prop :=
  match H.objs a with
  | some (.box _ slots) =>
    ∀ i w, slots[i]? = some w → slotIsF64 fmask i = true → (unpack64 w).isNaN = false
  | some (.pair _ _ _ w0 w1) =>
    (slotIsF64 fmask 0 = true → (unpack64 w0).isNaN = false) ∧
    (slotIsF64 fmask 1 = true → (unpack64 w1).isNaN = false)
  | _ => True
private theorem boxNanFree_zero (H : Heap) (x : Nat) : BoxNanFree H 0 x := by
  unfold BoxNanFree; cases H.objs x with
  | none => trivial
  | some o => cases o with
    | box _ _ => intro i _ _ hf; simp [slotIsF64, bitAt] at hf
    | pair _ _ _ _ _ => exact ⟨fun hf => by simp [slotIsF64, bitAt] at hf,
                               fun hf => by simp [slotIsF64, bitAt] at hf⟩
    | arr _ _ => trivial
private theorem eqSlotWord_refl (valEq : Nat → Nat → EqOutcome) (isF64 rc : Bool) (w : Nat)
    (hf : isF64 = true → (unpack64 w).isNaN = false)
    (hrc : isF64 = false → rc = true → valEq w w = .ok true) :
    eqSlotWord valEq isF64 rc rc w w = .ok true := by
  unfold eqSlotWord
  cases isF64
  · cases rc with | false => simp | true => exact hrc rfl rfl
  · simp [f64WordEq, ieeeEq_refl_of_not_nan _ (hf rfl)]
private theorem eqBoxSlots_refl (valEq : Nat → Nat → EqOutcome) (fmask rc : Nat) :
    ∀ (i : Nat) (s : List Nat),
      (∀ k w, s[k]? = some w → slotIsF64 fmask (i + k) = true → (unpack64 w).isNaN = false) →
      (∀ k w, s[k]? = some w → slotIsF64 fmask (i + k) = false →
        boxSlotIsRc rc (i + k) = true → valEq w w = .ok true) →
      eqBoxSlots valEq fmask rc rc i s s = .ok true
  | _, [], _, _ => rfl
  | i, w :: ws, hnan, hrc => by
    unfold eqBoxSlots
    have hcur := eqSlotWord_refl valEq (slotIsF64 fmask i) (boxSlotIsRc rc i) w
      (fun hf => by simpa using hnan 0 w rfl (by simpa using hf))
      (fun hf hr => by simpa using hrc 0 w rfl (by simpa using hf) (by simpa using hr))
    rw [hcur, outcomeAnd]
    apply eqBoxSlots_refl valEq fmask rc (i + 1) ws
    · intro k x hx hf; have hidx : i + 1 + k = i + (k + 1) := by omega
      rw [hidx] at hf; exact hnan (k + 1) x hx hf
    · intro k x hx hf hri; have hidx : i + 1 + k = i + (k + 1) := by omega
      rw [hidx] at hf hri; exact hrc (k + 1) x hx hf hri
private theorem eqArrElemsRc_refl (valEq : Nat → Nat → EqOutcome) (erc : Bool) :
    ∀ (es : List Nat), (erc = true → ∀ w, w ∈ es → valEq w w = .ok true) →
      eqArrElemsRc valEq erc erc es es = .ok true
  | [], _ => rfl
  | w :: ws, hrc => by
    unfold eqArrElemsRc
    have hcur := eqSlotWord_refl valEq false erc w (fun h => by cases h)
      (fun _ he => hrc he w List.mem_cons_self)
    rw [hcur, outcomeAnd]
    exact eqArrElemsRc_refl valEq erc ws fun h x hx => hrc h x (List.mem_cons_of_mem _ hx)
/-- Theorem 30: Unified non-NaN reflexivity — `s1ValEqWithFmask H fuel fmask a a = .ok true` for every valid RC value `a` whose `fmask`-selected float slots are NaN-free. -/
theorem s1ValEqWithFmask_refl_of_nan_free (H : Heap) (rank : Nat → Nat) (hv : HeapValid H rank) :
    ∀ (fuel fmask a : Nat), ValidRcWord H a → rank a < fuel →
      BoxNanFree H fmask a → s1ValEqWithFmask H fuel fmask a a = .ok true
  | 0, _, _, _, hr, _ => by omega
  | fuel + 1, fmask, a, hva, hr, hnn => by
    have step : ∀ w, (w = 0 ∨ ∃ c, H.objs w = some c ∧ rank w < rank a) →
        s1ValEqWithFmask H fuel 0 w w = .ok true := by
      intro w hw; rcases hw with rfl | ⟨c, hc, hrc'⟩
      · simp [s1ValEqWithFmask_zero_left]
      · exact s1ValEqWithFmask_refl_of_nan_free H rank hv fuel 0 w (Or.inr ⟨c, hc⟩) (by omega) (boxNanFree_zero H w)
    unfold s1ValEqWithFmask
    by_cases ha0 : a = 0
    · subst ha0; simp
    · have hz : (a == 0 || a == 0) = false := by simp [ha0]
      simp only [hz, Bool.false_eq_true, ↓reduceIte]
      rcases hva with rfl | ⟨oa, hoa⟩; · exact False.elim (ha0 rfl)
      rw [hoa]; unfold BoxNanFree at hnn; rw [hoa] at hnn
      cases oa with
      | box rc s =>
        dsimp only; apply eqBoxSlots_refl
        · intro k w hw hf; simp only [Nat.zero_add] at hf; exact hnn k w hw hf
        · intro k w hw _ hrc; simp only [Nat.zero_add] at hrc; exact step w (hv.2 a _ hoa k w hw hrc)
      | pair m h t w0 w1 =>
        dsimp only; have hP := hv.2 a _ hoa; unfold eqPairSlots
        rw [eqSlotWord_refl _ _ _ w0 hnn.1 (fun _ h0 => step w0 (hP.1 h0)),
            eqSlotWord_refl _ _ _ w1 hnn.2 (fun _ h1 => step w1 (hP.2 h1))]; rfl
      | arr erc es =>
        dsimp only; exact eqArrElemsRc_refl _ erc es fun hE w hw => step w (hv.2 a _ hoa hE w hw)
/-- Theorem 31: `s1BoxEqFmask` is reflexive on every NaN-free tuple, struct, or pair. -/
theorem s1BoxEqFmask_refl_of_nan_free (H : Heap) (rank : Nat → Nat) (hv : HeapValid H rank)
    (fuel fmask a : Nat) (hva : ValidRcWord H a) (hr : rank a < fuel + 1)
    (hnn : BoxNanFree H fmask a) : s1BoxEqFmask H fuel fmask a a = .ok true :=
  s1ValEqWithFmask_refl_of_nan_free H rank hv (fuel + 1) fmask a hva hr hnn
/-- Theorem 32: `s1ArrEqF64` is reflexive on every NaN-free `f64` array. -/
theorem s1ArrEqF64_refl_of_nan_free (H : Heap) (a : Nat) (ea : List Nat)
    (hA : H.objs a = some (.arr false ea))
    (hnn : ∀ w, w ∈ ea → (unpack64 w).isNaN = false) : s1ArrEqF64 H a a = .ok true := by
  unfold s1ArrEqF64; rw [hA]; clear hA
  suffices eqListF64 ea ea = true by simp [this]
  induction ea with
  | nil => rfl
  | cons w ws ih =>
    simp [eqListF64, f64WordEq, ieeeEq_refl_of_not_nan _ (hnn w List.mem_cons_self),
      ih fun x hx => hnn x (List.mem_cons_of_mem _ hx)]
/-- Theorem 33: `s1ArrEqTyped` with `.boxFmask` is reflexive on any array of NaN-free tuples, structs, or pairs. -/
theorem s1ArrEqBoxFmask_refl_of_nan_free (H : Heap) (rank : Nat → Nat) (hv : HeapValid H rank)
    (fuel fmask a : Nat) (ea : List Nat)
    (hA : H.objs a = some (.arr true ea)) (hra : rank a ≤ fuel + 1)
    (hnn : ∀ w, w ∈ ea → BoxNanFree H fmask w) :
    s1ArrEqTyped H fuel (.boxFmask fmask) a a = .ok true := by
  unfold s1ArrEqTyped; rw [hA]
  have hmem : ∀ w, w ∈ ea → s1BoxEqFmask H fuel fmask w w = .ok true := by
    intro w hw; rcases hv.2 a _ hA rfl w hw with rfl | ⟨c, hc, hrw⟩
    · simp [s1BoxEqFmask, s1ValEqWithFmask_zero_left]
    · exact s1BoxEqFmask_refl_of_nan_free H rank hv fuel fmask w (Or.inr ⟨c, hc⟩) (by omega) (hnn w hw)
  clear hA hra hnn hv
  induction ea with
  | nil => rfl
  | cons w ws ih =>
    simp [eqListBy, s1ElemEqTyped, hmem w List.mem_cons_self, outcomeAnd,
      ih fun x hx => hmem x (List.mem_cons_of_mem _ hx)]

/-! ===     PART 6: -0.0 == +0.0 ACROSS ARRAYS, TUPLES, STRUCTS & TAGGED UNIONS === -/
inductive SignedZeroListEquiv : List Nat → List Nat → Prop where
  | nil : SignedZeroListEquiv [] []
  | same_non_nan (w : Nat) (hnn : (unpack64 w).isNaN = false) (xs ys : List Nat) :
      SignedZeroListEquiv xs ys → SignedZeroListEquiv (w :: xs) (w :: ys)
  | neg_pos_zero (xs ys : List Nat) :
      SignedZeroListEquiv xs ys → SignedZeroListEquiv (negZero.pack64 :: xs) (posZero.pack64 :: ys)
  | pos_neg_zero (xs ys : List Nat) :
      SignedZeroListEquiv xs ys → SignedZeroListEquiv (posZero.pack64 :: xs) (negZero.pack64 :: ys)
/-- Theorem 34: `-0.0 == +0.0` across `f64` arrays under `s1ArrEqF64` and `s1ArrEqTyped .float64`. -/
theorem negZero_eq_posZero_in_arr_f64 (H : Heap) (fuel a b : Nat) (ea eb : List Nat)
    (hA : H.objs a = some (.arr false ea)) (hB : H.objs b = some (.arr false eb))
    (heq : SignedZeroListEquiv ea eb) :
    s1ArrEqF64 H a b = .ok true ∧ s1ArrEqTyped H fuel .float64 a b = .ok true := by
  have hlist : eqListF64 ea eb = true := by
    clear hA hB; induction heq with
    | nil => rfl
    | same_non_nan w hnn _ _ _ ih => simp [eqListF64, f64WordEq, ieeeEq_refl_of_not_nan _ hnn, ih]
    | neg_pos_zero _ _ _ ih => simp [eqListF64, f64WordEq_negZero_posZero, ih]
    | pos_neg_zero _ _ _ ih => rw [eqListF64, f64WordEq_symm, f64WordEq_negZero_posZero]; simpa using ih
  have htyped : eqListBy (s1ElemEqTyped H fuel .float64) ea eb = .ok true := by
    clear hA hB hlist; induction heq with
    | nil => rfl
    | same_non_nan w hnn _ _ _ ih =>
      simp [eqListBy, s1ElemEqTyped, f64WordEq, ieeeEq_refl_of_not_nan _ hnn, outcomeAnd, ih]
    | neg_pos_zero _ _ _ ih => simp [eqListBy, s1ElemEqTyped, f64WordEq_negZero_posZero, outcomeAnd, ih]
    | pos_neg_zero _ _ _ ih =>
      simp only [eqListBy, s1ElemEqTyped]
      rw [f64WordEq_symm, f64WordEq_negZero_posZero]; simpa [outcomeAnd] using ih
  exact ⟨by simp [s1ArrEqF64, hA, hB, hlist], by simp [s1ArrEqTyped, hA, hB, htyped]⟩
/-- Theorem 35: `-0.0 == +0.0` in tuples and structs (`S1_KIND_BOX` with `fmask`). -/
theorem negZero_eq_posZero_in_tuple_struct (H : Heap) (rank : Nat → Nat) (hv : HeapValid H rank)
    (fuel fmask rc a b : Nat) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (pre suf : List Nat)
    (hA : H.objs a = some (.box rc (pre ++ negZero.pack64 :: suf)))
    (hB : H.objs b = some (.box rc (pre ++ posZero.pack64 :: suf)))
    (hra : rank a < fuel + 1) (hfslot : slotIsF64 fmask pre.length = true)
    (hnnA : BoxNanFree H fmask a) : s1BoxEqFmask H fuel fmask a b = .ok true := by
  have hz : (a == 0 || b == 0) = false := by simp [ha0, hb0]
  unfold s1BoxEqFmask s1ValEqWithFmask; simp only [hz, Bool.false_eq_true, ↓reduceIte, hA, hB]
  unfold BoxNanFree at hnnA; rw [hA] at hnnA
  have hAux : ∀ (i : Nat) (p : List Nat), slotIsF64 fmask (i + p.length) = true →
      (∀ k w, (p ++ negZero.pack64 :: suf)[k]? = some w →
        slotIsF64 fmask (i + k) = true → (unpack64 w).isNaN = false) →
      (∀ k w, (p ++ negZero.pack64 :: suf)[k]? = some w →
        slotIsF64 fmask (i + k) = false → boxSlotIsRc rc (i + k) = true →
        s1ValEqWithFmask H fuel 0 w w = .ok true) →
      eqBoxSlots (s1ValEqWithFmask H fuel 0) fmask rc rc i
        (p ++ negZero.pack64 :: suf) (p ++ posZero.pack64 :: suf) = .ok true := by
    intro i p; induction p generalizing i with
    | nil =>
      intro hf hnn hrc; simp only [List.nil_append, List.length_nil, Nat.add_zero] at hf hnn hrc ⊢
      unfold eqBoxSlots; simp only [eqSlotWord, hf, ↓reduceIte, f64WordEq_negZero_posZero, outcomeAnd]
      apply eqBoxSlots_refl
      · intro k w hw hfk; have hidx : i + 1 + k = i + (k + 1) := by omega
        rw [hidx] at hfk; exact hnn (k + 1) w hw hfk
      · intro k w hw hfk hrk; have hidx : i + 1 + k = i + (k + 1) := by omega
        rw [hidx] at hfk hrk; exact hrc (k + 1) w hw hfk hrk
    | cons x xs ih =>
      intro hf hnn hrc; simp only [List.cons_append, List.length_cons] at hf hnn hrc ⊢
      unfold eqBoxSlots
      have hcur := eqSlotWord_refl (s1ValEqWithFmask H fuel 0) (slotIsF64 fmask i) (boxSlotIsRc rc i) x
        (fun hfi => by simpa using hnn 0 x rfl (by simpa using hfi))
        (fun hfi hri => by simpa using hrc 0 x rfl (by simpa using hfi) (by simpa using hri))
      rw [hcur, outcomeAnd]
      have hlen : i + 1 + xs.length = i + (xs.length + 1) := by omega
      apply ih (i + 1) (by rw [hlen]; exact hf)
      · intro k w hw hfk; have hidx : i + 1 + k = i + (k + 1) := by omega
        rw [hidx] at hfk; exact hnn (k + 1) w hw hfk
      · intro k w hw hfk hrk; have hidx : i + 1 + k = i + (k + 1) := by omega
        rw [hidx] at hfk hrk; exact hrc (k + 1) w hw hfk hrk
  apply hAux 0 pre (by simpa using hfslot)
  · intro k w hw hfk; simp only [Nat.zero_add] at hfk; exact hnnA k w hw hfk
  · intro k w hw _ hrk; simp only [Nat.zero_add] at hrk
    rcases hv.2 a _ hA k w hw hrk with rfl | ⟨c, hc, hrc'⟩
    · simp [s1ValEqWithFmask_zero_left]
    · exact s1ValEqWithFmask_refl_of_nan_free H rank hv fuel 0 w (Or.inr ⟨c, hc⟩) (by omega) (boxNanFree_zero H w)
/-- Theorem 36: `-0.0 == +0.0` in tagged unions (`S1_KIND_PAIR` with `fmask = 2`). -/
theorem negZero_eq_posZero_in_pair_union (H : Heap) (fuel a b tag : Nat)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha hb : Nat) (ta tb : List Nat)
    (hA : H.objs a = some (.pair .none ha ta tag negZero.pack64))
    (hB : H.objs b = some (.pair .none hb tb tag posZero.pack64)) :
    s1BoxEqFmask H fuel 2 a b = .ok true := by
  have hz : (a == 0 || b == 0) = false := by simp [ha0, hb0]
  have hf0 : slotIsF64 2 0 = false := by decide
  have hf1 : slotIsF64 2 1 = true := by decide
  unfold s1BoxEqFmask s1ValEqWithFmask
  simp [hz, hA, hB, eqPairSlots, eqSlotWord, pairW0IsRc, hf0, hf1, f64WordEq_negZero_posZero, outcomeAnd]
/-- Theorem 37: `-0.0 == +0.0` lifts to arrays of tuples/structs (`s1ArrEqTyped (.boxFmask)`). -/
theorem negZero_eq_posZero_in_arr_of_structs (H : Heap) (fuel fmask a b x y : Nat)
    (hA : H.objs a = some (.arr true [x])) (hB : H.objs b = some (.arr true [y]))
    (hxy : s1BoxEqFmask H fuel fmask x y = .ok true) :
    s1ArrEqTyped H fuel (.boxFmask fmask) a b = .ok true := by
  simp [s1ArrEqTyped, hA, hB, eqListBy, s1ElemEqTyped, hxy, outcomeAnd]

/-! ===     PART 7: NAN != NAN PROPAGATION ACROSS ARRAYS, TUPLES, STRUCTS & UNIONS === -/
/-- Theorem 38: `NaN != NaN` propagation in `f64` arrays (including `b = a`). -/
theorem nan_ne_nan_in_arr_f64 (H : Heap) (fuel a b : Nat) (ea eb : List Nat)
    (hA : H.objs a = some (.arr false ea)) (hB : H.objs b = some (.arr false eb))
    (w : Nat) (hw : w ∈ ea) (hnan : (unpack64 w).isNaN = true) :
    s1ArrEqF64 H a b = .ok false ∧ s1ArrEqTyped H fuel .float64 a b = .ok false := by
  have hlist : ∀ (xs ys : List Nat), w ∈ xs → eqListF64 xs ys = false := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro ys hmem; cases ys with | nil => rfl | cons y ys =>
        unfold eqListF64; rcases List.mem_cons.mp hmem with rfl | htail
        · simp [f64WordEq, ieeeEq_nan_left _ _ hnan]
        · simp [ih ys htail]
  have htyped : ∀ (xs ys : List Nat), w ∈ xs →
      eqListBy (s1ElemEqTyped H fuel .float64) xs ys = .ok false := by
    intro xs; induction xs with
    | nil => intro _ h; cases h
    | cons x xs ih =>
      intro ys hmem; cases ys with | nil => rfl | cons y ys =>
        unfold eqListBy; rcases List.mem_cons.mp hmem with rfl | htail
        · simp [s1ElemEqTyped, f64WordEq, ieeeEq_nan_left _ _ hnan, outcomeAnd]
        · rw [ih ys htail]; unfold s1ElemEqTyped; cases f64WordEq x y <;> rfl
  exact ⟨by simp [s1ArrEqF64, hA, hB, hlist ea eb hw], by simp [s1ArrEqTyped, hA, hB, htyped ea eb hw]⟩
private theorem eqBoxSlots_nan_false (valEq : Nat → Nat → EqOutcome) (fmask rca rcb : Nat) :
    ∀ (i : Nat) (sa sb : List Nat) (k w : Nat),
      sa[k]? = some w → slotIsF64 fmask (i + k) = true → (unpack64 w).isNaN = true →
      (∀ m x y, m < k → sa[m]? = some x → sb[m]? = some y →
        slotIsF64 fmask (i + m) = false → boxSlotIsRc rca (i + m) = true →
        boxSlotIsRc rcb (i + m) = true → valEq x y ≠ .segfault) →
      eqBoxSlots valEq fmask rca rcb i sa sb = .ok false
  | _, [], _, _, _, h, _, _, _ => by simp at h
  | _, _ :: _, [], _, _, _, _, _, _ => rfl
  | i, wa :: as, wb :: bs, 0, w, hget, hf, hnan, _ => by
    simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
    simp only [Nat.add_zero] at hf
    simp [eqBoxSlots, eqSlotWord, hf, f64WordEq, ieeeEq_nan_left _ _ hnan, outcomeAnd]
  | i, wa :: as, wb :: bs, k + 1, w, hget, hf, hnan, hsafe => by
    simp only [List.getElem?_cons_succ] at hget; unfold eqBoxSlots
    have hidxk : i + 1 + k = i + (k + 1) := by omega
    have hrest : eqBoxSlots valEq fmask rca rcb (i + 1) as bs = .ok false := by
      apply eqBoxSlots_nan_false valEq fmask rca rcb (i + 1) as bs k w hget (by rw [hidxk]; exact hf) hnan
      intro m x y hm hx hy hfm hrm1 hrm2
      have hidx : i + 1 + m = i + (m + 1) := by omega
      rw [hidx] at hfm hrm1 hrm2; exact hsafe (m + 1) x y (by omega) hx hy hfm hrm1 hrm2
    rw [hrest]
    have hcur := eqSlotWord_no_segfault valEq (slotIsF64 fmask i) (boxSlotIsRc rca i) (boxSlotIsRc rcb i) wa wb
      fun hfi hra hrb =>
        by simpa using hsafe 0 wa wb (by omega) rfl rfl (by simpa using hfi) (by simpa using hra) (by simpa using hrb)
    cases hc : eqSlotWord valEq (slotIsF64 fmask i) (boxSlotIsRc rca i) (boxSlotIsRc rcb i) wa wb with | ok b => cases b <;> rfl | segfault => exact False.elim (hcur hc)
/-- Theorem 39: `NaN != NaN` propagation in tuples and structs (`S1_KIND_BOX` with `fmask`). -/
theorem nan_ne_nan_in_tuple_struct (H : Heap) (rank : Nat → Nat) (hv : HeapValid H rank)
    (fuel fmask rca rcb a b : Nat) (ha0 : a ≠ 0) (hb0 : b ≠ 0) (sa sb : List Nat)
    (hA : H.objs a = some (.box rca sa)) (hB : H.objs b = some (.box rcb sb))
    (hra : rank a < fuel + 1) (hrb : rank b < fuel + 1)
    (k w : Nat) (hw : sa[k]? = some w) (hf : slotIsF64 fmask k = true)
    (hnan : (unpack64 w).isNaN = true) : s1BoxEqFmask H fuel fmask a b = .ok false := by
  have hz : (a == 0 || b == 0) = false := by simp [ha0, hb0]
  unfold s1BoxEqFmask s1ValEqWithFmask; simp only [hz, Bool.false_eq_true, ↓reduceIte, hA, hB]
  apply eqBoxSlots_nan_false (s1ValEqWithFmask H fuel 0) fmask rca rcb 0 sa sb k w hw (by simpa using hf) hnan
  intro m x y _ hx hy _ hrm1 hrm2; simp only [Nat.zero_add] at hrm1 hrm2
  rcases hv.2 a _ hA m x hx hrm1 with rfl | ⟨cx, hcx, hrx⟩
  · simp [s1ValEqWithFmask_zero_left]
  · rcases hv.2 b _ hB m y hy hrm2 with rfl | ⟨cy, hcy, hry⟩
    · simp [s1ValEqWithFmask_zero_right]
    · exact s1ValEqWithFmask_no_segfault H rank hv fuel 0 x y (Or.inr ⟨cx, hcx⟩) (Or.inr ⟨cy, hcy⟩) (by omega) (by omega)
/-- Theorem 40: `NaN != NaN` propagation in tagged unions (`S1_KIND_PAIR` with `fmask = 2`). -/
theorem nan_ne_nan_in_pair_union (H : Heap) (fuel a b tagA tagB w1a w1b : Nat)
    (ha0 : a ≠ 0) (hb0 : b ≠ 0) (ha hb : Nat) (ta tb : List Nat)
    (hA : H.objs a = some (.pair .none ha ta tagA w1a))
    (hB : H.objs b = some (.pair .none hb tb tagB w1b))
    (hnan : (unpack64 w1a).isNaN = true) : s1BoxEqFmask H fuel 2 a b = .ok false := by
  have hz : (a == 0 || b == 0) = false := by simp [ha0, hb0]
  have hf0 : slotIsF64 2 0 = false := by decide
  have hf1 : slotIsF64 2 1 = true := by decide
  unfold s1BoxEqFmask s1ValEqWithFmask
  simp only [hz, Bool.false_eq_true, ↓reduceIte, hA, hB, eqPairSlots, eqSlotWord, pairW0IsRc,
    hf0, hf1, f64WordEq, ieeeEq_nan_left _ _ hnan]
  cases (tagA == tagB) <;> rfl
/-- Theorem 41: `NaN != NaN` propagates from any NaN-bearing element to `s1ArrEqTyped` (arrays of tuples/structs under `.boxFmask` or nested `f64` arrays under `.arrF64`). -/
theorem nan_ne_nan_propagates_to_arr_of_composites (H : Heap) (fuel : Nat) (mode : EqMode)
    (a b : Nat) (ercA ercB : Bool) (ea eb : List Nat)
    (hA : H.objs a = some (.arr ercA ea)) (hB : H.objs b = some (.arr ercB eb))
    (k x : Nat) (hx : ea[k]? = some x)
    (hnanElem : ∀ y, y ∈ eb → s1ElemEqTyped H fuel mode x y = .ok false)
    (hsafe : ∀ m u v, m < k → ea[m]? = some u → eb[m]? = some v →
      s1ElemEqTyped H fuel mode u v ≠ .segfault) : s1ArrEqTyped H fuel mode a b = .ok false := by
  unfold s1ArrEqTyped; rw [hA, hB]
  have hAux : ∀ (xs ys : List Nat) (idx : Nat), xs[idx]? = some x →
      (∀ y, y ∈ ys → s1ElemEqTyped H fuel mode x y = .ok false) →
      (∀ m u v, m < idx → xs[m]? = some u → ys[m]? = some v →
        s1ElemEqTyped H fuel mode u v ≠ .segfault) →
      eqListBy (s1ElemEqTyped H fuel mode) xs ys = .ok false := by
    intro xs; induction xs with
    | nil => intro _ _ h; simp at h
    | cons u us ih =>
      intro ys idx hget hne hs; cases ys with
      | nil => rfl
      | cons v vs =>
        cases idx with
        | zero =>
          simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
          simp [eqListBy, hne v List.mem_cons_self, outcomeAnd]
        | succ idx' =>
          simp only [List.getElem?_cons_succ] at hget; unfold eqListBy
          have hrest := ih vs idx' hget (fun y hy => hne y (List.mem_cons_of_mem _ hy))
            (fun m p q hm hp hq => hs (m + 1) p q (by omega) hp hq)
          rw [hrest]; have hcur := hs 0 u v (by omega) rfl rfl
          cases hc : s1ElemEqTyped H fuel mode u v with | ok b' => cases b' <;> rfl | segfault => exact False.elim (hcur hc)
  exact hAux ea eb k hx hnanElem hsafe

end ZedVerify.Stage1C49S51TypedBoxEqIeeeZeroNanSound
