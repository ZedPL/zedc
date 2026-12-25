/-
  Wave 53 — Stage 1 CLAUDE_AUDIT C49 & S51 Typed Box-Header Equality,
  Typed IntervalSet Constructors, and Element-Kind Array Contains/Eq Soundness
  (`w53_lean_stage1_c49_s51_typed_val_eq`).

  Formally models and machine-checks:
  1. CLAUDE_AUDIT C49 — Box-header `S1_PAIR_W1_RC` bit discrimination in
     `s1_val_eq` / `s1_val_hash` / `s1_val_cmp` (`zed/selfhost/stage1_driver/rt_shim.c`):
     - Models the legacy pointer sniffer `s1_is_heap_ptr(w)` (`0x10000 <= w < 2^47`
       and `w % 8 == 0`) and proves a parametric family of over `1.75 * 10^13`
       64-bit scalar integers `8 * k` (`k >= 8192`, including `65536`, `100000`)
       that trigger false positives, with explicit counterexamples showing segfaults
       in sniffer-driven `s1_val_eq`, `s1_val_hash`, `s1_val_cmp`, and `s1_iset_from_arr`.
     - Models the 64-bit `S1RcHdr.meta` bit-packing (`kind : 3`, `aux : 12`, `hi48 : 48`)
       and full `PairRcPolicy` (`S1_PAIR_NONE` .. `S1_PAIR_TAG_NOTIN`), proving exact
       bit-packing roundtrips and `s1_pair_w1_is_rc` discrimination laws.
     - Proves progress (zero segfaults on all well-ranked heaps and arbitrary scalars),
       reflexivity, symmetry, transitivity of `typedValEq`, hash congruence
       (`typedValEq = ok true -> typedValHash a = typedValHash b`), total-order
       consistency (`typedValCmp = ok eq <-> typedValEq = ok true`), and antisymmetry
       of `typedValCmp`.
  2. CLAUDE_AUDIT C49 — Typed `IntervalSet` constructors (`intsOnly`, `rangesOnly`,
     `mixedUnion`):
     - Proves typed element decoding eliminates pointer-sniffer segfaults on integer
       arrays containing `65536` or any `8 * k >= 65536`, cleanly decodes direct range
       pairs and `S1_PAIR_W1_RC`/`S1_PAIR_TAG_NZ`-discriminated mixed `Int | Range`
       union wrappers, and preserves exact membership through canonical sorted
       non-adjacent interval normalization.
  3. CLAUDE_AUDIT S51 — Element-kind dispatch in `s1_arr_contains` and `s1_arr_eq`:
     - Models exact IEEE 754 `f64` bit triples `(sign, exp, frac)` and proves
       `-0.0 == +0.0`, `NaN != NaN`, symmetry, non-NaN reflexivity, and transitivity
       of `ieeeEq`, plus counterexamples refuting raw bit equality / `memcmp`.
     - Models 4-way element-kind dispatch (`scalarInt`, `float64`, `strBytes`,
       `composite`) in `arrContains` and `arrEq`, refutes legacy 2-way (`is_str`)
       pointer-identity bugs on composite elements and `memcmp` bugs on `f64` arrays,
       and proves progress, membership characterization, equivalence laws, and
       `arrEq`-congruence of `arrContains`.

  Standalone zero-trust Lean 4.36 proof (zero external imports, core foundations only).
-/

namespace ZedVerify.Stage1C49S51TypedBoxEqContainsSound

/-! ============================================================================
    PART 1: 64-BIT MACHINE WORDS, POINTER SNIFFER & SEGFAULT COUNTEREXAMPLES
    ============================================================================ -/

/-- Minimum canonical user-space address threshold in `s1_is_heap_ptr` (`0x10000`). -/
def HEAP_MIN : Nat := 65536

/-- Upper canonical x86-64 user-space limit in `s1_is_heap_ptr` (`0x0000800000000000 = 2^47`). -/
def HEAP_MAX : Nat := 140737488355328

/-- Outcome of a runtime memory-accessing operation. -/
inductive EvalResult (α : Type) where
  | ok (val : α)
  | segfault
deriving DecidableEq, Repr

/-- Ordering result for `s1_val_cmp` (`-1`, `0`, `+1`). -/
inductive CmpOrd where
  | lt
  | eq
  | gt
deriving DecidableEq, Repr

def CmpOrd.flip : CmpOrd → CmpOrd
  | .lt => .gt
  | .eq => .eq
  | .gt => .lt

theorem CmpOrd.flip_flip (c : CmpOrd) : c.flip.flip = c := by
  cases c <;> rfl

theorem CmpOrd.flip_eq_iff (c : CmpOrd) : c.flip = .eq ↔ c = .eq := by
  cases c <;> simp [CmpOrd.flip]

/-- Total order on unsigned machine words (`Nat`). -/
def cmpNat (a b : Nat) : CmpOrd :=
  if a < b then .lt else if b < a then .gt else .eq

theorem cmpNat_refl (a : Nat) : cmpNat a a = .eq := by
  simp [cmpNat]

theorem cmpNat_eq_iff (a b : Nat) : cmpNat a b = .eq ↔ a = b := by
  unfold cmpNat
  split
  · rename_i hlt
    constructor
    · intro h; cases h
    · intro heq; omega
  · split
    · rename_i h1 h2
      constructor
      · intro h; cases h
      · intro heq; omega
    · rename_i h1 h2
      constructor
      · intro _; omega
      · intro _; rfl

theorem cmpNat_antisymm (a b : Nat) : cmpNat b a = (cmpNat a b).flip := by
  unfold cmpNat
  by_cases h1 : a < b
  · have h2 : ¬ (b < a) := by omega
    simp [h1, h2, CmpOrd.flip]
  · by_cases h2 : b < a
    · simp [h1, h2, CmpOrd.flip]
    · simp [h1, h2, CmpOrd.flip]

/-- Legacy pointer sniffer `s1_is_heap_ptr(w)` from `rt_shim.c`:
    checks `0x10000 <= w < 2^47` and `w % 8 == 0`. -/
def sniffIsHeapPtr (w : Nat) : Bool :=
  decide (HEAP_MIN ≤ w) && decide (w < HEAP_MAX) && decide (w % 8 = 0)

/-- Counterexample 1: exact boundary integer `65536` (`0x10000`) is misclassified as a heap pointer. -/
theorem sniff_false_positive_65536 : sniffIsHeapPtr 65536 = true := by
  decide

/-- Counterexample 2: ordinary integer `100000` is misclassified as a heap pointer. -/
theorem sniff_false_positive_100000 : sniffIsHeapPtr 100000 = true := by
  decide

/-- Parametric family of over `1.75 * 10^13` 64-bit scalar integers misclassified as heap pointers. -/
theorem sniff_false_positive_family (k : Nat) (hlo : 8192 ≤ k) (hhi : k < 17592186044416) :
    sniffIsHeapPtr (8 * k) = true := by
  unfold sniffIsHeapPtr HEAP_MIN HEAP_MAX
  have h1 : 65536 ≤ 8 * k := by omega
  have h2 : 8 * k < 140737488355328 := by omega
  have h3 : (8 * k) % 8 = 0 := by omega
  simp [h1, h2, h3]

/-! ============================================================================
    PART 2: BOX HEADER BIT-PACKING & `S1_PAIR_W1_RC` POLICY DISCRIMINATION
    ============================================================================ -/

/-- 3-bit heap object kind (`S1_KIND_*` in `rt_shim.c`). -/
inductive ObjKind where
  | str      -- 0
  | arr      -- 1
  | arrLeaf  -- 2
  | arrInner -- 3
  | mapNode  -- 4
  | box      -- 5
  | pair     -- 6
  | boxBig   -- 7
deriving DecidableEq, Repr

def ObjKind.toNat : ObjKind → Nat
  | .str      => 0
  | .arr      => 1
  | .arrLeaf  => 2
  | .arrInner => 3
  | .mapNode  => 4
  | .box      => 5
  | .pair     => 6
  | .boxBig   => 7

def ObjKind.fromNat (n : Nat) : ObjKind :=
  match n % 8 with
  | 0 => .str
  | 1 => .arr
  | 2 => .arrLeaf
  | 3 => .arrInner
  | 4 => .mapNode
  | 5 => .box
  | 6 => .pair
  | _ => .boxBig

theorem ObjKind.fromNat_toNat (k : ObjKind) : ObjKind.fromNat k.toNat = k := by
  cases k <;> rfl

theorem ObjKind.toNat_lt_8 (k : ObjKind) : k.toNat < 8 := by
  cases k <;> decide

/-- Exact `S1_PAIR_*` RC policy modes stored in `aux12` of an `S1_KIND_PAIR` header. -/
inductive PairRcPolicy where
  | pairNone     -- 0: neither w0 nor w1 is RC
  | pairW0Rc     -- 1: w0 is RC, w1 is scalar
  | pairW1Rc     -- 2: w0 is scalar, w1 is RC
  | pairBothRc   -- 3: both w0 and w1 are RC
  | pairTagZero  -- 4: w1 is RC iff w0 == 0
  | pairTagNz    -- 5: w1 is RC iff w0 != 0
  | pairTagEq    -- 6: w1 is RC iff w0 == hi48
  | pairTagIn    -- 7: w1 is RC iff w0 in rodata tag list
  | pairTagNotIn -- 8: w1 is RC iff w0 not in rodata tag list
deriving DecidableEq, Repr

def PairRcPolicy.toNat : PairRcPolicy → Nat
  | .pairNone     => 0
  | .pairW0Rc     => 1
  | .pairW1Rc     => 2
  | .pairBothRc   => 3
  | .pairTagZero  => 4
  | .pairTagNz    => 5
  | .pairTagEq    => 6
  | .pairTagIn    => 7
  | .pairTagNotIn => 8

theorem PairRcPolicy.toNat_lt_4096 (p : PairRcPolicy) : p.toNat < 4096 := by
  cases p <;> decide

/-- Exact `s1_meta_pack(kind, aux12, hi48)` layout from `rt_shim.c`:
    bits `[0..2]` = `kind`, bits `[3..14]` = `aux12`, bits `[16..63]` = `hi48`. -/
def metaPack (kind aux12 hi48 : Nat) : Nat :=
  (kind % 8) + ((aux12 % 4096) * 8) + (hi48 * 65536)

def hdrKind (m : Nat) : Nat := m % 8
def hdrAux (m : Nat) : Nat := (m / 8) % 4096
def hdrHi48 (m : Nat) : Nat := m / 65536

theorem hdrKind_metaPack (kind aux12 hi48 : Nat) :
    hdrKind (metaPack kind aux12 hi48) = kind % 8 := by
  unfold hdrKind metaPack
  omega

theorem hdrAux_metaPack (kind aux12 hi48 : Nat) :
    hdrAux (metaPack kind aux12 hi48) = aux12 % 4096 := by
  unfold hdrAux metaPack
  omega

theorem hdrHi48_metaPack (kind aux12 hi48 : Nat) :
    hdrHi48 (metaPack kind aux12 hi48) = hi48 := by
  unfold hdrHi48 metaPack
  have h1 : kind % 8 < 8 := Nat.mod_lt _ (by decide)
  have h2 : aux12 % 4096 < 4096 := Nat.mod_lt _ (by decide)
  omega

/-- Exact `w0` RC predicate for `S1_KIND_PAIR`. -/
def pairW0IsRc (aux : PairRcPolicy) : Bool :=
  match aux with
  | .pairW0Rc | .pairBothRc => true
  | _ => false

/-- Exact `s1_pair_w1_is_rc` predicate from `rt_shim.c` lines 778–788. -/
def pairW1IsRc (aux : PairRcPolicy) (tagList : List Nat) (hi48 : Nat) (w0 : Nat) : Bool :=
  match aux with
  | .pairNone     => false
  | .pairW0Rc     => false
  | .pairW1Rc     => true
  | .pairBothRc   => true
  | .pairTagZero  => decide (w0 = 0)
  | .pairTagNz    => decide (w0 ≠ 0)
  | .pairTagEq    => decide (w0 = hi48)
  | .pairTagIn    => tagList.contains w0
  | .pairTagNotIn => !(tagList.contains w0)

theorem pairW1IsRc_pairNone (tl : List Nat) (hi w0 : Nat) :
    pairW1IsRc .pairNone tl hi w0 = false := rfl

theorem pairW1IsRc_pairW1Rc (tl : List Nat) (hi w0 : Nat) :
    pairW1IsRc .pairW1Rc tl hi w0 = true := rfl

theorem pairW1IsRc_pairBothRc (tl : List Nat) (hi w0 : Nat) :
    pairW1IsRc .pairBothRc tl hi w0 = true := rfl

theorem pairW1IsRc_tagZero_iff (tl : List Nat) (hi w0 : Nat) :
    pairW1IsRc .pairTagZero tl hi w0 = true ↔ w0 = 0 := by
  simp [pairW1IsRc]

theorem pairW1IsRc_tagNz_iff (tl : List Nat) (hi w0 : Nat) :
    pairW1IsRc .pairTagNz tl hi w0 = true ↔ w0 ≠ 0 := by
  simp [pairW1IsRc]

theorem pairW1IsRc_tagEq_iff (tl : List Nat) (hi w0 : Nat) :
    pairW1IsRc .pairTagEq tl hi w0 = true ↔ w0 = hi := by
  simp [pairW1IsRc]

theorem pairW1IsRc_tagNotIn_complement (tl : List Nat) (hi w0 : Nat) :
    pairW1IsRc .pairTagNotIn tl hi w0 = !(pairW1IsRc .pairTagIn tl hi w0) := rfl

/-- Compact 2-bit encoding of `(w0Rc, w1Rc)` for canonical pair ordering and hashing. -/
def pairRcTag (w0Rc w1Rc : Bool) : Nat :=
  (if w0Rc then 1 else 0) + (if w1Rc then 2 else 0)

theorem pairRcTag_inj {a1 a2 b1 b2 : Bool}
    (h : pairRcTag a1 a2 = pairRcTag b1 b2) : a1 = b1 ∧ a2 = b2 := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp [pairRcTag] at h ⊢

theorem pairRcTag_eq_iff (a1 a2 b1 b2 : Bool) :
    pairRcTag a1 a2 = pairRcTag b1 b2 ↔ (a1 = b1 ∧ a2 = b2) := by
  constructor
  · exact pairRcTag_inj
  · rintro ⟨rfl, rfl⟩; rfl

/-! ============================================================================
    PART 3: TYPED HEAP MODEL, ACYCLIC RANKING & LEGACY SNIFFER SEGFAULTS
    ============================================================================ -/

/-- Heap-allocated objects modeled with their Perceus RC header metadata. -/
inductive HeapObj where
  | strObj  (bytes : List Nat)
  | pairObj (aux : PairRcPolicy) (hi48 : Nat) (tagList : List Nat) (w0 w1 : Nat)
  | boxObj  (ptrMask : List Bool) (words : List Nat)
  | arrObj  (elemRc : Bool) (elems : List Nat)
deriving DecidableEq, Repr

def HeapObj.kind : HeapObj → ObjKind
  | .strObj _          => .str
  | .pairObj _ _ _ _ _ => .pair
  | .boxObj _ _        => .box
  | .arrObj _ _        => .arr

/-- Abstract heap mapping addresses to allocated `HeapObj` payloads. -/
abbrev Heap := Nat → Option HeapObj

/-- Empty heap (no allocated objects). -/
def emptyHeap : Heap := fun _ => none

/-- Deterministic 64-bit mixing hash model (pure arithmetic, matches `s1_mix_u64` role). -/
def mixWord (x : Nat) : Nat :=
  ((x * 11400714819323198485) + 1442695040888963407) % 18446744073709551616

def mixPair (a b : Nat) : Nat :=
  mixWord (a + mixWord b + 1315423911)

/-- Legacy sniffer-driven `s1_val_eq` step: dereferences any word passing `sniffIsHeapPtr`. -/
def legacySnifferValEq (h : Heap) (a b : Nat) : EvalResult Bool :=
  if a = b then .ok true
  else
    let ah := sniffIsHeapPtr a
    let bh := sniffIsHeapPtr b
    if !ah || !bh then .ok false
    else
      match h a, h b with
      | some _, some _ => .ok false
      | _, _ => .segfault

/-- Legacy sniffer-driven `s1_val_hash` step: dereferences any word passing `sniffIsHeapPtr`. -/
def legacySnifferValHash (h : Heap) (v : Nat) : EvalResult Nat :=
  if !sniffIsHeapPtr v then .ok (mixWord v)
  else
    match h v with
    | some _ => .ok 1
    | none   => .segfault

/-- Legacy sniffer-driven `s1_val_cmp` step: dereferences any word passing `sniffIsHeapPtr`. -/
def legacySnifferValCmp (h : Heap) (a b : Nat) : EvalResult CmpOrd :=
  if a = b then .ok .eq
  else
    let ah := sniffIsHeapPtr a
    let bh := sniffIsHeapPtr b
    if !ah && !bh then .ok (cmpNat a b)
    else if !ah || !bh then .ok (if ah then .gt else .lt)
    else
      match h a, h b with
      | some _, some _ => .ok .eq
      | _, _ => .segfault

/-- Counterexample 3 (C49): legacy sniffer `s1_val_eq` segfaults comparing scalar `65536` and `65544`. -/
theorem legacy_sniffer_val_eq_segfault :
    legacySnifferValEq emptyHeap 65536 65544 = .segfault := by
  decide

/-- Counterexample 4 (C49): legacy sniffer `s1_val_hash` segfaults hashing scalar `65536`. -/
theorem legacy_sniffer_val_hash_segfault :
    legacySnifferValHash emptyHeap 65536 = .segfault := by
  decide

/-- Counterexample 5 (C49): legacy sniffer `s1_val_cmp` segfaults comparing scalar `65536` and `100000`. -/
theorem legacy_sniffer_val_cmp_segfault :
    legacySnifferValCmp emptyHeap 65536 100000 = .segfault := by
  decide

/-- Well-typedness of a word `(isRc, w)` at rank bound `< bound` under heap `h` and ranking `rank`. -/
def WordWf (h : Heap) (rank : Nat → Nat) (bound : Nat) (isRc : Bool) (w : Nat) : Prop :=
  isRc = true → (∃ obj, h w = some obj) ∧ rank w < bound

/-- Well-typedness of all box slots with respect to `ptrMask`. -/
def BoxSlotsWf (h : Heap) (rank : Nat → Nat) (bound : Nat) :
    List Bool → List Nat → Prop
  | [], [] => True
  | m :: ms, w :: ws => WordWf h rank bound m w ∧ BoxSlotsWf h rank bound ms ws
  | _, _ => False

/-- Well-typedness of all array elements with respect to `elemRc`. -/
def ArrElemsWf (h : Heap) (rank : Nat → Nat) (bound : Nat) (elemRc : Bool) :
    List Nat → Prop
  | [] => True
  | w :: ws => WordWf h rank bound elemRc w ∧ ArrElemsWf h rank bound elemRc ws

/-- Structural object well-formedness: every header-indicated RC child is a mapped pointer
    with strictly smaller rank, while every non-RC slot may hold ANY arbitrary 64-bit word. -/
def ObjWf (h : Heap) (rank : Nat → Nat) (bound : Nat) : HeapObj → Prop
  | .strObj _ => True
  | .pairObj aux hi48 tl w0 w1 =>
      WordWf h rank bound (pairW0IsRc aux) w0 ∧
      WordWf h rank bound (pairW1IsRc aux tl hi48 w0) w1
  | .boxObj mask words => BoxSlotsWf h rank bound mask words
  | .arrObj elemRc elems => ArrElemsWf h rank bound elemRc elems

/-- Global acyclic ranked heap invariant: every mapped object respects its header RC bits. -/
def HeapRanked (h : Heap) (rank : Nat → Nat) : Prop :=
  ∀ addr obj, h addr = some obj → ObjWf h rank (rank addr) obj

theorem wordWf_scalar (h : Heap) (rank : Nat → Nat) (bound w : Nat) :
    WordWf h rank bound false w := by
  intro hrc
  cases hrc

theorem wordWf_mono (h : Heap) (rank : Nat → Nat) {b1 b2 : Nat} (hle : b1 ≤ b2)
    (isRc : Bool) (w : Nat) (hw : WordWf h rank b1 isRc w) :
    WordWf h rank b2 isRc w := by
  intro hrc
  have ⟨hex, hlt⟩ := hw hrc
  exact ⟨hex, Nat.lt_of_lt_of_le hlt hle⟩

/-! ============================================================================
    PART 4: HEADER-DRIVEN `typedValEq`, `typedValHash`, `typedValCmp` (C49)
    ============================================================================ -/

/-- Exact list comparison for UTF-8 byte payloads (`S1_KIND_STR`). -/
def cmpNatList : List Nat → List Nat → CmpOrd
  | [], [] => .eq
  | [], _ :: _ => .lt
  | _ :: _, [] => .gt
  | a :: as, b :: bs =>
      match cmpNat a b with
      | .eq => cmpNatList as bs
      | ord => ord

theorem cmpNatList_refl (xs : List Nat) : cmpNatList xs xs = .eq := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [cmpNatList, cmpNat_refl, ih]

theorem cmpNatList_antisymm (xs ys : List Nat) :
    cmpNatList ys xs = (cmpNatList xs ys).flip := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          simp only [cmpNatList]
          rw [cmpNat_antisymm x y]
          cases cmpNat x y
          · rfl
          · simp [CmpOrd.flip, ih ys]
          · rfl

theorem cmpNatList_eq_iff (xs ys : List Nat) : cmpNatList xs ys = .eq ↔ xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp [cmpNatList]
  | cons x xs ih =>
      cases ys with
      | nil => simp [cmpNatList]
      | cons y ys =>
          simp only [cmpNatList]
          cases h : cmpNat x y
          · have hne : x ≠ y := by
              intro heq; rw [heq, cmpNat_refl] at h; cases h
            simp [hne]
          · have heq : x = y := (cmpNat_eq_iff x y).mp h
            subst heq
            simp [ih ys]
          · have hne : x ≠ y := by
              intro heq; rw [heq, cmpNat_refl] at h; cases h
            simp [hne]

/-- Hash of a byte sequence (pure deterministic fold). -/
def hashNatList (acc : Nat) : List Nat → Nat
  | [] => acc
  | b :: bs => hashNatList (mixPair acc b) bs

/-- Helper: mapping `Bool -> Nat` is injective. -/
theorem bool_map_nat_inj {xs ys : List Bool}
    (h : xs.map (fun b => if b then 1 else 0) = ys.map (fun b => if b then 1 else 0)) :
    xs = ys := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp at h
  | cons x xs ih =>
      cases ys with
      | nil => simp at h
      | cons y ys =>
          simp only [List.map_cons, List.cons.injEq] at h
          have hxy : x = y := by
            cases x <;> cases y <;> simp at h ⊢
          rw [hxy, ih h.2]

/-- Standalone structural combinators for box slots and array elements. -/
def eqBoxSlots (step : Bool → Nat → Nat → EvalResult Bool) :
    List Bool → List Nat → List Nat → EvalResult Bool
  | [], [], [] => .ok true
  | m :: ms, x :: xs, y :: ys =>
      match step m x y with
      | .segfault => .segfault
      | .ok false => .ok false
      | .ok true  => eqBoxSlots step ms xs ys
  | _, _, _ => .ok false

def eqArrElems (step : Nat → Nat → EvalResult Bool) :
    List Nat → List Nat → EvalResult Bool
  | [], [] => .ok true
  | x :: xs, y :: ys =>
      match step x y with
      | .segfault => .segfault
      | .ok false => .ok false
      | .ok true  => eqArrElems step xs ys
  | _, _ => .ok false

def hashBoxSlots (step : Bool → Nat → EvalResult Nat) (acc : Nat) :
    List Bool → List Nat → EvalResult Nat
  | [], [] => .ok acc
  | m :: ms, x :: xs =>
      match step m x with
      | .segfault => .segfault
      | .ok hx => hashBoxSlots step (mixPair acc hx) ms xs
  | _, _ => .ok acc

def hashArrElems (step : Nat → EvalResult Nat) (acc : Nat) :
    List Nat → EvalResult Nat
  | [] => .ok acc
  | x :: xs =>
      match step x with
      | .segfault => .segfault
      | .ok hx => hashArrElems step (mixPair acc hx) xs

def cmpBoxSlots (step : Bool → Nat → Nat → EvalResult CmpOrd) :
    List Bool → List Nat → List Nat → EvalResult CmpOrd
  | [], [], [] => .ok .eq
  | m :: ms, x :: xs, y :: ys =>
      match step m x y with
      | .segfault => .segfault
      | .ok .lt => .ok .lt
      | .ok .gt => .ok .gt
      | .ok .eq => cmpBoxSlots step ms xs ys
  | _, [], _ :: _ => .ok .lt
  | _, _ :: _, [] => .ok .gt
  | _, _, _ => .ok .eq

def cmpArrElems (step : Nat → Nat → EvalResult CmpOrd) :
    List Nat → List Nat → EvalResult CmpOrd
  | [], [] => .ok .eq
  | [], _ :: _ => .ok .lt
  | _ :: _, [] => .ok .gt
  | x :: xs, y :: ys =>
      match step x y with
      | .segfault => .segfault
      | .ok .lt => .ok .lt
      | .ok .gt => .ok .gt
      | .ok .eq => cmpArrElems step xs ys

/-- Header-driven deep value equality (`s1_val_eq` model):
    - When `isRc = false`, NEVER touches the heap; compares raw scalar words directly.
    - When `isRc = true`, dereferences `a` and `b` and uses header RC bits
      (`pairW0IsRc`, `pairW1IsRc`, `ptrMask`, `elemRc`) for every child slot. -/
def typedValEq (h : Heap) : Nat → Bool → Nat → Nat → EvalResult Bool
  | _, false, a, b => .ok (decide (a = b))
  | 0, true, _, _ => .segfault
  | fuel + 1, true, a, b =>
      match h a, h b with
      | some objA, some objB =>
          match objA, objB with
          | .strObj bsA, .strObj bsB => .ok (decide (bsA = bsB))
          | .pairObj auxA hiA tlA wa0 wa1, .pairObj auxB hiB tlB wb0 wb1 =>
              let w0RcA := pairW0IsRc auxA
              let w0RcB := pairW0IsRc auxB
              let w1RcA := pairW1IsRc auxA tlA hiA wa0
              let w1RcB := pairW1IsRc auxB tlB hiB wb0
              if pairRcTag w0RcA w1RcA = pairRcTag w0RcB w1RcB then
                match typedValEq h fuel w0RcA wa0 wb0 with
                | .segfault => .segfault
                | .ok false => .ok false
                | .ok true  => typedValEq h fuel w1RcA wa1 wb1
              else .ok false
          | .boxObj mA wsA, .boxObj mB wsB =>
              if mA = mB then eqBoxSlots (typedValEq h fuel) mA wsA wsB
              else .ok false
          | .arrObj rcA esA, .arrObj rcB esB =>
              if rcA = rcB then eqArrElems (typedValEq h fuel rcA) esA esB
              else .ok false
          | _, _ => .ok false
      | _, _ => .segfault

/-- Header-driven deep value hash (`s1_val_hash_depth` model). -/
def typedValHash (h : Heap) : Nat → Bool → Nat → EvalResult Nat
  | _, false, v => .ok (mixWord v)
  | 0, true, _ => .segfault
  | fuel + 1, true, v =>
      match h v with
      | none => .segfault
      | some (.strObj bs) => .ok (hashNatList (mixWord 101) bs)
      | some (.pairObj aux hi tl w0 w1) =>
          let w0Rc := pairW0IsRc aux
          let w1Rc := pairW1IsRc aux tl hi w0
          let tag := pairRcTag w0Rc w1Rc
          match typedValHash h fuel w0Rc w0 with
          | .segfault => .segfault
          | .ok h0 =>
              match typedValHash h fuel w1Rc w1 with
              | .segfault => .segfault
              | .ok h1 => .ok (mixPair (mixWord (202 + tag)) (mixPair h0 h1))
      | some (.boxObj mask ws) =>
          let mHash := hashNatList (mixWord 303) (mask.map fun b => if b then 1 else 0)
          hashBoxSlots (typedValHash h fuel) mHash mask ws
      | some (.arrObj rc es) =>
          let base := mixWord (404 + if rc then 1 else 0)
          hashArrElems (typedValHash h fuel rc) base es

/-- Header-driven deep total-order comparison (`s1_val_cmp` model). -/
def typedValCmp (h : Heap) : Nat → Bool → Nat → Nat → EvalResult CmpOrd
  | _, false, a, b => .ok (cmpNat a b)
  | 0, true, _, _ => .segfault
  | fuel + 1, true, a, b =>
      match h a, h b with
      | some objA, some objB =>
          match objA, objB with
          | .strObj bsA, .strObj bsB => .ok (cmpNatList bsA bsB)
          | .pairObj auxA hiA tlA wa0 wa1, .pairObj auxB hiB tlB wb0 wb1 =>
              let w0RcA := pairW0IsRc auxA
              let w0RcB := pairW0IsRc auxB
              let w1RcA := pairW1IsRc auxA tlA hiA wa0
              let w1RcB := pairW1IsRc auxB tlB hiB wb0
              match cmpNat (pairRcTag w0RcA w1RcA) (pairRcTag w0RcB w1RcB) with
              | .lt => .ok .lt
              | .gt => .ok .gt
              | .eq =>
                  match typedValCmp h fuel w0RcA wa0 wb0 with
                  | .segfault => .segfault
                  | .ok .lt => .ok .lt
                  | .ok .gt => .ok .gt
                  | .ok .eq => typedValCmp h fuel w1RcA wa1 wb1
          | .boxObj mA wsA, .boxObj mB wsB =>
              match cmpNatList (mA.map fun b => if b then 1 else 0)
                               (mB.map fun b => if b then 1 else 0) with
              | .lt => .ok .lt
              | .gt => .ok .gt
              | .eq => cmpBoxSlots (typedValCmp h fuel) mA wsA wsB
          | .arrObj rcA esA, .arrObj rcB esB =>
              match cmpNat (if rcA then 1 else 0) (if rcB then 1 else 0) with
              | .lt => .ok .lt
              | .gt => .ok .gt
              | .eq => cmpArrElems (typedValCmp h fuel rcA) esA esB
          | objA, objB => .ok (cmpNat objA.kind.toNat objB.kind.toNat)
      | _, _ => .segfault

/-- Scalar safety 1: `typedValEq` with `isRc = false` NEVER segfaults on any 64-bit integer. -/
theorem typedValEq_scalar_no_segfault (h : Heap) (fuel a b : Nat) :
    typedValEq h fuel false a b = .ok (decide (a = b)) := by
  cases fuel <;> rfl

/-- Scalar safety 2: `typedValHash` with `isRc = false` NEVER segfaults on any 64-bit integer. -/
theorem typedValHash_scalar_no_segfault (h : Heap) (fuel v : Nat) :
    typedValHash h fuel false v = .ok (mixWord v) := by
  cases fuel <;> rfl

/-- Scalar safety 3: `typedValCmp` with `isRc = false` NEVER segfaults on any 64-bit integer. -/
theorem typedValCmp_scalar_no_segfault (h : Heap) (fuel a b : Nat) :
    typedValCmp h fuel false a b = .ok (cmpNat a b) := by
  cases fuel <;> rfl

/-- Concrete C49 witness: `typedValEq` on unmapped `65536` vs `65544` succeeds with `false` (no segfault). -/
theorem typedValEq_65536_safe :
    typedValEq emptyHeap 4 false 65536 65544 = .ok false := rfl

/-- Concrete C49 witness: `typedValHash` on unmapped `65536` succeeds without segfault. -/
theorem typedValHash_65536_safe :
    typedValHash emptyHeap 4 false 65536 = .ok (mixWord 65536) := rfl

/-- Concrete C49 witness: `typedValCmp` on unmapped `65536` vs `100000` returns `.ok .lt`. -/
theorem typedValCmp_65536_100000_safe :
    typedValCmp emptyHeap 4 false 65536 100000 = .ok .lt := by
  decide

/-- Progress (Zero Segfaults) for `typedValEq` on any ranked heap. -/
theorem typedValEq_progress (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank) :
    ∀ fuel isRc a b,
      WordWf h rank fuel isRc a →
      WordWf h rank fuel isRc b →
      ∃ r, typedValEq h fuel isRc a b = .ok r := by
  intro fuel
  induction fuel with
  | zero =>
      intro isRc a b ha _
      cases isRc with
      | false => exact ⟨decide (a = b), rfl⟩
      | true => have ⟨_, hlt⟩ := ha rfl; omega
  | succ f ih =>
      intro isRc a b ha hb
      cases isRc with
      | false => exact ⟨decide (a = b), rfl⟩
      | true =>
          have ⟨⟨objA, hA⟩, hltA⟩ := ha rfl
          have ⟨⟨objB, hB⟩, hltB⟩ := hb rfl
          have wfA := hr a objA hA
          have wfB := hr b objB hB
          have hleA : rank a ≤ f := Nat.le_of_lt_succ hltA
          have hleB : rank b ≤ f := Nat.le_of_lt_succ hltB
          simp only [typedValEq, hA, hB]
          cases objA with
          | strObj bsA =>
              cases objB with
              | strObj bsB => exact ⟨decide (bsA = bsB), rfl⟩
              | pairObj _ _ _ _ _ => exact ⟨false, rfl⟩
              | boxObj _ _ => exact ⟨false, rfl⟩
              | arrObj _ _ => exact ⟨false, rfl⟩
          | pairObj auxA hiA tlA wa0 wa1 =>
              cases objB with
              | strObj _ => exact ⟨false, rfl⟩
              | boxObj _ _ => exact ⟨false, rfl⟩
              | arrObj _ _ => exact ⟨false, rfl⟩
              | pairObj auxB hiB tlB wb0 wb1 =>
                  dsimp only
                  by_cases htag :
                      pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0) =
                      pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0)
                  · simp only [htag, ↓reduceIte]
                    have ⟨hw0eq, hw1eq⟩ := pairRcTag_inj htag
                    have ⟨wfa0, wfa1⟩ := wfA
                    have ⟨wfb0, wfb1⟩ := wfB
                    have wfb0' := wordWf_mono h rank hleB _ _ wfb0
                    rw [← hw0eq] at wfb0'
                    have ⟨r0, hr0⟩ := ih (pairW0IsRc auxA) wa0 wb0
                      (wordWf_mono h rank hleA _ _ wfa0) wfb0'
                    rw [hr0]
                    cases r0 with
                    | false => exact ⟨false, rfl⟩
                    | true =>
                        have wfb1' := wordWf_mono h rank hleB _ _ wfb1
                        rw [← hw1eq] at wfb1'
                        exact ih (pairW1IsRc auxA tlA hiA wa0) wa1 wb1
                          (wordWf_mono h rank hleA _ _ wfa1) wfb1'
                  · simp [htag]
          | boxObj mA wsA =>
              cases objB with
              | strObj _ => exact ⟨false, rfl⟩
              | pairObj _ _ _ _ _ => exact ⟨false, rfl⟩
              | arrObj _ _ => exact ⟨false, rfl⟩
              | boxObj mB wsB =>
                  dsimp only
                  by_cases hm : mA = mB
                  · subst hm
                    simp only [↓reduceIte]
                    have aux : ∀ ms xs ys,
                        BoxSlotsWf h rank (rank a) ms xs →
                        BoxSlotsWf h rank (rank b) ms ys →
                        ∃ r, eqBoxSlots (typedValEq h f) ms xs ys = .ok r := by
                      intro ms
                      induction ms with
                      | nil =>
                          intro xs ys hxs hys
                          cases xs <;> cases ys <;> simp [BoxSlotsWf] at hxs hys
                          exact ⟨true, rfl⟩
                      | cons m ms ihms =>
                          intro xs ys hxs hys
                          cases xs with
                          | nil => simp [BoxSlotsWf] at hxs
                          | cons x xs =>
                              cases ys with
                              | nil => simp [BoxSlotsWf] at hys
                              | cons y ys =>
                                  have ⟨hx, hxs'⟩ := hxs
                                  have ⟨hy, hys'⟩ := hys
                                  have ⟨r0, hr0⟩ := ih m x y
                                    (wordWf_mono h rank hleA m x hx)
                                    (wordWf_mono h rank hleB m y hy)
                                  simp only [eqBoxSlots, hr0]
                                  cases r0 with
                                  | false => exact ⟨false, rfl⟩
                                  | true => exact ihms xs ys hxs' hys'
                    exact aux mA wsA wsB wfA wfB
                  · simp [hm]
          | arrObj rcA esA =>
              cases objB with
              | strObj _ => exact ⟨false, rfl⟩
              | pairObj _ _ _ _ _ => exact ⟨false, rfl⟩
              | boxObj _ _ => exact ⟨false, rfl⟩
              | arrObj rcB esB =>
                  dsimp only
                  by_cases hrc : rcA = rcB
                  · subst hrc
                    simp only [↓reduceIte]
                    have aux : ∀ xs ys,
                        ArrElemsWf h rank (rank a) rcA xs →
                        ArrElemsWf h rank (rank b) rcA ys →
                        ∃ r, eqArrElems (typedValEq h f rcA) xs ys = .ok r := by
                      intro xs
                      induction xs with
                      | nil =>
                          intro ys _ _
                          cases ys with
                          | nil => exact ⟨true, rfl⟩
                          | cons _ _ => exact ⟨false, rfl⟩
                      | cons x xs ihxs =>
                          intro ys hxs hys
                          cases ys with
                          | nil => exact ⟨false, rfl⟩
                          | cons y ys =>
                              have ⟨hx, hxs'⟩ := hxs
                              have ⟨hy, hys'⟩ := hys
                              have ⟨r0, hr0⟩ := ih rcA x y
                                (wordWf_mono h rank hleA rcA x hx)
                                (wordWf_mono h rank hleB rcA y hy)
                              simp only [eqArrElems, hr0]
                              cases r0 with
                              | false => exact ⟨false, rfl⟩
                              | true => exact ihxs ys hxs' hys'
                    exact aux esA esB wfA wfB
                  · simp [hrc]

/-- Progress (Zero Segfaults) for `typedValHash` on any ranked heap. -/
theorem typedValHash_progress (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank) :
    ∀ fuel isRc v,
      WordWf h rank fuel isRc v →
      ∃ hv, typedValHash h fuel isRc v = .ok hv := by
  intro fuel
  induction fuel with
  | zero =>
      intro isRc v hv
      cases isRc with
      | false => exact ⟨mixWord v, rfl⟩
      | true => have ⟨_, hlt⟩ := hv rfl; omega
  | succ f ih =>
      intro isRc v hv
      cases isRc with
      | false => exact ⟨mixWord v, rfl⟩
      | true =>
          have ⟨⟨obj, hV⟩, hlt⟩ := hv rfl
          have wf := hr v obj hV
          have hle : rank v ≤ f := Nat.le_of_lt_succ hlt
          simp only [typedValHash, hV]
          cases obj with
          | strObj bs => exact ⟨hashNatList (mixWord 101) bs, rfl⟩
          | pairObj aux hi tl w0 w1 =>
              have ⟨wf0, wf1⟩ := wf
              have ⟨h0, hh0⟩ := ih (pairW0IsRc aux) w0 (wordWf_mono h rank hle _ _ wf0)
              have ⟨h1, hh1⟩ := ih (pairW1IsRc aux tl hi w0) w1 (wordWf_mono h rank hle _ _ wf1)
              simp only [hh0, hh1]
              exact ⟨_, rfl⟩
          | boxObj mask ws =>
              have aux : ∀ acc ms xs,
                  BoxSlotsWf h rank (rank v) ms xs →
                  ∃ r, hashBoxSlots (typedValHash h f) acc ms xs = .ok r := by
                intro acc ms
                induction ms generalizing acc with
                | nil =>
                    intro xs hxs
                    cases xs <;> simp [BoxSlotsWf] at hxs
                    exact ⟨acc, rfl⟩
                | cons m ms ihms =>
                    intro xs hxs
                    cases xs with
                    | nil => simp [BoxSlotsWf] at hxs
                    | cons x xs =>
                        have ⟨hx, hxs'⟩ := hxs
                        have ⟨hxVal, hhx⟩ := ih m x (wordWf_mono h rank hle m x hx)
                        simp only [hashBoxSlots, hhx]
                        exact ihms (mixPair acc hxVal) xs hxs'
              exact aux _ mask ws wf
          | arrObj rc es =>
              have aux : ∀ acc xs,
                  ArrElemsWf h rank (rank v) rc xs →
                  ∃ r, hashArrElems (typedValHash h f rc) acc xs = .ok r := by
                intro acc xs
                induction xs generalizing acc with
                | nil => intro _; exact ⟨acc, rfl⟩
                | cons x xs ihxs =>
                    intro hxs
                    have ⟨hx, hxs'⟩ := hxs
                    have ⟨hxVal, hhx⟩ := ih rc x (wordWf_mono h rank hle rc x hx)
                    simp only [hashArrElems, hhx]
                    exact ihxs (mixPair acc hxVal) hxs'
              exact aux _ es wf

/-- Progress (Zero Segfaults) for `typedValCmp` on any ranked heap. -/
theorem typedValCmp_progress (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank) :
    ∀ fuel isRc a b,
      WordWf h rank fuel isRc a →
      WordWf h rank fuel isRc b →
      ∃ ord, typedValCmp h fuel isRc a b = .ok ord := by
  intro fuel
  induction fuel with
  | zero =>
      intro isRc a b ha _
      cases isRc with
      | false => exact ⟨cmpNat a b, rfl⟩
      | true => have ⟨_, hlt⟩ := ha rfl; omega
  | succ f ih =>
      intro isRc a b ha hb
      cases isRc with
      | false => exact ⟨cmpNat a b, rfl⟩
      | true =>
          have ⟨⟨objA, hA⟩, hltA⟩ := ha rfl
          have ⟨⟨objB, hB⟩, hltB⟩ := hb rfl
          have wfA := hr a objA hA
          have wfB := hr b objB hB
          have hleA : rank a ≤ f := Nat.le_of_lt_succ hltA
          have hleB : rank b ≤ f := Nat.le_of_lt_succ hltB
          simp only [typedValCmp, hA, hB]
          cases objA with
          | strObj bsA =>
              cases objB with
              | strObj bsB => exact ⟨cmpNatList bsA bsB, rfl⟩
              | pairObj _ _ _ _ _ => exact ⟨_, rfl⟩
              | boxObj _ _ => exact ⟨_, rfl⟩
              | arrObj _ _ => exact ⟨_, rfl⟩
          | pairObj auxA hiA tlA wa0 wa1 =>
              cases objB with
              | strObj _ => exact ⟨_, rfl⟩
              | boxObj _ _ => exact ⟨_, rfl⟩
              | arrObj _ _ => exact ⟨_, rfl⟩
              | pairObj auxB hiB tlB wb0 wb1 =>
                  dsimp only
                  cases htag : cmpNat
                      (pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0))
                      (pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0)) with
                  | lt => exact ⟨.lt, rfl⟩
                  | gt => exact ⟨.gt, rfl⟩
                  | eq =>
                      have ⟨hw0eq, hw1eq⟩ := pairRcTag_inj ((cmpNat_eq_iff _ _).mp htag)
                      have ⟨wfa0, wfa1⟩ := wfA
                      have ⟨wfb0, wfb1⟩ := wfB
                      have wfb0' := wordWf_mono h rank hleB _ _ wfb0
                      rw [← hw0eq] at wfb0'
                      have ⟨ord0, hord0⟩ := ih (pairW0IsRc auxA) wa0 wb0
                        (wordWf_mono h rank hleA _ _ wfa0) wfb0'
                      rw [hord0]
                      cases ord0 with
                      | lt => exact ⟨.lt, rfl⟩
                      | gt => exact ⟨.gt, rfl⟩
                      | eq =>
                          have wfb1' := wordWf_mono h rank hleB _ _ wfb1
                          rw [← hw1eq] at wfb1'
                          exact ih (pairW1IsRc auxA tlA hiA wa0) wa1 wb1
                            (wordWf_mono h rank hleA _ _ wfa1) wfb1'
          | boxObj mA wsA =>
              cases objB with
              | strObj _ => exact ⟨_, rfl⟩
              | pairObj _ _ _ _ _ => exact ⟨_, rfl⟩
              | arrObj _ _ => exact ⟨_, rfl⟩
              | boxObj mB wsB =>
                  dsimp only
                  cases hmc : cmpNatList
                      (mA.map fun b => if b then 1 else 0)
                      (mB.map fun b => if b then 1 else 0) with
                  | lt => exact ⟨.lt, rfl⟩
                  | gt => exact ⟨.gt, rfl⟩
                  | eq =>
                      have hmeq := bool_map_nat_inj ((cmpNatList_eq_iff _ _).mp hmc)
                      subst hmeq
                      have aux : ∀ ms xs ys,
                          BoxSlotsWf h rank (rank a) ms xs →
                          BoxSlotsWf h rank (rank b) ms ys →
                          ∃ ord, cmpBoxSlots (typedValCmp h f) ms xs ys = .ok ord := by
                        intro ms
                        induction ms with
                        | nil =>
                            intro xs ys hxs hys
                            cases xs <;> cases ys <;> simp [BoxSlotsWf] at hxs hys
                            exact ⟨.eq, rfl⟩
                        | cons m ms ihms =>
                            intro xs ys hxs hys
                            cases xs with
                            | nil => simp [BoxSlotsWf] at hxs
                            | cons x xs =>
                                cases ys with
                                | nil => simp [BoxSlotsWf] at hys
                                | cons y ys =>
                                    have ⟨hx, hxs'⟩ := hxs
                                    have ⟨hy, hys'⟩ := hys
                                    have ⟨o0, ho0⟩ := ih m x y
                                      (wordWf_mono h rank hleA m x hx)
                                      (wordWf_mono h rank hleB m y hy)
                                    simp only [cmpBoxSlots, ho0]
                                    cases o0 with
                                    | lt => exact ⟨.lt, rfl⟩
                                    | gt => exact ⟨.gt, rfl⟩
                                    | eq => exact ihms xs ys hxs' hys'
                      exact aux mA wsA wsB wfA wfB
          | arrObj rcA esA =>
              cases objB with
              | strObj _ => exact ⟨_, rfl⟩
              | pairObj _ _ _ _ _ => exact ⟨_, rfl⟩
              | boxObj _ _ => exact ⟨_, rfl⟩
              | arrObj rcB esB =>
                  dsimp only
                  cases hrc : cmpNat (if rcA then 1 else 0) (if rcB then 1 else 0) with
                  | lt => exact ⟨.lt, rfl⟩
                  | gt => exact ⟨.gt, rfl⟩
                  | eq =>
                      have hrceq : rcA = rcB := by
                        have := (cmpNat_eq_iff _ _).mp hrc
                        cases rcA <;> cases rcB <;> simp_all
                      subst hrceq
                      have aux : ∀ xs ys,
                          ArrElemsWf h rank (rank a) rcA xs →
                          ArrElemsWf h rank (rank b) rcA ys →
                          ∃ ord, cmpArrElems (typedValCmp h f rcA) xs ys = .ok ord := by
                        intro xs
                        induction xs with
                        | nil =>
                            intro ys _ _
                            cases ys with
                            | nil => exact ⟨.eq, rfl⟩
                            | cons _ _ => exact ⟨.lt, rfl⟩
                        | cons x xs ihxs =>
                            intro ys hxs hys
                            cases ys with
                            | nil => exact ⟨.gt, rfl⟩
                            | cons y ys =>
                                have ⟨hx, hxs'⟩ := hxs
                                have ⟨hy, hys'⟩ := hys
                                have ⟨o0, ho0⟩ := ih rcA x y
                                  (wordWf_mono h rank hleA rcA x hx)
                                  (wordWf_mono h rank hleB rcA y hy)
                                simp only [cmpArrElems, ho0]
                                cases o0 with
                                | lt => exact ⟨.lt, rfl⟩
                                | gt => exact ⟨.gt, rfl⟩
                                | eq => exact ihxs ys hxs' hys'
                      exact aux esA esB wfA wfB

/-- Reflexivity of `typedValEq` on any well-ranked value. -/
theorem typedValEq_refl (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank) :
    ∀ fuel isRc a, WordWf h rank fuel isRc a → typedValEq h fuel isRc a a = .ok true := by
  intro fuel
  induction fuel with
  | zero =>
      intro isRc a ha
      cases isRc with
      | false => simp [typedValEq]
      | true => have ⟨_, hlt⟩ := ha rfl; omega
  | succ f ih =>
      intro isRc a ha
      cases isRc with
      | false => simp [typedValEq]
      | true =>
          have ⟨⟨obj, hA⟩, hlt⟩ := ha rfl
          have wf := hr a obj hA
          have hle : rank a ≤ f := Nat.le_of_lt_succ hlt
          simp only [typedValEq, hA]
          cases obj with
          | strObj bs => simp
          | pairObj aux hi tl w0 w1 =>
              have ⟨wf0, wf1⟩ := wf
              simp only [↓reduceIte]
              rw [ih (pairW0IsRc aux) w0 (wordWf_mono h rank hle _ _ wf0)]
              exact ih (pairW1IsRc aux tl hi w0) w1 (wordWf_mono h rank hle _ _ wf1)
          | boxObj mask ws =>
              simp only [↓reduceIte]
              have aux : ∀ ms xs, BoxSlotsWf h rank (rank a) ms xs →
                  eqBoxSlots (typedValEq h f) ms xs xs = .ok true := by
                intro ms
                induction ms with
                | nil =>
                    intro xs hxs
                    cases xs <;> simp [BoxSlotsWf] at hxs
                    rfl
                | cons m ms ihms =>
                    intro xs hxs
                    cases xs with
                    | nil => simp [BoxSlotsWf] at hxs
                    | cons x xs =>
                        have ⟨hx, hxs'⟩ := hxs
                        simp only [eqBoxSlots, ih m x (wordWf_mono h rank hle m x hx)]
                        exact ihms xs hxs'
              exact aux mask ws wf
          | arrObj rc es =>
              simp only [↓reduceIte]
              have aux : ∀ xs, ArrElemsWf h rank (rank a) rc xs →
                  eqArrElems (typedValEq h f rc) xs xs = .ok true := by
                intro xs
                induction xs with
                | nil => intro _; rfl
                | cons x xs ihxs =>
                    intro hxs
                    have ⟨hx, hxs'⟩ := hxs
                    simp only [eqArrElems, ih rc x (wordWf_mono h rank hle rc x hx)]
                    exact ihxs hxs'
              exact aux es wf

/-- Symmetry of `typedValEq` (holds unconditionally for every heap and fuel). -/
theorem typedValEq_symm (h : Heap) :
    ∀ fuel isRc a b r,
      typedValEq h fuel isRc a b = .ok r →
      typedValEq h fuel isRc b a = .ok r := by
  intro fuel
  induction fuel with
  | zero =>
      intro isRc a b r hab
      cases isRc with
      | false =>
          simp only [typedValEq, EvalResult.ok.injEq] at hab ⊢
          rw [← hab]; by_cases heq : a = b <;> simp [heq, eq_comm]
      | true => simp [typedValEq] at hab
  | succ f ih =>
      intro isRc a b r hab
      cases isRc with
      | false =>
          simp only [typedValEq, EvalResult.ok.injEq] at hab ⊢
          rw [← hab]; by_cases heq : a = b <;> simp [heq, eq_comm]
      | true =>
          simp only [typedValEq] at hab ⊢
          cases hA : h a <;> cases hB : h b <;> simp [hA, hB] at hab ⊢
          rename_i objA objB
          cases objA <;> cases objB <;> simp only at hab ⊢
          · rename_i bsA bsB
            simp only [EvalResult.ok.injEq] at hab ⊢
            rw [← hab]; by_cases heq : bsA = bsB <;> simp [heq, eq_comm]
          · exact hab
          · exact hab
          · exact hab
          · exact hab
          · rename_i auxA hiA tlA wa0 wa1 auxB hiB tlB wb0 wb1
            by_cases htag :
                pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0) =
                pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0)
            · have ⟨hw0eq, hw1eq⟩ := pairRcTag_inj htag
              simp only [htag, ↓reduceIte] at hab
              simp only [↓reduceIte, ← hw0eq, ← hw1eq]
              cases hr0 : typedValEq h f (pairW0IsRc auxA) wa0 wb0 with
              | segfault => simp [hr0] at hab
              | ok b0 =>
                  rw [ih (pairW0IsRc auxA) wa0 wb0 b0 hr0]
                  cases b0 with
                  | false => simp [hr0] at hab; simp [hab]
                  | true =>
                      simp only [hr0] at hab
                      exact ih (pairW1IsRc auxA tlA hiA wa0) wa1 wb1 r hab
            · have htag' :
                  pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0) ≠
                  pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0) :=
                fun heq => htag heq.symm
              simp only [htag, ↓reduceIte] at hab
              simp only [htag', ↓reduceIte]
              exact hab
          · exact hab
          · exact hab
          · exact hab
          · exact hab
          · rename_i mA wsA mB wsB
            by_cases hm : mA = mB
            · subst hm
              simp only [↓reduceIte] at hab ⊢
              have aux : ∀ ms xs ys r,
                  eqBoxSlots (typedValEq h f) ms xs ys = .ok r →
                  eqBoxSlots (typedValEq h f) ms ys xs = .ok r := by
                intro ms
                induction ms with
                | nil =>
                    intro xs ys r hxy
                    cases xs <;> cases ys <;> simp [eqBoxSlots] at hxy ⊢ <;> exact hxy
                | cons m ms ihms =>
                    intro xs ys r hxy
                    cases xs <;> cases ys <;> simp only [eqBoxSlots] at hxy ⊢
                    · exact hxy
                    · exact hxy
                    · exact hxy
                    · rename_i x xs y ys
                      cases hr0 : typedValEq h f m x y with
                      | segfault => simp [hr0] at hxy
                      | ok b0 =>
                          rw [ih m x y b0 hr0]
                          cases b0 with
                          | false => simp [hr0] at hxy; simp [hxy]
                          | true => simp [hr0] at hxy; exact ihms xs ys r hxy
              exact aux mA wsA wsB r hab
            · have hm' : mB ≠ mA := fun heq => hm heq.symm
              simp only [hm, ↓reduceIte] at hab
              simp only [hm', ↓reduceIte]
              exact hab
          · exact hab
          · exact hab
          · exact hab
          · exact hab
          · rename_i rcA esA rcB esB
            by_cases hrc : rcA = rcB
            · subst hrc
              simp only [↓reduceIte] at hab ⊢
              have aux : ∀ xs ys r,
                  eqArrElems (typedValEq h f rcA) xs ys = .ok r →
                  eqArrElems (typedValEq h f rcA) ys xs = .ok r := by
                intro xs
                induction xs with
                | nil =>
                    intro ys r hxy
                    cases ys <;> simp [eqArrElems] at hxy ⊢ <;> exact hxy
                | cons x xs ihxs =>
                    intro ys r hxy
                    cases ys with
                    | nil => simp [eqArrElems] at hxy ⊢; exact hxy
                    | cons y ys =>
                        simp only [eqArrElems] at hxy ⊢
                        cases hr0 : typedValEq h f rcA x y with
                        | segfault => simp [hr0] at hxy
                        | ok b0 =>
                            rw [ih rcA x y b0 hr0]
                            cases b0 with
                            | false => simp [hr0] at hxy; simp [hxy]
                            | true => simp [hr0] at hxy; exact ihxs ys r hxy
              exact aux esA esB r hab
            · have hrc' : rcB ≠ rcA := fun heq => hrc heq.symm
              simp only [hrc, ↓reduceIte] at hab
              simp only [hrc', ↓reduceIte]
              exact hab

/-- Transitivity of `typedValEq` (holds unconditionally for every heap and fuel). -/
theorem typedValEq_trans (h : Heap) :
    ∀ fuel isRc a b c,
      typedValEq h fuel isRc a b = .ok true →
      typedValEq h fuel isRc b c = .ok true →
      typedValEq h fuel isRc a c = .ok true := by
  intro fuel
  induction fuel with
  | zero =>
      intro isRc a b c hab hbc
      cases isRc with
      | false =>
          simp only [typedValEq, EvalResult.ok.injEq, decide_eq_true_eq] at hab hbc ⊢
          exact hab.trans hbc
      | true => simp [typedValEq] at hab
  | succ f ih =>
      intro isRc a b c hab hbc
      cases isRc with
      | false =>
          simp only [typedValEq, EvalResult.ok.injEq, decide_eq_true_eq] at hab hbc ⊢
          exact hab.trans hbc
      | true =>
          simp only [typedValEq] at hab hbc ⊢
          cases hA : h a <;> cases hB : h b <;> cases hC : h c <;>
            simp [hA, hB, hC] at hab hbc ⊢
          rename_i objA objB objC
          cases objA <;> cases objB <;> cases objC <;> simp only at hab hbc ⊢
          all_goals try cases hab
          all_goals try cases hbc
          · simp only [EvalResult.ok.injEq, decide_eq_true_eq] at hab hbc ⊢
            exact hab.trans hbc
          · rename_i auxA hiA tlA wa0 wa1 auxB hiB tlB wb0 wb1 auxC hiC tlC wc0 wc1
            by_cases h1 :
                pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0) =
                pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0)
            · by_cases h2 :
                  pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0) =
                  pairRcTag (pairW0IsRc auxC) (pairW1IsRc auxC tlC hiC wc0)
              · have ⟨hw0ab, hw1ab⟩ := pairRcTag_inj h1
                have h3 : pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0) =
                          pairRcTag (pairW0IsRc auxC) (pairW1IsRc auxC tlC hiC wc0) :=
                  h1.trans h2
                simp only [h1, ↓reduceIte] at hab
                simp only [h2, ↓reduceIte] at hbc
                simp only [h3, ↓reduceIte]
                rw [← hw0ab, ← hw1ab] at hbc
                cases hr0ab : typedValEq h f (pairW0IsRc auxA) wa0 wb0 with
                | segfault => simp [hr0ab] at hab
                | ok b0ab =>
                    cases b0ab with
                    | false => simp [hr0ab] at hab
                    | true =>
                        simp only [hr0ab] at hab
                        cases hr0bc : typedValEq h f (pairW0IsRc auxA) wb0 wc0 with
                        | segfault => simp [hr0bc] at hbc
                        | ok b0bc =>
                            cases b0bc with
                            | false => simp [hr0bc] at hbc
                            | true =>
                                simp only [hr0bc] at hbc
                                rw [ih (pairW0IsRc auxA) wa0 wb0 wc0 hr0ab hr0bc]
                                exact ih (pairW1IsRc auxA tlA hiA wa0) wa1 wb1 wc1 hab hbc
              · simp [h2] at hbc
            · simp [h1] at hab
          · rename_i mA wsA mB wsB mC wsC
            by_cases h1 : mA = mB
            · by_cases h2 : mB = mC
              · subst h1; subst h2
                simp only [↓reduceIte] at hab hbc ⊢
                have aux : ∀ ms xs ys zs,
                    eqBoxSlots (typedValEq h f) ms xs ys = .ok true →
                    eqBoxSlots (typedValEq h f) ms ys zs = .ok true →
                    eqBoxSlots (typedValEq h f) ms xs zs = .ok true := by
                  intro ms
                  induction ms with
                  | nil =>
                      intro xs ys zs hxy hyz
                      cases xs <;> cases ys <;> cases zs <;>
                        simp [eqBoxSlots] at hxy hyz ⊢
                  | cons m ms ihms =>
                      intro xs ys zs hxy hyz
                      cases xs <;> cases ys <;> cases zs <;>
                        simp only [eqBoxSlots] at hxy hyz ⊢
                      all_goals try cases hxy
                      all_goals try cases hyz
                      rename_i x xs y ys z zs
                      cases hr1 : typedValEq h f m x y with
                      | segfault => simp [hr1] at hxy
                      | ok b1 =>
                          cases b1 with
                          | false => simp [hr1] at hxy
                          | true =>
                              simp only [hr1] at hxy
                              cases hr2 : typedValEq h f m y z with
                              | segfault => simp [hr2] at hyz
                              | ok b2 =>
                                  cases b2 with
                                  | false => simp [hr2] at hyz
                                  | true =>
                                      simp only [hr2] at hyz
                                      rw [ih m x y z hr1 hr2]
                                      exact ihms xs ys zs hxy hyz
                exact aux mA wsA wsB wsC hab hbc
              · simp [h2] at hbc
            · simp [h1] at hab
          · rename_i rcA esA rcB esB rcC esC
            by_cases h1 : rcA = rcB
            · by_cases h2 : rcB = rcC
              · subst h1; subst h2
                simp only [↓reduceIte] at hab hbc ⊢
                have aux : ∀ xs ys zs,
                    eqArrElems (typedValEq h f rcA) xs ys = .ok true →
                    eqArrElems (typedValEq h f rcA) ys zs = .ok true →
                    eqArrElems (typedValEq h f rcA) xs zs = .ok true := by
                  intro xs
                  induction xs with
                  | nil =>
                      intro ys zs hxy hyz
                      cases ys <;> cases zs <;> simp [eqArrElems] at hxy hyz ⊢
                  | cons x xs ihxs =>
                      intro ys zs hxy hyz
                      cases ys <;> cases zs <;> simp only [eqArrElems] at hxy hyz ⊢
                      all_goals try cases hxy
                      all_goals try cases hyz
                      rename_i y ys z zs
                      cases hr1 : typedValEq h f rcA x y with
                      | segfault => simp [hr1] at hxy
                      | ok b1 =>
                          cases b1 with
                          | false => simp [hr1] at hxy
                          | true =>
                              simp only [hr1] at hxy
                              cases hr2 : typedValEq h f rcA y z with
                              | segfault => simp [hr2] at hyz
                              | ok b2 =>
                                  cases b2 with
                                  | false => simp [hr2] at hyz
                                  | true =>
                                      simp only [hr2] at hyz
                                      rw [ih rcA x y z hr1 hr2]
                                      exact ihxs ys zs hxy hyz
                exact aux esA esB esC hab hbc
              · simp [h2] at hbc
            · simp [h1] at hab

/-- Hash-Equality Congruence (C49): structurally equal values ALWAYS produce identical hashes! -/
theorem typedValHash_congr (h : Heap) :
    ∀ fuel isRc a b,
      typedValEq h fuel isRc a b = .ok true →
      typedValHash h fuel isRc a = typedValHash h fuel isRc b := by
  intro fuel
  induction fuel with
  | zero =>
      intro isRc a b hab
      cases isRc with
      | false =>
          simp only [typedValEq, EvalResult.ok.injEq, decide_eq_true_eq] at hab
          subst hab; rfl
      | true => simp [typedValEq] at hab
  | succ f ih =>
      intro isRc a b hab
      cases isRc with
      | false =>
          simp only [typedValEq, EvalResult.ok.injEq, decide_eq_true_eq] at hab
          subst hab; rfl
      | true =>
          simp only [typedValEq] at hab
          simp only [typedValHash]
          cases hA : h a <;> cases hB : h b <;> simp [hA, hB] at hab ⊢
          rename_i objA objB
          cases objA <;> cases objB <;> simp only at hab ⊢
          all_goals try cases hab
          · simp only [EvalResult.ok.injEq, decide_eq_true_eq] at hab
            rw [hab]
          · rename_i auxA hiA tlA wa0 wa1 auxB hiB tlB wb0 wb1
            by_cases htag :
                pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0) =
                pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0)
            · have ⟨hw0eq, hw1eq⟩ := pairRcTag_inj htag
              simp only [htag, ↓reduceIte] at hab
              cases hr0 : typedValEq h f (pairW0IsRc auxA) wa0 wb0 with
              | segfault => simp [hr0] at hab
              | ok b0 =>
                  cases b0 with
                  | false => simp [hr0] at hab
                  | true =>
                      simp only [hr0] at hab
                      have hh0 := ih (pairW0IsRc auxA) wa0 wb0 hr0
                      have hh1 := ih (pairW1IsRc auxA tlA hiA wa0) wa1 wb1 hab
                      rw [← hw0eq, ← hw1eq, hh0, hh1]
            · simp [htag] at hab
          · rename_i mA wsA mB wsB
            by_cases hm : mA = mB
            · subst hm
              simp only [↓reduceIte] at hab
              have aux : ∀ acc ms xs ys,
                  eqBoxSlots (typedValEq h f) ms xs ys = .ok true →
                  hashBoxSlots (typedValHash h f) acc ms xs =
                  hashBoxSlots (typedValHash h f) acc ms ys := by
                intro acc ms
                induction ms generalizing acc with
                | nil =>
                    intro xs ys hxy
                    cases xs <;> cases ys <;> simp [eqBoxSlots] at hxy ⊢
                | cons m ms ihms =>
                    intro xs ys hxy
                    cases xs <;> cases ys <;> simp only [eqBoxSlots] at hxy
                    all_goals try cases hxy
                    rename_i x xs y ys
                    cases hr0 : typedValEq h f m x y with
                    | segfault => simp [hr0] at hxy
                    | ok b0 =>
                        cases b0 with
                        | false => simp [hr0] at hxy
                        | true =>
                            simp only [hr0] at hxy
                            have hhx := ih m x y hr0
                            simp only [hashBoxSlots, hhx]
                            cases typedValHash h f m y with
                            | segfault => rfl
                            | ok hx => exact ihms (mixPair acc hx) xs ys hxy
              exact aux _ mA wsA wsB hab
            · simp [hm] at hab
          · rename_i rcA esA rcB esB
            by_cases hrc : rcA = rcB
            · subst hrc
              simp only [↓reduceIte] at hab
              have aux : ∀ acc xs ys,
                  eqArrElems (typedValEq h f rcA) xs ys = .ok true →
                  hashArrElems (typedValHash h f rcA) acc xs =
                  hashArrElems (typedValHash h f rcA) acc ys := by
                intro acc xs
                induction xs generalizing acc with
                | nil =>
                    intro ys hxy
                    cases ys <;> simp [eqArrElems] at hxy ⊢
                | cons x xs ihxs =>
                    intro ys hxy
                    cases ys with
                    | nil => simp [eqArrElems] at hxy
                    | cons y ys =>
                        simp only [eqArrElems] at hxy
                        cases hr0 : typedValEq h f rcA x y with
                        | segfault => simp [hr0] at hxy
                        | ok b0 =>
                            cases b0 with
                            | false => simp [hr0] at hxy
                            | true =>
                                simp only [hr0] at hxy
                                have hhx := ih rcA x y hr0
                                simp only [hashArrElems, hhx]
                                cases typedValHash h f rcA y with
                                | segfault => rfl
                                | ok hx => exact ihxs (mixPair acc hx) ys hxy
              exact aux _ esA esB hab
            · simp [hrc] at hab

/-- Antisymmetry of `typedValCmp`. -/
theorem typedValCmp_antisymm (h : Heap) :
    ∀ fuel isRc a b ord,
      typedValCmp h fuel isRc a b = .ok ord →
      typedValCmp h fuel isRc b a = .ok ord.flip := by
  intro fuel
  induction fuel with
  | zero =>
      intro isRc a b ord hab
      cases isRc with
      | false =>
          simp only [typedValCmp, EvalResult.ok.injEq] at hab ⊢
          rw [← hab, cmpNat_antisymm]
      | true => simp [typedValCmp] at hab
  | succ f ih =>
      intro isRc a b ord hab
      cases isRc with
      | false =>
          simp only [typedValCmp, EvalResult.ok.injEq] at hab ⊢
          rw [← hab, cmpNat_antisymm]
      | true =>
          simp only [typedValCmp] at hab ⊢
          cases hA : h a <;> cases hB : h b <;> simp [hA, hB] at hab ⊢
          rename_i objA objB
          cases objA <;> cases objB <;> simp only at hab ⊢
          · simp only [EvalResult.ok.injEq] at hab ⊢
            rw [← hab, cmpNatList_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · rename_i auxA hiA tlA wa0 wa1 auxB hiB tlB wb0 wb1
            rw [cmpNat_antisymm]
            cases htag : cmpNat
                (pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0))
                (pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0)) with
            | lt => simp [htag] at hab; simp [CmpOrd.flip, ← hab]
            | gt => simp [htag] at hab; simp [CmpOrd.flip, ← hab]
            | eq =>
                have ⟨hw0eq, hw1eq⟩ := pairRcTag_inj ((cmpNat_eq_iff _ _).mp htag)
                simp only [htag] at hab
                simp only [CmpOrd.flip, ← hw0eq, ← hw1eq]
                cases ho0 : typedValCmp h f (pairW0IsRc auxA) wa0 wb0 with
                | segfault => simp [ho0] at hab
                | ok o0 =>
                    rw [ih (pairW0IsRc auxA) wa0 wb0 o0 ho0]
                    cases o0 with
                    | lt => simp [ho0] at hab; simp [CmpOrd.flip, ← hab]
                    | gt => simp [ho0] at hab; simp [CmpOrd.flip, ← hab]
                    | eq =>
                        simp only [ho0] at hab
                        exact ih (pairW1IsRc auxA tlA hiA wa0) wa1 wb1 ord hab
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · rename_i mA wsA mB wsB
            rw [cmpNatList_antisymm]
            cases hmc : cmpNatList
                (mA.map fun b => if b then 1 else 0)
                (mB.map fun b => if b then 1 else 0) with
            | lt => simp [hmc] at hab; simp [CmpOrd.flip, ← hab]
            | gt => simp [hmc] at hab; simp [CmpOrd.flip, ← hab]
            | eq =>
                have hmeq := bool_map_nat_inj ((cmpNatList_eq_iff _ _).mp hmc)
                subst hmeq
                simp only [hmc] at hab
                simp only [CmpOrd.flip]
                have aux : ∀ ms xs ys ord,
                    cmpBoxSlots (typedValCmp h f) ms xs ys = .ok ord →
                    cmpBoxSlots (typedValCmp h f) ms ys xs = .ok ord.flip := by
                  intro ms
                  induction ms with
                  | nil =>
                      intro xs ys ord hxy
                      cases xs <;> cases ys <;> simp [cmpBoxSlots] at hxy ⊢ <;>
                        simp [← hxy, CmpOrd.flip]
                  | cons m ms ihms =>
                      intro xs ys ord hxy
                      cases xs <;> cases ys <;> simp only [cmpBoxSlots] at hxy ⊢
                      · injection hxy with hord; subst hord; rfl
                      · injection hxy with hord; subst hord; rfl
                      · injection hxy with hord; subst hord; rfl
                      · rename_i x xs y ys
                        cases ho0 : typedValCmp h f m x y with
                        | segfault => simp [ho0] at hxy
                        | ok o0 =>
                            rw [ih m x y o0 ho0]
                            cases o0 with
                            | lt => simp [ho0] at hxy; simp [CmpOrd.flip, ← hxy]
                            | gt => simp [ho0] at hxy; simp [CmpOrd.flip, ← hxy]
                            | eq => simp [ho0] at hxy; exact ihms xs ys ord hxy
                exact aux mA wsA wsB ord hab
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · simp only [EvalResult.ok.injEq] at hab ⊢; rw [← hab, cmpNat_antisymm]
          · rename_i rcA esA rcB esB
            rw [cmpNat_antisymm]
            cases hrc : cmpNat (if rcA then 1 else 0) (if rcB then 1 else 0) with
            | lt => simp [hrc] at hab; simp [CmpOrd.flip, ← hab]
            | gt => simp [hrc] at hab; simp [CmpOrd.flip, ← hab]
            | eq =>
                have hrceq : rcA = rcB := by
                  have := (cmpNat_eq_iff _ _).mp hrc
                  cases rcA <;> cases rcB <;> simp_all
                subst hrceq
                simp only [hrc] at hab
                simp only [CmpOrd.flip]
                have aux : ∀ xs ys ord,
                    cmpArrElems (typedValCmp h f rcA) xs ys = .ok ord →
                    cmpArrElems (typedValCmp h f rcA) ys xs = .ok ord.flip := by
                  intro xs
                  induction xs with
                  | nil =>
                      intro ys ord hxy
                      cases ys <;> simp [cmpArrElems] at hxy ⊢ <;>
                        simp [← hxy, CmpOrd.flip]
                  | cons x xs ihxs =>
                      intro ys ord hxy
                      cases ys with
                      | nil => simp [cmpArrElems] at hxy ⊢; simp [← hxy, CmpOrd.flip]
                      | cons y ys =>
                          simp only [cmpArrElems] at hxy ⊢
                          cases ho0 : typedValCmp h f rcA x y with
                          | segfault => simp [ho0] at hxy
                          | ok o0 =>
                              rw [ih rcA x y o0 ho0]
                              cases o0 with
                              | lt => simp [ho0] at hxy; simp [CmpOrd.flip, ← hxy]
                              | gt => simp [ho0] at hxy; simp [CmpOrd.flip, ← hxy]
                              | eq => simp [ho0] at hxy; exact ihxs ys ord hxy
                exact aux esA esB ord hab

/-- Consistency between `typedValCmp = .ok .eq` and `typedValEq = .ok true` on ranked heaps. -/
theorem typedValCmp_eq_iff_valEq (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank) :
    ∀ fuel isRc a b,
      WordWf h rank fuel isRc a →
      WordWf h rank fuel isRc b →
      (typedValCmp h fuel isRc a b = .ok .eq ↔ typedValEq h fuel isRc a b = .ok true) := by
  intro fuel
  induction fuel with
  | zero =>
      intro isRc a b ha _
      cases isRc with
      | false =>
          simp only [typedValCmp, typedValEq, EvalResult.ok.injEq, cmpNat_eq_iff, decide_eq_true_eq]
      | true => have ⟨_, hlt⟩ := ha rfl; omega
  | succ f ih =>
      intro isRc a b ha hb
      cases isRc with
      | false =>
          simp only [typedValCmp, typedValEq, EvalResult.ok.injEq, cmpNat_eq_iff, decide_eq_true_eq]
      | true =>
          have ⟨⟨objA, hA⟩, hltA⟩ := ha rfl
          have ⟨⟨objB, hB⟩, hltB⟩ := hb rfl
          have wfA := hr a objA hA
          have wfB := hr b objB hB
          have hleA : rank a ≤ f := Nat.le_of_lt_succ hltA
          have hleB : rank b ≤ f := Nat.le_of_lt_succ hltB
          simp only [typedValCmp, typedValEq, hA, hB]
          cases objA <;> cases objB <;> simp only
          · simp only [EvalResult.ok.injEq, cmpNatList_eq_iff, decide_eq_true_eq]
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · rename_i auxA hiA tlA wa0 wa1 auxB hiB tlB wb0 wb1
            cases htag : cmpNat
                (pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0))
                (pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0)) with
            | lt =>
                have hne : pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0) ≠
                           pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0) := by
                  intro heq; rw [heq, cmpNat_refl] at htag; cases htag
                simp [hne]
            | gt =>
                have hne : pairRcTag (pairW0IsRc auxA) (pairW1IsRc auxA tlA hiA wa0) ≠
                           pairRcTag (pairW0IsRc auxB) (pairW1IsRc auxB tlB hiB wb0) := by
                  intro heq; rw [heq, cmpNat_refl] at htag; cases htag
                simp [hne]
            | eq =>
                have hteq := (cmpNat_eq_iff _ _).mp htag
                have ⟨hw0eq, hw1eq⟩ := pairRcTag_inj hteq
                simp only [hteq, ↓reduceIte]
                have ⟨wfa0, wfa1⟩ := wfA
                have ⟨wfb0, wfb1⟩ := wfB
                have wfa0' := wordWf_mono h rank hleA _ _ wfa0
                have wfb0' := wordWf_mono h rank hleB _ _ wfb0
                rw [← hw0eq] at wfb0'
                have wfa1' := wordWf_mono h rank hleA _ _ wfa1
                have wfb1' := wordWf_mono h rank hleB _ _ wfb1
                rw [← hw1eq] at wfb1'
                have ih0 := ih (pairW0IsRc auxA) wa0 wb0 wfa0' wfb0'
                have ih1 := ih (pairW1IsRc auxA tlA hiA wa0) wa1 wb1 wfa1' wfb1'
                have ⟨o0, ho0⟩ := typedValCmp_progress h rank hr f _ wa0 wb0 wfa0' wfb0'
                have ⟨r0, hr0⟩ := typedValEq_progress h rank hr f _ wa0 wb0 wfa0' wfb0'
                rw [ho0, hr0]
                cases o0 <;> cases r0
                · simp
                · exfalso; have := ih0.mpr hr0; rw [ho0] at this; cases this
                · exfalso; have := ih0.mp ho0; rw [hr0] at this; cases this
                · exact ih1
                · simp
                · exfalso; have := ih0.mpr hr0; rw [ho0] at this; cases this
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · rename_i mA wsA mB wsB
            cases hmc : cmpNatList
                (mA.map fun b => if b then 1 else 0)
                (mB.map fun b => if b then 1 else 0) with
            | lt =>
                have hne : mA ≠ mB := by
                  intro heq; subst heq; rw [cmpNatList_refl] at hmc; cases hmc
                simp [hne]
            | gt =>
                have hne : mA ≠ mB := by
                  intro heq; subst heq; rw [cmpNatList_refl] at hmc; cases hmc
                simp [hne]
            | eq =>
                have hmeq := bool_map_nat_inj ((cmpNatList_eq_iff _ _).mp hmc)
                subst hmeq
                simp only [↓reduceIte]
                have aux : ∀ ms xs ys,
                    BoxSlotsWf h rank (rank a) ms xs →
                    BoxSlotsWf h rank (rank b) ms ys →
                    (cmpBoxSlots (typedValCmp h f) ms xs ys = .ok .eq ↔
                     eqBoxSlots (typedValEq h f) ms xs ys = .ok true) := by
                  intro ms
                  induction ms with
                  | nil =>
                      intro xs ys hxs hys
                      cases xs <;> cases ys <;> simp [BoxSlotsWf] at hxs hys
                      simp [cmpBoxSlots, eqBoxSlots]
                  | cons m ms ihms =>
                      intro xs ys hxs hys
                      cases xs with
                      | nil => simp [BoxSlotsWf] at hxs
                      | cons x xs =>
                          cases ys with
                          | nil => simp [BoxSlotsWf] at hys
                          | cons y ys =>
                              have ⟨hx, hxs'⟩ := hxs
                              have ⟨hy, hys'⟩ := hys
                              have hx' := wordWf_mono h rank hleA m x hx
                              have hy' := wordWf_mono h rank hleB m y hy
                              have ih0 := ih m x y hx' hy'
                              have ⟨o0, ho0⟩ := typedValCmp_progress h rank hr f m x y hx' hy'
                              have ⟨r0, hr0⟩ := typedValEq_progress h rank hr f m x y hx' hy'
                              simp only [cmpBoxSlots, eqBoxSlots, ho0, hr0]
                              cases o0 <;> cases r0
                              · simp
                              · exfalso; have := ih0.mpr hr0; rw [ho0] at this; cases this
                              · exfalso; have := ih0.mp ho0; rw [hr0] at this; cases this
                              · exact ihms xs ys hxs' hys'
                              · simp
                              · exfalso; have := ih0.mpr hr0; rw [ho0] at this; cases this
                exact aux mA wsA wsB wfA wfB
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · simp only [EvalResult.ok.injEq, cmpNat_eq_iff, HeapObj.kind, ObjKind.toNat]; decide
          · rename_i rcA esA rcB esB
            cases hrc : cmpNat (if rcA then 1 else 0) (if rcB then 1 else 0) with
            | lt =>
                have hne : rcA ≠ rcB := by
                  intro heq; subst heq; rw [cmpNat_refl] at hrc; cases hrc
                simp [hne]
            | gt =>
                have hne : rcA ≠ rcB := by
                  intro heq; subst heq; rw [cmpNat_refl] at hrc; cases hrc
                simp [hne]
            | eq =>
                have hrceq : rcA = rcB := by
                  have := (cmpNat_eq_iff _ _).mp hrc
                  cases rcA <;> cases rcB <;> simp_all
                subst hrceq
                simp only [↓reduceIte]
                have aux : ∀ xs ys,
                    ArrElemsWf h rank (rank a) rcA xs →
                    ArrElemsWf h rank (rank b) rcA ys →
                    (cmpArrElems (typedValCmp h f rcA) xs ys = .ok .eq ↔
                     eqArrElems (typedValEq h f rcA) xs ys = .ok true) := by
                  intro xs
                  induction xs with
                  | nil =>
                      intro ys _ _
                      cases ys <;> simp [cmpArrElems, eqArrElems]
                  | cons x xs ihxs =>
                      intro ys hxs hys
                      cases ys with
                      | nil => simp [cmpArrElems, eqArrElems]
                      | cons y ys =>
                          have ⟨hx, hxs'⟩ := hxs
                          have ⟨hy, hys'⟩ := hys
                          have hx' := wordWf_mono h rank hleA rcA x hx
                          have hy' := wordWf_mono h rank hleB rcA y hy
                          have ih0 := ih rcA x y hx' hy'
                          have ⟨o0, ho0⟩ := typedValCmp_progress h rank hr f rcA x y hx' hy'
                          have ⟨r0, hr0⟩ := typedValEq_progress h rank hr f rcA x y hx' hy'
                          simp only [cmpArrElems, eqArrElems, ho0, hr0]
                          cases o0 <;> cases r0
                          · simp
                          · exfalso; have := ih0.mpr hr0; rw [ho0] at this; cases this
                          · exfalso; have := ih0.mp ho0; rw [hr0] at this; cases this
                          · exact ihxs ys hxs' hys'
                          · simp
                          · exfalso; have := ih0.mpr hr0; rw [ho0] at this; cases this
                exact aux esA esB wfA wfB

/-- Concrete C49 `S1_PAIR_W1_RC` discrimination witness:
    - Pair at `70000` has `aux = .pairNone`, `w1 = 65536` (unmapped scalar!): NEVER dereferenced.
    - Pairs at `70016` and `70032` have `aux = .pairW1Rc`, pointing to distinct heap strings
      `80000` and `80016` with identical bytes `[65, 66]`: deeply equal AND same hash! -/
def c49DemoHeap : Heap := fun addr =>
  if addr = 80000 then some (.strObj [65, 66])
  else if addr = 80016 then some (.strObj [65, 66])
  else if addr = 70000 then some (.pairObj .pairNone 0 [] 0 65536)
  else if addr = 70016 then some (.pairObj .pairW1Rc 0 [] 1 80000)
  else if addr = 70032 then some (.pairObj .pairW1Rc 0 [] 1 80016)
  else none

theorem pair_w1_scalar_65536_no_segfault :
    typedValEq c49DemoHeap 4 true 70000 70000 = .ok true ∧
    typedValHash c49DemoHeap 4 true 70000 =
      .ok (mixPair (mixWord 202) (mixPair (mixWord 0) (mixWord 65536))) := by
  decide

theorem pair_w1_rc_deep_eq_and_hash_match :
    typedValEq c49DemoHeap 4 true 70016 70032 = .ok true ∧
    typedValHash c49DemoHeap 4 true 70016 = typedValHash c49DemoHeap 4 true 70032 ∧
    typedValCmp c49DemoHeap 4 true 70016 70032 = .ok .eq := by
  decide

/-! ============================================================================
    PART 5: TYPED `IntervalSet` CONSTRUCTORS — INT, RANGE & MIXED UNION (C49)
    ============================================================================ -/

/-- Closed integer interval `[lo, hi]`. -/
structure Interval where
  lo : Int
  hi : Int
deriving DecidableEq, Repr

def Interval.mem (iv : Interval) (x : Int) : Prop :=
  iv.lo ≤ x ∧ x ≤ iv.hi

def Interval.nonEmpty (iv : Interval) : Prop :=
  iv.lo ≤ iv.hi

def memIntervals (ivs : List Interval) (x : Int) : Prop :=
  ∃ iv ∈ ivs, iv.mem x

/-- Canonical sorted, strictly separated (`a.hi + 1 < b.lo`), non-empty interval list. -/
def CanonicalIntervals : List Interval → Prop
  | [] => True
  | [iv] => iv.nonEmpty
  | a :: b :: rest => a.nonEmpty ∧ a.hi + 1 < b.lo ∧ CanonicalIntervals (b :: rest)

/-- Insert a non-empty interval into a canonical interval list, merging overlapping/adjacent runs. -/
def insertInterval (iv : Interval) : List Interval → List Interval
  | [] => [iv]
  | h :: t =>
      if iv.hi + 1 < h.lo then
        iv :: h :: t
      else if h.hi + 1 < iv.lo then
        h :: insertInterval iv t
      else
        let merged : Interval := ⟨min iv.lo h.lo, max iv.hi h.hi⟩
        insertInterval merged t

/-- Canonical interval set normalization (`s1_iset_alloc_norm` model). -/
def normIntervals : List Interval → List Interval
  | [] => []
  | iv :: rest =>
      if iv.lo ≤ iv.hi then insertInterval iv (normIntervals rest)
      else normIntervals rest

theorem insertInterval_mem (iv : Interval) (xs : List Interval) (x : Int) :
    memIntervals (insertInterval iv xs) x ↔ iv.mem x ∨ memIntervals xs x := by
  induction xs generalizing iv with
  | nil =>
      simp [insertInterval, memIntervals]
  | cons h t ih =>
      unfold insertInterval
      split
      · simp [memIntervals]
      · split
        · have hstep : memIntervals (h :: insertInterval iv t) x ↔
              h.mem x ∨ memIntervals (insertInterval iv t) x := by
            simp [memIntervals]
          have hstep2 : memIntervals (h :: t) x ↔ h.mem x ∨ memIntervals t x := by
            simp [memIntervals]
          rw [hstep, hstep2, ih iv]
          constructor
          · rintro (hx | hmem | ht)
            · exact Or.inr (Or.inl hx)
            · exact Or.inl hmem
            · exact Or.inr (Or.inr ht)
          · rintro (hmem | hx | ht)
            · exact Or.inr (Or.inl hmem)
            · exact Or.inl hx
            · exact Or.inr (Or.inr ht)
        · rename_i hnot1 hnot2
          rw [ih ⟨min iv.lo h.lo, max iv.hi h.hi⟩]
          simp only [memIntervals, List.mem_cons, exists_eq_or_imp, Interval.mem]
          constructor
          · rintro (⟨hlo, hhi⟩ | ht)
            · by_cases hle : x ≤ iv.hi
              · by_cases hge : iv.lo ≤ x
                · exact Or.inl ⟨hge, hle⟩
                · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
              · exact Or.inr (Or.inl ⟨by omega, by omega⟩)
            · exact Or.inr (Or.inr ht)
          · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩ | ht)
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inl ⟨by omega, by omega⟩
            · exact Or.inr ht

theorem normIntervals_mem (xs : List Interval) (x : Int) :
    memIntervals (normIntervals xs) x ↔ memIntervals xs x := by
  induction xs with
  | nil => simp [normIntervals, memIntervals]
  | cons iv rest ih =>
      unfold normIntervals
      by_cases hne : iv.lo ≤ iv.hi
      · simp only [hne, ↓reduceIte]
        rw [insertInterval_mem, ih]
        simp [memIntervals]
      · simp only [hne, ↓reduceIte]
        rw [ih]
        simp only [memIntervals, List.mem_cons, exists_eq_or_imp, Interval.mem]
        constructor
        · exact Or.inr
        · rintro (⟨h1, h2⟩ | hrest)
          · omega
          · exact hrest

theorem canonical_tail_lo_gt (h : Interval) (xs : List Interval)
    (hc : CanonicalIntervals (h :: xs)) :
    ∀ x ∈ xs, h.hi + 1 < x.lo := by
  induction xs generalizing h with
  | nil => intro x hx; cases hx
  | cons b rest ih =>
      intro x hx
      have ⟨_, hsep, hcb⟩ := hc
      cases hx with
      | head => exact hsep
      | tail _ hmem =>
          have hne_b : b.nonEmpty := by
            cases rest with
            | nil => exact hcb
            | cons _ _ => exact hcb.1
          have hgt := ih b hcb x hmem
          unfold Interval.nonEmpty at hne_b
          omega

theorem insertInterval_head_gt (bound : Int) (iv : Interval) (xs : List Interval)
    (h1 : bound < iv.lo) (h2 : ∀ x ∈ xs, bound < x.lo) :
    ∀ a t, insertInterval iv xs = a :: t → bound < a.lo := by
  induction xs generalizing iv with
  | nil =>
      intro a t heq
      simp only [insertInterval, List.cons.injEq] at heq
      rw [← heq.1]; exact h1
  | cons h rest ih =>
      intro a t heq
      unfold insertInterval at heq
      split at heq
      · simp only [List.cons.injEq] at heq
        rw [← heq.1]; exact h1
      · split at heq
        · simp only [List.cons.injEq] at heq
          rw [← heq.1]; exact h2 h (List.mem_cons_self ..)
        · have hh : bound < h.lo := h2 h (List.mem_cons_self ..)
          have hmerged : bound < (⟨min iv.lo h.lo, max iv.hi h.hi⟩ : Interval).lo := by
            dsimp only; omega
          exact ih ⟨min iv.lo h.lo, max iv.hi h.hi⟩ hmerged
            (fun x hx => h2 x (List.mem_cons_of_mem _ hx)) a t heq

theorem insertInterval_canonical (iv : Interval) (hne : iv.nonEmpty) (xs : List Interval)
    (hc : CanonicalIntervals xs) : CanonicalIntervals (insertInterval iv xs) := by
  induction xs generalizing iv with
  | nil => exact hne
  | cons h t ih =>
      unfold insertInterval
      split
      · rename_i hsep
        exact ⟨hne, hsep, hc⟩
      · split
        · rename_i _ hsep
          have hhne : h.nonEmpty := by
            cases t with
            | nil => exact hc
            | cons _ _ => exact hc.1
          have ht : CanonicalIntervals t := by
            cases t with
            | nil => trivial
            | cons _ _ => exact hc.2.2
          have hgt : ∀ x ∈ t, h.hi + 1 < x.lo := canonical_tail_lo_gt h t hc
          have hct : CanonicalIntervals (insertInterval iv t) := ih iv hne ht
          cases hres : insertInterval iv t with
          | nil => exact hhne
          | cons a rest =>
              have hlt : h.hi + 1 < a.lo := insertInterval_head_gt (h.hi + 1) iv t hsep hgt a rest hres
              rw [hres] at hct
              exact ⟨hhne, hlt, hct⟩
        · rename_i hnot1 hnot2
          have hhne : h.nonEmpty := by
            cases t with
            | nil => exact hc
            | cons _ _ => exact hc.1
          have ht : CanonicalIntervals t := by
            cases t with
            | nil => trivial
            | cons _ _ => exact hc.2.2
          have hmerged : (⟨min iv.lo h.lo, max iv.hi h.hi⟩ : Interval).nonEmpty := by
            unfold Interval.nonEmpty at hne hhne ⊢
            dsimp only
            omega
          exact ih ⟨min iv.lo h.lo, max iv.hi h.hi⟩ hmerged ht

theorem normIntervals_canonical (xs : List Interval) :
    CanonicalIntervals (normIntervals xs) := by
  induction xs with
  | nil => trivial
  | cons iv rest ih =>
      unfold normIntervals
      by_cases hne : iv.lo ≤ iv.hi
      · simp only [hne, ↓reduceIte]
        exact insertInterval_canonical iv hne (normIntervals rest) ih
      · simp only [hne, ↓reduceIte]
        exact ih

/-- Legacy sniffer-driven `s1_iset_from_arr` element decoder (segfaults on `65536`!). -/
def legacyIsetDecodeElem (h : Heap) (el : Nat) : EvalResult (Option Interval) :=
  if sniffIsHeapPtr el then
    match h el with
    | none => .segfault
    | some (.pairObj .pairNone _ _ lo hi) =>
        if (Int.ofNat lo) ≤ (Int.ofNat hi) then .ok (some ⟨Int.ofNat lo, Int.ofNat hi⟩)
        else .ok none
    | some _ => .ok (some ⟨Int.ofNat el, Int.ofNat el⟩)
  else
    .ok (some ⟨Int.ofNat el, Int.ofNat el⟩)

/-- Counterexample 6 (C49): legacy `s1_iset_from_arr` segfaults on scalar `65536`. -/
theorem legacy_iset_decode_65536_segfault :
    legacyIsetDecodeElem emptyHeap 65536 = .segfault := by
  decide

/-- Static constructor element kind for `IntervalSet([...])`. -/
inductive IsetCtorKind where
  | intsOnly    -- `[int]`: direct scalars, NEVER dereferences heap
  | rangesOnly  -- `[Range]`: heap `pairObj .pairNone (lo, hi)`
  | mixedUnion  -- `[int | Range]`: heap union wrapper discriminated by `pairW1IsRc`
deriving DecidableEq, Repr

/-- Typed `IntervalSet` element decoder using static constructor kind and `pairW1IsRc`. -/
def typedIsetDecodeElem (h : Heap) : IsetCtorKind → Nat → EvalResult (Option Interval)
  | .intsOnly, el =>
      .ok (some ⟨Int.ofNat el, Int.ofNat el⟩)
  | .rangesOnly, el =>
      match h el with
      | some (.pairObj .pairNone _ _ lo hi) =>
          if lo ≤ hi then .ok (some ⟨Int.ofNat lo, Int.ofNat hi⟩) else .ok none
      | _ => .segfault
  | .mixedUnion, el =>
      match h el with
      | some (.pairObj aux hi48 tl tag pay) =>
          if pairW1IsRc aux tl hi48 tag then
            match h pay with
            | some (.pairObj .pairNone _ _ lo hi) =>
                if lo ≤ hi then .ok (some ⟨Int.ofNat lo, Int.ofNat hi⟩) else .ok none
            | _ => .segfault
          else
            .ok (some ⟨Int.ofNat pay, Int.ofNat pay⟩)
      | _ => .segfault

/-- Decode a full array of `IntervalSet` constructor elements and normalize. -/
def typedIsetDecodeList (h : Heap) (ctor : IsetCtorKind) : List Nat → EvalResult (List Interval)
  | [] => .ok []
  | el :: rest =>
      match typedIsetDecodeElem h ctor el with
      | .segfault => .segfault
      | .ok none => typedIsetDecodeList h ctor rest
      | .ok (some iv) =>
          match typedIsetDecodeList h ctor rest with
          | .segfault => .segfault
          | .ok ivs => .ok (iv :: ivs)

def typedIsetFromArr (h : Heap) (ctor : IsetCtorKind) (xs : List Nat) :
    EvalResult (List Interval) :=
  match typedIsetDecodeList h ctor xs with
  | .segfault => .segfault
  | .ok ivs => .ok (normIntervals ivs)

/-- Well-typedness of an `IntervalSet` constructor element. -/
def IsetElemWf (h : Heap) : IsetCtorKind → Nat → Prop
  | .intsOnly, _ => True
  | .rangesOnly, el =>
      ∃ hi48 tl lo hi, h el = some (.pairObj .pairNone hi48 tl lo hi)
  | .mixedUnion, el =>
      ∃ aux hi48 tl tag pay,
        h el = some (.pairObj aux hi48 tl tag pay) ∧
        (pairW1IsRc aux tl hi48 tag = true →
          ∃ hi2 tl2 lo hi, h pay = some (.pairObj .pairNone hi2 tl2 lo hi))

/-- Soundness 1 (C49): `intsOnly` `IntervalSet` constructor NEVER segfaults on ANY integer list
    (including `[65536, 100000, 131072]`) and preserves exact integer membership! -/
theorem typedIsetFromArr_intsOnly_safe (h : Heap) (xs : List Nat) :
    ∃ norm, typedIsetFromArr h .intsOnly xs = .ok norm ∧
      CanonicalIntervals norm ∧
      (∀ x : Int, memIntervals norm x ↔ ∃ n ∈ xs, x = Int.ofNat n) := by
  have hdec : typedIsetDecodeList h .intsOnly xs =
      .ok (xs.map fun n => ⟨Int.ofNat n, Int.ofNat n⟩) := by
    induction xs with
    | nil => rfl
    | cons n rest ih =>
        simp [typedIsetDecodeList, typedIsetDecodeElem, ih]
  refine ⟨normIntervals (xs.map fun n => ⟨Int.ofNat n, Int.ofNat n⟩), ?_, ?_, ?_⟩
  · simp [typedIsetFromArr, hdec]
  · exact normIntervals_canonical _
  · intro x
    rw [normIntervals_mem]
    simp only [memIntervals, List.mem_map, Interval.mem]
    constructor
    · rintro ⟨iv, ⟨n, hn, rfl⟩, hlo, hhi⟩
      dsimp only at hlo hhi
      exact ⟨n, hn, by omega⟩
    · rintro ⟨n, hn, rfl⟩
      exact ⟨⟨Int.ofNat n, Int.ofNat n⟩, ⟨n, hn, rfl⟩, by dsimp only; omega, by dsimp only; omega⟩

/-- Concrete C49 witness: `IntervalSet([65536, 100000])` builds cleanly with zero segfaults. -/
theorem typedIsetFromArr_65536_100000_safe :
    typedIsetFromArr emptyHeap .intsOnly [65536, 100000] =
      .ok [⟨65536, 65536⟩, ⟨100000, 100000⟩] := by
  decide

/-- Soundness 2 (C49): `typedIsetFromArr` NEVER segfaults for any constructor kind
    (`intsOnly`, `rangesOnly`, or `mixedUnion`) on well-typed inputs and yields canonical output. -/
theorem typedIsetFromArr_progress (h : Heap) (ctor : IsetCtorKind) (xs : List Nat)
    (hwf : ∀ el ∈ xs, IsetElemWf h ctor el) :
    ∃ norm, typedIsetFromArr h ctor xs = .ok norm ∧ CanonicalIntervals norm := by
  have hdec : ∃ ivs, typedIsetDecodeList h ctor xs = .ok ivs := by
    induction xs with
    | nil => exact ⟨[], rfl⟩
    | cons el rest ih =>
        have hel : IsetElemWf h ctor el := hwf el (List.mem_cons_self ..)
        have hrest : ∀ e ∈ rest, IsetElemWf h ctor e := fun e he =>
          hwf e (List.mem_cons_of_mem _ he)
        have ⟨ivs, hivs⟩ := ih hrest
        cases ctor with
        | intsOnly =>
            exact ⟨⟨Int.ofNat el, Int.ofNat el⟩ :: ivs, by
              simp [typedIsetDecodeList, typedIsetDecodeElem, hivs]⟩
        | rangesOnly =>
            rcases hel with ⟨hi48, tl, lo, hi, hmap⟩
            by_cases hle : lo ≤ hi
            · exact ⟨⟨Int.ofNat lo, Int.ofNat hi⟩ :: ivs, by
                simp [typedIsetDecodeList, typedIsetDecodeElem, hmap, hle, hivs]⟩
            · exact ⟨ivs, by
                simp [typedIsetDecodeList, typedIsetDecodeElem, hmap, hle, hivs]⟩
        | mixedUnion =>
            rcases hel with ⟨aux, hi48, tl, tag, pay, hmap, hrc⟩
            by_cases hbit : pairW1IsRc aux tl hi48 tag = true
            · rcases hrc hbit with ⟨hi2, tl2, lo, hi, hpay⟩
              by_cases hle : lo ≤ hi
              · exact ⟨⟨Int.ofNat lo, Int.ofNat hi⟩ :: ivs, by
                  simp [typedIsetDecodeList, typedIsetDecodeElem, hmap, hbit, hpay, hle, hivs]⟩
              · exact ⟨ivs, by
                  simp [typedIsetDecodeList, typedIsetDecodeElem, hmap, hbit, hpay, hle, hivs]⟩
            · have hbf : pairW1IsRc aux tl hi48 tag = false := by
                cases h : pairW1IsRc aux tl hi48 tag <;> simp_all
              exact ⟨⟨Int.ofNat pay, Int.ofNat pay⟩ :: ivs, by
                simp [typedIsetDecodeList, typedIsetDecodeElem, hmap, hbf, hivs]⟩
  rcases hdec with ⟨ivs, hivs⟩
  exact ⟨normIntervals ivs, by simp [typedIsetFromArr, hivs], normIntervals_canonical ivs⟩

/-- Concrete C49 mixed-union witness: `mixedUnion` with tag `0` carrying scalar `65536`
    (`pairTagNz` => `w1_is_rc = false`) and tag `1` carrying heap range `10..=20`
    (`pairTagNz` => `w1_is_rc = true`) succeeds with zero segfaults! -/
def c49MixedIsetHeap : Heap := fun addr =>
  if addr = 90000 then some (.pairObj .pairTagNz 0 [] 0 65536)
  else if addr = 90016 then some (.pairObj .pairTagNz 0 [] 1 90032)
  else if addr = 90032 then some (.pairObj .pairNone 0 [] 10 20)
  else none

theorem mixedUnion_iset_65536_and_range_safe :
    typedIsetFromArr c49MixedIsetHeap .mixedUnion [90000, 90016] =
      .ok [⟨10, 20⟩, ⟨65536, 65536⟩] := by
  decide

/-! ============================================================================
    PART 6: IEEE 754 `f64` EQUALITY & ELEMENT-KIND DISPATCH IN
            `s1_arr_contains` / `s1_arr_eq` (S51)
    ============================================================================ -/

/-- Exact IEEE 754 binary64 bit-field decomposition `(sign, exp, frac)` decoded from a 64-bit word. -/
structure F64Bits where
  sign : Bool
  exp  : Nat   -- 11-bit biased exponent (0..2047)
  frac : Nat   -- 52-bit significand (0..2^52 - 1)
deriving DecidableEq, Repr

/-- Decode a 64-bit unsigned word (`Nat`) into IEEE 754 `F64Bits`. -/
def F64Bits.ofWord (w : Nat) : F64Bits :=
  { sign := decide ((w / 9223372036854775808) % 2 = 1)
    exp  := (w / 4503599627370496) % 2048
    frac := w % 4503599627370496 }

/-- Canonical `+0.0` (`0x0000000000000000`) and `-0.0` (`0x8000000000000000`). -/
def F64_POS_ZERO_WORD : Nat := 0
def F64_NEG_ZERO_WORD : Nat := 9223372036854775808
/-- Canonical quiet NaN (`0x7FF8000000000000`). -/
def F64_QNAN_WORD     : Nat := 9221120237041090560

def F64Bits.isZero (f : F64Bits) : Bool :=
  decide (f.exp = 0) && decide (f.frac = 0)

def F64Bits.isNaN (f : F64Bits) : Bool :=
  decide (f.exp = 2047) && decide (f.frac ≠ 0)

/-- Exact IEEE 754 `==` on binary64 bit triples:
    - `NaN == x` is ALWAYS `false` (including `NaN == NaN`),
    - `-0.0 == +0.0` and `+0.0 == -0.0` are ALWAYS `true`,
    - all other bit patterns compare by exact bit equality. -/
def F64Bits.ieeeEq (a b : F64Bits) : Bool :=
  if a.isNaN || b.isNaN then false
  else if a.isZero && b.isZero then true
  else decide (a = b)

/-- Word-level IEEE 754 `f64` equality (`s1_f64_eq`). -/
def f64WordEq (a b : Nat) : Bool :=
  F64Bits.ieeeEq (F64Bits.ofWord a) (F64Bits.ofWord b)

/-- Legacy raw bit equality (`memcmp` / `va == vb` on `f64` words). -/
def rawWordEq (a b : Nat) : Bool := decide (a = b)

theorem ieeeEq_negZero_posZero :
    f64WordEq F64_NEG_ZERO_WORD F64_POS_ZERO_WORD = true ∧
    f64WordEq F64_POS_ZERO_WORD F64_NEG_ZERO_WORD = true := by
  decide

/-- Counterexample 7 (S51): legacy `memcmp` / `s1_scalar_eq` returns `false` on `-0.0 == +0.0`. -/
theorem rawWordEq_negZero_posZero_bug :
    rawWordEq F64_NEG_ZERO_WORD F64_POS_ZERO_WORD = false := by
  decide

theorem ieeeEq_qnan_false :
    f64WordEq F64_QNAN_WORD F64_QNAN_WORD = false := by
  decide

/-- Counterexample 8 (S51): legacy `memcmp` / `va == vb` returns `true` on `NaN == NaN`. -/
theorem rawWordEq_qnan_bug :
    rawWordEq F64_QNAN_WORD F64_QNAN_WORD = true := by
  decide

theorem F64Bits.ieeeEq_nan_left (a b : F64Bits) (ha : a.isNaN = true) :
    F64Bits.ieeeEq a b = false := by
  simp [F64Bits.ieeeEq, ha]

theorem F64Bits.ieeeEq_nan_right (a b : F64Bits) (hb : b.isNaN = true) :
    F64Bits.ieeeEq a b = false := by
  simp [F64Bits.ieeeEq, hb]

theorem F64Bits.ieeeEq_symm (a b : F64Bits) :
    F64Bits.ieeeEq a b = F64Bits.ieeeEq b a := by
  unfold F64Bits.ieeeEq
  by_cases ha : a.isNaN = true
  · simp [ha]
  · by_cases hb : b.isNaN = true
    · simp [ha, hb]
    · have haf : a.isNaN = false := by cases h : a.isNaN <;> simp_all
      have hbf : b.isNaN = false := by cases h : b.isNaN <;> simp_all
      simp only [haf, hbf, Bool.or_self, Bool.false_eq_true, ↓reduceIte]
      by_cases hza : a.isZero = true
      · by_cases hzb : b.isZero = true
        · simp [hza, hzb]
        · have hzbf : b.isZero = false := by cases h : b.isZero <;> simp_all
          simp [hza, hzbf, eq_comm]
      · have hzaf : a.isZero = false := by cases h : a.isZero <;> simp_all
        simp [hzaf, eq_comm]

theorem F64Bits.ieeeEq_refl_nonNaN (a : F64Bits) (h : a.isNaN = false) :
    F64Bits.ieeeEq a a = true := by
  unfold F64Bits.ieeeEq
  simp [h]

theorem F64Bits.ieeeEq_trans (a b c : F64Bits)
    (hab : F64Bits.ieeeEq a b = true) (hbc : F64Bits.ieeeEq b c = true) :
    F64Bits.ieeeEq a c = true := by
  unfold F64Bits.ieeeEq at hab hbc ⊢
  by_cases ha : a.isNaN = true
  · simp [ha] at hab
  · by_cases hb : b.isNaN = true
    · simp [hb] at hab
    · by_cases hc : c.isNaN = true
      · simp [hc] at hbc
      · have haf : a.isNaN = false := by cases h : a.isNaN <;> simp_all
        have hbf : b.isNaN = false := by cases h : b.isNaN <;> simp_all
        have hcf : c.isNaN = false := by cases h : c.isNaN <;> simp_all
        simp only [haf, hbf, hcf, Bool.or_self, Bool.false_eq_true, ↓reduceIte] at hab hbc ⊢
        by_cases hzab : (a.isZero && b.isZero) = true
        · have hza : a.isZero = true := (Bool.and_eq_true _ _).mp hzab |>.1
          have hzb : b.isZero = true := (Bool.and_eq_true _ _).mp hzab |>.2
          by_cases hzbc : (b.isZero && c.isZero) = true
          · have hzc : c.isZero = true := (Bool.and_eq_true _ _).mp hzbc |>.2
            simp [hza, hzc]
          · simp only [hzbc, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hbc
            subst hbc
            simp [hza, hzb]
        · simp only [hzab, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hab
          subst hab
          exact hbc

/-- 4-way element kind for `s1_arr_contains` and `s1_arr_eq` (S51). -/
inductive ArrElemKind where
  | scalarInt  -- `int`, `bool`, `char`, enum tag
  | float64    -- `f64`: IEEE `-0.0 == +0.0`, `NaN != NaN`
  | strBytes   -- `str`, `bytes`: deep byte equality (`typedValEq ... true`)
  | composite  -- tuples, records, structs, nested arrays, maps, sets, unions (`typedValEq ... true`)
deriving DecidableEq, Repr

def ArrElemKind.isRc : ArrElemKind → Bool
  | .scalarInt => false
  | .float64   => false
  | .strBytes  => true
  | .composite => true

/-- Element-kind equality dispatcher for `s1_arr_contains` and `s1_arr_eq`. -/
def arrElemEq (h : Heap) (fuel : Nat) : ArrElemKind → Nat → Nat → EvalResult Bool
  | .scalarInt, a, b => .ok (decide (a = b))
  | .float64,   a, b => .ok (f64WordEq a b)
  | .strBytes,  a, b => typedValEq h fuel true a b
  | .composite, a, b => typedValEq h fuel true a b

/-- Element-kind dispatched `s1_arr_contains`. -/
def arrContains (h : Heap) (fuel : Nat) (ek : ArrElemKind) :
    List Nat → Nat → EvalResult Bool
  | [], _ => .ok false
  | x :: xs, target =>
      match arrElemEq h fuel ek x target with
      | .segfault => .segfault
      | .ok true  => .ok true
      | .ok false => arrContains h fuel ek xs target

/-- Element-kind dispatched `s1_arr_eq`. -/
def arrEq (h : Heap) (fuel : Nat) (ek : ArrElemKind) :
    List Nat → List Nat → EvalResult Bool
  | [], [] => .ok true
  | x :: xs, y :: ys =>
      match arrElemEq h fuel ek x y with
      | .segfault => .segfault
      | .ok false => .ok false
      | .ok true  => arrEq h fuel ek xs ys
  | _, _ => .ok false

/-- Legacy 2-way `s1_arr_contains` (`is_str` only: falls back to raw scalar equality for
    `f64` and `composite`!). -/
def legacyArrContains (h : Heap) (fuel : Nat) (isStr : Bool) :
    List Nat → Nat → EvalResult Bool
  | [], _ => .ok false
  | x :: xs, target =>
      let eqRes := if isStr then typedValEq h fuel true x target else .ok (decide (x = target))
      match eqRes with
      | .segfault => .segfault
      | .ok true  => .ok true
      | .ok false => legacyArrContains h fuel isStr xs target

/-- Legacy `memcmp`-style `s1_arr_eq` on flat scalar/float arrays. -/
def legacyFlatArrEq : List Nat → List Nat → Bool
  | [], [] => true
  | x :: xs, y :: ys => decide (x = y) && legacyFlatArrEq xs ys
  | _, _ => false

/-- Counterexample 9 (S51): legacy `s1_arr_contains` fails on composite elements
    (`c49DemoHeap` pairs `70016` and `70032` are structurally equal at distinct addresses),
    while typed `arrContains` with `.composite` returns `.ok true`! -/
theorem legacy_vs_typed_arrContains_composite :
    legacyArrContains c49DemoHeap 4 false [70016] 70032 = .ok false ∧
    arrContains c49DemoHeap 4 .composite [70016] 70032 = .ok true := by
  decide

/-- Counterexample 10 (S51): legacy `s1_arr_contains` and `legacyFlatArrEq` fail on
    `[-0.0]` vs `+0.0` and `[NaN]` vs `[NaN]`, while typed `.float64` dispatch enforces IEEE 754! -/
theorem legacy_vs_typed_f64_arr_ops :
    legacyArrContains emptyHeap 4 false [F64_NEG_ZERO_WORD] F64_POS_ZERO_WORD = .ok false ∧
    arrContains emptyHeap 4 .float64 [F64_NEG_ZERO_WORD] F64_POS_ZERO_WORD = .ok true ∧
    legacyFlatArrEq [F64_NEG_ZERO_WORD] [F64_POS_ZERO_WORD] = false ∧
    arrEq emptyHeap 4 .float64 [F64_NEG_ZERO_WORD] [F64_POS_ZERO_WORD] = .ok true ∧
    legacyFlatArrEq [F64_QNAN_WORD] [F64_QNAN_WORD] = true ∧
    arrEq emptyHeap 4 .float64 [F64_QNAN_WORD] [F64_QNAN_WORD] = .ok false := by
  decide

/-- Well-typedness of an element list under `ek : ArrElemKind`. -/
def ElemListWf (h : Heap) (rank : Nat → Nat) (fuel : Nat) (ek : ArrElemKind)
    (xs : List Nat) : Prop :=
  ∀ x ∈ xs, WordWf h rank fuel ek.isRc x

theorem arrElemEq_progress (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank)
    (fuel : Nat) (ek : ArrElemKind) (a b : Nat)
    (ha : WordWf h rank fuel ek.isRc a) (hb : WordWf h rank fuel ek.isRc b) :
    ∃ r, arrElemEq h fuel ek a b = .ok r := by
  cases ek with
  | scalarInt => exact ⟨decide (a = b), rfl⟩
  | float64   => exact ⟨f64WordEq a b, rfl⟩
  | strBytes  => exact typedValEq_progress h rank hr fuel true a b ha hb
  | composite => exact typedValEq_progress h rank hr fuel true a b ha hb

theorem arrElemEq_symm (h : Heap) (fuel : Nat) (ek : ArrElemKind) (a b : Nat) (r : Bool)
    (hab : arrElemEq h fuel ek a b = .ok r) :
    arrElemEq h fuel ek b a = .ok r := by
  cases ek with
  | scalarInt =>
      simp only [arrElemEq, EvalResult.ok.injEq] at hab ⊢
      rw [← hab]; by_cases heq : a = b <;> simp [heq, eq_comm]
  | float64 =>
      simp only [arrElemEq, f64WordEq, EvalResult.ok.injEq] at hab ⊢
      rw [F64Bits.ieeeEq_symm, hab]
  | strBytes  => exact typedValEq_symm h fuel true a b r hab
  | composite => exact typedValEq_symm h fuel true a b r hab

theorem arrElemEq_trans (h : Heap) (fuel : Nat) (ek : ArrElemKind) (a b c : Nat)
    (hab : arrElemEq h fuel ek a b = .ok true)
    (hbc : arrElemEq h fuel ek b c = .ok true) :
    arrElemEq h fuel ek a c = .ok true := by
  cases ek with
  | scalarInt =>
      simp only [arrElemEq, EvalResult.ok.injEq, decide_eq_true_eq] at hab hbc ⊢
      exact hab.trans hbc
  | float64 =>
      simp only [arrElemEq, f64WordEq, EvalResult.ok.injEq] at hab hbc ⊢
      exact F64Bits.ieeeEq_trans _ _ _ hab hbc
  | strBytes  => exact typedValEq_trans h fuel true a b c hab hbc
  | composite => exact typedValEq_trans h fuel true a b c hab hbc

/-- Progress (Zero Segfaults) for `arrContains` across all 4 element kinds. -/
theorem arrContains_progress (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank)
    (fuel : Nat) (ek : ArrElemKind) (xs : List Nat) (target : Nat)
    (hxs : ElemListWf h rank fuel ek xs) (ht : WordWf h rank fuel ek.isRc target) :
    ∃ r, arrContains h fuel ek xs target = .ok r := by
  induction xs with
  | nil => exact ⟨false, rfl⟩
  | cons x xs ih =>
      have hx := hxs x (List.mem_cons_self ..)
      have ⟨r0, hr0⟩ := arrElemEq_progress h rank hr fuel ek x target hx ht
      simp only [arrContains, hr0]
      cases r0 with
      | true => exact ⟨true, rfl⟩
      | false =>
          exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

/-- Exact membership characterization of `arrContains`. -/
theorem arrContains_iff_exists (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank)
    (fuel : Nat) (ek : ArrElemKind) (xs : List Nat) (target : Nat)
    (hxs : ElemListWf h rank fuel ek xs) (ht : WordWf h rank fuel ek.isRc target) :
    arrContains h fuel ek xs target = .ok true ↔
      ∃ x ∈ xs, arrElemEq h fuel ek x target = .ok true := by
  induction xs with
  | nil => simp [arrContains]
  | cons x xs ih =>
      have hx := hxs x (List.mem_cons_self ..)
      have hrest : ElemListWf h rank fuel ek xs := fun y hy =>
        hxs y (List.mem_cons_of_mem _ hy)
      have ⟨r0, hr0⟩ := arrElemEq_progress h rank hr fuel ek x target hx ht
      simp only [arrContains, hr0, List.mem_cons, exists_eq_or_imp]
      cases r0 with
      | true => simp
      | false =>
          rw [ih hrest]
          simp

/-- Progress (Zero Segfaults) for `arrEq` across all 4 element kinds. -/
theorem arrEq_progress (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank)
    (fuel : Nat) (ek : ArrElemKind) (xs ys : List Nat)
    (hxs : ElemListWf h rank fuel ek xs) (hys : ElemListWf h rank fuel ek ys) :
    ∃ r, arrEq h fuel ek xs ys = .ok r := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact ⟨true, rfl⟩
      | cons _ _ => exact ⟨false, rfl⟩
  | cons x xs ih =>
      cases ys with
      | nil => exact ⟨false, rfl⟩
      | cons y ys =>
          have hx := hxs x (List.mem_cons_self ..)
          have hy := hys y (List.mem_cons_self ..)
          have ⟨r0, hr0⟩ := arrElemEq_progress h rank hr fuel ek x y hx hy
          simp only [arrEq, hr0]
          cases r0 with
          | false => exact ⟨false, rfl⟩
          | true =>
              exact ih ys
                (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
                (fun b hb => hys b (List.mem_cons_of_mem _ hb))

/-- Arrays of different lengths never compare equal under `arrEq`. -/
theorem arrEq_len_ne_false (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank)
    (fuel : Nat) (ek : ArrElemKind) (xs ys : List Nat)
    (hxs : ElemListWf h rank fuel ek xs) (hys : ElemListWf h rank fuel ek ys)
    (hne : xs.length ≠ ys.length) :
    arrEq h fuel ek xs ys = .ok false := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => exact absurd rfl hne
      | cons _ _ => rfl
  | cons x xs ih =>
      cases ys with
      | nil => rfl
      | cons y ys =>
          have hx := hxs x (List.mem_cons_self ..)
          have hy := hys y (List.mem_cons_self ..)
          have ⟨r0, hr0⟩ := arrElemEq_progress h rank hr fuel ek x y hx hy
          simp only [arrEq, hr0]
          cases r0 with
          | false => rfl
          | true =>
              have hne' : xs.length ≠ ys.length := by
                simp only [List.length_cons] at hne; omega
              exact ih ys
                (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
                (fun b hb => hys b (List.mem_cons_of_mem _ hb))
                hne'

/-- Symmetry of `arrEq`. -/
theorem arrEq_symm (h : Heap) (fuel : Nat) (ek : ArrElemKind) (xs ys : List Nat) (r : Bool)
    (hxy : arrEq h fuel ek xs ys = .ok r) :
    arrEq h fuel ek ys xs = .ok r := by
  induction xs generalizing ys with
  | nil =>
      cases ys <;> simp [arrEq] at hxy ⊢ <;> exact hxy
  | cons x xs ih =>
      cases ys with
      | nil => simp [arrEq] at hxy ⊢; exact hxy
      | cons y ys =>
          simp only [arrEq] at hxy ⊢
          cases hr0 : arrElemEq h fuel ek x y with
          | segfault => simp [hr0] at hxy
          | ok b0 =>
              rw [arrElemEq_symm h fuel ek x y b0 hr0]
              cases b0 with
              | false => simp [hr0] at hxy; simp [hxy]
              | true => simp [hr0] at hxy; exact ih ys hxy

/-- Transitivity of `arrEq`. -/
theorem arrEq_trans (h : Heap) (fuel : Nat) (ek : ArrElemKind) (xs ys zs : List Nat)
    (hxy : arrEq h fuel ek xs ys = .ok true)
    (hyz : arrEq h fuel ek ys zs = .ok true) :
    arrEq h fuel ek xs zs = .ok true := by
  induction xs generalizing ys zs with
  | nil =>
      cases ys <;> cases zs <;> simp [arrEq] at hxy hyz ⊢
  | cons x xs ih =>
      cases ys <;> cases zs <;> simp only [arrEq] at hxy hyz ⊢
      all_goals try cases hxy
      all_goals try cases hyz
      rename_i y ys z zs
      cases hr1 : arrElemEq h fuel ek x y with
      | segfault => simp [hr1] at hxy
      | ok b1 =>
          cases b1 with
          | false => simp [hr1] at hxy
          | true =>
              simp only [hr1] at hxy
              cases hr2 : arrElemEq h fuel ek y z with
              | segfault => simp [hr2] at hyz
              | ok b2 =>
                  cases b2 with
                  | false => simp [hr2] at hyz
                  | true =>
                      simp only [hr2] at hyz
                      rw [arrElemEq_trans h fuel ek x y z hr1 hr2]
                      exact ih ys zs hxy hyz

/-- Reflexivity of `arrEq` for all non-float element kinds (`scalarInt`, `strBytes`, `composite`). -/
theorem arrEq_refl_nonFloat (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank)
    (fuel : Nat) (ek : ArrElemKind) (hne : ek ≠ .float64) (xs : List Nat)
    (hxs : ElemListWf h rank fuel ek xs) :
    arrEq h fuel ek xs xs = .ok true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := hxs x (List.mem_cons_self ..)
      have heq : arrElemEq h fuel ek x x = .ok true := by
        cases ek with
        | scalarInt => simp [arrElemEq]
        | float64   => exact absurd rfl hne
        | strBytes  => exact typedValEq_refl h rank hr fuel true x hx
        | composite => exact typedValEq_refl h rank hr fuel true x hx
      simp only [arrEq, heq]
      exact ih (fun y hy => hxs y (List.mem_cons_of_mem _ hy))

/-- Reflexivity of `arrEq` on `f64` arrays whenever no element is NaN. -/
theorem arrEq_refl_float_noNaN (h : Heap) (fuel : Nat) (xs : List Nat)
    (hnoNaN : ∀ x ∈ xs, (F64Bits.ofWord x).isNaN = false) :
    arrEq h fuel .float64 xs xs = .ok true := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
      have hx := hnoNaN x (List.mem_cons_self ..)
      simp only [arrEq, arrElemEq, f64WordEq, F64Bits.ieeeEq_refl_nonNaN _ hx]
      exact ih (fun y hy => hnoNaN y (List.mem_cons_of_mem _ hy))

/-- Congruence of `arrContains` under `arrEq` (S51):
    if two arrays are equal under `arrEq h fuel ek`, then `arrContains` agrees on every target! -/
theorem arrEq_congr_arrContains (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank)
    (fuel : Nat) (ek : ArrElemKind) (xs ys : List Nat) (target : Nat)
    (hxs : ElemListWf h rank fuel ek xs) (hys : ElemListWf h rank fuel ek ys)
    (ht : WordWf h rank fuel ek.isRc target)
    (heq : arrEq h fuel ek xs ys = .ok true) :
    arrContains h fuel ek xs target = arrContains h fuel ek ys target := by
  induction xs generalizing ys with
  | nil =>
      cases ys with
      | nil => rfl
      | cons _ _ => simp [arrEq] at heq
  | cons x xs ih =>
      cases ys with
      | nil => simp [arrEq] at heq
      | cons y ys =>
          simp only [arrEq] at heq
          cases hxy : arrElemEq h fuel ek x y with
          | segfault => simp [hxy] at heq
          | ok bxy =>
              cases bxy with
              | false => simp [hxy] at heq
              | true =>
                  simp only [hxy] at heq
                  have hx := hxs x (List.mem_cons_self ..)
                  have hy := hys y (List.mem_cons_self ..)
                  have ⟨rx, hrx⟩ := arrElemEq_progress h rank hr fuel ek x target hx ht
                  have ⟨ry, hry⟩ := arrElemEq_progress h rank hr fuel ek y target hy ht
                  have hreq : rx = ry := by
                    cases rx <;> cases ry
                    · rfl
                    · exfalso
                      have hxt := arrElemEq_trans h fuel ek x y target hxy hry
                      rw [hrx] at hxt; cases hxt
                    · exfalso
                      have hyx := arrElemEq_symm h fuel ek x y true hxy
                      have hyt := arrElemEq_trans h fuel ek y x target hyx hrx
                      rw [hry] at hyt; cases hyt
                    · rfl
                  subst hreq
                  simp only [arrContains, hrx, hry]
                  cases rx with
                  | true => rfl
                  | false =>
                      exact ih ys
                        (fun a ha => hxs a (List.mem_cons_of_mem _ ha))
                        (fun b hb => hys b (List.mem_cons_of_mem _ hb))
                        heq

/-! ============================================================================
    PART 7: END-TO-END C49 + S51 MASTER SOUNDNESS THEOREM
    ============================================================================ -/

/-- Master Soundness Theorem for CLAUDE_AUDIT C49 & S51:
    1. Box-header `S1_PAIR_W1_RC` / `ptrMask` / `elemRc` discrimination in `typedValEq`,
       `typedValHash`, and `typedValCmp` is segfault-free on all ranked heaps and arbitrary
       64-bit scalars (including `>= 65536` divisible by `8`), preserves hash congruence
       and total-order equivalence;
    2. Typed `IntervalSet` constructors (`intsOnly`, `rangesOnly`, `mixedUnion`) are
       segfault-free and produce canonical sorted non-adjacent interval sets;
    3. Element-kind dispatch in `arrContains` and `arrEq` is segfault-free, enforces
       IEEE 754 `-0.0 == +0.0` and `NaN != NaN`, performs deep composite equality,
       and makes `arrContains` congruent under `arrEq`. -/
theorem stage1_c49_s51_master_soundness
    (h : Heap) (rank : Nat → Nat) (hr : HeapRanked h rank) (fuel : Nat) :
    (∀ a b : Nat,
        typedValEq h fuel false a b = .ok (decide (a = b)) ∧
        typedValHash h fuel false a = .ok (mixWord a) ∧
        typedValCmp h fuel false a b = .ok (cmpNat a b)) ∧
    (∀ isRc a b,
        WordWf h rank fuel isRc a → WordWf h rank fuel isRc b →
        (∃ r, typedValEq h fuel isRc a b = .ok r) ∧
        (∃ hv, typedValHash h fuel isRc a = .ok hv) ∧
        (∃ ord, typedValCmp h fuel isRc a b = .ok ord) ∧
        (typedValCmp h fuel isRc a b = .ok .eq ↔ typedValEq h fuel isRc a b = .ok true) ∧
        (typedValEq h fuel isRc a b = .ok true →
          typedValHash h fuel isRc a = typedValHash h fuel isRc b)) ∧
    (∀ ctor xs,
        (∀ el ∈ xs, IsetElemWf h ctor el) →
        ∃ norm, typedIsetFromArr h ctor xs = .ok norm ∧ CanonicalIntervals norm) ∧
    (f64WordEq F64_NEG_ZERO_WORD F64_POS_ZERO_WORD = true ∧
     f64WordEq F64_QNAN_WORD F64_QNAN_WORD = false ∧
     (∀ ek xs ys target,
        ElemListWf h rank fuel ek xs → ElemListWf h rank fuel ek ys →
        WordWf h rank fuel ek.isRc target →
        arrEq h fuel ek xs ys = .ok true →
        arrContains h fuel ek xs target = arrContains h fuel ek ys target)) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b
    exact ⟨typedValEq_scalar_no_segfault h fuel a b,
           typedValHash_scalar_no_segfault h fuel a,
           typedValCmp_scalar_no_segfault h fuel a b⟩
  · intro isRc a b ha hb
    exact ⟨typedValEq_progress h rank hr fuel isRc a b ha hb,
           typedValHash_progress h rank hr fuel isRc a ha,
           typedValCmp_progress h rank hr fuel isRc a b ha hb,
           typedValCmp_eq_iff_valEq h rank hr fuel isRc a b ha hb,
           typedValHash_congr h fuel isRc a b⟩
  · intro ctor xs hwf
    exact typedIsetFromArr_progress h ctor xs hwf
  · refine ⟨ieeeEq_negZero_posZero.1, ieeeEq_qnan_false, ?_⟩
    intro ek xs ys target hxs hys ht heq
    exact arrEq_congr_arrContains h rank hr fuel ek xs ys target hxs hys ht heq

end ZedVerify.Stage1C49S51TypedBoxEqContainsSound
