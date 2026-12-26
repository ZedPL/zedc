/-
  Wave 88 — Audit S90: Parameterized Union Runtime Type-Tag Injectivity & Dispatch Soundness
  (`verify/lean/UnionParamTypeTagDistinctSound.lean`).

  Standalone, zero-trust Lean 4.36.0 proof (pure `Init` only; zero Mathlib; zero escape hatches:
  no `sorry`, no `admit`, no `axiom`, no `unsafe`, no `implemented_by`, no `partial`, no
  `native_decide`).

  Mirrors `zed/selfhost/stage1_driver/lower_union.zed` (`s1_canon_ty_d`, `s1_non_atom_tag_key`,
  `s1_non_atom_tag_id`), `zed/selfhost/stage1_driver/s1_types.zed` (`atom_tag_id` 31-bit FNV-1a),
  and `zed/selfhost/stage1_driver/lower_is.zed` (`emit_type_test` / `match (a is T)` dispatch).

  Main results:
  1. Structural prefix-freeness & global injectivity of canonical token encoding
     (`encodeToks_prefix_free`, `encodeToks_injective`) over arbitrarily nested `ParamType` trees.
  2. Constructor-specific injectivity & distinctness theorems for `[T]`, `[[T]]` (and `nestArray n T`),
     `(T1, T2)`, `Map(K, V)`, `Set(T)`, `Fn(Ps -> R)`, and cross-constructor separation.
  3. Exactness & injectivity of depth-bounded encoding (`encodeToksD`) when `typeDepth t ≤ d`.
  4. Exact 31-bit FNV-1a runtime tag hashing (`fnv1a31_pos`, `fnv1a31_le_mask31`) guaranteeing
     every runtime tag lies in `[1, 2147483647]` (disjoint from the untagged sentinel `0`).
  5. Soundness, uniqueness, no-false-positive, order-independence, and exhaustiveness of runtime
     `is` tests and `match (a is T)` dispatch (`evalIs_iff_eq_of_injective`,
     `evalMatchIs_unique_dispatch`, `evalMatchIs_no_false_positive`,
     `evalMatchIs_order_independent`, `evalMatchIs_exhaustive_total`).
  6. Computable bridge (`allDistinctTags_sound`) plus concrete `rfl`/`decide` witnesses verifying
     Zed's exact canonical string keys and 31-bit FNV-1a tags distinguish `[int]` vs `[f64]` vs
     `[Utf8String]`, `(int, int)` vs `(Utf8String, int)`, `Map(K1, V1)` vs `Map(K2, V2)`, and
     nested `[[int]]` vs `[[f64]]`, and dispatch `match (a is T)` to the unique matching arm.
  7. Six concrete negative-control refutation theorems (`neg_ctrl_1`..`neg_ctrl_6`) proving that
     shallow constructor-only tagging, arity-only tuple tagging, 1-level shallow tagging, and
     under-budgeted depth truncation all cause tag collisions and misdispatch `is` / `match (a is T)`.
-/

namespace UnionParamTypeTagDistinctSound

/-! ## 1. Parameterized Type AST & Structural Depth -/

/-- Parameterized Zed static type AST for runtime union discriminator analysis. -/
inductive ParamType where
  | tInt
  | tF64
  | tBool
  | tStr
  | tBytes
  | tUnit
  | tRat
  | tStruct (name : String)
  | tArray (elem : ParamType)
  | tTuple (elems : List ParamType)
  | tMap (key : ParamType) (val : ParamType)
  | tSet (elem : ParamType)
  | tRecord (fields : List (String × ParamType))
  | tFn (params : List ParamType) (ret : ParamType)
  | tAtom (name : String)
  | tAtomVal (name : String) (payload : ParamType)
  | tUnion (members : List ParamType)
  deriving Repr

/-- `n`-fold nested array constructor `[... [t] ...]`. -/
def nestArray : Nat → ParamType → ParamType
  | 0, t => t
  | n + 1, t => .tArray (nestArray n t)

mutual
  /-- Exact structural depth of a `ParamType` tree. -/
  def typeDepth : ParamType → Nat
    | .tInt | .tF64 | .tBool | .tStr | .tBytes | .tUnit | .tRat
    | .tStruct _ | .tAtom _ => 1
    | .tArray e => typeDepth e + 1
    | .tSet e => typeDepth e + 1
    | .tAtomVal _ p => typeDepth p + 1
    | .tMap k v => max (typeDepth k) (typeDepth v) + 1
    | .tTuple ts => listDepth ts + 1
    | .tRecord fs => fieldsDepth fs + 1
    | .tFn ps r => max (listDepth ps) (typeDepth r) + 1
    | .tUnion ms => listDepth ms + 1

  /-- Maximum structural depth across a list of types. -/
  def listDepth : List ParamType → Nat
    | [] => 0
    | t :: ts => max (typeDepth t) (listDepth ts)

  /-- Maximum structural depth across a list of named record fields. -/
  def fieldsDepth : List (String × ParamType) → Nat
    | [] => 0
    | (_, t) :: fs => max (typeDepth t) (fieldsDepth fs)
end

/-- `typeDepth` of an `n`-fold nested array increases by exactly `n`. -/
theorem typeDepth_nestArray (n : Nat) (t : ParamType) :
    typeDepth (nestArray n t) = typeDepth t + n := by
  induction n with
  | zero => rfl
  | succ k ih =>
    simp [nestArray, typeDepth, ih, Nat.add_assoc]

/-! ## 2. Prefix-Free Structural Token Encoding & Global Injectivity -/

/-- Unambiguous structural tokens for canonical recursive type serialization. -/
inductive TagTok where
  | kInt
  | kF64
  | kBool
  | kStr
  | kBytes
  | kUnit
  | kRat
  | kStruct (name : String)
  | kArrOpen
  | kArrClose
  | kSetOpen
  | kSetClose
  | kMapOpen
  | kMapSep
  | kMapClose
  | kTupOpen
  | kTupCons
  | kTupEnd
  | kRecOpen
  | kRecField (name : String)
  | kRecEnd
  | kFnOpen
  | kFnArrow
  | kFnClose
  | kAtom (name : String)
  | kAtomValOpen (name : String)
  | kAtomValClose
  | kUnionOpen
  | kUnionEnd
  | kTrunc
  deriving Repr, DecidableEq

mutual
  /-- Full recursive structural token encoding of a `ParamType`. -/
  def encodeToks : ParamType → List TagTok
    | .tInt => [.kInt]
    | .tF64 => [.kF64]
    | .tBool => [.kBool]
    | .tStr => [.kStr]
    | .tBytes => [.kBytes]
    | .tUnit => [.kUnit]
    | .tRat => [.kRat]
    | .tStruct s => [.kStruct s]
    | .tAtom a => [.kAtom a]
    | .tAtomVal a p => .kAtomValOpen a :: encodeToks p ++ [.kAtomValClose]
    | .tArray e => .kArrOpen :: encodeToks e ++ [.kArrClose]
    | .tSet e => .kSetOpen :: encodeToks e ++ [.kSetClose]
    | .tMap k v => .kMapOpen :: encodeToks k ++ (.kMapSep :: encodeToks v ++ [.kMapClose])
    | .tTuple ts => .kTupOpen :: encodeListToks ts
    | .tRecord fs => .kRecOpen :: encodeFieldsToks fs
    | .tFn ps r => .kFnOpen :: encodeListToks ps ++ (.kFnArrow :: encodeToks r ++ [.kFnClose])
    | .tUnion ms => .kUnionOpen :: encodeListToks ms ++ [.kUnionEnd]

  /-- Delimited token encoding of a list of `ParamType`s. -/
  def encodeListToks : List ParamType → List TagTok
    | [] => [.kTupEnd]
    | t :: ts => .kTupCons :: encodeToks t ++ encodeListToks ts

  /-- Delimited token encoding of record fields. -/
  def encodeFieldsToks : List (String × ParamType) → List TagTok
    | [] => [.kRecEnd]
    | (nm, t) :: fs => .kRecField nm :: encodeToks t ++ encodeFieldsToks fs
end

/-- Every encoded type token stream is non-empty. -/
theorem encodeToks_nonempty (t : ParamType) : encodeToks t ≠ [] := by
  cases t <;> simp [encodeToks]

mutual
  /-- **Prefix-Freeness (Types)**:
      If `encodeToks t1 ++ r1 = encodeToks t2 ++ r2`, then `t1 = t2` and `r1 = r2`. -/
  theorem encodeToks_prefix_free (t1 t2 : ParamType) (r1 r2 : List TagTok)
      (h : encodeToks t1 ++ r1 = encodeToks t2 ++ r2) :
      t1 = t2 ∧ r1 = r2 := by
    cases t1 <;> cases t2 <;> simp [encodeToks, List.cons_append, List.append_assoc] at h
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · exact ⟨rfl, h⟩
    · rcases h with ⟨hs, hr⟩
      exact ⟨congrArg ParamType.tStruct hs, hr⟩
    · have ⟨he, hr⟩ := encodeToks_prefix_free _ _ (.kArrClose :: r1) (.kArrClose :: r2) h
      injection hr with _ hr'
      exact ⟨congrArg ParamType.tArray he, hr'⟩
    · have ⟨hl, hr⟩ := encodeListToks_prefix_free _ _ r1 r2 h
      exact ⟨congrArg ParamType.tTuple hl, hr⟩
    · have ⟨hk, hrest⟩ := encodeToks_prefix_free _ _ _ _ h
      injection hrest with _ hrest'
      have ⟨hv, hr⟩ := encodeToks_prefix_free _ _ (.kMapClose :: r1) (.kMapClose :: r2) hrest'
      injection hr with _ hr'
      exact ⟨by rw [hk, hv], hr'⟩
    · have ⟨he, hr⟩ := encodeToks_prefix_free _ _ (.kSetClose :: r1) (.kSetClose :: r2) h
      injection hr with _ hr'
      exact ⟨congrArg ParamType.tSet he, hr'⟩
    · have ⟨hf, hr⟩ := encodeFieldsToks_prefix_free _ _ r1 r2 h
      exact ⟨congrArg ParamType.tRecord hf, hr⟩
    · have ⟨hp, hrest⟩ := encodeListToks_prefix_free _ _ _ _ h
      injection hrest with _ hrest'
      have ⟨hret, hr⟩ := encodeToks_prefix_free _ _ (.kFnClose :: r1) (.kFnClose :: r2) hrest'
      injection hr with _ hr'
      exact ⟨by rw [hp, hret], hr'⟩
    · rcases h with ⟨ha, hr⟩
      exact ⟨congrArg ParamType.tAtom ha, hr⟩
    · rcases h with ⟨ha, hrest⟩
      have ⟨hp, hr⟩ := encodeToks_prefix_free _ _ (.kAtomValClose :: r1) (.kAtomValClose :: r2) hrest
      injection hr with _ hr'
      exact ⟨by rw [ha, hp], hr'⟩
    · have ⟨hm, hr⟩ := encodeListToks_prefix_free _ _ (.kUnionEnd :: r1) (.kUnionEnd :: r2) h
      injection hr with _ hr'
      exact ⟨congrArg ParamType.tUnion hm, hr'⟩
  termination_by sizeOf t1

  /-- **Prefix-Freeness (Type Lists)**:
      If `encodeListToks xs ++ r1 = encodeListToks ys ++ r2`, then `xs = ys` and `r1 = r2`. -/
  theorem encodeListToks_prefix_free (xs ys : List ParamType) (r1 r2 : List TagTok)
      (h : encodeListToks xs ++ r1 = encodeListToks ys ++ r2) :
      xs = ys ∧ r1 = r2 := by
    cases xs <;> cases ys <;> simp [encodeListToks, List.cons_append, List.append_assoc] at h
    · exact ⟨rfl, h⟩
    · have ⟨ht, hrest⟩ := encodeToks_prefix_free _ _ _ _ h
      have ⟨htl, hr⟩ := encodeListToks_prefix_free _ _ r1 r2 hrest
      exact ⟨by rw [ht, htl], hr⟩
  termination_by sizeOf xs

  /-- **Prefix-Freeness (Record Fields)**:
      If `encodeFieldsToks xs ++ r1 = encodeFieldsToks ys ++ r2`, then `xs = ys` and `r1 = r2`. -/
  theorem encodeFieldsToks_prefix_free :
      ∀ (xs ys : List (String × ParamType)) (r1 r2 : List TagTok),
      encodeFieldsToks xs ++ r1 = encodeFieldsToks ys ++ r2 →
      xs = ys ∧ r1 = r2
    | [], [], r1, r2, h => by
      simp [encodeFieldsToks] at h
      exact ⟨rfl, h⟩
    | [], (_, _) :: _, _, _, h => by
      simp [encodeFieldsToks] at h
    | (_, _) :: _, [], _, _, h => by
      simp [encodeFieldsToks] at h
    | (n1, t1) :: rest1, (n2, t2) :: rest2, r1, r2, h => by
      simp [encodeFieldsToks, List.cons_append, List.append_assoc] at h
      rcases h with ⟨hn, hrest⟩
      have ⟨ht, hrest2⟩ := encodeToks_prefix_free t1 t2 (encodeFieldsToks rest1 ++ r1) (encodeFieldsToks rest2 ++ r2) hrest
      have ⟨htl, hr⟩ := encodeFieldsToks_prefix_free rest1 rest2 r1 r2 hrest2
      exact ⟨by rw [hn, ht, htl], hr⟩
  termination_by xs => sizeOf xs
end

/-- **Global Structural Injectivity**:
    Equal structural token encodings imply identical `ParamType` ASTs. -/
theorem encodeToks_injective {t1 t2 : ParamType} (h : encodeToks t1 = encodeToks t2) :
    t1 = t2 := by
  have h' : encodeToks t1 ++ [] = encodeToks t2 ++ [] := by simpa using h
  exact (encodeToks_prefix_free t1 t2 [] [] h').1

/-- Kernel-verified `DecidableEq` for `ParamType` derived directly from `encodeToks_injective`. -/
instance : DecidableEq ParamType := fun t1 t2 =>
  if h : encodeToks t1 = encodeToks t2 then
    isTrue (encodeToks_injective h)
  else
    isFalse (fun heq => h (congrArg encodeToks heq))

/-- Contrapositive of global structural injectivity: distinct types produce distinct encodings. -/
theorem encodeToks_ne_of_ne {t1 t2 : ParamType} (hne : t1 ≠ t2) :
    encodeToks t1 ≠ encodeToks t2 := by
  intro heq
  exact hne (encodeToks_injective heq)

/-! ## 3. Parameterized Container Injectivity & Cross-Constructor Separation -/

/-- Array tag injectivity: `[a]` and `[b]` share an encoding iff `a = b`. -/
theorem encodeToks_array_iff (a b : ParamType) :
    encodeToks (.tArray a) = encodeToks (.tArray b) ↔ a = b := by
  constructor
  · intro h
    have heq := encodeToks_injective h
    injection heq
  · intro h
    rw [h]

/-- Array tag distinctness: `a ≠ b → encodeToks [a] ≠ encodeToks [b]`. -/
theorem encodeToks_array_ne {a b : ParamType} (h : a ≠ b) :
    encodeToks (.tArray a) ≠ encodeToks (.tArray b) :=
  fun heq => h ((encodeToks_array_iff a b).mp heq)

/-- Nested array injectivity at arbitrary depth `n`: `[[...a...]]` vs `[[...b...]]`. -/
theorem encodeToks_nestArray_iff (n : Nat) (a b : ParamType) :
    encodeToks (nestArray n a) = encodeToks (nestArray n b) ↔ a = b := by
  induction n with
  | zero =>
    exact ⟨encodeToks_injective, fun h => by rw [h]⟩
  | succ k ih =>
    simp only [nestArray]
    constructor
    · intro h
      have h1 := (encodeToks_array_iff _ _).mp h
      exact ih.mp (by rw [h1])
    · intro h
      rw [h]

/-- Doubly-nested array distinctness: `a ≠ b → encodeToks [[a]] ≠ encodeToks [[b]]`. -/
theorem encodeToks_nested2_array_ne {a b : ParamType} (h : a ≠ b) :
    encodeToks (.tArray (.tArray a)) ≠ encodeToks (.tArray (.tArray b)) :=
  fun heq => h ((encodeToks_nestArray_iff 2 a b).mp heq)

/-- Tuple tag injectivity: `(xs...)` and `(ys...)` share an encoding iff `xs = ys`. -/
theorem encodeToks_tuple_iff (xs ys : List ParamType) :
    encodeToks (.tTuple xs) = encodeToks (.tTuple ys) ↔ xs = ys := by
  constructor
  · intro h
    have heq := encodeToks_injective h
    injection heq
  · intro h
    rw [h]

/-- Pair tuple distinctness: differing in either slot yields distinct structural tags. -/
theorem encodeToks_pair_ne {a1 b1 a2 b2 : ParamType} (h : a1 ≠ a2 ∨ b1 ≠ b2) :
    encodeToks (.tTuple [a1, b1]) ≠ encodeToks (.tTuple [a2, b2]) := by
  intro heq
  have hlist := (encodeToks_tuple_iff [a1, b1] [a2, b2]).mp heq
  injection hlist with ha htail
  injection htail with hb _
  rcases h with h1 | h2
  · exact h1 ha
  · exact h2 hb

/-- Map tag injectivity: `Map(k1, v1)` and `Map(k2, v2)` share an encoding iff `k1 = k2 ∧ v1 = v2`. -/
theorem encodeToks_map_iff (k1 v1 k2 v2 : ParamType) :
    encodeToks (.tMap k1 v1) = encodeToks (.tMap k2 v2) ↔ k1 = k2 ∧ v1 = v2 := by
  constructor
  · intro h
    have heq := encodeToks_injective h
    injection heq with hk hv
    exact ⟨hk, hv⟩
  · rintro ⟨hk, hv⟩
    rw [hk, hv]

/-- Map tag distinctness: `Map(K1, V1)` vs `Map(K2, V2)` are distinct whenever `K1 ≠ K2 ∨ V1 ≠ V2`. -/
theorem encodeToks_map_ne {k1 v1 k2 v2 : ParamType} (h : k1 ≠ k2 ∨ v1 ≠ v2) :
    encodeToks (.tMap k1 v1) ≠ encodeToks (.tMap k2 v2) := by
  intro heq
  have ⟨hk, hv⟩ := (encodeToks_map_iff k1 v1 k2 v2).mp heq
  rcases h with h1 | h2
  · exact h1 hk
  · exact h2 hv

/-- Set tag injectivity: `Set(a)` and `Set(b)` share an encoding iff `a = b`. -/
theorem encodeToks_set_iff (a b : ParamType) :
    encodeToks (.tSet a) = encodeToks (.tSet b) ↔ a = b := by
  constructor
  · intro h
    have heq := encodeToks_injective h
    injection heq
  · intro h
    rw [h]

/-- Function tag injectivity: `Fn(p1 -> r1)` and `Fn(p2 -> r2)` share an encoding iff `p1 = p2 ∧ r1 = r2`. -/
theorem encodeToks_fn_iff (p1 p2 : List ParamType) (r1 r2 : ParamType) :
    encodeToks (.tFn p1 r1) = encodeToks (.tFn p2 r2) ↔ p1 = p2 ∧ r1 = r2 := by
  constructor
  · intro h
    have heq := encodeToks_injective h
    injection heq with hp hr
    exact ⟨hp, hr⟩
  · rintro ⟨hp, hr⟩
    rw [hp, hr]

/-- Cross-constructor separation: arrays never collide with tuples, maps, or sets. -/
theorem encodeToks_cross_ctor_array_ne (e : ParamType) (ts : List ParamType)
    (k v s : ParamType) :
    encodeToks (.tArray e) ≠ encodeToks (.tTuple ts) ∧
    encodeToks (.tArray e) ≠ encodeToks (.tMap k v) ∧
    encodeToks (.tArray e) ≠ encodeToks (.tSet s) := by
  refine ⟨?_, ?_, ?_⟩ <;> intro h <;> cases encodeToks_injective h

/-! ## 4. Depth-Bounded Encoding Exactness & Injectivity (`s1_canon_ty_d`) -/

mutual
  /-- Depth-bounded structural encoding mirroring Zed's `s1_canon_ty_d(..., d, ...)` truncation at `d = 0`. -/
  def encodeToksD : Nat → ParamType → List TagTok
    | 0, _ => [.kTrunc]
    | _ + 1, .tInt => [.kInt]
    | _ + 1, .tF64 => [.kF64]
    | _ + 1, .tBool => [.kBool]
    | _ + 1, .tStr => [.kStr]
    | _ + 1, .tBytes => [.kBytes]
    | _ + 1, .tUnit => [.kUnit]
    | _ + 1, .tRat => [.kRat]
    | _ + 1, .tStruct s => [.kStruct s]
    | _ + 1, .tAtom a => [.kAtom a]
    | d + 1, .tAtomVal a p => .kAtomValOpen a :: encodeToksD d p ++ [.kAtomValClose]
    | d + 1, .tArray e => .kArrOpen :: encodeToksD d e ++ [.kArrClose]
    | d + 1, .tSet e => .kSetOpen :: encodeToksD d e ++ [.kSetClose]
    | d + 1, .tMap k v => .kMapOpen :: encodeToksD d k ++ (.kMapSep :: encodeToksD d v ++ [.kMapClose])
    | d + 1, .tTuple ts => .kTupOpen :: encodeListToksD d ts
    | d + 1, .tRecord fs => .kRecOpen :: encodeFieldsToksD d fs
    | d + 1, .tFn ps r => .kFnOpen :: encodeListToksD d ps ++ (.kFnArrow :: encodeToksD d r ++ [.kFnClose])
    | d + 1, .tUnion ms => .kUnionOpen :: encodeListToksD d ms ++ [.kUnionEnd]

  /-- Depth-bounded list encoding. -/
  def encodeListToksD (d : Nat) : List ParamType → List TagTok
    | [] => [.kTupEnd]
    | t :: ts => .kTupCons :: encodeToksD d t ++ encodeListToksD d ts

  /-- Depth-bounded record-field encoding. -/
  def encodeFieldsToksD (d : Nat) : List (String × ParamType) → List TagTok
    | [] => [.kRecEnd]
    | (nm, t) :: fs => .kRecField nm :: encodeToksD d t ++ encodeFieldsToksD d fs
end

mutual
  /-- **Depth-Budget Exactness (Types)**:
      Whenever `typeDepth t ≤ d`, depth-bounded `encodeToksD d t` equals the full `encodeToks t`. -/
  theorem encodeToksD_eq_encodeToks (d : Nat) (t : ParamType) (hd : typeDepth t ≤ d) :
      encodeToksD d t = encodeToks t := by
    cases d with
    | zero =>
      cases t <;> simp [typeDepth] at hd
    | succ d' =>
      cases t with
      | tInt | tF64 | tBool | tStr | tBytes | tUnit | tRat | tStruct _ | tAtom _ => rfl
      | tArray e =>
        simp only [typeDepth] at hd
        have he : typeDepth e ≤ d' := Nat.le_of_succ_le_succ hd
        simp [encodeToksD, encodeToks, encodeToksD_eq_encodeToks d' e he]
      | tSet e =>
        simp only [typeDepth] at hd
        have he : typeDepth e ≤ d' := Nat.le_of_succ_le_succ hd
        simp [encodeToksD, encodeToks, encodeToksD_eq_encodeToks d' e he]
      | tAtomVal a p =>
        simp only [typeDepth] at hd
        have hp : typeDepth p ≤ d' := Nat.le_of_succ_le_succ hd
        simp [encodeToksD, encodeToks, encodeToksD_eq_encodeToks d' p hp]
      | tMap k v =>
        simp only [typeDepth] at hd
        have hmax : max (typeDepth k) (typeDepth v) ≤ d' := Nat.le_of_succ_le_succ hd
        have hk : typeDepth k ≤ d' := Nat.le_trans (Nat.le_max_left _ _) hmax
        have hv : typeDepth v ≤ d' := Nat.le_trans (Nat.le_max_right _ _) hmax
        simp [encodeToksD, encodeToks, encodeToksD_eq_encodeToks d' k hk, encodeToksD_eq_encodeToks d' v hv]
      | tTuple ts =>
        simp only [typeDepth] at hd
        have hts : listDepth ts ≤ d' := Nat.le_of_succ_le_succ hd
        simp [encodeToksD, encodeToks, encodeListToksD_eq_encodeListToks d' ts hts]
      | tRecord fs =>
        simp only [typeDepth] at hd
        have hfs : fieldsDepth fs ≤ d' := Nat.le_of_succ_le_succ hd
        simp [encodeToksD, encodeToks, encodeFieldsToksD_eq_encodeFieldsToks d' fs hfs]
      | tFn ps r =>
        simp only [typeDepth] at hd
        have hmax : max (listDepth ps) (typeDepth r) ≤ d' := Nat.le_of_succ_le_succ hd
        have hps : listDepth ps ≤ d' := Nat.le_trans (Nat.le_max_left _ _) hmax
        have hr : typeDepth r ≤ d' := Nat.le_trans (Nat.le_max_right _ _) hmax
        simp [encodeToksD, encodeToks, encodeListToksD_eq_encodeListToks d' ps hps, encodeToksD_eq_encodeToks d' r hr]
      | tUnion ms =>
        simp only [typeDepth] at hd
        have hms : listDepth ms ≤ d' := Nat.le_of_succ_le_succ hd
        simp [encodeToksD, encodeToks, encodeListToksD_eq_encodeListToks d' ms hms]
  termination_by sizeOf t

  /-- **Depth-Budget Exactness (Lists)**. -/
  theorem encodeListToksD_eq_encodeListToks (d : Nat) (ts : List ParamType) (hd : listDepth ts ≤ d) :
      encodeListToksD d ts = encodeListToks ts := by
    cases ts with
    | nil => rfl
    | cons t rest =>
      simp only [listDepth] at hd
      have ht : typeDepth t ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
      have hrest : listDepth rest ≤ d := Nat.le_trans (Nat.le_max_right _ _) hd
      simp [encodeListToksD, encodeListToks, encodeToksD_eq_encodeToks d t ht,
            encodeListToksD_eq_encodeListToks d rest hrest]
  termination_by sizeOf ts

  /-- **Depth-Budget Exactness (Record Fields)**. -/
  theorem encodeFieldsToksD_eq_encodeFieldsToks (d : Nat) :
      ∀ (fs : List (String × ParamType)), fieldsDepth fs ≤ d →
      encodeFieldsToksD d fs = encodeFieldsToks fs
    | [], _ => rfl
    | (nm, t) :: rest, hd => by
      simp only [fieldsDepth] at hd
      have ht : typeDepth t ≤ d := Nat.le_trans (Nat.le_max_left _ _) hd
      have hrest : fieldsDepth rest ≤ d := Nat.le_trans (Nat.le_max_right _ _) hd
      simp [encodeFieldsToksD, encodeFieldsToks, encodeToksD_eq_encodeToks d t ht,
            encodeFieldsToksD_eq_encodeFieldsToks d rest hrest]
  termination_by fs => sizeOf fs
end

/-- **Depth-Bounded Injectivity**:
    If both `t1` and `t2` fit within depth budget `d`, then `encodeToksD d t1 = encodeToksD d t2 → t1 = t2`. -/
theorem encodeToksD_injective_of_depth {d : Nat} {t1 t2 : ParamType}
    (h1 : typeDepth t1 ≤ d) (h2 : typeDepth t2 ≤ d)
    (heq : encodeToksD d t1 = encodeToksD d t2) :
    t1 = t2 := by
  rw [encodeToksD_eq_encodeToks d t1 h1, encodeToksD_eq_encodeToks d t2 h2] at heq
  exact encodeToks_injective heq

/-! ## 5. Exact Zed Stage 1 Canonical String Key & 31-Bit FNV-1a Tag Hash -/

/-- Exact Zed Stage 1 FNV-1a 31-bit constants from `zed/selfhost/stage1_driver/s1_types.zed`. -/
def fnvBasis : Nat := 2166136261
def fnvPrime : Nat := 16777619
def fnvMask31 : Nat := 2147483647 -- 2^31 - 1

/-- Single FNV-1a 31-bit byte step: `((acc ^^^ b) * prime) &&& mask31`. -/
def fnvStep (acc : Nat) (b : Nat) : Nat :=
  ((acc ^^^ b) * fnvPrime) &&& fnvMask31

/-- Character-list fold for FNV-1a 31-bit (kernel-reducible; coincides with UTF-8 bytes on ASCII keys). -/
def fnvFoldChars (acc : Nat) : List Char → Nat
  | [] => acc
  | c :: cs => fnvFoldChars (fnvStep acc c.toNat) cs

/-- Exact Zed Stage 1 `atom_tag_id(name)`: positive 31-bit FNV-1a hash (`1..=2147483647`). -/
def fnv1a31 (s : String) : Nat :=
  let h := fnvFoldChars fnvBasis s.toList
  if h == 0 then 1 else h

/-- Every FNV-1a step masks to 31 bits (`≤ 2147483647`). -/
theorem fnvStep_le_mask31 (acc : Nat) (b : Nat) :
    fnvStep acc b ≤ fnvMask31 := by
  unfold fnvStep fnvMask31
  have hlt : (((acc ^^^ b) * fnvPrime) &&& 2147483647) < 2147483648 := by
    have hpow : (2147483647 : Nat) = 2 ^ 31 - 1 := rfl
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_lt _ (by decide)
  exact Nat.le_of_lt_succ hlt

/-- `fnvFoldChars` preserves the 31-bit upper bound when the accumulator is masked. -/
theorem fnvFoldChars_le_mask31_of_le (acc : Nat) (cs : List Char) (hacc : acc ≤ fnvMask31) :
    fnvFoldChars acc cs ≤ fnvMask31 := by
  induction cs generalizing acc with
  | nil => exact hacc
  | cons c rest ih =>
    exact ih (fnvStep acc c.toNat) (fnvStep_le_mask31 acc c.toNat)

/-- `fnvFoldChars` starting from any seed on a non-empty character list is always `≤ 2147483647`. -/
theorem fnvFoldChars_nonempty_le_mask31 (acc : Nat) (c : Char) (cs : List Char) :
    fnvFoldChars acc (c :: cs) ≤ fnvMask31 :=
  fnvFoldChars_le_mask31_of_le (fnvStep acc c.toNat) cs (fnvStep_le_mask31 acc c.toNat)

/-- **Positivity**: `fnv1a31 s ≥ 1` for all strings (never collides with untagged sentinel `0`). -/
theorem fnv1a31_pos (s : String) : 1 ≤ fnv1a31 s := by
  unfold fnv1a31
  dsimp only
  split
  · exact Nat.le_refl 1
  · rename_i hne
    have hnz : fnvFoldChars fnvBasis s.toList ≠ 0 := by
      intro hz
      exact hne (by simp [hz])
    exact Nat.pos_of_ne_zero hnz

/-- **31-bit Upper Bound**: For every non-empty key string, `fnv1a31 s ≤ 2147483647`. -/
theorem fnv1a31_le_mask31 (s : String) (hne : s.toList ≠ []) :
    fnv1a31 s ≤ fnvMask31 := by
  unfold fnv1a31
  dsimp only
  split
  · decide
  · cases hlist : s.toList with
    | nil => exact False.elim (hne hlist)
    | cons c cs => exact fnvFoldChars_nonempty_le_mask31 fnvBasis c cs

-- Exact Zed Stage 1 `s1_canon_ty_d` string serializer (from `lower_union.zed`).
mutual
  /-- Canonical Zed type string for runtime non-atom union tag keys. -/
  def canonStr : ParamType → String
    | .tInt => "int"
    | .tF64 => "f64"
    | .tBool => "bool"
    | .tStr => "str"
    | .tBytes => "bytes"
    | .tUnit => "unit"
    | .tRat => "rat"
    | .tStruct sn => "S(" ++ sn ++ ")"
    | .tAtom anm => "#" ++ anm
    | .tAtomVal anm p => "#" ++ anm ++ "(" ++ canonStr p ++ ")"
    | .tArray e => "[" ++ canonStr e ++ "]"
    | .tSet e => "Set(" ++ canonStr e ++ ")"
    | .tMap k v => "Map(" ++ canonStr k ++ "," ++ canonStr v ++ ")"
    | .tTuple ts => "(" ++ canonListStr ts ++ ")"
    | .tRecord fs => "R(" ++ canonFieldsStr fs ++ ")"
    | .tFn ps r => "Fn(" ++ canonListStr ps ++ "->" ++ canonStr r ++ ")"
    | .tUnion ms => "U(" ++ canonListStr ms ++ ")"

  /-- Comma-separated canonical type list string. -/
  def canonListStr : List ParamType → String
    | [] => ""
    | [t] => canonStr t
    | t :: ts => canonStr t ++ "," ++ canonListStr ts

  /-- Comma-separated canonical record-field list string. -/
  def canonFieldsStr : List (String × ParamType) → String
    | [] => ""
    | [(nm, t)] => nm ++ ":" ++ canonStr t
    | (nm, t) :: fs => nm ++ ":" ++ canonStr t ++ "," ++ canonFieldsStr fs
end

/-- Exact Zed Stage 1 `s1_non_atom_tag_key` prefixing `"__na_"` (or `"__na_struct:"`). -/
def nonAtomTagKey : ParamType → String
  | .tStruct sn => "__na_struct:" ++ sn
  | other => "__na_" ++ canonStr other

/-- Exact Zed Stage 1 `s1_non_atom_tag_id`: 31-bit FNV-1a hash of the canonical non-atom key. -/
def runtimeTagId (t : ParamType) : Nat :=
  fnv1a31 (nonAtomTagKey t)

/-- Every runtime tag ID produced by `runtimeTagId` is strictly positive (never `0`). -/
theorem runtimeTagId_pos (t : ParamType) : 1 ≤ runtimeTagId t :=
  fnv1a31_pos (nonAtomTagKey t)

/-! ## 6. Operational Semantics of `is` and `match (a is T)` Dispatch -/

/-- Runtime tagged union value carrying its dynamic type tag and opaque payload word. -/
structure TaggedVal where
  tag : Nat
  payload : Nat
  deriving Repr, DecidableEq

/-- Constructs a runtime tagged value using tag function `tagOf`. -/
def mkTagged (tagOf : ParamType → Nat) (t : ParamType) (payload : Nat) : TaggedVal :=
  { tag := tagOf t, payload := payload }

/-- Runtime semantics of `a is T`: compares `a.tag` against `expectedTag`. -/
def evalIs (v : TaggedVal) (expectedTag : Nat) : Bool :=
  v.tag == expectedTag

/-- A single arm of `match (a is T)` pairing a target type `T` with its result value. -/
structure MatchArm (α : Type) where
  targetTy : ParamType
  result : α
  deriving Repr

/-- Operational semantics of `match (a is T)` returning the first matching arm's result. -/
def evalMatchIs {α : Type} (tagOf : ParamType → Nat) (v : TaggedVal) :
    List (MatchArm α) → Option α
  | [] => none
  | arm :: rest =>
    if evalIs v (tagOf arm.targetTy) then some arm.result
    else evalMatchIs tagOf v rest

/-- Predicate: `tagOf` is injective on a finite type set (universe) `U`. -/
def InjectiveOn (tagOf : ParamType → Nat) (U : List ParamType) : Prop :=
  ∀ t1 ∈ U, ∀ t2 ∈ U, tagOf t1 = tagOf t2 → t1 = t2

/-- Predicate: all arms in a `match (a is T)` statement target distinct types. -/
def DistinctArmTypes {α : Type} : List (MatchArm α) → Prop
  | [] => True
  | arm :: rest => (∀ a ∈ rest, a.targetTy ≠ arm.targetTy) ∧ DistinctArmTypes rest

/-- **Soundness of `is` Test**:
    Under a tag function injective on `U`, `a is q` returns `true` iff `a`'s dynamic type equals `q`. -/
theorem evalIs_iff_eq_of_injective {tagOf : ParamType → Nat} {U : List ParamType}
    (hinj : InjectiveOn tagOf U) {t q : ParamType} (ht : t ∈ U) (hq : q ∈ U) (p : Nat) :
    evalIs (mkTagged tagOf t p) (tagOf q) = true ↔ t = q := by
  unfold evalIs mkTagged
  simp only [beq_iff_eq]
  exact ⟨fun heq => hinj t ht q hq heq, fun heq => by rw [heq]⟩

/-- **Unique Dispatch Soundness of `match (a is T)`**:
    If `tagOf` is injective on `U`, every arm's target type lies in `U`, arm types are pairwise
    distinct, `t ∈ U`, and `arm = ⟨t, res⟩` appears in `arms`, then `evalMatchIs` ALWAYS dispatches
    to `some res` (the unique matching arm) regardless of arm order. -/
theorem evalMatchIs_unique_dispatch {α : Type} {tagOf : ParamType → Nat} {U : List ParamType}
    (hinj : InjectiveOn tagOf U)
    {arms : List (MatchArm α)}
    (hsub : ∀ a ∈ arms, a.targetTy ∈ U)
    (hdist : DistinctArmTypes arms)
    {t : ParamType} (ht : t ∈ U) {res : α} (hmem : MatchArm.mk t res ∈ arms) (p : Nat) :
    evalMatchIs tagOf (mkTagged tagOf t p) arms = some res := by
  induction arms with
  | nil => cases hmem
  | cons a rest ih =>
    rcases hdist with ⟨hhead_ne, hrest_dist⟩
    have haU : a.targetTy ∈ U := hsub a (List.Mem.head rest)
    have hrest_sub : ∀ x ∈ rest, x.targetTy ∈ U := fun x hx => hsub x (List.Mem.tail a hx)
    simp only [evalMatchIs]
    cases hmem with
    | head =>
      have htrue : evalIs (mkTagged tagOf t p) (tagOf t) = true :=
        (evalIs_iff_eq_of_injective hinj ht ht p).mpr rfl
      simp [htrue]
    | tail _ hmem_rest =>
      have hne : t ≠ a.targetTy := hhead_ne ⟨t, res⟩ hmem_rest
      have hfalse : evalIs (mkTagged tagOf t p) (tagOf a.targetTy) = false := by
        cases hval : evalIs (mkTagged tagOf t p) (tagOf a.targetTy) with
        | false => rfl
        | true =>
          have heq := (evalIs_iff_eq_of_injective hinj ht haU p).mp hval
          exact False.elim (hne heq)
      simp [hfalse]
      exact ih hrest_sub hrest_dist hmem_rest

/-- **No False-Positive Dispatch**:
    If `t ∈ U` has no arm in `arms`, then `evalMatchIs` returns `none` (never misdispatches to another arm). -/
theorem evalMatchIs_no_false_positive {α : Type} {tagOf : ParamType → Nat} {U : List ParamType}
    (hinj : InjectiveOn tagOf U)
    {arms : List (MatchArm α)}
    (hsub : ∀ a ∈ arms, a.targetTy ∈ U)
    {t : ParamType} (ht : t ∈ U)
    (habsent : ∀ a ∈ arms, a.targetTy ≠ t) (p : Nat) :
    evalMatchIs tagOf (mkTagged tagOf t p) arms = none := by
  induction arms with
  | nil => rfl
  | cons a rest ih =>
    have haU : a.targetTy ∈ U := hsub a (List.Mem.head rest)
    have hne : a.targetTy ≠ t := habsent a (List.Mem.head rest)
    have hfalse : evalIs (mkTagged tagOf t p) (tagOf a.targetTy) = false := by
      cases hval : evalIs (mkTagged tagOf t p) (tagOf a.targetTy) with
      | false => rfl
      | true =>
        have heq := (evalIs_iff_eq_of_injective hinj ht haU p).mp hval
        exact False.elim (hne heq.symm)
    simp only [evalMatchIs, hfalse]
    exact ih (fun x hx => hsub x (List.Mem.tail a hx)) (fun x hx => habsent x (List.Mem.tail a hx))

/-- **Order Independence of `match (a is T)`**:
    Any two well-formed arm lists containing the same `(t, res)` arm dispatch identically. -/
theorem evalMatchIs_order_independent {α : Type} {tagOf : ParamType → Nat} {U : List ParamType}
    (hinj : InjectiveOn tagOf U)
    {arms1 arms2 : List (MatchArm α)}
    (hsub1 : ∀ a ∈ arms1, a.targetTy ∈ U) (hdist1 : DistinctArmTypes arms1)
    (hsub2 : ∀ a ∈ arms2, a.targetTy ∈ U) (hdist2 : DistinctArmTypes arms2)
    {t : ParamType} (ht : t ∈ U) {res : α}
    (hm1 : MatchArm.mk t res ∈ arms1) (hm2 : MatchArm.mk t res ∈ arms2) (p : Nat) :
    evalMatchIs tagOf (mkTagged tagOf t p) arms1 = evalMatchIs tagOf (mkTagged tagOf t p) arms2 := by
  rw [evalMatchIs_unique_dispatch hinj hsub1 hdist1 ht hm1 p,
      evalMatchIs_unique_dispatch hinj hsub2 hdist2 ht hm2 p]

/-- **Exhaustiveness / Totality**:
    If every member `t ∈ U` has a corresponding arm in `arms`, `evalMatchIs` always succeeds (`isSome`). -/
theorem evalMatchIs_exhaustive_total {α : Type} {tagOf : ParamType → Nat} {U : List ParamType}
    (hinj : InjectiveOn tagOf U)
    {arms : List (MatchArm α)}
    (hsub : ∀ a ∈ arms, a.targetTy ∈ U)
    (hdist : DistinctArmTypes arms)
    (hexh : ∀ t ∈ U, ∃ res, MatchArm.mk t res ∈ arms)
    {t : ParamType} (ht : t ∈ U) (p : Nat) :
    (evalMatchIs tagOf (mkTagged tagOf t p) arms).isSome = true := by
  rcases hexh t ht with ⟨res, hmem⟩
  rw [evalMatchIs_unique_dispatch hinj hsub hdist ht hmem p]
  rfl

/-! ## 7. Decidable Tag-Distinctness Bridge & S90 Concrete Witnesses -/

/-- Executable checker: verifies `tagOf` is injective on every pair of types in `ts`. -/
def allDistinctTags (tagOf : ParamType → Nat) : List ParamType → Bool
  | [] => true
  | t :: ts =>
    ts.all (fun u => decide (t = u) || (tagOf t != tagOf u)) && allDistinctTags tagOf ts

/-- **Soundness of Executable Pairwise Checker**:
    `allDistinctTags tagOf ts = true` implies `InjectiveOn tagOf ts`. -/
theorem allDistinctTags_sound (tagOf : ParamType → Nat) (ts : List ParamType)
    (h : allDistinctTags tagOf ts = true) :
    InjectiveOn tagOf ts := by
  induction ts with
  | nil =>
    intro t1 ht1
    cases ht1
  | cons x rest ih =>
    simp only [allDistinctTags, Bool.and_eq_true, List.all_eq_true, Bool.or_eq_true,
               decide_eq_true_eq, bne_iff_ne] at h
    rcases h with ⟨hhead, htail⟩
    have ih_inj := ih htail
    intro t1 ht1 t2 ht2 htag
    cases ht1 with
    | head =>
      cases ht2 with
      | head => rfl
      | tail _ ht2' =>
        rcases hhead t2 ht2' with heq | hne
        · exact heq
        · exact False.elim (hne htag)
    | tail _ ht1' =>
      cases ht2 with
      | head =>
        rcases hhead t1 ht1' with heq | hne
        · exact heq.symm
        · exact False.elim (hne htag.symm)
      | tail _ ht2' =>
        exact ih_inj t1 ht1' t2 ht2' htag

/-- Exact canonical S90 test types covering arrays, tuples, maps, and nested arrays. -/
def tyArrInt : ParamType := .tArray .tInt
def tyArrF64 : ParamType := .tArray .tF64
def tyArrStr : ParamType := .tArray .tStr
def tyTupIntInt : ParamType := .tTuple [.tInt, .tInt]
def tyTupStrInt : ParamType := .tTuple [.tStr, .tInt]
def tyMapIntStr : ParamType := .tMap .tInt .tStr
def tyMapStrInt : ParamType := .tMap .tStr .tInt
def tyMapIntInt : ParamType := .tMap .tInt .tInt
def tyMapIntF64 : ParamType := .tMap .tInt .tF64
def tyNestArrInt : ParamType := .tArray (.tArray .tInt)
def tyNestArrF64 : ParamType := .tArray (.tArray .tF64)
def tyNestArrStr : ParamType := .tArray (.tArray .tStr)

/-- Combined 12-member parameterized union containing all S90 container shapes simultaneously. -/
def s90MegaUnion : List ParamType :=
  [ tyArrInt, tyArrF64, tyArrStr,
    tyTupIntInt, tyTupStrInt,
    tyMapIntStr, tyMapStrInt, tyMapIntInt, tyMapIntF64,
    tyNestArrInt, tyNestArrF64, tyNestArrStr ]

/-- **Witness 1 (`rfl`)**: Canonical string keys of `[int]`, `[f64]`, `[Utf8String]`,
    `(int, int)`, `(Utf8String, int)`, `Map(int, str)`, `Map(str, int)`, `[[int]]`, `[[f64]]`. -/
theorem witness_1_canon_keys :
    nonAtomTagKey tyArrInt = "__na_[int]" ∧
    nonAtomTagKey tyArrF64 = "__na_[f64]" ∧
    nonAtomTagKey tyArrStr = "__na_[str]" ∧
    nonAtomTagKey tyTupIntInt = "__na_(int,int)" ∧
    nonAtomTagKey tyTupStrInt = "__na_(str,int)" ∧
    nonAtomTagKey tyMapIntStr = "__na_Map(int,str)" ∧
    nonAtomTagKey tyMapStrInt = "__na_Map(str,int)" ∧
    nonAtomTagKey tyNestArrInt = "__na_[[int]]" ∧
    nonAtomTagKey tyNestArrF64 = "__na_[[f64]]" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **Witness 2 (`decide`)**: `[int]` vs `[f64]` vs `[Utf8String]` have pairwise distinct
    structural token encodings AND distinct positive 31-bit FNV-1a runtime tags. -/
theorem witness_2_array_param_distinct :
    encodeToks tyArrInt ≠ encodeToks tyArrF64 ∧
    encodeToks tyArrInt ≠ encodeToks tyArrStr ∧
    encodeToks tyArrF64 ≠ encodeToks tyArrStr ∧
    runtimeTagId tyArrInt ≠ runtimeTagId tyArrF64 ∧
    runtimeTagId tyArrInt ≠ runtimeTagId tyArrStr ∧
    runtimeTagId tyArrF64 ≠ runtimeTagId tyArrStr := by
  decide

/-- **Witness 3 (`decide`)**: `(int, int)` vs `(Utf8String, int)` have distinct structural
    token encodings AND distinct 31-bit FNV-1a runtime tags. -/
theorem witness_3_tuple_param_distinct :
    encodeToks tyTupIntInt ≠ encodeToks tyTupStrInt ∧
    runtimeTagId tyTupIntInt ≠ runtimeTagId tyTupStrInt := by
  decide

/-- **Witness 4 (`decide`)**: `Map(K1, V1)` vs `Map(K2, V2)` (key swap and value change)
    have pairwise distinct 31-bit FNV-1a runtime tags. -/
theorem witness_4_map_param_distinct :
    runtimeTagId tyMapIntStr ≠ runtimeTagId tyMapStrInt ∧
    runtimeTagId tyMapIntInt ≠ runtimeTagId tyMapIntF64 ∧
    runtimeTagId tyMapIntStr ≠ runtimeTagId tyMapIntInt ∧
    runtimeTagId tyMapStrInt ≠ runtimeTagId tyMapIntF64 := by
  decide

/-- **Witness 5 (`decide`)**: Nested `[[int]]` vs `[[f64]]` vs `[[Utf8String]]` have
    pairwise distinct structural token encodings AND distinct 31-bit FNV-1a runtime tags. -/
theorem witness_5_nested_array_distinct :
    encodeToks tyNestArrInt ≠ encodeToks tyNestArrF64 ∧
    runtimeTagId tyNestArrInt ≠ runtimeTagId tyNestArrF64 ∧
    runtimeTagId tyNestArrInt ≠ runtimeTagId tyNestArrStr ∧
    runtimeTagId tyNestArrF64 ≠ runtimeTagId tyNestArrStr := by
  decide

/-- **Witness 6 (`decide`)**: All 12 parameterized container types in `s90MegaUnion` have
    pairwise distinct 31-bit FNV-1a runtime tags simultaneously. -/
theorem witness_6_mega_union_all_distinct :
    allDistinctTags runtimeTagId s90MegaUnion = true := by
  decide

/-- **S90 Mega-Union Injectivity Theorem**:
    `runtimeTagId` is provably injective across the entire 12-member parameterized union. -/
theorem s90_mega_union_injective :
    InjectiveOn runtimeTagId s90MegaUnion :=
  allDistinctTags_sound runtimeTagId s90MegaUnion witness_6_mega_union_all_distinct

/-- Concrete 12-arm `match (a is T)` table over `s90MegaUnion`. -/
def s90MatchArms : List (MatchArm String) :=
  [ ⟨tyArrInt, "arm_arr_int"⟩,
    ⟨tyArrF64, "arm_arr_f64"⟩,
    ⟨tyArrStr, "arm_arr_str"⟩,
    ⟨tyTupIntInt, "arm_tup_ii"⟩,
    ⟨tyTupStrInt, "arm_tup_si"⟩,
    ⟨tyMapIntStr, "arm_map_is"⟩,
    ⟨tyMapStrInt, "arm_map_si"⟩,
    ⟨tyMapIntInt, "arm_map_ii"⟩,
    ⟨tyMapIntF64, "arm_map_if"⟩,
    ⟨tyNestArrInt, "arm_nest_int"⟩,
    ⟨tyNestArrF64, "arm_nest_f64"⟩,
    ⟨tyNestArrStr, "arm_nest_str"⟩ ]

/-- **Witness 7 (`rfl`)**: Executable `match (a is T)` dispatches every parameterized variant
    to its exact unique arm across `[int]`, `[f64]`, `[str]`, `(int,int)`, `(str,int)`,
    `Map(int,str)`, `Map(str,int)`, `[[int]]`, and `[[f64]]`. -/
theorem witness_7_match_is_unique_dispatch :
    evalMatchIs runtimeTagId (mkTagged runtimeTagId tyArrInt 1) s90MatchArms = some "arm_arr_int" ∧
    evalMatchIs runtimeTagId (mkTagged runtimeTagId tyArrF64 2) s90MatchArms = some "arm_arr_f64" ∧
    evalMatchIs runtimeTagId (mkTagged runtimeTagId tyArrStr 3) s90MatchArms = some "arm_arr_str" ∧
    evalMatchIs runtimeTagId (mkTagged runtimeTagId tyTupIntInt 4) s90MatchArms = some "arm_tup_ii" ∧
    evalMatchIs runtimeTagId (mkTagged runtimeTagId tyTupStrInt 5) s90MatchArms = some "arm_tup_si" ∧
    evalMatchIs runtimeTagId (mkTagged runtimeTagId tyMapIntStr 6) s90MatchArms = some "arm_map_is" ∧
    evalMatchIs runtimeTagId (mkTagged runtimeTagId tyMapStrInt 7) s90MatchArms = some "arm_map_si" ∧
    evalMatchIs runtimeTagId (mkTagged runtimeTagId tyNestArrInt 8) s90MatchArms = some "arm_nest_int" ∧
    evalMatchIs runtimeTagId (mkTagged runtimeTagId tyNestArrF64 9) s90MatchArms = some "arm_nest_f64" := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ## 8. Negative-Control Refutations of Shallow Constructor-Only Tagging -/

/-- Buggy pre-S90 shallow constructor-only tag key (erases element/key/value/slot types). -/
def shallowTagKey : ParamType → String
  | .tInt => "__na_int"
  | .tF64 => "__na_f64"
  | .tBool => "__na_bool"
  | .tStr => "__na_str"
  | .tBytes => "__na_bytes"
  | .tUnit => "__na_unit"
  | .tRat => "__na_rat"
  | .tStruct sn => "__na_struct:" ++ sn
  | .tArray _ => "__na_array"
  | .tTuple ts => "__na_tuple:" ++ toString ts.length
  | .tMap _ _ => "__na_map"
  | .tSet _ => "__na_set"
  | .tRecord _ => "__na_record"
  | .tFn _ _ => "__na_fn"
  | .tAtom a => "#" ++ a
  | .tAtomVal a _ => "#" ++ a
  | .tUnion _ => "__na_union"

/-- Runtime tag ID derived from the buggy shallow constructor-only key. -/
def shallowTagId (t : ParamType) : Nat :=
  fnv1a31 (shallowTagKey t)

/-- Slightly less shallow 1-level tagger that inspects only the immediate outer constructor
    of an array element (distinguishing `[int]` vs `[f64]` but still erasing `[[int]]` vs `[[f64]]`). -/
def shallow1LevelTagKey : ParamType → String
  | .tArray e => "__na_array:" ++ shallowTagKey e
  | other => shallowTagKey other

/-- Runtime tag ID derived from the 1-level-only shallow tagger. -/
def shallow1LevelTagId (t : ParamType) : Nat :=
  fnv1a31 (shallow1LevelTagKey t)

/-- **Negative Control 1 (`¬ ...`)**:
    Shallow constructor-only tagging is NOT injective on arrays: `[int]` and `[f64]` collide
    on `"__na_array"`, causing `match (a is T)` on `[f64]` to falsely dispatch to the `[int]` arm! -/
theorem neg_ctrl_1_shallow_array_int_f64_refutation :
    ¬ (∀ a b : ParamType, a ≠ b → shallowTagId (.tArray a) ≠ shallowTagId (.tArray b)) := by
  intro h
  have hne : ParamType.tInt ≠ ParamType.tF64 := by intro heq; cases heq
  exact h .tInt .tF64 hne rfl

/-- Concrete misdispatch witness for Negative Control 1 (`[f64]` hits `[int]` arm). -/
theorem neg_ctrl_1_misdispatch_witness :
    evalIs (mkTagged shallowTagId tyArrF64 42) (shallowTagId tyArrInt) = true ∧
    evalMatchIs shallowTagId (mkTagged shallowTagId tyArrF64 42)
      [⟨tyArrInt, "wrong_int_arm"⟩, ⟨tyArrF64, "right_f64_arm"⟩] = some "wrong_int_arm" := by
  exact ⟨rfl, rfl⟩

/-- **Negative Control 2 (`¬ ...`)**:
    Shallow constructor-only tagging fails to distinguish `[Utf8String]` from `[int]`. -/
theorem neg_ctrl_2_shallow_array_str_refutation :
    ¬ (shallowTagId tyArrStr ≠ shallowTagId tyArrInt) := by
  intro h
  exact h rfl

/-- **Negative Control 3 (`¬ ...`)**:
    Shallow arity-only tuple tagging (`"__na_tuple:2"`) is NOT injective on tuples:
    `(int, int)` and `(Utf8String, int)` collide and misdispatch `match (a is T)`! -/
theorem neg_ctrl_3_shallow_tuple_arity_refutation :
    ¬ (∀ xs ys : List ParamType, xs ≠ ys → shallowTagId (.tTuple xs) ≠ shallowTagId (.tTuple ys)) := by
  intro h
  have hne : [ParamType.tInt, ParamType.tInt] ≠ [ParamType.tStr, ParamType.tInt] := by
    intro heq
    cases heq
  exact h [.tInt, .tInt] [.tStr, .tInt] hne rfl

/-- Concrete misdispatch witness for Negative Control 3 (`(Utf8String, int)` hits `(int, int)` arm). -/
theorem neg_ctrl_3_tuple_misdispatch_witness :
    evalMatchIs shallowTagId (mkTagged shallowTagId tyTupStrInt 7)
      [⟨tyTupIntInt, "wrong_ii_arm"⟩, ⟨tyTupStrInt, "right_si_arm"⟩] = some "wrong_ii_arm" := by
  rfl

/-- **Negative Control 4 (`¬ ...`)**:
    Shallow constructor-only map tagging (`"__na_map"`) is NOT injective on `Map(K, V)`:
    `Map(int, Utf8String)` and `Map(Utf8String, int)` collide! -/
theorem neg_ctrl_4_shallow_map_refutation :
    ¬ (∀ k1 v1 k2 v2 : ParamType,
        (k1 ≠ k2 ∨ v1 ≠ v2) → shallowTagId (.tMap k1 v1) ≠ shallowTagId (.tMap k2 v2)) := by
  intro h
  have hne : ParamType.tInt ≠ ParamType.tStr ∨ ParamType.tStr ≠ ParamType.tInt :=
    Or.inl (by intro heq; cases heq)
  exact h .tInt .tStr .tStr .tInt hne rfl

/-- **Negative Control 5 (`¬ ...`)**:
    Even 1-level shallow tagging fails on nested `[[int]]` vs `[[f64]]` because both outer
    elements erase to `"__na_array"`, proving full recursive structural encoding is necessary! -/
theorem neg_ctrl_5_shallow_1level_nested_array_refutation :
    ¬ (shallow1LevelTagId tyNestArrInt ≠ shallow1LevelTagId tyNestArrF64) := by
  intro h
  exact h rfl

/-- **Negative Control 6 (`¬ ...`)**:
    Under-budgeted depth truncation (`d = 2 < typeDepth [[int]] = 3`) breaks injectivity on
    `[[int]]` vs `[[f64]]`, proving the depth-budget precondition `typeDepth t ≤ d` is necessary! -/
theorem neg_ctrl_6_depth_truncation_nested_refutation :
    ¬ (encodeToksD 2 tyNestArrInt ≠ encodeToksD 2 tyNestArrF64) := by
  intro h
  exact h rfl

end UnionParamTypeTagDistinctSound
