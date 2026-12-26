/-
  Zero-Trust Lean 4 Formal Verification (`w99_lean_08_type_test_param_s90`)
  Repository: ZedPL/zedc
  Module: verify/lean/type_test_param_s90_proof.lean

  Formal proof of parameterized runtime type-test (`is`) soundness for ZedPL v0.9.1
  (preventing S90 wrong-arm dispatch on parameterized union members):
    1. Prefix-free canonical tokenization `canonToks` and global injectivity across all
       `ParamType` trees of arbitrary nesting depth (arrays, tuples, maps, sets, structs,
       functions, and primitives).
    2. Exact agreement and injectivity of depth-bounded canonicalization `canonToksD`
       whenever `typeDepth t <= d` (matching `TAG_MAX_DEPTH = 16` in
       `zed/selfhost/stage1_driver/s1_union_tag.zed`).
    3. Exact 31-bit FNV-1a runtime discriminator `atomTagId` (mirroring `s1_types.zed`):
       every non-empty key—and unconditionally every `canonTagId t`—lies strictly in
       `[1, 2147483647]` (never colliding with the untagged sentinel `0`).
    4. Concrete S90 canonical key & 31-bit FNV-1a runtime tag disjointness:
       - `[int]` vs `[f64]` (`"__na_[int]"` vs `"__na_[f64]"`)
       - `(int, int)` vs `(Utf8String, int)` (`"__na_(int,int)"` vs `"__na_(str,int)"`)
       - Additional parameterized families (`[int]` vs `[Utf8String]`, `[[int]]` vs `[[f64]]`,
         `Map(int, Utf8String)` vs `Map(Utf8String, int)`, `Set(int)` vs `Set(f64)`,
         `(int) -> int` vs `(Utf8String) -> int`, and `[int]` vs `(int, int)`).
    5. Runtime `is`-test soundness & completeness (`evalIsTest`) and multi-arm match
       dispatch soundness (`dispatchArms`): zero wrong-arm dispatch whenever runtime tags
       are injective on the union's member domain, instantiated for `[int] | [f64]` and
       `(int, int) | (Utf8String, int)`.
    6. Negative-control counterexamples proving necessity of both parameterized keys
       (pre-S90 `"__na_array"` and `"__na_tuple:2"` cause concrete wrong-arm dispatch)
       and sufficient depth budget (`d < typeDepth t` causes truncation collision).

  Pure Lean 4 core + `Init` (zero Mathlib, zero external imports, zero `sorry`,
  zero `admit`, zero `axiom`, zero `native_decide`, zero `partial`, zero `unsafe`).

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/type_test_param_s90_proof.lean
-/

namespace ZedVerify.TypeTestParamS90Proof

/-! ## Part 1: Parameterized `ParamType` AST, Depth & Canonical Prefix-Free Tokenization -/

/-- Parameterized non-atom runtime type AST mirroring `S1Type` in `stage1_driver`. -/
inductive ParamType where
  | tInt
  | tF64
  | tBool
  | tStr
  | tBytes
  | tUnit
  | tStruct (name : String)
  | tArray (elem : ParamType)
  | tSet (elem : ParamType)
  | tMap (key : ParamType) (val : ParamType)
  | tTuple (elems : List ParamType)
  | tFn (params : List ParamType) (ret : ParamType)

/- Structural nesting depth of a `ParamType` tree. -/
mutual
  def typeDepth : ParamType → Nat
    | .tInt | .tF64 | .tBool | .tStr | .tBytes | .tUnit | .tStruct _ => 1
    | .tArray e => typeDepth e + 1
    | .tSet e => typeDepth e + 1
    | .tMap k v => Nat.max (typeDepth k) (typeDepth v) + 1
    | .tTuple ts => typeDepthList ts + 1
    | .tFn ps r => Nat.max (typeDepthList ps) (typeDepth r) + 1

  def typeDepthList : List ParamType → Nat
    | [] => 0
    | t :: ts => Nat.max (typeDepth t) (typeDepthList ts)
end

/-- Prefix-free canonical tag tokens modeling recursive serialization structure. -/
inductive TagTok where
  | tkInt
  | tkF64
  | tkBool
  | tkStr
  | tkBytes
  | tkUnit
  | tkStruct (name : String)
  | tkArrOpen
  | tkArrClose
  | tkSetOpen
  | tkSetClose
  | tkMapOpen
  | tkMapSep
  | tkMapClose
  | tkTupOpen (arity : Nat)
  | tkTupClose
  | tkFnOpen (arity : Nat)
  | tkFnRet
  | tkFnClose
  | tkTrunc
  deriving DecidableEq, Repr

/- Exact unbounded canonical tokenization of a `ParamType`. -/
mutual
  def canonToks : ParamType → List TagTok
    | .tInt => [.tkInt]
    | .tF64 => [.tkF64]
    | .tBool => [.tkBool]
    | .tStr => [.tkStr]
    | .tBytes => [.tkBytes]
    | .tUnit => [.tkUnit]
    | .tStruct nm => [.tkStruct nm]
    | .tArray e => [.tkArrOpen] ++ canonToks e ++ [.tkArrClose]
    | .tSet e => [.tkSetOpen] ++ canonToks e ++ [.tkSetClose]
    | .tMap k v => [.tkMapOpen] ++ canonToks k ++ [.tkMapSep] ++ canonToks v ++ [.tkMapClose]
    | .tTuple ts => [.tkTupOpen ts.length] ++ canonToksList ts ++ [.tkTupClose]
    | .tFn ps r => [.tkFnOpen ps.length] ++ canonToksList ps ++ [.tkFnRet] ++ canonToks r ++ [.tkFnClose]

  def canonToksList : List ParamType → List TagTok
    | [] => []
    | t :: ts => canonToks t ++ canonToksList ts
end

/- Depth-bounded canonical tokenization mirroring `TAG_MAX_DEPTH = 16` in `s1_union_tag.zed`. -/
mutual
  def canonToksD : Nat → ParamType → List TagTok
    | 0, _ => [.tkTrunc]
    | _ + 1, .tInt => [.tkInt]
    | _ + 1, .tF64 => [.tkF64]
    | _ + 1, .tBool => [.tkBool]
    | _ + 1, .tStr => [.tkStr]
    | _ + 1, .tBytes => [.tkBytes]
    | _ + 1, .tUnit => [.tkUnit]
    | _ + 1, .tStruct nm => [.tkStruct nm]
    | d + 1, .tArray e => [.tkArrOpen] ++ canonToksD d e ++ [.tkArrClose]
    | d + 1, .tSet e => [.tkSetOpen] ++ canonToksD d e ++ [.tkSetClose]
    | d + 1, .tMap k v => [.tkMapOpen] ++ canonToksD d k ++ [.tkMapSep] ++ canonToksD d v ++ [.tkMapClose]
    | d + 1, .tTuple ts => [.tkTupOpen ts.length] ++ canonToksListD d ts ++ [.tkTupClose]
    | d + 1, .tFn ps r => [.tkFnOpen ps.length] ++ canonToksListD d ps ++ [.tkFnRet] ++ canonToksD d r ++ [.tkFnClose]

  def canonToksListD : Nat → List ParamType → List TagTok
    | _, [] => []
    | d, t :: ts => canonToksD d t ++ canonToksListD d ts
end

/- Theorem 1: Canonical tokenization is prefix-free for every `ParamType` and same-length list. -/
mutual
  theorem canonToks_prefix_free :
      ∀ (a b : ParamType) (r1 r2 : List TagTok),
        canonToks a ++ r1 = canonToks b ++ r2 → a = b ∧ r1 = r2
    | .tInt, .tInt, r1, r2, h => by simp [canonToks] at h; exact ⟨rfl, h⟩
    | .tF64, .tF64, r1, r2, h => by simp [canonToks] at h; exact ⟨rfl, h⟩
    | .tBool, .tBool, r1, r2, h => by simp [canonToks] at h; exact ⟨rfl, h⟩
    | .tStr, .tStr, r1, r2, h => by simp [canonToks] at h; exact ⟨rfl, h⟩
    | .tBytes, .tBytes, r1, r2, h => by simp [canonToks] at h; exact ⟨rfl, h⟩
    | .tUnit, .tUnit, r1, r2, h => by simp [canonToks] at h; exact ⟨rfl, h⟩
    | .tStruct n1, .tStruct n2, r1, r2, h => by
        simp [canonToks] at h
        exact ⟨congrArg ParamType.tStruct h.1, h.2⟩
    | .tArray e1, .tArray e2, r1, r2, h => by
        simp only [canonToks, List.append_assoc, List.cons_append, List.nil_append] at h
        injection h with _ h1
        have ⟨he, hr⟩ := canonToks_prefix_free e1 e2 (.tkArrClose :: r1) (.tkArrClose :: r2) h1
        injection hr with _ hr2
        exact ⟨congrArg ParamType.tArray he, hr2⟩
    | .tSet e1, .tSet e2, r1, r2, h => by
        simp only [canonToks, List.append_assoc, List.cons_append, List.nil_append] at h
        injection h with _ h1
        have ⟨he, hr⟩ := canonToks_prefix_free e1 e2 (.tkSetClose :: r1) (.tkSetClose :: r2) h1
        injection hr with _ hr2
        exact ⟨congrArg ParamType.tSet he, hr2⟩
    | .tMap k1 v1, .tMap k2 v2, r1, r2, h => by
        simp only [canonToks, List.append_assoc, List.cons_append, List.nil_append] at h
        injection h with _ h1
        have ⟨hk, hr1⟩ :=
          canonToks_prefix_free k1 k2
            (.tkMapSep :: (canonToks v1 ++ .tkMapClose :: r1))
            (.tkMapSep :: (canonToks v2 ++ .tkMapClose :: r2)) h1
        injection hr1 with _ h2
        have ⟨hv, hr2⟩ := canonToks_prefix_free v1 v2 (.tkMapClose :: r1) (.tkMapClose :: r2) h2
        injection hr2 with _ hr3
        exact ⟨by rw [hk, hv], hr3⟩
    | .tTuple ts1, .tTuple ts2, r1, r2, h => by
        simp only [canonToks, List.append_assoc, List.cons_append, List.nil_append] at h
        injection h with hHead hTail
        injection hHead with hLen
        have ⟨hts, hr1⟩ :=
          canonToksList_prefix_free ts1 ts2 hLen (.tkTupClose :: r1) (.tkTupClose :: r2) hTail
        injection hr1 with _ hr2
        exact ⟨congrArg ParamType.tTuple hts, hr2⟩
    | .tFn ps1 ret1, .tFn ps2 ret2, r1, r2, h => by
        simp only [canonToks, List.append_assoc, List.cons_append, List.nil_append] at h
        injection h with hHead hTail
        injection hHead with hLen
        have ⟨hps, hr1⟩ :=
          canonToksList_prefix_free ps1 ps2 hLen
            (.tkFnRet :: (canonToks ret1 ++ .tkFnClose :: r1))
            (.tkFnRet :: (canonToks ret2 ++ .tkFnClose :: r2)) hTail
        injection hr1 with _ h2
        have ⟨hret, hr2⟩ :=
          canonToks_prefix_free ret1 ret2 (.tkFnClose :: r1) (.tkFnClose :: r2) h2
        injection hr2 with _ hr3
        exact ⟨by rw [hps, hret], hr3⟩
    | .tInt, .tF64, _, _, h | .tInt, .tBool, _, _, h | .tInt, .tStr, _, _, h
    | .tInt, .tBytes, _, _, h | .tInt, .tUnit, _, _, h | .tInt, .tStruct _, _, _, h
    | .tInt, .tArray _, _, _, h | .tInt, .tSet _, _, _, h | .tInt, .tMap _ _, _, _, h
    | .tInt, .tTuple _, _, _, h | .tInt, .tFn _ _, _, _, h
    | .tF64, .tInt, _, _, h | .tF64, .tBool, _, _, h | .tF64, .tStr, _, _, h
    | .tF64, .tBytes, _, _, h | .tF64, .tUnit, _, _, h | .tF64, .tStruct _, _, _, h
    | .tF64, .tArray _, _, _, h | .tF64, .tSet _, _, _, h | .tF64, .tMap _ _, _, _, h
    | .tF64, .tTuple _, _, _, h | .tF64, .tFn _ _, _, _, h
    | .tBool, .tInt, _, _, h | .tBool, .tF64, _, _, h | .tBool, .tStr, _, _, h
    | .tBool, .tBytes, _, _, h | .tBool, .tUnit, _, _, h | .tBool, .tStruct _, _, _, h
    | .tBool, .tArray _, _, _, h | .tBool, .tSet _, _, _, h | .tBool, .tMap _ _, _, _, h
    | .tBool, .tTuple _, _, _, h | .tBool, .tFn _ _, _, _, h
    | .tStr, .tInt, _, _, h | .tStr, .tF64, _, _, h | .tStr, .tBool, _, _, h
    | .tStr, .tBytes, _, _, h | .tStr, .tUnit, _, _, h | .tStr, .tStruct _, _, _, h
    | .tStr, .tArray _, _, _, h | .tStr, .tSet _, _, _, h | .tStr, .tMap _ _, _, _, h
    | .tStr, .tTuple _, _, _, h | .tStr, .tFn _ _, _, _, h
    | .tBytes, .tInt, _, _, h | .tBytes, .tF64, _, _, h | .tBytes, .tBool, _, _, h
    | .tBytes, .tStr, _, _, h | .tBytes, .tUnit, _, _, h | .tBytes, .tStruct _, _, _, h
    | .tBytes, .tArray _, _, _, h | .tBytes, .tSet _, _, _, h | .tBytes, .tMap _ _, _, _, h
    | .tBytes, .tTuple _, _, _, h | .tBytes, .tFn _ _, _, _, h
    | .tUnit, .tInt, _, _, h | .tUnit, .tF64, _, _, h | .tUnit, .tBool, _, _, h
    | .tUnit, .tStr, _, _, h | .tUnit, .tBytes, _, _, h | .tUnit, .tStruct _, _, _, h
    | .tUnit, .tArray _, _, _, h | .tUnit, .tSet _, _, _, h | .tUnit, .tMap _ _, _, _, h
    | .tUnit, .tTuple _, _, _, h | .tUnit, .tFn _ _, _, _, h
    | .tStruct _, .tInt, _, _, h | .tStruct _, .tF64, _, _, h | .tStruct _, .tBool, _, _, h
    | .tStruct _, .tStr, _, _, h | .tStruct _, .tBytes, _, _, h | .tStruct _, .tUnit, _, _, h
    | .tStruct _, .tArray _, _, _, h | .tStruct _, .tSet _, _, _, h | .tStruct _, .tMap _ _, _, _, h
    | .tStruct _, .tTuple _, _, _, h | .tStruct _, .tFn _ _, _, _, h
    | .tArray _, .tInt, _, _, h | .tArray _, .tF64, _, _, h | .tArray _, .tBool, _, _, h
    | .tArray _, .tStr, _, _, h | .tArray _, .tBytes, _, _, h | .tArray _, .tUnit, _, _, h
    | .tArray _, .tStruct _, _, _, h | .tArray _, .tSet _, _, _, h | .tArray _, .tMap _ _, _, _, h
    | .tArray _, .tTuple _, _, _, h | .tArray _, .tFn _ _, _, _, h
    | .tSet _, .tInt, _, _, h | .tSet _, .tF64, _, _, h | .tSet _, .tBool, _, _, h
    | .tSet _, .tStr, _, _, h | .tSet _, .tBytes, _, _, h | .tSet _, .tUnit, _, _, h
    | .tSet _, .tStruct _, _, _, h | .tSet _, .tArray _, _, _, h | .tSet _, .tMap _ _, _, _, h
    | .tSet _, .tTuple _, _, _, h | .tSet _, .tFn _ _, _, _, h
    | .tMap _ _, .tInt, _, _, h | .tMap _ _, .tF64, _, _, h | .tMap _ _, .tBool, _, _, h
    | .tMap _ _, .tStr, _, _, h | .tMap _ _, .tBytes, _, _, h | .tMap _ _, .tUnit, _, _, h
    | .tMap _ _, .tStruct _, _, _, h | .tMap _ _, .tArray _, _, _, h | .tMap _ _, .tSet _, _, _, h
    | .tMap _ _, .tTuple _, _, _, h | .tMap _ _, .tFn _ _, _, _, h
    | .tTuple _, .tInt, _, _, h | .tTuple _, .tF64, _, _, h | .tTuple _, .tBool, _, _, h
    | .tTuple _, .tStr, _, _, h | .tTuple _, .tBytes, _, _, h | .tTuple _, .tUnit, _, _, h
    | .tTuple _, .tStruct _, _, _, h | .tTuple _, .tArray _, _, _, h | .tTuple _, .tSet _, _, _, h
    | .tTuple _, .tMap _ _, _, _, h | .tTuple _, .tFn _ _, _, _, h
    | .tFn _ _, .tInt, _, _, h | .tFn _ _, .tF64, _, _, h | .tFn _ _, .tBool, _, _, h
    | .tFn _ _, .tStr, _, _, h | .tFn _ _, .tBytes, _, _, h | .tFn _ _, .tUnit, _, _, h
    | .tFn _ _, .tStruct _, _, _, h | .tFn _ _, .tArray _, _, _, h | .tFn _ _, .tSet _, _, _, h
    | .tFn _ _, .tMap _ _, _, _, h | .tFn _ _, .tTuple _, _, _, h => by
        simp [canonToks] at h

  theorem canonToksList_prefix_free :
      ∀ (xs ys : List ParamType), xs.length = ys.length →
        ∀ (r1 r2 : List TagTok),
          canonToksList xs ++ r1 = canonToksList ys ++ r2 → xs = ys ∧ r1 = r2
    | [], [], _, r1, r2, h => by simp [canonToksList] at h; exact ⟨rfl, h⟩
    | [], _ :: _, hLen, _, _, _ => by simp at hLen
    | _ :: _, [], hLen, _, _, _ => by simp at hLen
    | x :: xs, y :: ys, hLen, r1, r2, h => by
        simp only [List.length_cons] at hLen
        have hLen' : xs.length = ys.length := Nat.succ.inj hLen
        simp only [canonToksList, List.append_assoc] at h
        have ⟨hxy, hRest⟩ :=
          canonToks_prefix_free x y (canonToksList xs ++ r1) (canonToksList ys ++ r2) h
        have ⟨hxsys, hr⟩ := canonToksList_prefix_free xs ys hLen' r1 r2 hRest
        exact ⟨by rw [hxy, hxsys], hr⟩
end

/-- Theorem 2: Global injectivity of canonical type-tag tokenization across all `ParamType` trees. -/
theorem canonToks_injective {a b : ParamType} (h : canonToks a = canonToks b) : a = b := by
  have h' : canonToks a ++ [] = canonToks b ++ [] := by simpa using h
  exact (canonToks_prefix_free a b [] [] h').1

/- Theorem 3: Depth-bounded canonicalization is exact whenever `typeDepth t <= d`. -/
mutual
  theorem canonToksD_eq_canonToks :
      ∀ (d : Nat) (t : ParamType), typeDepth t ≤ d → canonToksD d t = canonToks t
    | 0, t, h => by
        cases t <;> simp [typeDepth] at h
    | _ + 1, .tInt, _ => rfl
    | _ + 1, .tF64, _ => rfl
    | _ + 1, .tBool, _ => rfl
    | _ + 1, .tStr, _ => rfl
    | _ + 1, .tBytes, _ => rfl
    | _ + 1, .tUnit, _ => rfl
    | _ + 1, .tStruct _, _ => rfl
    | d + 1, .tArray e, h => by
        simp only [typeDepth] at h
        have he : typeDepth e ≤ d := Nat.le_of_succ_le_succ h
        simp [canonToksD, canonToks, canonToksD_eq_canonToks d e he]
    | d + 1, .tSet e, h => by
        simp only [typeDepth] at h
        have he : typeDepth e ≤ d := Nat.le_of_succ_le_succ h
        simp [canonToksD, canonToks, canonToksD_eq_canonToks d e he]
    | d + 1, .tMap k v, h => by
        simp only [typeDepth] at h
        have hkv : Nat.max (typeDepth k) (typeDepth v) ≤ d := Nat.le_of_succ_le_succ h
        have hk : typeDepth k ≤ d := Nat.le_trans (Nat.le_max_left _ _) hkv
        have hv : typeDepth v ≤ d := Nat.le_trans (Nat.le_max_right _ _) hkv
        simp [canonToksD, canonToks, canonToksD_eq_canonToks d k hk, canonToksD_eq_canonToks d v hv]
    | d + 1, .tTuple ts, h => by
        simp only [typeDepth] at h
        have hts : typeDepthList ts ≤ d := Nat.le_of_succ_le_succ h
        simp [canonToksD, canonToks, canonToksListD_eq_canonToksList d ts hts]
    | d + 1, .tFn ps r, h => by
        simp only [typeDepth] at h
        have hpr : Nat.max (typeDepthList ps) (typeDepth r) ≤ d := Nat.le_of_succ_le_succ h
        have hps : typeDepthList ps ≤ d := Nat.le_trans (Nat.le_max_left _ _) hpr
        have hr : typeDepth r ≤ d := Nat.le_trans (Nat.le_max_right _ _) hpr
        simp [canonToksD, canonToks, canonToksListD_eq_canonToksList d ps hps,
          canonToksD_eq_canonToks d r hr]

  theorem canonToksListD_eq_canonToksList :
      ∀ (d : Nat) (ts : List ParamType), typeDepthList ts ≤ d →
        canonToksListD d ts = canonToksList ts
    | _, [], _ => rfl
    | d, t :: ts, h => by
        simp only [typeDepthList] at h
        have ht : typeDepth t ≤ d := Nat.le_trans (Nat.le_max_left _ _) h
        have hts : typeDepthList ts ≤ d := Nat.le_trans (Nat.le_max_right _ _) h
        simp [canonToksListD, canonToksList, canonToksD_eq_canonToks d t ht,
          canonToksListD_eq_canonToksList d ts hts]
end

/-- Theorem 4: Depth-bounded canonicalization is injective within its depth budget. -/
theorem canonToksD_injective_of_depth {d : Nat} {a b : ParamType}
    (ha : typeDepth a ≤ d) (hb : typeDepth b ≤ d)
    (heq : canonToksD d a = canonToksD d b) : a = b := by
  rw [canonToksD_eq_canonToks d a ha, canonToksD_eq_canonToks d b hb] at heq
  exact canonToks_injective heq

/-! ## Part 2: ZedPL v0.9.1 Canonical String Keys & 31-Bit FNV-1a Runtime Tag Hash -/

/- Exact canonical type-key body mirroring `canon_ty_d` in `s1_union_tag.zed`. -/
mutual
  def canonTyBody : ParamType → String
    | .tInt => "int"
    | .tF64 => "f64"
    | .tBool => "bool"
    | .tStr => "str"
    | .tBytes => "bytes"
    | .tUnit => "unit"
    | .tStruct sn => "S(" ++ sn ++ ")"
    | .tArray e => "[" ++ canonTyBody e ++ "]"
    | .tSet e => "Set(" ++ canonTyBody e ++ ")"
    | .tMap k v => "Map(" ++ canonTyBody k ++ "," ++ canonTyBody v ++ ")"
    | .tTuple [] => "unit"
    | .tTuple ts => "(" ++ canonTyListBody ts ++ ")"
    | .tFn ps r => "Fn(" ++ canonTyListBody ps ++ "->" ++ canonTyBody r ++ ")"

  def canonTyListBody : List ParamType → String
    | [] => ""
    | [t] => canonTyBody t
    | t :: ts => canonTyBody t ++ "," ++ canonTyListBody ts
end

/-- Exact canonical non-atom tag key mirroring `s1_canon_tag_key_env` in `s1_union_tag.zed`. -/
def canonTagKey : ParamType → String
  | .tStruct sn => "__na_struct:" ++ sn
  | other => "__na_" ++ canonTyBody other

/-- ZedPL v0.9.1 31-bit FNV-1a parameters from `zed/selfhost/stage1_driver/s1_types.zed`. -/
abbrev FNV_BASIS : Nat := 2166136261
abbrev FNV_PRIME : Nat := 16777619
abbrev MASK31 : Nat := 2147483647

/-- Single FNV-1a byte step masked to 31 bits (`0..=2147483647`). -/
def fnvStep (acc : Nat) (b : Nat) : Nat :=
  ((acc ^^^ b) * FNV_PRIME) &&& MASK31

/-- Byte-fold loop for 31-bit FNV-1a. -/
def fnvFold : Nat → List Nat → Nat
  | acc, [] => acc
  | acc, b :: bs => fnvFold (fnvStep acc b) bs

/-- Exact `atom_tag_id` from `s1_types.zed` (for ASCII canonical keys, `c.toNat` is the exact
    UTF-8 byte value and reduces purely in the Lean 4 kernel). -/
def atomTagId (name : String) : Nat :=
  let h := fnvFold FNV_BASIS (name.toList.map Char.toNat)
  if h == 0 then 1 else h

/-- Exact canonical runtime discriminator tag `s1_canon_tag_id_env` for a `ParamType`. -/
def canonTagId (t : ParamType) : Nat :=
  atomTagId (canonTagKey t)

private theorem fnvStep_le_mask31 (acc : Nat) (b : Nat) : fnvStep acc b ≤ MASK31 := by
  unfold fnvStep
  exact Nat.and_le_right

private theorem fnvFold_le_mask31 :
    ∀ (bs : List Nat) (acc : Nat), acc ≤ MASK31 → fnvFold acc bs ≤ MASK31
  | [], _, h => h
  | b :: bs, acc, _ => fnvFold_le_mask31 bs (fnvStep acc b) (fnvStep_le_mask31 acc b)

/-- Theorem 5: Every non-empty key's 31-bit FNV-1a runtime tag lies in `[1, 2147483647]` (never `0`). -/
theorem atomTagId_pos_and_bounded (name : String) (hne : name.toList ≠ []) :
    1 ≤ atomTagId name ∧ atomTagId name ≤ MASK31 := by
  unfold atomTagId
  dsimp only
  split
  · exact ⟨Nat.le_refl 1, by decide⟩
  · rename_i hNotZero
    have hNe : fnvFold FNV_BASIS (name.toList.map Char.toNat) ≠ 0 := by
      intro hEq
      exact hNotZero (by simp [hEq])
    have hPos : 1 ≤ fnvFold FNV_BASIS (name.toList.map Char.toNat) :=
      Nat.succ_le_of_lt (Nat.pos_of_ne_zero hNe)
    have hBound : fnvFold FNV_BASIS (name.toList.map Char.toNat) ≤ MASK31 := by
      cases hChars : name.toList with
      | nil => exact absurd hChars hne
      | cons c cs =>
          simp only [List.map, fnvFold]
          exact fnvFold_le_mask31 (cs.map Char.toNat) (fnvStep FNV_BASIS c.toNat)
            (fnvStep_le_mask31 FNV_BASIS c.toNat)
    exact ⟨hPos, hBound⟩

private theorem toList_append_nonempty_of_left {a b : String} (ha : a.toList ≠ []) :
    (a ++ b).toList ≠ [] := by
  rw [String.toList_append]
  intro hNil
  exact ha (List.append_eq_nil_iff.mp hNil).1

/-- Theorem 6: Every `ParamType` produces a non-empty canonical key and a valid positive 31-bit runtime tag. -/
theorem canonTagId_pos_and_bounded (t : ParamType) :
    1 ≤ canonTagId t ∧ canonTagId t ≤ MASK31 := by
  unfold canonTagId
  apply atomTagId_pos_and_bounded
  cases t with
  | tStruct sn =>
      simp only [canonTagKey]
      exact toList_append_nonempty_of_left (by decide)
  | tInt | tF64 | tBool | tStr | tBytes | tUnit
  | tArray _ | tSet _ | tMap _ _ | tTuple _ | tFn _ _ =>
      simp only [canonTagKey]
      exact toList_append_nonempty_of_left (by decide)

/-! ## Part 3: Concrete S90 Canonical Key & 31-Bit Runtime Tag Disjointness -/

/-- Theorem 7: `[int]` and `[f64]` have disjoint canonical tag keys (`"__na_[int]"` vs `"__na_[f64]"`). -/
theorem array_int_f64_canon_key_ne :
    canonTagKey (.tArray .tInt) ≠ canonTagKey (.tArray .tF64) := by
  decide

/-- Theorem 8: `[int]` and `[f64]` have disjoint 31-bit FNV-1a runtime discriminator tags. -/
theorem array_int_f64_runtime_tag_ne :
    canonTagId (.tArray .tInt) ≠ canonTagId (.tArray .tF64) := by
  decide

/-- Theorem 9: `(int, int)` and `(Utf8String, int)` have disjoint canonical tag keys. -/
theorem tuple_int_int_str_int_canon_key_ne :
    canonTagKey (.tTuple [.tInt, .tInt]) ≠ canonTagKey (.tTuple [.tStr, .tInt]) := by
  decide

/-- Theorem 10: `(int, int)` and `(Utf8String, int)` have disjoint 31-bit FNV-1a runtime tags. -/
theorem tuple_int_int_str_int_runtime_tag_ne :
    canonTagId (.tTuple [.tInt, .tInt]) ≠ canonTagId (.tTuple [.tStr, .tInt]) := by
  decide

/-- Theorem 11: Nested and multi-parameter type families also receive disjoint canonical runtime tags. -/
theorem param_family_disjoint_runtime_tags :
    canonTagId (.tArray .tInt) ≠ canonTagId (.tArray .tStr) ∧
    canonTagId (.tArray (.tArray .tInt)) ≠ canonTagId (.tArray (.tArray .tF64)) ∧
    canonTagId (.tMap .tInt .tStr) ≠ canonTagId (.tMap .tStr .tInt) ∧
    canonTagId (.tSet .tInt) ≠ canonTagId (.tSet .tF64) ∧
    canonTagId (.tFn [.tInt] .tInt) ≠ canonTagId (.tFn [.tStr] .tInt) ∧
    canonTagId (.tArray .tInt) ≠ canonTagId (.tTuple [.tInt, .tInt]) := by
  decide

/-! ## Part 4: Runtime `is` Type-Test Semantics & Multi-Arm Dispatch Soundness -/

/-- A runtime union value carrying its runtime discriminator tag and actual dynamic `ParamType`. -/
structure TaggedVal where
  tag : Nat
  actualType : ParamType

/-- Well-taggedness invariant: runtime value tag equals the compiler's emitted tag for its dynamic type. -/
def WellTagged (tagFn : ParamType → Nat) (v : TaggedVal) : Prop :=
  v.tag = tagFn v.actualType

/-- Injectivity of a runtime tag function restricted to a union's member domain `U`. -/
def TagInjectiveOn (tagFn : ParamType → Nat) (U : List ParamType) : Prop :=
  ∀ a b, a ∈ U → b ∈ U → tagFn a = tagFn b → a = b

/-- Runtime `v is target` check emitted by `lower_is.zed` (`emit_type_test`). -/
def evalIsTest (tagFn : ParamType → Nat) (v : TaggedVal) (target : ParamType) : Bool :=
  v.tag == tagFn target

/-- Sequential multi-arm `match` / `if-else is` dispatch over `(armType, armResult)` branches. -/
def dispatchArms {α : Type} (tagFn : ParamType → Nat) (v : TaggedVal) :
    List (ParamType × α) → Option α
  | [] => none
  | (armTy, res) :: rest =>
      if evalIsTest tagFn v armTy then some res else dispatchArms tagFn v rest

/-- Theorem 12: Runtime `is` type-test is sound and complete on any tag-injective union domain. -/
theorem evalIsTest_sound_and_complete
    {tagFn : ParamType → Nat} {U : List ParamType} {v : TaggedVal} {target : ParamType}
    (hInj : TagInjectiveOn tagFn U)
    (hWt : WellTagged tagFn v)
    (hvU : v.actualType ∈ U)
    (htU : target ∈ U) :
    evalIsTest tagFn v target = true ↔ v.actualType = target := by
  unfold evalIsTest WellTagged at *
  rw [hWt]
  constructor
  · intro hBeq
    have hTagEq : tagFn v.actualType = tagFn target := eq_of_beq hBeq
    exact hInj v.actualType target hvU htU hTagEq
  · intro hTyEq
    rw [hTyEq]
    exact beq_self_eq_true _

/-- Theorem 13: Disjoint parameterized types in a tag-injective union strictly fail `is`. -/
theorem evalIsTest_rejects_disjoint_param_type
    {tagFn : ParamType → Nat} {U : List ParamType} {v : TaggedVal} {target : ParamType}
    (hInj : TagInjectiveOn tagFn U)
    (hWt : WellTagged tagFn v)
    (hvU : v.actualType ∈ U)
    (htU : target ∈ U)
    (hNe : v.actualType ≠ target) :
    evalIsTest tagFn v target = false := by
  cases h : evalIsTest tagFn v target with
  | false => rfl
  | true =>
      have hEq := (evalIsTest_sound_and_complete hInj hWt hvU htU).mp h
      exact absurd hEq hNe

/-- Theorem 14: Multi-arm dispatch never selects a wrong arm (zero S90 wrong-arm dispatch). -/
theorem dispatchArms_no_wrong_arm {α : Type}
    {tagFn : ParamType → Nat} {U : List ParamType} {v : TaggedVal}
    (hInj : TagInjectiveOn tagFn U)
    (hWt : WellTagged tagFn v)
    (hvU : v.actualType ∈ U) :
    ∀ (arms : List (ParamType × α)) (res : α),
      (∀ p ∈ arms, p.1 ∈ U) →
      dispatchArms tagFn v arms = some res →
      (v.actualType, res) ∈ arms
  | [], _, _, h => by simp [dispatchArms] at h
  | (armTy, armRes) :: rest, res, hArmsU, h => by
      simp only [dispatchArms] at h
      have hArmU : armTy ∈ U := hArmsU (armTy, armRes) (List.Mem.head rest)
      cases hTest : evalIsTest tagFn v armTy with
      | true =>
          rw [hTest] at h
          simp only [↓reduceIte, Option.some.injEq] at h
          have hTyEq : v.actualType = armTy :=
            (evalIsTest_sound_and_complete hInj hWt hvU hArmU).mp hTest
          rw [hTyEq, ← h]
          exact List.Mem.head rest
      | false =>
          rw [hTest] at h
          simp only [Bool.false_eq_true, ↓reduceIte] at h
          have hRestU : ∀ p ∈ rest, p.1 ∈ U := fun p hp => hArmsU p (List.Mem.tail _ hp)
          exact List.Mem.tail _ (dispatchArms_no_wrong_arm hInj hWt hvU rest res hRestU h)

/-- Theorem 15: Multi-arm dispatch deterministically reaches the matching arm when present. -/
theorem dispatchArms_selects_matching_arm {α : Type}
    {tagFn : ParamType → Nat} {U : List ParamType} {v : TaggedVal}
    (hInj : TagInjectiveOn tagFn U)
    (hWt : WellTagged tagFn v)
    (hvU : v.actualType ∈ U) :
    ∀ (arms : List (ParamType × α)) (res : α),
      (∀ p ∈ arms, p.1 ∈ U) →
      (∀ a ∈ arms, ∀ b ∈ arms, a.1 = b.1 → a.2 = b.2) →
      (v.actualType, res) ∈ arms →
      dispatchArms tagFn v arms = some res
  | [], _, _, _, hMem => by cases hMem
  | (armTy, armRes) :: rest, res, hArmsU, hUniq, hMem => by
      simp only [dispatchArms]
      have hArmU : armTy ∈ U := hArmsU (armTy, armRes) (List.Mem.head rest)
      by_cases hEq : v.actualType = armTy
      · have hTrue : evalIsTest tagFn v armTy = true :=
          (evalIsTest_sound_and_complete hInj hWt hvU hArmU).mpr hEq
        rw [hTrue]
        simp only [↓reduceIte, Option.some.injEq]
        exact hUniq (armTy, armRes) (List.Mem.head rest) (v.actualType, res) hMem hEq.symm
      · have hFalse : evalIsTest tagFn v armTy = false :=
          evalIsTest_rejects_disjoint_param_type hInj hWt hvU hArmU hEq
        rw [hFalse]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hInRest : (v.actualType, res) ∈ rest := by
          cases hMem with
          | head => exact absurd rfl hEq
          | tail _ hTail => exact hTail
        have hRestU : ∀ p ∈ rest, p.1 ∈ U := fun p hp => hArmsU p (List.Mem.tail _ hp)
        have hRestUniq : ∀ a ∈ rest, ∀ b ∈ rest, a.1 = b.1 → a.2 = b.2 :=
          fun a ha b hb => hUniq a (List.Mem.tail _ ha) b (List.Mem.tail _ hb)
        exact dispatchArms_selects_matching_arm hInj hWt hvU rest res hRestU hRestUniq hInRest

/-- Theorem 16: Concrete `[int] | [f64]` union dispatch under `canonTagId` never mis-dispatches. -/
theorem s90_concrete_array_union_dispatch_sound {α : Type} (armInt armF64 : α) :
    let vInt : TaggedVal := ⟨canonTagId (.tArray .tInt), .tArray .tInt⟩
    let vF64 : TaggedVal := ⟨canonTagId (.tArray .tF64), .tArray .tF64⟩
    let arms : List (ParamType × α) := [(.tArray .tInt, armInt), (.tArray .tF64, armF64)]
    dispatchArms canonTagId vInt arms = some armInt ∧
    dispatchArms canonTagId vF64 arms = some armF64 := by
  have hNe : (canonTagId (.tArray .tF64) == canonTagId (.tArray .tInt)) = false := by decide
  simp [dispatchArms, evalIsTest, hNe]

/-- Theorem 17: Concrete `(int, int) | (Utf8String, int)` union dispatch under `canonTagId` never mis-dispatches. -/
theorem s90_concrete_tuple_union_dispatch_sound {α : Type} (armII armSI : α) :
    let vII : TaggedVal := ⟨canonTagId (.tTuple [.tInt, .tInt]), .tTuple [.tInt, .tInt]⟩
    let vSI : TaggedVal := ⟨canonTagId (.tTuple [.tStr, .tInt]), .tTuple [.tStr, .tInt]⟩
    let arms : List (ParamType × α) :=
      [(.tTuple [.tInt, .tInt], armII), (.tTuple [.tStr, .tInt], armSI)]
    dispatchArms canonTagId vII arms = some armII ∧
    dispatchArms canonTagId vSI arms = some armSI := by
  have hNe : (canonTagId (.tTuple [.tStr, .tInt]) == canonTagId (.tTuple [.tInt, .tInt])) = false := by
    decide
  simp [dispatchArms, evalIsTest, hNe]

/-! ## Part 5: Negative-Control Counterexamples (Pre-S90 Type Erasure & Depth Truncation) -/

/-- Pre-S90 type-erasing tag key that collapsed all arrays to `"__na_array"` and tuples to arity only. -/
def legacyErasedKey : ParamType → String
  | .tInt => "__na_int"
  | .tF64 => "__na_f64"
  | .tBool => "__na_bool"
  | .tStr => "__na_str"
  | .tBytes => "__na_bytes"
  | .tUnit => "__na_unit"
  | .tStruct sn => "__na_struct:" ++ sn
  | .tArray _ => "__na_array"
  | .tSet _ => "__na_set"
  | .tMap _ _ => "__na_map"
  | .tTuple ts => "__na_tuple:" ++ toString ts.length
  | .tFn ps _ => "__na_fn:" ++ toString ps.length

def legacyErasedTagId (t : ParamType) : Nat :=
  atomTagId (legacyErasedKey t)

/-- Theorem 18 (Negative Control 1): Pre-S90 erased array tags cause `[f64]` to dispatch to the `[int]` arm. -/
theorem ce_legacy_erased_array_wrong_arm :
    let vF64 : TaggedVal := ⟨legacyErasedTagId (.tArray .tF64), .tArray .tF64⟩
    let arms : List (ParamType × String) := [(.tArray .tInt, "int_arm"), (.tArray .tF64, "f64_arm")]
    legacyErasedTagId (.tArray .tInt) = legacyErasedTagId (.tArray .tF64) ∧
    dispatchArms legacyErasedTagId vF64 arms = some "int_arm" := by
  decide

/-- Theorem 19 (Negative Control 2): Pre-S90 arity-only tuple tags cause `(Utf8String, int)` to hit `(int, int)`. -/
theorem ce_legacy_erased_tuple_wrong_arm :
    let vSI : TaggedVal := ⟨legacyErasedTagId (.tTuple [.tStr, .tInt]), .tTuple [.tStr, .tInt]⟩
    let arms : List (ParamType × String) :=
      [(.tTuple [.tInt, .tInt], "int_int_arm"), (.tTuple [.tStr, .tInt], "str_int_arm")]
    legacyErasedTagId (.tTuple [.tInt, .tInt]) = legacyErasedTagId (.tTuple [.tStr, .tInt]) ∧
    dispatchArms legacyErasedTagId vSI arms = some "int_int_arm" := by
  decide

/-- Theorem 20 (Negative Control 3): Insufficient depth budget (`d = 1 < 2 = typeDepth [int]`) causes collision. -/
theorem ce_truncated_depth_collision :
    typeDepth (.tArray .tInt) = 2 ∧
    typeDepth (.tArray .tF64) = 2 ∧
    canonToksD 1 (.tArray .tInt) = canonToksD 1 (.tArray .tF64) := by
  decide

/-! ## Part 6: Master S90 Parameterized Runtime Type-Test Soundness Theorem -/

/-- Theorem 21 (Master S90 Soundness): Combines global canonical injectivity, positive bounded
    31-bit FNV-1a tags, concrete `[int] != [f64]` and `(int, int) != (Utf8String, int)` runtime
    tag disjointness, and zero-wrong-arm `is` dispatch soundness. -/
theorem s90_parameterized_type_test_soundness_master :
    (∀ a b : ParamType, canonToks a = canonToks b → a = b) ∧
    (∀ t : ParamType, 1 ≤ canonTagId t ∧ canonTagId t ≤ MASK31) ∧
    canonTagKey (.tArray .tInt) ≠ canonTagKey (.tArray .tF64) ∧
    canonTagId (.tArray .tInt) ≠ canonTagId (.tArray .tF64) ∧
    canonTagKey (.tTuple [.tInt, .tInt]) ≠ canonTagKey (.tTuple [.tStr, .tInt]) ∧
    canonTagId (.tTuple [.tInt, .tInt]) ≠ canonTagId (.tTuple [.tStr, .tInt]) ∧
    (∀ (U : List ParamType) (v : TaggedVal) (target : ParamType),
      TagInjectiveOn canonTagId U →
      WellTagged canonTagId v →
      v.actualType ∈ U →
      target ∈ U →
      (evalIsTest canonTagId v target = true ↔ v.actualType = target)) := by
  refine ⟨fun _ _ h => canonToks_injective h,
          canonTagId_pos_and_bounded,
          array_int_f64_canon_key_ne,
          array_int_f64_runtime_tag_ne,
          tuple_int_int_str_int_canon_key_ne,
          tuple_int_int_str_int_runtime_tag_ne,
          ?_⟩
  intro U v target hInj hWt hvU htU
  exact evalIsTest_sound_and_complete hInj hWt hvU htU

end ZedVerify.TypeTestParamS90Proof
