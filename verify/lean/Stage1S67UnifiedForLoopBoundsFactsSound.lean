/-
  Wave 64 — Stage 1 S67 Unified Linear Bounds & Length Fact Propagation
  Soundness (`verify/lean/Stage1S67UnifiedForLoopBoundsFactsSound.lean`).

  NOTE ON SCOPE:
  This file is a self-contained, zero-trust Lean 4.36 formal soundness proof of
  the unified linear bounds & length fact propagation system corresponding to
  `CLAUDE_AUDIT S67` across:
  - `for` comprehensions (`for i in lo..<hi`, `for i in lo..=hi`,
    `for k -> v in arr/bytes`),
  - `loop` constructs (`loop j { initial ...; while cond; ... }` with monotone
    non-negative step counters and length-preserving array updates),
  - nested `if` guards (full `then` and fail-closed `else` polarity handling),
  - `Bytes` vs `Utf8String` length-dimension semantics (`Bytes.len == Bytes.byte_len`,
    while `Utf8String.byte_len` never implies `Utf8String.char_at` bounds),
  - linear scaling and halving (`2 * i`, `2 * i + 1`, `i / 2`, `lo..<len / 2`,
    `m ≥ 2 * n - 1`),
  - reverse indexing (`xs.len - 1 - i`, `n - 1 - i`, `m - j` under `j > 0`),
  - full end-to-end `bluestein_core` (`zed/lib/math/complex_fft_poly.zed:347-392`),
  while strictly preserving 100% of `S53` fail-closed negative rejections.

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: every theorem is constructively proved without
  unverified escape hatches and with zero warnings; verified under
  `lean --trust=0 -DwarningAsError=true` and `leanchecker`.

  Contents:
  1. Core identifiers, collection kinds (`arr`, `bytes`, `utf8Str`), structured
     collection paths, length dimensions (`elemLen`, `byteLen`), and concrete
     runtime store (`RuntimeState`) with `Bytes` length-coincidence invariant.
  2. Unified linear index expressions (`const`, `var`, `addConst`, `scale2`,
     `div2`, `subFromLen`, `subFromVar`), length expressions (including
     `halfCollLen` and `halfVar`), access operations, and checked operational
     semantics.
  3. Typed `UnifiedFactTable` abstract domain (affine aliases, length aliases,
     `lo`/`hi`, `minLen`, `ltMargin`, `scaledLtMargin`, `lenEq`, `lenGe`,
     `varGeVar`), semantic satisfaction `Satisfies`, constructive lookup /
     bridging / recording soundness, and SSA/collection freshness preservation.
  4. Unified propagation for `for` range/iterators (`addForRangeFacts`,
     `addForIterFacts`), `loop` counters & `while` guards (`addLoopFacts`),
     nested `if` guards (`refineFactsForCond`), and `bluestein_core` padding /
     length-preserving allocations.
  5. Unified total-index checker (`isAccessProvenTotal`) and S53 fail-closed
     gate (`s53CheckAccess`), proving elided accesses never trap and unproven
     unguarded accesses are strictly rejected.
  6. Compositional statement-level soundness (`checkStmtUnified_sound`) over
     `for`, `loop`, `if`, `let`, allocations, and accesses.
  7. Universal symbolic soundness theorems for every S67 feature and complete
     end-to-end `bluestein_core` bounds safety.
  8. Executable `decide` positive witnesses and 100% S53 fail-closed negative
     refutations with concrete trapping counterexample states.
-/

namespace ZedVerify.Stage1S67UnifiedForLoopBoundsFactsSound

/-! ## 1. Core Identifiers, Collection Paths, Dimensions, and Runtime Store -/

abbrev VarId := Nat
abbrev FieldId := Nat
abbrev CollId := Nat

/-- Constructive boolean equality on `Nat`. -/
def natEq : Nat → Nat → Bool
  | 0,     0     => true
  | 0,     _ + 1 => false
  | _ + 1, 0     => false
  | a + 1, b + 1 => natEq a b

theorem natEq_iff (a b : Nat) : natEq a b = true ↔ a = b := by
  induction a generalizing b with
  | zero =>
    cases b with
    | zero => simp [natEq]
    | succ _ => simp [natEq]
  | succ _ ih =>
    cases b with
    | zero => simp [natEq]
    | succ _ =>
      simp only [natEq, ih]
      omega

theorem natEq_refl (a : Nat) : natEq a a = true :=
  (natEq_iff a a).mpr rfl

/-- Collection kind distinguishing typed arrays `[T]`, raw byte buffers `Bytes`,
    and UTF-8 strings `Utf8String`. -/
inductive CollKind where
  | arr
  | bytes
  | utf8Str
  deriving DecidableEq, Repr

/-- Length dimension separating element/codepoint length (`.len`) from byte
    length (`.byte_len`). For `Bytes`, `elemLen` and `byteLen` always coincide;
    for `Utf8String`, `char_at` requires `elemLen` while `byte_at` requires
    `byteLen`. -/
inductive LengthDim where
  | elemLen
  | byteLen
  deriving DecidableEq, Repr

/-- Structured collection receiver path supporting local variables, single- and
    two-level struct fields (`st.buf`, `a.b.c`), and compile-time constant
    arrays of known static length. -/
inductive CollPath where
  | var (k : CollKind) (v : VarId)
  | field (k : CollKind) (base : VarId) (fld : FieldId)
  | nestedField (k : CollKind) (base : VarId) (f1 f2 : FieldId)
  | constArr (cid : CollId) (staticLen : Nat)
  deriving DecidableEq, Repr

/-- Extracts the collection kind of a `CollPath`. -/
def CollPath.kind : CollPath → CollKind
  | .var k _ => k
  | .field k _ _ => k
  | .nestedField k _ _ _ => k
  | .constArr _ _ => .arr

/-- Static element length known at compile time for a `CollPath` and dimension,
    returning `some k` only for `constArr cid k` along `elemLen`. -/
def CollPath.staticElemLen (p : CollPath) (d : LengthDim) : Option Nat :=
  match p, d with
  | .constArr _ k, .elemLen => some k
  | _, _ => none

/-- Concrete runtime store mapping scalar integer variables to `Int` and
    collection paths (per length dimension) to their non-negative `Nat` length. -/
structure RuntimeState where
  varVal : VarId → Int
  collLen : CollPath → LengthDim → Nat

/-- Well-formedness invariant on `RuntimeState`:
    1. Every constant array's concrete `.elemLen` equals its compile-time
       `staticLen`.
    2. Every `Bytes` collection has identical `.elemLen` and `.byteLen`
       (matching `lower_guard_facts.zed:478-487`). -/
structure RuntimeState.wf (st : RuntimeState) : Prop where
  constArr_ok : ∀ cid k, st.collLen (.constArr cid k) .elemLen = k
  bytes_dim_ok : ∀ p : CollPath, p.kind = .bytes →
    st.collLen p .byteLen = st.collLen p .elemLen


theorem bytes_collLen_eq {st : RuntimeState} (hwf : st.wf) {p : CollPath}
    {d1 d2 : LengthDim} (h : d1 = d2 ∨ p.kind = .bytes) :
    st.collLen p d1 = st.collLen p d2 := by
  rcases h with rfl | hb
  · rfl
  · cases d1 <;> cases d2 <;> simp [hwf.bytes_dim_ok p hb]

/-- Updating a single scalar variable in `RuntimeState`. -/
def RuntimeState.setVar (st : RuntimeState) (v : VarId) (val : Int) : RuntimeState :=
  { varVal := fun x => if x = v then val else st.varVal x
    collLen := st.collLen }

theorem RuntimeState.setVar_wf {st : RuntimeState} (hwf : st.wf) (v : VarId) (val : Int) :
    (st.setVar v val).wf :=
  ⟨hwf.constArr_ok, hwf.bytes_dim_ok⟩

theorem RuntimeState.setVar_same (st : RuntimeState) (v : VarId) (val : Int) :
    (st.setVar v val).varVal v = val := by
  simp [RuntimeState.setVar]

theorem RuntimeState.setVar_other (st : RuntimeState) {v x : VarId} (h : x ≠ v) (val : Int) :
    (st.setVar v val).varVal x = st.varVal x := by
  simp [RuntimeState.setVar, h]

/-- Allocating or updating the length of a non-constant collection `p` to `len`
    (updating both dimensions identically when `p.kind = .bytes` so `wf` is
    preserved). -/
def RuntimeState.setCollLen (st : RuntimeState) (p : CollPath) (d : LengthDim) (len : Nat) :
    RuntimeState :=
  { varVal := st.varVal
    collLen := fun q dq =>
      if q = p then
        if p.kind = .bytes then len
        else if dq = d then len
        else st.collLen q dq
      else st.collLen q dq }

theorem RuntimeState.setCollLen_wf {st : RuntimeState} (hwf : st.wf)
    {p : CollPath} (hnc : ∀ cid k, p ≠ .constArr cid k) (d : LengthDim) (len : Nat) :
    (st.setCollLen p d len).wf := by
  refine ⟨?_, ?_⟩
  · intro cid k
    have hne : CollPath.constArr cid k ≠ p := fun h => hnc cid k h.symm
    simp [RuntimeState.setCollLen, hne, hwf.constArr_ok]
  · intro q hq
    by_cases heq : q = p
    · subst heq
      simp [RuntimeState.setCollLen, hq]
    · simp [RuntimeState.setCollLen, heq, hwf.bytes_dim_ok q hq]

theorem RuntimeState.setCollLen_same (st : RuntimeState) (p : CollPath) (d : LengthDim)
    (len : Nat) :
    (st.setCollLen p d len).collLen p d = len := by
  simp [RuntimeState.setCollLen]

theorem RuntimeState.setCollLen_other (st : RuntimeState) {p q : CollPath} (h : q ≠ p)
    (d dq : LengthDim) (len : Nat) :
    (st.setCollLen p d len).collLen q dq = st.collLen q dq := by
  simp [RuntimeState.setCollLen, h]

/-! ## 2. Unified Linear Index & Length Expressions and Access Semantics -/

/-- Unified linear index expression language supporting:
    - integer constants (`const k`),
    - scalar variables (`var v`),
    - constant affine shifts (`i - 1`, `i + 1`, `2*i + 1`),
    - doubling (`2 * e`, e.g., `2 * i` in FFT / interleaved arrays),
    - halving (`e / 2`, e.g., `i / 2`, `mid = n / 2`),
    - reverse indexing from a collection length (`xs.len + off - sub`, e.g.,
      `xs.len - 1 - i`),
    - reverse indexing from a length-alias variable (`m + off - sub`, e.g.,
      `m - j` in `bluestein_core`, `n - 1 - i`). -/
inductive IdxExpr where
  | const (k : Int)
  | var (v : VarId)
  | addConst (e : IdxExpr) (c : Int)
  | scale2 (e : IdxExpr)
  | div2 (e : IdxExpr)
  | subFromLen (p : CollPath) (d : LengthDim) (off : Int) (sub : IdxExpr)
  | subFromVar (base : VarId) (off : Int) (sub : IdxExpr)
  deriving DecidableEq, Repr

/-- Concrete integer evaluation of a unified index expression. -/
def evalIdx (st : RuntimeState) : IdxExpr → Int
  | .const k => k
  | .var v => st.varVal v
  | .addConst e c => evalIdx st e + c
  | .scale2 e => 2 * evalIdx st e
  | .div2 e => evalIdx st e / 2
  | .subFromLen p d off sub => Int.ofNat (st.collLen p d) + off - evalIdx st sub
  | .subFromVar base off sub => st.varVal base + off - evalIdx st sub

/-- Constant-only folding for index expressions (matches `eval_guard_int_const`). -/
def evalConstIdx : IdxExpr → Option Int
  | .const k => some k
  | .addConst e c =>
    match evalConstIdx e with
    | some k => some (k + c)
    | none => none
  | .scale2 e =>
    match evalConstIdx e with
    | some k => some (2 * k)
    | none => none
  | .div2 e =>
    match evalConstIdx e with
    | some k => some (k / 2)
    | none => none
  | _ => none

theorem evalConstIdx_sound (st : RuntimeState) (e : IdxExpr) (k : Int)
    (h : evalConstIdx e = some k) :
    evalIdx st e = k := by
  induction e generalizing k with
  | const c =>
    simp [evalConstIdx] at h
    simp [evalIdx, h]
  | var _ => simp [evalConstIdx] at h
  | addConst e' c ih =>
    simp only [evalConstIdx] at h
    cases hc : evalConstIdx e' with
    | none => simp [hc] at h
    | some k' =>
      simp [hc] at h
      have he := ih k' hc
      simp [evalIdx, he, ← h]
  | scale2 e' ih =>
    simp only [evalConstIdx] at h
    cases hc : evalConstIdx e' with
    | none => simp [hc] at h
    | some k' =>
      simp [hc] at h
      have he := ih k' hc
      simp [evalIdx, he, ← h]
  | div2 e' ih =>
    simp only [evalConstIdx] at h
    cases hc : evalConstIdx e' with
    | none => simp [hc] at h
    | some k' =>
      simp [hc] at h
      have he := ih k' hc
      simp [evalIdx, he, ← h]
  | subFromLen _ _ _ _ => simp [evalConstIdx] at h
  | subFromVar _ _ _ => simp [evalConstIdx] at h

/-- Constructive affine offset peeling (`v + off`), matching `peel_const_offset`. -/
def peelIdxOffset : IdxExpr → Option (VarId × Int)
  | .var v => some (v, 0)
  | .addConst e c =>
    match peelIdxOffset e with
    | some (v, off) => some (v, off + c)
    | none => none
  | _ => none

theorem peelIdxOffset_sound (st : RuntimeState) (e : IdxExpr) (v : VarId) (off : Int)
    (h : peelIdxOffset e = some (v, off)) :
    evalIdx st e = st.varVal v + off := by
  induction e generalizing off with
  | const _ => simp [peelIdxOffset] at h
  | var w =>
    simp [peelIdxOffset] at h
    rcases h with ⟨rfl, rfl⟩
    simp [evalIdx]
  | addConst e' c ih =>
    simp only [peelIdxOffset] at h
    cases hp : peelIdxOffset e' with
    | none => simp [hp] at h
    | some pair =>
      rcases pair with ⟨w, off'⟩
      simp [hp] at h
      rcases h with ⟨rfl, rfl⟩
      have he := ih off' hp
      simp [evalIdx, he]
      omega
  | scale2 _ => simp [peelIdxOffset] at h
  | div2 _ => simp [peelIdxOffset] at h
  | subFromLen _ _ _ _ => simp [peelIdxOffset] at h
  | subFromVar _ _ _ => simp [peelIdxOffset] at h

/-- Constructive scaled-by-2 offset peeling (`2 * v + off`), covering `2*i`,
    `2*i + 1`, `2*(i + c) + d`, etc. -/
def peelScale2Offset : IdxExpr → Option (VarId × Int)
  | .scale2 e =>
    match peelIdxOffset e with
    | some (v, off) => some (v, 2 * off)
    | none => none
  | .addConst e c =>
    match peelScale2Offset e with
    | some (v, off) => some (v, off + c)
    | none => none
  | _ => none

theorem peelScale2Offset_sound (st : RuntimeState) (e : IdxExpr) (v : VarId) (off : Int)
    (h : peelScale2Offset e = some (v, off)) :
    evalIdx st e = 2 * st.varVal v + off := by
  induction e generalizing off with
  | const _ => simp [peelScale2Offset] at h
  | var _ => simp [peelScale2Offset] at h
  | addConst e' c ih =>
    simp only [peelScale2Offset] at h
    cases hp : peelScale2Offset e' with
    | none => simp [hp] at h
    | some pair =>
      rcases pair with ⟨w, off'⟩
      simp [hp] at h
      rcases h with ⟨rfl, rfl⟩
      have he := ih off' hp
      simp [evalIdx, he]
      omega
  | scale2 e' =>
    simp only [peelScale2Offset] at h
    cases hp : peelIdxOffset e' with
    | none => simp [hp] at h
    | some pair =>
      rcases pair with ⟨w, off'⟩
      simp [hp] at h
      rcases h with ⟨rfl, rfl⟩
      have he := peelIdxOffset_sound st e' w off' hp
      simp [evalIdx, he]
      omega
  | div2 _ => simp [peelScale2Offset] at h
  | subFromLen _ _ _ _ => simp [peelScale2Offset] at h
  | subFromVar _ _ _ => simp [peelScale2Offset] at h

/-- Constructive halving offset peeling (`(v + innerOff) / 2 + outerOff`),
    covering `i / 2`, `(i + 1) / 2`, `i / 2 + 1`, etc. -/
def peelDiv2Offset : IdxExpr → Option (VarId × Int × Int)
  | .div2 e =>
    match peelIdxOffset e with
    | some (v, innerOff) => some (v, innerOff, 0)
    | none => none
  | .addConst e c =>
    match peelDiv2Offset e with
    | some (v, innerOff, outerOff) => some (v, innerOff, outerOff + c)
    | none => none
  | _ => none

theorem peelDiv2Offset_sound (st : RuntimeState) (e : IdxExpr)
    (v : VarId) (innerOff outerOff : Int)
    (h : peelDiv2Offset e = some (v, innerOff, outerOff)) :
    evalIdx st e = (st.varVal v + innerOff) / 2 + outerOff := by
  induction e generalizing outerOff with
  | const _ => simp [peelDiv2Offset] at h
  | var _ => simp [peelDiv2Offset] at h
  | addConst e' c ih =>
    simp only [peelDiv2Offset] at h
    cases hp : peelDiv2Offset e' with
    | none => simp [hp] at h
    | some triple =>
      rcases triple with ⟨w, ioff, ooff⟩
      simp [hp] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have he := ih ooff hp
      simp [evalIdx, he]
      omega
  | scale2 _ => simp [peelDiv2Offset] at h
  | div2 e' =>
    simp only [peelDiv2Offset] at h
    cases hp : peelIdxOffset e' with
    | none => simp [hp] at h
    | some pair =>
      rcases pair with ⟨w, ioff⟩
      simp [hp] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have he := peelIdxOffset_sound st e' w ioff hp
      simp [evalIdx, he]
  | subFromLen _ _ _ _ => simp [peelDiv2Offset] at h
  | subFromVar _ _ _ => simp [peelDiv2Offset] at h

/-- Fundamental integer halving arithmetic lemmas for non-negative values. -/
theorem int_div2_nonneg {x : Int} (hx : 0 ≤ x) : 0 ≤ x / 2 := by omega

theorem int_div2_le_self {x : Int} (hx : 0 ≤ x) : x / 2 ≤ x := by omega

theorem int_two_mul_div2_le (x : Int) : 2 * (x / 2) ≤ x := by omega

theorem int_lt_half_implies_two_mul_plus_one_lt {x : Int} {L : Nat}
    (hlt : x < Int.ofNat L / 2) :
    2 * x + 1 < Int.ofNat L := by
  simp only [Int.ofNat_eq_natCast] at hlt ⊢
  omega

theorem int_lt_half_implies_lt_full {x : Int} {L : Nat}
    (hlt : x < Int.ofNat L / 2) :
    x < Int.ofNat L := by
  simp only [Int.ofNat_eq_natCast] at hlt ⊢
  omega

/-- Length expression language used for `for` range bounds (`lo`/`hi`) and
    `while`/`if` upper-bound comparisons, including halved lengths `xs.len / 2`
    and `n / 2`. -/
inductive LenExpr where
  | constInt (k : Int)
  | collLenOff (p : CollPath) (d : LengthDim) (off : Int)
  | varOff (v : VarId) (off : Int)
  | halfCollLen (p : CollPath) (d : LengthDim)
  | halfVar (v : VarId)
  deriving DecidableEq, Repr

/-- Concrete integer evaluation of a length expression. -/
def evalLenExpr (st : RuntimeState) : LenExpr → Int
  | .constInt k => k
  | .collLenOff p d off => Int.ofNat (st.collLen p d) + off
  | .varOff v off => st.varVal v + off
  | .halfCollLen p d => Int.ofNat (st.collLen p d) / 2
  | .halfVar v => st.varVal v / 2

/-- Checked collection access operations covered by Stage 1 S67 & S53:
    - `arrIndex p ix`: `arr[ix]`, `gf(arr, ix)`, `sf(arr, ix, v)`
    - `bytesGet p ix`: `b[ix]`, `b.get(ix)`, `b.byte_at(ix)` on `Bytes`
    - `strByteAt p ix`: `s.byte_at(ix)` on `Utf8String`
    - `strCharAt p ix`: `s.char_at(ix)` on `Utf8String` -/
inductive AccessOp where
  | arrIndex (p : CollPath) (ix : IdxExpr)
  | bytesGet (p : CollPath) (ix : IdxExpr)
  | strByteAt (p : CollPath) (ix : IdxExpr)
  | strCharAt (p : CollPath) (ix : IdxExpr)
  deriving DecidableEq, Repr

/-- Target collection path of an `AccessOp`. -/
def AccessOp.path : AccessOp → CollPath
  | .arrIndex p _ => p
  | .bytesGet p _ => p
  | .strByteAt p _ => p
  | .strCharAt p _ => p

/-- Target length dimension of an `AccessOp`. -/
def AccessOp.dim : AccessOp → LengthDim
  | .arrIndex _ _ => .elemLen
  | .bytesGet _ _ => .elemLen
  | .strByteAt _ _ => .byteLen
  | .strCharAt _ _ => .elemLen

/-- Target index expression of an `AccessOp`. -/
def AccessOp.idx : AccessOp → IdxExpr
  | .arrIndex _ ix => ix
  | .bytesGet _ ix => ix
  | .strByteAt _ ix => ix
  | .strCharAt _ ix => ix

/-- Concrete runtime outcome of a bounds-checked collection access. -/
inductive AccessResult where
  | ok
  | oobTrap
  deriving DecidableEq, Repr

/-- Concrete checked operational semantics of an `AccessOp`. -/
def evalAccessChecked (st : RuntimeState) (op : AccessOp) : AccessResult :=
  let i := evalIdx st op.idx
  let n := Int.ofNat (st.collLen op.path op.dim)
  if 0 ≤ i ∧ i < n then .ok else .oobTrap

/-- In-bounds proposition corresponding to `evalAccessChecked st op = .ok`. -/
def AccessOp.InBounds (st : RuntimeState) (op : AccessOp) : Prop :=
  0 ≤ evalIdx st op.idx ∧ evalIdx st op.idx < Int.ofNat (st.collLen op.path op.dim)

theorem evalAccessChecked_eq_ok_iff (st : RuntimeState) (op : AccessOp) :
    evalAccessChecked st op = .ok ↔ op.InBounds st := by
  unfold evalAccessChecked AccessOp.InBounds
  by_cases h : 0 ≤ evalIdx st op.idx ∧ evalIdx st op.idx < Int.ofNat (st.collLen op.path op.dim)
  · simp [h]
  · simp only [h, ↓reduceIte, iff_false]
    decide

/-! ## 3. Typed `UnifiedFactTable` Abstract Domain & Semantic Satisfaction -/

/-- Affine alias fact: `src = base + off`. -/
structure AffFact where
  src : VarId
  base : VarId
  off : Int
  deriving DecidableEq, Repr

/-- Length alias fact: `var = path.len(dim) + off`. -/
structure LenAliasFact where
  var : VarId
  path : CollPath
  dim : LengthDim
  off : Int
  deriving DecidableEq, Repr

/-- Inclusive lower bound fact: `lo ≤ var`. -/
structure LoFact where
  var : VarId
  lo : Int
  deriving DecidableEq, Repr

/-- Inclusive upper bound fact: `var ≤ hi`. -/
structure HiFact where
  var : VarId
  hi : Int
  deriving DecidableEq, Repr

/-- Minimum collection length fact: `minK ≤ path.len(dim)`. -/
structure MinLenFact where
  path : CollPath
  dim : LengthDim
  minK : Int
  deriving DecidableEq, Repr

/-- Linear upper-bound margin fact: `var + margin < path.len(dim)`. -/
structure LtMarginFact where
  path : CollPath
  dim : LengthDim
  var : VarId
  margin : Int
  deriving DecidableEq, Repr

/-- Scaled-by-2 upper-bound margin fact: `2 * var + margin < path.len(dim)`.
    Captures `for i in 0..<xs.len / 2` (`margin = 1`, proving both `xs[2*i]`
    and `xs[2*i + 1]`) and `2 * var + off < xs.len` guards. -/
structure ScaledLtMarginFact where
  path : CollPath
  dim : LengthDim
  var : VarId
  margin : Int
  deriving DecidableEq, Repr

/-- Symmetric collection length equality fact: `p1.len(dim) = p2.len(dim)`. -/
structure LenEqFact where
  p1 : CollPath
  p2 : CollPath
  dim : LengthDim
  deriving DecidableEq, Repr

/-- Directed linear length dominance fact: `hiPath.len(dim) ≥ loPath.len(dim) + off`.
    Captures `bluestein_core` padding `m ≥ 2*n - 1 ≥ n` (so `br.len ≥ xs.len`,
    `c_re.len ≥ w_re.len`) and general length-dominance guards. -/
structure LenGeFact where
  hiPath : CollPath
  loPath : CollPath
  dim : LengthDim
  off : Int
  deriving DecidableEq, Repr

/-- Variable-to-variable linear inequality fact: `hiVar ≥ loVar + off`.
    Captures `m ≥ n` from `m = next_power_of_two(2 * n - 1)` when `n ≥ 1`. -/
structure VarGeVarFact where
  hiVar : VarId
  loVar : VarId
  off : Int
  deriving DecidableEq, Repr

def AffFact.holds (st : RuntimeState) (f : AffFact) : Prop :=
  st.varVal f.src = st.varVal f.base + f.off

def LenAliasFact.holds (st : RuntimeState) (f : LenAliasFact) : Prop :=
  st.varVal f.var = Int.ofNat (st.collLen f.path f.dim) + f.off

def LoFact.holds (st : RuntimeState) (f : LoFact) : Prop :=
  f.lo ≤ st.varVal f.var

def HiFact.holds (st : RuntimeState) (f : HiFact) : Prop :=
  st.varVal f.var ≤ f.hi

def MinLenFact.holds (st : RuntimeState) (f : MinLenFact) : Prop :=
  f.minK ≤ Int.ofNat (st.collLen f.path f.dim)

def LtMarginFact.holds (st : RuntimeState) (f : LtMarginFact) : Prop :=
  st.varVal f.var + f.margin < Int.ofNat (st.collLen f.path f.dim)

def ScaledLtMarginFact.holds (st : RuntimeState) (f : ScaledLtMarginFact) : Prop :=
  2 * st.varVal f.var + f.margin < Int.ofNat (st.collLen f.path f.dim)

def LenEqFact.holds (st : RuntimeState) (f : LenEqFact) : Prop :=
  st.collLen f.p1 f.dim = st.collLen f.p2 f.dim

def LenGeFact.holds (st : RuntimeState) (f : LenGeFact) : Prop :=
  Int.ofNat (st.collLen f.loPath f.dim) + f.off ≤ Int.ofNat (st.collLen f.hiPath f.dim)

def VarGeVarFact.holds (st : RuntimeState) (f : VarGeVarFact) : Prop :=
  st.varVal f.loVar + f.off ≤ st.varVal f.hiVar

/-- Unified flow-sensitive fact table extending Stage 1's `GuardFactTable` with
    `scaledLtMargins` (`2 * i + m < len`), `lenGes` (`p1.len ≥ p2.len + off`),
    and `varGeVars` (`m ≥ n + off`). -/
structure UnifiedFactTable where
  affs : List AffFact
  lenAliases : List LenAliasFact
  los : List LoFact
  his : List HiFact
  minLens : List MinLenFact
  ltMargins : List LtMarginFact
  scaledLtMargins : List ScaledLtMarginFact
  lenEqs : List LenEqFact
  lenGes : List LenGeFact
  varGeVars : List VarGeVarFact
  deriving DecidableEq, Repr

/-- Empty fact table containing zero assumptions. -/
def UnifiedFactTable.empty : UnifiedFactTable :=
  { affs := [], lenAliases := [], los := [], his := [], minLens := [],
    ltMargins := [], scaledLtMargins := [], lenEqs := [], lenGes := [],
    varGeVars := [] }

/-- Semantic satisfaction relation: `ft.Satisfies st` holds iff every recorded
    fact in `ft` is concretely true in `st`. -/
structure UnifiedFactTable.Satisfies (ft : UnifiedFactTable) (st : RuntimeState) : Prop where
  affs_ok : ∀ f ∈ ft.affs, f.holds st
  lenAliases_ok : ∀ f ∈ ft.lenAliases, f.holds st
  los_ok : ∀ f ∈ ft.los, f.holds st
  his_ok : ∀ f ∈ ft.his, f.holds st
  minLens_ok : ∀ f ∈ ft.minLens, f.holds st
  ltMargins_ok : ∀ f ∈ ft.ltMargins, f.holds st
  scaledLtMargins_ok : ∀ f ∈ ft.scaledLtMargins, f.holds st
  lenEqs_ok : ∀ f ∈ ft.lenEqs, f.holds st
  lenGes_ok : ∀ f ∈ ft.lenGes, f.holds st
  varGeVars_ok : ∀ f ∈ ft.varGeVars, f.holds st

theorem UnifiedFactTable.empty_satisfies (st : RuntimeState) :
    UnifiedFactTable.empty.Satisfies st := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (intro _ h; cases h)

/-! ### 3.1 Constructive Lookups & Soundness -/

/-- Looks up an affine alias `v = base + off`. -/
def lookupAff (ft : UnifiedFactTable) (v : VarId) : Option (VarId × Int) :=
  go ft.affs
where
  go : List AffFact → Option (VarId × Int)
    | [] => none
    | f :: rest => if f.src = v then some (f.base, f.off) else go rest

theorem lookupAff_go_sound {st : RuntimeState} (fs : List AffFact)
    (hfs : ∀ f ∈ fs, f.holds st) {v base : VarId} {off : Int}
    (hl : lookupAff.go v fs = some (base, off)) :
    st.varVal v = st.varVal base + off := by
  induction fs with
  | nil => simp [lookupAff.go] at hl
  | cons f rest ih =>
    simp only [lookupAff.go] at hl
    by_cases heq : f.src = v
    · simp [heq] at hl
      rcases hl with ⟨rfl, rfl⟩
      have hf := hfs f List.mem_cons_self
      unfold AffFact.holds at hf
      rw [← heq, hf]
    · simp [heq] at hl
      exact ih (fun g hg => hfs g (List.mem_cons_of_mem f hg)) hl

theorem lookupAff_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {v base : VarId} {off : Int}
    (hl : lookupAff ft v = some (base, off)) :
    st.varVal v = st.varVal base + off :=
  lookupAff_go_sound ft.affs hs.affs_ok hl

/-- Resolves one affine alias hop: given `(v, off)` where `v = base + aoff`,
    returns `(base, aoff + off)`, or `(v, off)` if no alias is recorded. -/
def resolveAff (ft : UnifiedFactTable) (v : VarId) (off : Int) : VarId × Int :=
  match lookupAff ft v with
  | some (base, aoff) => (base, aoff + off)
  | none => (v, off)

theorem resolveAff_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) (v : VarId) (off : Int) :
    let r := resolveAff ft v off
    st.varVal v + off = st.varVal r.1 + r.2 := by
  unfold resolveAff
  cases hl : lookupAff ft v with
  | none => simp
  | some pair =>
    rcases pair with ⟨base, aoff⟩
    have ha := lookupAff_sound hs hl
    simp only [ha]
    omega

/-- Looks up a length alias `v = p.len(d) + off`. -/
def lookupLenAlias (ft : UnifiedFactTable) (v : VarId) : Option (CollPath × LengthDim × Int) :=
  go ft.lenAliases
where
  go : List LenAliasFact → Option (CollPath × LengthDim × Int)
    | [] => none
    | f :: rest => if f.var = v then some (f.path, f.dim, f.off) else go rest

theorem lookupLenAlias_go_sound {st : RuntimeState} (fs : List LenAliasFact)
    (hfs : ∀ f ∈ fs, f.holds st) {v : VarId} {p : CollPath} {d : LengthDim} {off : Int}
    (hl : lookupLenAlias.go v fs = some (p, d, off)) :
    st.varVal v = Int.ofNat (st.collLen p d) + off := by
  induction fs with
  | nil => simp [lookupLenAlias.go] at hl
  | cons f rest ih =>
    simp only [lookupLenAlias.go] at hl
    by_cases heq : f.var = v
    · simp [heq] at hl
      rcases hl with ⟨rfl, rfl, rfl⟩
      have hf := hfs f List.mem_cons_self
      unfold LenAliasFact.holds at hf
      rw [← heq, hf]
    · simp [heq] at hl
      exact ih (fun g hg => hfs g (List.mem_cons_of_mem f hg)) hl

theorem lookupLenAlias_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {v : VarId} {p : CollPath} {d : LengthDim} {off : Int}
    (hl : lookupLenAlias ft v = some (p, d, off)) :
    st.varVal v = Int.ofNat (st.collLen p d) + off :=
  lookupLenAlias_go_sound ft.lenAliases hs.lenAliases_ok hl

/-- Looks up all length aliases matching `v` for a specific target `(p, d)`
    (needed when `m = br.len` AND `m = bi.len` are both recorded for the same
    variable `m`!). -/
def lookupLenAliasFor (ft : UnifiedFactTable) (v : VarId) (p : CollPath) (d : LengthDim) :
    Option Int :=
  go ft.lenAliases
where
  go : List LenAliasFact → Option Int
    | [] => none
    | f :: rest =>
      if f.var = v ∧ f.path = p ∧ (f.dim = d ∨ p.kind = .bytes) then some f.off
      else go rest

theorem lookupLenAliasFor_go_sound {st : RuntimeState} (hwf : st.wf)
    (fs : List LenAliasFact) (hfs : ∀ f ∈ fs, f.holds st)
    {v : VarId} {p : CollPath} {d : LengthDim} {off : Int}
    (hl : lookupLenAliasFor.go v p d fs = some off) :
    st.varVal v = Int.ofNat (st.collLen p d) + off := by
  induction fs with
  | nil => simp [lookupLenAliasFor.go] at hl
  | cons f rest ih =>
    simp only [lookupLenAliasFor.go] at hl
    by_cases hcond : f.var = v ∧ f.path = p ∧ (f.dim = d ∨ p.kind = .bytes)
    · simp [hcond] at hl
      rcases hcond with ⟨hv, hp, hdim⟩
      subst hl
      have hf := hfs f List.mem_cons_self
      unfold LenAliasFact.holds at hf
      rw [← hv, hf, hp]
      rcases hdim with rfl | hbytes
      · rfl
      · cases fd : f.dim <;> cases d <;> simp [hwf.bytes_dim_ok p hbytes]
    · simp [hcond] at hl
      exact ih (fun g hg => hfs g (List.mem_cons_of_mem f hg)) hl

theorem lookupLenAliasFor_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st)
    {v : VarId} {p : CollPath} {d : LengthDim} {off : Int}
    (hl : lookupLenAliasFor ft v p d = some off) :
    st.varVal v = Int.ofNat (st.collLen p d) + off :=
  lookupLenAliasFor_go_sound hwf ft.lenAliases hs.lenAliases_ok hl

/-- Looks up the tightest (maximum) recorded lower bound `lo` for `v`. -/
def lookupLo (ft : UnifiedFactTable) (v : VarId) : Option Int :=
  go ft.los none
where
  go : List LoFact → Option Int → Option Int
    | [], acc => acc
    | f :: rest, acc =>
      let acc' :=
        if f.var = v then
          match acc with
          | none => some f.lo
          | some prev => some (if f.lo > prev then f.lo else prev)
        else acc
      go rest acc'

theorem lookupLo_go_sound {st : RuntimeState} (fs : List LoFact) (acc : Option Int)
    (hacc : ∀ a, acc = some a → a ≤ st.varVal v)
    (hfs : ∀ f ∈ fs, f.holds st) {lo : Int}
    (hl : lookupLo.go v fs acc = some lo) :
    lo ≤ st.varVal v := by
  induction fs generalizing acc with
  | nil =>
    simp [lookupLo.go] at hl
    exact hacc lo hl
  | cons f rest ih =>
    simp only [lookupLo.go] at hl
    have hf := hfs f List.mem_cons_self
    unfold LoFact.holds at hf
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    apply ih _ _ hrest hl
    intro a ha
    by_cases heq : f.var = v
    · simp only [heq, ↓reduceIte] at ha
      cases hacc_eq : acc with
      | none =>
        simp [hacc_eq] at ha
        subst ha; rw [← heq]; exact hf
      | some prev =>
        simp [hacc_eq] at ha
        have hprev := hacc prev hacc_eq
        split at ha
        · subst ha; rw [← heq]; exact hf
        · subst ha; exact hprev
    · simp only [heq, ↓reduceIte] at ha
      exact hacc a ha

theorem lookupLo_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {v : VarId} {lo : Int}
    (hl : lookupLo ft v = some lo) :
    lo ≤ st.varVal v :=
  lookupLo_go_sound ft.los none (by intro _ h; cases h) hs.los_ok hl

/-- Looks up the tightest (minimum) recorded upper bound `hi` for `v`. -/
def lookupHi (ft : UnifiedFactTable) (v : VarId) : Option Int :=
  go ft.his none
where
  go : List HiFact → Option Int → Option Int
    | [], acc => acc
    | f :: rest, acc =>
      let acc' :=
        if f.var = v then
          match acc with
          | none => some f.hi
          | some prev => some (if f.hi < prev then f.hi else prev)
        else acc
      go rest acc'

theorem lookupHi_go_sound {st : RuntimeState} (fs : List HiFact) (acc : Option Int)
    (hacc : ∀ a, acc = some a → st.varVal v ≤ a)
    (hfs : ∀ f ∈ fs, f.holds st) {hi : Int}
    (hl : lookupHi.go v fs acc = some hi) :
    st.varVal v ≤ hi := by
  induction fs generalizing acc with
  | nil =>
    simp [lookupHi.go] at hl
    exact hacc hi hl
  | cons f rest ih =>
    simp only [lookupHi.go] at hl
    have hf := hfs f List.mem_cons_self
    unfold HiFact.holds at hf
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    apply ih _ _ hrest hl
    intro a ha
    by_cases heq : f.var = v
    · simp only [heq, ↓reduceIte] at ha
      cases hacc_eq : acc with
      | none =>
        simp [hacc_eq] at ha
        subst ha; rw [← heq]; exact hf
      | some prev =>
        simp [hacc_eq] at ha
        have hprev := hacc prev hacc_eq
        split at ha
        · subst ha; rw [← heq]; exact hf
        · subst ha; exact hprev
    · simp only [heq, ↓reduceIte] at ha
      exact hacc a ha

theorem lookupHi_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {v : VarId} {hi : Int}
    (hl : lookupHi ft v = some hi) :
    st.varVal v ≤ hi :=
  lookupHi_go_sound ft.his none (by intro _ h; cases h) hs.his_ok hl

/-- Looks up the largest proven minimum length for `(p, d)` (bridging `elemLen`
    and `byteLen` automatically when `p.kind = .bytes`, and incorporating static
    length for `constArr`). -/
def lookupMinLen (ft : UnifiedFactTable) (p : CollPath) (d : LengthDim) : Int :=
  let staticInit : Int := match p.staticElemLen d with
    | some k => Int.ofNat k
    | none => 0
  go ft.minLens staticInit
where
  go : List MinLenFact → Int → Int
    | [], acc => acc
    | f :: rest, acc =>
      let acc' :=
        if f.path = p ∧ (f.dim = d ∨ p.kind = .bytes) then
          if f.minK > acc then f.minK else acc
        else acc
      go rest acc'

theorem lookupMinLen_go_sound {st : RuntimeState} (hwf : st.wf)
    (fs : List MinLenFact) (acc : Int)
    (hacc : acc ≤ Int.ofNat (st.collLen p d))
    (hfs : ∀ f ∈ fs, f.holds st) :
    lookupMinLen.go p d fs acc ≤ Int.ofNat (st.collLen p d) := by
  induction fs generalizing acc with
  | nil =>
    simp [lookupMinLen.go]
    exact hacc
  | cons f rest ih =>
    simp only [lookupMinLen.go]
    have hf := hfs f List.mem_cons_self
    unfold MinLenFact.holds at hf
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    apply ih _ _ hrest
    by_cases hcond : f.path = p ∧ (f.dim = d ∨ p.kind = .bytes)
    · simp only [hcond, and_self, ↓reduceIte]
      rcases hcond with ⟨rfl, hdim⟩
      have hdeq := bytes_collLen_eq hwf hdim
      rw [hdeq] at hf
      split
      · exact hf
      · exact hacc
    · simp only [hcond, ↓reduceIte]
      exact hacc

theorem lookupMinLen_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) (p : CollPath) (d : LengthDim) :
    lookupMinLen ft p d ≤ Int.ofNat (st.collLen p d) := by
  unfold lookupMinLen
  apply lookupMinLen_go_sound hwf ft.minLens _ _ hs.minLens_ok
  cases p with
  | constArr cid k =>
    cases d with
    | elemLen =>
      simp [CollPath.staticElemLen, hwf.constArr_ok cid k]
    | byteLen =>
      simp [CollPath.staticElemLen]
  | var _ _ => simp [CollPath.staticElemLen]
  | field _ _ _ => simp [CollPath.staticElemLen]
  | nestedField _ _ _ _ => simp [CollPath.staticElemLen]

/-- Looks up the largest recorded `ltMargin` for `(p, d, v)`, automatically
    bridging `elemLen`/`byteLen` when `p.kind = .bytes`. -/
def lookupLtMargin (ft : UnifiedFactTable) (p : CollPath) (d : LengthDim) (v : VarId) :
    Option Int :=
  go ft.ltMargins none
where
  go : List LtMarginFact → Option Int → Option Int
    | [], acc => acc
    | f :: rest, acc =>
      let acc' :=
        if f.path = p ∧ (f.dim = d ∨ p.kind = .bytes) ∧ f.var = v then
          match acc with
          | none => some f.margin
          | some prev => some (if f.margin > prev then f.margin else prev)
        else acc
      go rest acc'

theorem lookupLtMargin_go_sound {st : RuntimeState} (hwf : st.wf)
    (fs : List LtMarginFact) (acc : Option Int)
    (hacc : ∀ a, acc = some a → st.varVal v + a < Int.ofNat (st.collLen p d))
    (hfs : ∀ f ∈ fs, f.holds st) {m : Int}
    (hl : lookupLtMargin.go p d v fs acc = some m) :
    st.varVal v + m < Int.ofNat (st.collLen p d) := by
  induction fs generalizing acc with
  | nil =>
    simp [lookupLtMargin.go] at hl
    exact hacc m hl
  | cons f rest ih =>
    simp only [lookupLtMargin.go] at hl
    have hf := hfs f List.mem_cons_self
    unfold LtMarginFact.holds at hf
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    apply ih _ _ hrest hl
    intro a ha
    by_cases hcond : f.path = p ∧ (f.dim = d ∨ p.kind = .bytes) ∧ f.var = v
    · simp only [hcond, and_self, ↓reduceIte] at ha
      rcases hcond with ⟨rfl, hdim, rfl⟩
      have hdeq := bytes_collLen_eq hwf hdim
      have hf' : st.varVal f.var + f.margin < Int.ofNat (st.collLen f.path d) := by
        rw [← hdeq]; exact hf
      cases hacc_eq : acc with
      | none =>
        simp [hacc_eq] at ha; subst ha; exact hf'
      | some prev =>
        simp [hacc_eq] at ha
        have hprev := hacc prev hacc_eq
        split at ha
        · subst ha; exact hf'
        · subst ha; exact hprev
    · simp only [hcond, ↓reduceIte] at ha
      exact hacc a ha

theorem lookupLtMargin_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st)
    {p : CollPath} {d : LengthDim} {v : VarId} {m : Int}
    (hl : lookupLtMargin ft p d v = some m) :
    st.varVal v + m < Int.ofNat (st.collLen p d) :=
  lookupLtMargin_go_sound hwf ft.ltMargins none (by intro _ h; cases h) hs.ltMargins_ok hl

/-- Looks up the largest recorded `scaledLtMargin` (`2 * v + m < p.len(d)`),
    bridging `elemLen`/`byteLen` for `Bytes`. -/
def lookupScaledLtMargin (ft : UnifiedFactTable) (p : CollPath) (d : LengthDim) (v : VarId) :
    Option Int :=
  go ft.scaledLtMargins none
where
  go : List ScaledLtMarginFact → Option Int → Option Int
    | [], acc => acc
    | f :: rest, acc =>
      let acc' :=
        if f.path = p ∧ (f.dim = d ∨ p.kind = .bytes) ∧ f.var = v then
          match acc with
          | none => some f.margin
          | some prev => some (if f.margin > prev then f.margin else prev)
        else acc
      go rest acc'

theorem lookupScaledLtMargin_go_sound {st : RuntimeState} (hwf : st.wf)
    (fs : List ScaledLtMarginFact) (acc : Option Int)
    (hacc : ∀ a, acc = some a → 2 * st.varVal v + a < Int.ofNat (st.collLen p d))
    (hfs : ∀ f ∈ fs, f.holds st) {m : Int}
    (hl : lookupScaledLtMargin.go p d v fs acc = some m) :
    2 * st.varVal v + m < Int.ofNat (st.collLen p d) := by
  induction fs generalizing acc with
  | nil =>
    simp [lookupScaledLtMargin.go] at hl
    exact hacc m hl
  | cons f rest ih =>
    simp only [lookupScaledLtMargin.go] at hl
    have hf := hfs f List.mem_cons_self
    unfold ScaledLtMarginFact.holds at hf
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    apply ih _ _ hrest hl
    intro a ha
    by_cases hcond : f.path = p ∧ (f.dim = d ∨ p.kind = .bytes) ∧ f.var = v
    · simp only [hcond, and_self, ↓reduceIte] at ha
      rcases hcond with ⟨rfl, hdim, rfl⟩
      have hdeq := bytes_collLen_eq hwf hdim
      have hf' : 2 * st.varVal f.var + f.margin < Int.ofNat (st.collLen f.path d) := by
        rw [← hdeq]; exact hf
      cases hacc_eq : acc with
      | none =>
        simp [hacc_eq] at ha; subst ha; exact hf'
      | some prev =>
        simp [hacc_eq] at ha
        have hprev := hacc prev hacc_eq
        split at ha
        · subst ha; exact hf'
        · subst ha; exact hprev
    · simp only [hcond, ↓reduceIte] at ha
      exact hacc a ha

theorem lookupScaledLtMargin_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st)
    {p : CollPath} {d : LengthDim} {v : VarId} {m : Int}
    (hl : lookupScaledLtMargin ft p d v = some m) :
    2 * st.varVal v + m < Int.ofNat (st.collLen p d) :=
  lookupScaledLtMargin_go_sound hwf ft.scaledLtMargins none
    (by intro _ h; cases h) hs.scaledLtMargins_ok hl

/-- Checks whether `v + off < p.len(d)` is proven directly, via a `lenEq` peer,
    or via a `lenGe` dominated collection `p.len(d) ≥ loPath.len(d) + geOff`. -/
def ltMarginGuarded (ft : UnifiedFactTable) (p : CollPath) (d : LengthDim)
    (v : VarId) (off : Int) : Bool :=
  let direct := match lookupLtMargin ft p d v with
    | some m => decide (off ≤ m)
    | none => false
  if direct then true
  else if goPeers ft.lenEqs then true
  else goGe ft.lenGes
where
  goPeers : List LenEqFact → Bool
    | [] => false
    | eq :: rest =>
      let peerOpt : Option CollPath :=
        if eq.dim = d ∧ eq.p1 = p then some eq.p2
        else if eq.dim = d ∧ eq.p2 = p then some eq.p1
        else none
      match peerOpt with
      | some peer =>
        match lookupLtMargin ft peer d v with
        | some m => if off ≤ m then true else goPeers rest
        | none => goPeers rest
      | none => goPeers rest
  goGe : List LenGeFact → Bool
    | [] => false
    | g :: rest =>
      if g.dim = d ∧ g.hiPath = p then
        match lookupLtMargin ft g.loPath d v with
        | some m => if off ≤ m + g.off then true else goGe rest
        | none => goGe rest
      else goGe rest

theorem ltMarginGuarded_goPeers_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st)
    {p : CollPath} {d : LengthDim} {v : VarId} {off : Int}
    (eqs : List LenEqFact) (heqs : ∀ e ∈ eqs, e.holds st)
    (hg : ltMarginGuarded.goPeers ft p d v off eqs = true) :
    st.varVal v + off < Int.ofNat (st.collLen p d) := by
  induction eqs with
  | nil => simp [ltMarginGuarded.goPeers] at hg
  | cons eq rest ih =>
    simp only [ltMarginGuarded.goPeers] at hg
    have heq_holds := heqs eq List.mem_cons_self
    unfold LenEqFact.holds at heq_holds
    by_cases h1 : eq.dim = d ∧ eq.p1 = p
    · simp only [h1, and_self, ↓reduceIte] at hg
      cases hm : lookupLtMargin ft eq.p2 d v with
      | none =>
        simp [hm] at hg
        exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
      | some m =>
        simp only [hm] at hg
        by_cases hoff : off ≤ m
        · have hlt := lookupLtMargin_sound hwf hs hm
          rw [← h1.1, ← h1.2, heq_holds, h1.1]
          omega
        · simp [hoff] at hg
          exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
    · simp only [h1, ↓reduceIte] at hg
      by_cases h2 : eq.dim = d ∧ eq.p2 = p
      · simp only [h2, and_self, ↓reduceIte] at hg
        cases hm : lookupLtMargin ft eq.p1 d v with
        | none =>
          simp [hm] at hg
          exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
        | some m =>
          simp only [hm] at hg
          by_cases hoff : off ≤ m
          · have hlt := lookupLtMargin_sound hwf hs hm
            rw [← h2.1, ← h2.2, ← heq_holds, h2.1]
            omega
          · simp [hoff] at hg
            exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
      · simp only [h2, ↓reduceIte] at hg
        exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg

theorem ltMarginGuarded_goGe_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st)
    {p : CollPath} {d : LengthDim} {v : VarId} {off : Int}
    (ges : List LenGeFact) (hges : ∀ g ∈ ges, g.holds st)
    (hg : ltMarginGuarded.goGe ft p d v off ges = true) :
    st.varVal v + off < Int.ofNat (st.collLen p d) := by
  induction ges with
  | nil => simp [ltMarginGuarded.goGe] at hg
  | cons g rest ih =>
    simp only [ltMarginGuarded.goGe] at hg
    have hg_holds := hges g List.mem_cons_self
    unfold LenGeFact.holds at hg_holds
    by_cases hcond : g.dim = d ∧ g.hiPath = p
    · simp only [hcond, and_self, ↓reduceIte] at hg
      cases hm : lookupLtMargin ft g.loPath d v with
      | none =>
        simp [hm] at hg
        exact ih (fun x hx => hges x (List.mem_cons_of_mem g hx)) hg
      | some m =>
        simp only [hm] at hg
        by_cases hoff : off ≤ m + g.off
        · have hlt := lookupLtMargin_sound hwf hs hm
          rw [← hcond.1, ← hcond.2]
          rw [← hcond.1] at hlt
          omega
        · simp [hoff] at hg
          exact ih (fun x hx => hges x (List.mem_cons_of_mem g hx)) hg
    · simp only [hcond, ↓reduceIte] at hg
      exact ih (fun x hx => hges x (List.mem_cons_of_mem g hx)) hg

theorem ltMarginGuarded_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st)
    {p : CollPath} {d : LengthDim} {v : VarId} {off : Int}
    (hg : ltMarginGuarded ft p d v off = true) :
    st.varVal v + off < Int.ofNat (st.collLen p d) := by
  unfold ltMarginGuarded at hg
  cases hm : lookupLtMargin ft p d v with
  | some m =>
    simp only [hm] at hg
    by_cases hoff : off ≤ m
    · have hlt := lookupLtMargin_sound hwf hs hm
      omega
    · simp only [hoff, decide_false, Bool.false_eq_true, ↓reduceIte] at hg
      split at hg
      · rename_i hp
        exact ltMarginGuarded_goPeers_sound hwf hs ft.lenEqs hs.lenEqs_ok hp
      · exact ltMarginGuarded_goGe_sound hwf hs ft.lenGes hs.lenGes_ok hg
  | none =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hg
    split at hg
    · rename_i hp
      exact ltMarginGuarded_goPeers_sound hwf hs ft.lenEqs hs.lenEqs_ok hp
    · exact ltMarginGuarded_goGe_sound hwf hs ft.lenGes hs.lenGes_ok hg

/-- Checks whether `2 * v + off < p.len(d)` is proven directly, via a `lenEq`
    peer, or via a `lenGe` dominated collection. -/
def scaledLtMarginGuarded (ft : UnifiedFactTable) (p : CollPath) (d : LengthDim)
    (v : VarId) (off : Int) : Bool :=
  let direct := match lookupScaledLtMargin ft p d v with
    | some m => decide (off ≤ m)
    | none => false
  if direct then true
  else if goPeers ft.lenEqs then true
  else goGe ft.lenGes
where
  goPeers : List LenEqFact → Bool
    | [] => false
    | eq :: rest =>
      let peerOpt : Option CollPath :=
        if eq.dim = d ∧ eq.p1 = p then some eq.p2
        else if eq.dim = d ∧ eq.p2 = p then some eq.p1
        else none
      match peerOpt with
      | some peer =>
        match lookupScaledLtMargin ft peer d v with
        | some m => if off ≤ m then true else goPeers rest
        | none => goPeers rest
      | none => goPeers rest
  goGe : List LenGeFact → Bool
    | [] => false
    | g :: rest =>
      if g.dim = d ∧ g.hiPath = p then
        match lookupScaledLtMargin ft g.loPath d v with
        | some m => if off ≤ m + g.off then true else goGe rest
        | none => goGe rest
      else goGe rest

theorem scaledLtMarginGuarded_goPeers_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st)
    {p : CollPath} {d : LengthDim} {v : VarId} {off : Int}
    (eqs : List LenEqFact) (heqs : ∀ e ∈ eqs, e.holds st)
    (hg : scaledLtMarginGuarded.goPeers ft p d v off eqs = true) :
    2 * st.varVal v + off < Int.ofNat (st.collLen p d) := by
  induction eqs with
  | nil => simp [scaledLtMarginGuarded.goPeers] at hg
  | cons eq rest ih =>
    simp only [scaledLtMarginGuarded.goPeers] at hg
    have heq_holds := heqs eq List.mem_cons_self
    unfold LenEqFact.holds at heq_holds
    by_cases h1 : eq.dim = d ∧ eq.p1 = p
    · simp only [h1, and_self, ↓reduceIte] at hg
      cases hm : lookupScaledLtMargin ft eq.p2 d v with
      | none =>
        simp [hm] at hg
        exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
      | some m =>
        simp only [hm] at hg
        by_cases hoff : off ≤ m
        · have hlt := lookupScaledLtMargin_sound hwf hs hm
          rw [← h1.1, ← h1.2, heq_holds, h1.1]
          omega
        · simp [hoff] at hg
          exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
    · simp only [h1, ↓reduceIte] at hg
      by_cases h2 : eq.dim = d ∧ eq.p2 = p
      · simp only [h2, and_self, ↓reduceIte] at hg
        cases hm : lookupScaledLtMargin ft eq.p1 d v with
        | none =>
          simp [hm] at hg
          exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
        | some m =>
          simp only [hm] at hg
          by_cases hoff : off ≤ m
          · have hlt := lookupScaledLtMargin_sound hwf hs hm
            rw [← h2.1, ← h2.2, ← heq_holds, h2.1]
            omega
          · simp [hoff] at hg
            exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
      · simp only [h2, ↓reduceIte] at hg
        exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg

theorem scaledLtMarginGuarded_goGe_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st)
    {p : CollPath} {d : LengthDim} {v : VarId} {off : Int}
    (ges : List LenGeFact) (hges : ∀ g ∈ ges, g.holds st)
    (hg : scaledLtMarginGuarded.goGe ft p d v off ges = true) :
    2 * st.varVal v + off < Int.ofNat (st.collLen p d) := by
  induction ges with
  | nil => simp [scaledLtMarginGuarded.goGe] at hg
  | cons g rest ih =>
    simp only [scaledLtMarginGuarded.goGe] at hg
    have hg_holds := hges g List.mem_cons_self
    unfold LenGeFact.holds at hg_holds
    by_cases hcond : g.dim = d ∧ g.hiPath = p
    · simp only [hcond, and_self, ↓reduceIte] at hg
      cases hm : lookupScaledLtMargin ft g.loPath d v with
      | none =>
        simp [hm] at hg
        exact ih (fun x hx => hges x (List.mem_cons_of_mem g hx)) hg
      | some m =>
        simp only [hm] at hg
        by_cases hoff : off ≤ m + g.off
        · have hlt := lookupScaledLtMargin_sound hwf hs hm
          rw [← hcond.1, ← hcond.2]
          rw [← hcond.1] at hlt
          omega
        · simp [hoff] at hg
          exact ih (fun x hx => hges x (List.mem_cons_of_mem g hx)) hg
    · simp only [hcond, ↓reduceIte] at hg
      exact ih (fun x hx => hges x (List.mem_cons_of_mem g hx)) hg

theorem scaledLtMarginGuarded_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st)
    {p : CollPath} {d : LengthDim} {v : VarId} {off : Int}
    (hg : scaledLtMarginGuarded ft p d v off = true) :
    2 * st.varVal v + off < Int.ofNat (st.collLen p d) := by
  unfold scaledLtMarginGuarded at hg
  cases hm : lookupScaledLtMargin ft p d v with
  | some m =>
    simp only [hm] at hg
    by_cases hoff : off ≤ m
    · have hlt := lookupScaledLtMargin_sound hwf hs hm
      omega
    · simp only [hoff, decide_false, Bool.false_eq_true, ↓reduceIte] at hg
      split at hg
      · rename_i hp
        exact scaledLtMarginGuarded_goPeers_sound hwf hs ft.lenEqs hs.lenEqs_ok hp
      · exact scaledLtMarginGuarded_goGe_sound hwf hs ft.lenGes hs.lenGes_ok hg
  | none =>
    simp only [hm, Bool.false_eq_true, ↓reduceIte] at hg
    split at hg
    · rename_i hp
      exact scaledLtMarginGuarded_goPeers_sound hwf hs ft.lenEqs hs.lenEqs_ok hp
    · exact scaledLtMarginGuarded_goGe_sound hwf hs ft.lenGes hs.lenGes_ok hg

/-! ### 3.2 Fact Recording Operations & Satisfaction Preservation -/

def recordAff (ft : UnifiedFactTable) (src base : VarId) (off : Int) : UnifiedFactTable :=
  { ft with affs := { src := src, base := base, off := off } :: ft.affs }

def recordLenAlias (ft : UnifiedFactTable) (v : VarId) (p : CollPath) (d : LengthDim)
    (off : Int) : UnifiedFactTable :=
  { ft with lenAliases := { var := v, path := p, dim := d, off := off } :: ft.lenAliases }

def recordLo (ft : UnifiedFactTable) (v : VarId) (lo : Int) : UnifiedFactTable :=
  { ft with los := { var := v, lo := lo } :: ft.los }

def recordHi (ft : UnifiedFactTable) (v : VarId) (hi : Int) : UnifiedFactTable :=
  { ft with his := { var := v, hi := hi } :: ft.his }

def recordMinLen (ft : UnifiedFactTable) (p : CollPath) (d : LengthDim) (k : Int) :
    UnifiedFactTable :=
  if k ≤ 0 then ft
  else { ft with minLens := { path := p, dim := d, minK := k } :: ft.minLens }

def recordLtMargin (ft : UnifiedFactTable) (p : CollPath) (d : LengthDim) (v : VarId)
    (margin : Int) : UnifiedFactTable :=
  { ft with ltMargins := { path := p, dim := d, var := v, margin := margin } :: ft.ltMargins }

def recordScaledLtMargin (ft : UnifiedFactTable) (p : CollPath) (d : LengthDim) (v : VarId)
    (margin : Int) : UnifiedFactTable :=
  { ft with
    scaledLtMargins := { path := p, dim := d, var := v, margin := margin } :: ft.scaledLtMargins }

def recordLenEq (ft : UnifiedFactTable) (p1 p2 : CollPath) (d : LengthDim) : UnifiedFactTable :=
  { ft with lenEqs := { p1 := p1, p2 := p2, dim := d } :: ft.lenEqs }

def recordLenGe (ft : UnifiedFactTable) (hiPath loPath : CollPath) (d : LengthDim) (off : Int) :
    UnifiedFactTable :=
  { ft with
    lenGes := { hiPath := hiPath, loPath := loPath, dim := d, off := off } :: ft.lenGes }

def recordVarGeVar (ft : UnifiedFactTable) (hiVar loVar : VarId) (off : Int) : UnifiedFactTable :=
  { ft with
    varGeVars := { hiVar := hiVar, loVar := loVar, off := off } :: ft.varGeVars }

theorem recordAff_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {src base : VarId} {off : Int}
    (h : st.varVal src = st.varVal base + off) :
    (recordAff ft src base off).Satisfies st := by
  refine ⟨?_, hs.lenAliases_ok, hs.los_ok, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok,
          hs.scaledLtMargins_ok, hs.lenEqs_ok, hs.lenGes_ok, hs.varGeVars_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.affs_ok f hmem

theorem recordLenAlias_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {v : VarId} {p : CollPath} {d : LengthDim} {off : Int}
    (h : st.varVal v = Int.ofNat (st.collLen p d) + off) :
    (recordLenAlias ft v p d off).Satisfies st := by
  refine ⟨hs.affs_ok, ?_, hs.los_ok, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok,
          hs.scaledLtMargins_ok, hs.lenEqs_ok, hs.lenGes_ok, hs.varGeVars_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.lenAliases_ok f hmem

theorem recordLo_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {v : VarId} {lo : Int}
    (h : lo ≤ st.varVal v) :
    (recordLo ft v lo).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, ?_, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok,
          hs.scaledLtMargins_ok, hs.lenEqs_ok, hs.lenGes_ok, hs.varGeVars_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.los_ok f hmem

theorem recordHi_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {v : VarId} {hi : Int}
    (h : st.varVal v ≤ hi) :
    (recordHi ft v hi).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, ?_, hs.minLens_ok, hs.ltMargins_ok,
          hs.scaledLtMargins_ok, hs.lenEqs_ok, hs.lenGes_ok, hs.varGeVars_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.his_ok f hmem

theorem recordMinLen_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {p : CollPath} {d : LengthDim} {k : Int}
    (h : k ≤ Int.ofNat (st.collLen p d)) :
    (recordMinLen ft p d k).Satisfies st := by
  unfold recordMinLen
  split
  · exact hs
  · refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, hs.his_ok, ?_, hs.ltMargins_ok,
            hs.scaledLtMargins_ok, hs.lenEqs_ok, hs.lenGes_ok, hs.varGeVars_ok⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact h
    · exact hs.minLens_ok f hmem

theorem recordLtMargin_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {p : CollPath} {d : LengthDim} {v : VarId} {m : Int}
    (h : st.varVal v + m < Int.ofNat (st.collLen p d)) :
    (recordLtMargin ft p d v m).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, hs.his_ok, hs.minLens_ok, ?_,
          hs.scaledLtMargins_ok, hs.lenEqs_ok, hs.lenGes_ok, hs.varGeVars_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.ltMargins_ok f hmem

theorem recordScaledLtMargin_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {p : CollPath} {d : LengthDim} {v : VarId} {m : Int}
    (h : 2 * st.varVal v + m < Int.ofNat (st.collLen p d)) :
    (recordScaledLtMargin ft p d v m).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok,
          ?_, hs.lenEqs_ok, hs.lenGes_ok, hs.varGeVars_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.scaledLtMargins_ok f hmem

theorem recordLenEq_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {p1 p2 : CollPath} {d : LengthDim}
    (h : st.collLen p1 d = st.collLen p2 d) :
    (recordLenEq ft p1 p2 d).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok,
          hs.scaledLtMargins_ok, ?_, hs.lenGes_ok, hs.varGeVars_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.lenEqs_ok f hmem

theorem recordLenGe_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {hiPath loPath : CollPath} {d : LengthDim} {off : Int}
    (h : Int.ofNat (st.collLen loPath d) + off ≤ Int.ofNat (st.collLen hiPath d)) :
    (recordLenGe ft hiPath loPath d off).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok,
          hs.scaledLtMargins_ok, hs.lenEqs_ok, ?_, hs.varGeVars_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.lenGes_ok f hmem

theorem recordVarGeVar_satisfies {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) {hiVar loVar : VarId} {off : Int}
    (h : st.varVal loVar + off ≤ st.varVal hiVar) :
    (recordVarGeVar ft hiVar loVar off).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok,
          hs.scaledLtMargins_ok, hs.lenEqs_ok, hs.lenGes_ok, ?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.varGeVars_ok f hmem

/-! ### 3.3 SSA Variable & Collection Freshness Preservation -/

/-- Decidable check that SSA variable `v` does not appear in any existing fact
    in `ft` (modelling Stage 1's SSA-stamped signatures `name@cur_i`). -/
def varFreshInFacts (v : VarId) (ft : UnifiedFactTable) : Bool :=
  ft.affs.all (fun f => decide (f.src ≠ v ∧ f.base ≠ v)) &&
  ft.lenAliases.all (fun f => decide (f.var ≠ v)) &&
  ft.los.all (fun f => decide (f.var ≠ v)) &&
  ft.his.all (fun f => decide (f.var ≠ v)) &&
  ft.ltMargins.all (fun f => decide (f.var ≠ v)) &&
  ft.scaledLtMargins.all (fun f => decide (f.var ≠ v)) &&
  ft.varGeVars.all (fun f => decide (f.hiVar ≠ v ∧ f.loVar ≠ v))

theorem satisfies_setVar_of_fresh {ft : UnifiedFactTable} {st : RuntimeState}
    {v : VarId} (val : Int) (hs : ft.Satisfies st)
    (hfr : varFreshInFacts v ft = true) :
    ft.Satisfies (st.setVar v val) := by
  unfold varFreshInFacts at hfr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  rcases hfr with ⟨⟨⟨⟨⟨⟨haff, hlen⟩, hlo⟩, hhi⟩, hlt⟩, hslt⟩, hvge⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hne := haff f hf
    have h0 := hs.affs_ok f hf
    unfold AffFact.holds at h0 ⊢
    rw [RuntimeState.setVar_other st hne.1, RuntimeState.setVar_other st hne.2]
    exact h0
  · intro f hf
    have hne := hlen f hf
    have h0 := hs.lenAliases_ok f hf
    unfold LenAliasFact.holds at h0 ⊢
    rw [RuntimeState.setVar_other st hne]
    exact h0
  · intro f hf
    have hne := hlo f hf
    have h0 := hs.los_ok f hf
    unfold LoFact.holds at h0 ⊢
    rw [RuntimeState.setVar_other st hne]
    exact h0
  · intro f hf
    have hne := hhi f hf
    have h0 := hs.his_ok f hf
    unfold HiFact.holds at h0 ⊢
    rw [RuntimeState.setVar_other st hne]
    exact h0
  · intro f hf
    exact hs.minLens_ok f hf
  · intro f hf
    have hne := hlt f hf
    have h0 := hs.ltMargins_ok f hf
    unfold LtMarginFact.holds at h0 ⊢
    rw [RuntimeState.setVar_other st hne]
    exact h0
  · intro f hf
    have hne := hslt f hf
    have h0 := hs.scaledLtMargins_ok f hf
    unfold ScaledLtMarginFact.holds at h0 ⊢
    rw [RuntimeState.setVar_other st hne]
    exact h0
  · intro f hf
    exact hs.lenEqs_ok f hf
  · intro f hf
    exact hs.lenGes_ok f hf
  · intro f hf
    have hne := hvge f hf
    have h0 := hs.varGeVars_ok f hf
    unfold VarGeVarFact.holds at h0 ⊢
    rw [RuntimeState.setVar_other st hne.1, RuntimeState.setVar_other st hne.2]
    exact h0

/-- Decidable check that collection `p` is fresh (does not appear in any
    existing fact in `ft`) and is not a compile-time constant array. -/
def collFreshInFacts (p : CollPath) (ft : UnifiedFactTable) : Bool :=
  (match p with | .constArr _ _ => false | _ => true) &&
  ft.lenAliases.all (fun f => decide (f.path ≠ p)) &&
  ft.minLens.all (fun f => decide (f.path ≠ p)) &&
  ft.ltMargins.all (fun f => decide (f.path ≠ p)) &&
  ft.scaledLtMargins.all (fun f => decide (f.path ≠ p)) &&
  ft.lenEqs.all (fun f => decide (f.p1 ≠ p ∧ f.p2 ≠ p)) &&
  ft.lenGes.all (fun f => decide (f.hiPath ≠ p ∧ f.loPath ≠ p))

theorem collFreshInFacts_not_constArr {p : CollPath} {ft : UnifiedFactTable}
    (hfr : collFreshInFacts p ft = true) :
    ∀ cid k, p ≠ .constArr cid k := by
  intro cid k heq
  subst heq
  simp [collFreshInFacts] at hfr

theorem satisfies_setCollLen_of_fresh {ft : UnifiedFactTable} {st : RuntimeState}
    {p : CollPath} (d : LengthDim) (len : Nat) (hs : ft.Satisfies st)
    (hfr : collFreshInFacts p ft = true) :
    ft.Satisfies (st.setCollLen p d len) := by
  unfold collFreshInFacts at hfr
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr
  rcases hfr with ⟨⟨⟨⟨⟨⟨_, hlen⟩, hmin⟩, hlt⟩, hslt⟩, hleq⟩, hlge⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf; exact hs.affs_ok f hf
  · intro f hf
    have hne := hlen f hf
    have h0 := hs.lenAliases_ok f hf
    unfold LenAliasFact.holds at h0 ⊢
    rw [RuntimeState.setCollLen_other st hne]
    exact h0
  · intro f hf; exact hs.los_ok f hf
  · intro f hf; exact hs.his_ok f hf
  · intro f hf
    have hne := hmin f hf
    have h0 := hs.minLens_ok f hf
    unfold MinLenFact.holds at h0 ⊢
    rw [RuntimeState.setCollLen_other st hne]
    exact h0
  · intro f hf
    have hne := hlt f hf
    have h0 := hs.ltMargins_ok f hf
    unfold LtMarginFact.holds at h0 ⊢
    rw [RuntimeState.setCollLen_other st hne]
    exact h0
  · intro f hf
    have hne := hslt f hf
    have h0 := hs.scaledLtMargins_ok f hf
    unfold ScaledLtMarginFact.holds at h0 ⊢
    rw [RuntimeState.setCollLen_other st hne]
    exact h0
  · intro f hf
    have hne := hleq f hf
    have h0 := hs.lenEqs_ok f hf
    unfold LenEqFact.holds at h0 ⊢
    rw [RuntimeState.setCollLen_other st hne.1, RuntimeState.setCollLen_other st hne.2]
    exact h0
  · intro f hf
    have hne := hlge f hf
    have h0 := hs.lenGes_ok f hf
    unfold LenGeFact.holds at h0 ⊢
    rw [RuntimeState.setCollLen_other st hne.1, RuntimeState.setCollLen_other st hne.2]
    exact h0
  · intro f hf; exact hs.varGeVars_ok f hf

/-! ## 4. Unified Fact Propagation (`for`, `loop`, `if`, Allocations, Padding) -/

/-- Specification of a `for` range generator (`for iterVar in loExpr..<hiExpr`
    or `for iterVar in loExpr..=hiExpr`). -/
structure ForRangeSpec where
  iterVar : VarId
  loExpr : LenExpr
  hiExpr : LenExpr
  isInclusive : Bool
  deriving DecidableEq, Repr

/-- Infers a sound inclusive lower bound for a `LenExpr` in `ft`. -/
def inferLenExprLo (ft : UnifiedFactTable) : LenExpr → Option Int
  | .constInt k => some k
  | .collLenOff p d off => some (lookupMinLen ft p d + off)
  | .varOff v off =>
    match lookupLo ft v with
    | some lv => some (lv + off)
    | none =>
      match lookupLenAlias ft v with
      | some (p, d, aoff) => some (lookupMinLen ft p d + aoff + off)
      | none => none
  | .halfCollLen p d => some (lookupMinLen ft p d / 2)
  | .halfVar v =>
    match lookupLo ft v with
    | some lv => if 0 ≤ lv then some (lv / 2) else none
    | none =>
      match lookupLenAlias ft v with
      | some (p, d, aoff) =>
        let lb := lookupMinLen ft p d + aoff
        if 0 ≤ lb then some (lb / 2) else none
      | none => none

theorem inferLenExprLo_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) {e : LenExpr} {lo : Int}
    (h : inferLenExprLo ft e = some lo) :
    lo ≤ evalLenExpr st e := by
  cases e with
  | constInt k =>
    simp [inferLenExprLo] at h
    subst h
    simp [evalLenExpr]
  | collLenOff p d off =>
    simp [inferLenExprLo] at h
    subst h
    have hml := lookupMinLen_sound hwf hs p d
    simp only [evalLenExpr]
    omega
  | varOff v off =>
    simp only [inferLenExprLo] at h
    cases hl : lookupLo ft v with
    | some lv =>
      simp [hl] at h
      subst h
      have hlo := lookupLo_sound hs hl
      simp only [evalLenExpr]
      omega
    | none =>
      simp only [hl] at h
      cases ha : lookupLenAlias ft v with
      | none => simp [ha] at h
      | some triple =>
        rcases triple with ⟨p, d, aoff⟩
        simp [ha] at h
        subst h
        have hlen := lookupLenAlias_sound hs ha
        have hml := lookupMinLen_sound hwf hs p d
        simp only [evalLenExpr, hlen]
        omega
  | halfCollLen p d =>
    simp [inferLenExprLo] at h
    subst h
    have hml := lookupMinLen_sound hwf hs p d
    simp only [evalLenExpr]
    omega
  | halfVar v =>
    simp only [inferLenExprLo] at h
    cases hl : lookupLo ft v with
    | some lv =>
      simp only [hl] at h
      by_cases h0 : 0 ≤ lv
      · simp [h0] at h
        subst h
        have hlo := lookupLo_sound hs hl
        simp only [evalLenExpr]
        omega
      · simp [h0] at h
    | none =>
      simp only [hl] at h
      cases ha : lookupLenAlias ft v with
      | none => simp [ha] at h
      | some triple =>
        rcases triple with ⟨p, d, aoff⟩
        simp only [ha] at h
        by_cases h0 : 0 ≤ lookupMinLen ft p d + aoff
        · simp [h0] at h
          subst h
          have hlen := lookupLenAlias_sound hs ha
          have hml := lookupMinLen_sound hwf hs p d
          simp only [evalLenExpr, hlen]
          omega
        · simp [h0] at h

/-- Infers a sound inclusive upper bound for a `LenExpr` in `ft`. -/
def inferLenExprHi (ft : UnifiedFactTable) : LenExpr → Option Int
  | .constInt k => some k
  | .collLenOff p d off =>
    match p.staticElemLen d with
    | some k => some (Int.ofNat k + off)
    | none => none
  | .varOff v off =>
    match lookupHi ft v with
    | some hv => some (hv + off)
    | none => none
  | .halfCollLen p d =>
    match p.staticElemLen d with
    | some k => some (Int.ofNat k / 2)
    | none => none
  | .halfVar v =>
    match lookupHi ft v with
    | some hv => some (hv / 2)
    | none => none

theorem inferLenExprHi_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) {e : LenExpr} {hi : Int}
    (h : inferLenExprHi ft e = some hi) :
    evalLenExpr st e ≤ hi := by
  cases e with
  | constInt k =>
    simp [inferLenExprHi] at h
    subst h
    simp [evalLenExpr]
  | collLenOff p d off =>
    simp only [inferLenExprHi] at h
    cases p with
    | constArr cid k =>
      cases d with
      | elemLen =>
        simp [CollPath.staticElemLen] at h
        subst h
        simp [evalLenExpr, hwf.constArr_ok cid k]
      | byteLen => simp [CollPath.staticElemLen] at h
    | var _ _ => simp [CollPath.staticElemLen] at h
    | field _ _ _ => simp [CollPath.staticElemLen] at h
    | nestedField _ _ _ _ => simp [CollPath.staticElemLen] at h
  | varOff v off =>
    simp only [inferLenExprHi] at h
    cases hl : lookupHi ft v with
    | none => simp [hl] at h
    | some hv =>
      simp [hl] at h
      subst h
      have hhi := lookupHi_sound hs hl
      simp only [evalLenExpr]
      omega
  | halfCollLen p d =>
    simp only [inferLenExprHi] at h
    cases p with
    | constArr cid k =>
      cases d with
      | elemLen =>
        simp [CollPath.staticElemLen] at h
        subst h
        simp [evalLenExpr, hwf.constArr_ok cid k]
      | byteLen => simp [CollPath.staticElemLen] at h
    | var _ _ => simp [CollPath.staticElemLen] at h
    | field _ _ _ => simp [CollPath.staticElemLen] at h
    | nestedField _ _ _ _ => simp [CollPath.staticElemLen] at h
  | halfVar v =>
    simp only [inferLenExprHi] at h
    cases hl : lookupHi ft v with
    | none => simp [hl] at h
    | some hv =>
      simp [hl] at h
      subst h
      have hhi := lookupHi_sound hs hl
      simp only [evalLenExpr]
      omega

/-- Propagates `ltMargin` facts from `hiVar` to `iterVar` when `iterVar` is
    bounded above by `hiVar + hiOff` (strict or inclusive), matching
    `propagate_hi_lt_facts` in `lower_for_s53.zed:110-127`. -/
def propagateHiLtMargins (srcFt dstFt : UnifiedFactTable) (hiVar : VarId) (hiOff : Int)
    (iterVar : VarId) (isInc : Bool) : UnifiedFactTable :=
  go srcFt.ltMargins dstFt
where
  go : List LtMarginFact → UnifiedFactTable → UnifiedFactTable
    | [], acc => acc
    | f :: rest, acc =>
      let acc' :=
        if f.var = hiVar then
          let m := f.margin - hiOff + (if isInc then 0 else 1)
          recordLtMargin acc f.path f.dim iterVar m
        else acc
      go rest acc'

theorem propagateHiLtMargins_go_sound {st : RuntimeState}
    (fs : List LtMarginFact) (hfs : ∀ f ∈ fs, f.holds st)
    {dstFt : UnifiedFactTable} (hdst : dstFt.Satisfies st)
    {hiVar iterVar : VarId} {hiOff : Int} {isInc : Bool}
    (hbound : if isInc then st.varVal iterVar ≤ st.varVal hiVar + hiOff
              else st.varVal iterVar < st.varVal hiVar + hiOff) :
    (propagateHiLtMargins.go hiVar hiOff iterVar isInc fs dstFt).Satisfies st := by
  induction fs generalizing dstFt with
  | nil => exact hdst
  | cons f rest ih =>
    simp only [propagateHiLtMargins.go]
    have hf := hfs f List.mem_cons_self
    unfold LtMarginFact.holds at hf
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    apply ih hrest
    by_cases heq : f.var = hiVar
    · simp only [heq, ↓reduceIte]
      apply recordLtMargin_satisfies hdst
      rw [heq] at hf
      simp only [Int.ofNat_eq_natCast] at hf ⊢
      cases isInc <;> simp at hbound ⊢ <;> omega
    · simp only [heq, ↓reduceIte]
      exact hdst

/-- Propagates ALL length aliases of `hiVar` into `ltMargin` facts for `iterVar`
    when `iterVar < hiVar + hiOff` (or `≤`). This handles multiple collections
    sharing the same length variable (e.g., `m = br.len = bi.len = c_re.len`
    and `n = xs.len = w_re.len = w_im.len` in `bluestein_core`!). -/
def propagateLenAliasLtMargins (srcFt dstFt : UnifiedFactTable) (hiVar : VarId) (hiOff : Int)
    (iterVar : VarId) (isInc : Bool) : UnifiedFactTable :=
  go srcFt.lenAliases dstFt
where
  go : List LenAliasFact → UnifiedFactTable → UnifiedFactTable
    | [], acc => acc
    | f :: rest, acc =>
      let acc' :=
        if f.var = hiVar then
          let m := 0 - (f.off + hiOff) - (if isInc then 1 else 0)
          recordLtMargin acc f.path f.dim iterVar m
        else acc
      go rest acc'

theorem propagateLenAliasLtMargins_go_sound {st : RuntimeState}
    (fs : List LenAliasFact) (hfs : ∀ f ∈ fs, f.holds st)
    {dstFt : UnifiedFactTable} (hdst : dstFt.Satisfies st)
    {hiVar iterVar : VarId} {hiOff : Int} {isInc : Bool}
    (hbound : if isInc then st.varVal iterVar ≤ st.varVal hiVar + hiOff
              else st.varVal iterVar < st.varVal hiVar + hiOff) :
    (propagateLenAliasLtMargins.go hiVar hiOff iterVar isInc fs dstFt).Satisfies st := by
  induction fs generalizing dstFt with
  | nil => exact hdst
  | cons f rest ih =>
    simp only [propagateLenAliasLtMargins.go]
    have hf := hfs f List.mem_cons_self
    unfold LenAliasFact.holds at hf
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    apply ih hrest
    by_cases heq : f.var = hiVar
    · simp only [heq, ↓reduceIte]
      apply recordLtMargin_satisfies hdst
      rw [heq] at hf
      simp only [Int.ofNat_eq_natCast] at hf ⊢
      cases isInc <;> simp at hbound ⊢ <;> omega
    · simp only [heq, ↓reduceIte]
      exact hdst

/-- Propagates `varGeVar` dominance facts (`bigVar ≥ hiVar + gOff`) into
    `ltMargin` facts for every collection aliased to `bigVar`!
    Crucially, in `bluestein_core`: `m ≥ n` (`varGeVar m n 0`) and `br.len = m`,
    so `j < n` automatically yields `j < br.len`, `j < bi.len`, `j < c_re.len`! -/
def propagateVarGeLenAliases (srcFt dstFt : UnifiedFactTable) (hiVar : VarId) (hiOff : Int)
    (iterVar : VarId) (isInc : Bool) : UnifiedFactTable :=
  go srcFt.varGeVars dstFt
where
  go : List VarGeVarFact → UnifiedFactTable → UnifiedFactTable
    | [], acc => acc
    | vg :: rest, acc =>
      let acc' :=
        if vg.loVar = hiVar then
          propagateLenAliasLtMargins srcFt acc vg.hiVar (hiOff - vg.off) iterVar isInc
        else acc
      go rest acc'

theorem propagateVarGeLenAliases_go_sound {st : RuntimeState}
    (srcFt : UnifiedFactTable) (hsrc : srcFt.Satisfies st)
    (vgs : List VarGeVarFact) (hvgs : ∀ g ∈ vgs, g.holds st)
    {dstFt : UnifiedFactTable} (hdst : dstFt.Satisfies st)
    {hiVar iterVar : VarId} {hiOff : Int} {isInc : Bool}
    (hbound : if isInc then st.varVal iterVar ≤ st.varVal hiVar + hiOff
              else st.varVal iterVar < st.varVal hiVar + hiOff) :
    (propagateVarGeLenAliases.go srcFt hiVar hiOff iterVar isInc vgs dstFt).Satisfies st := by
  induction vgs generalizing dstFt with
  | nil => exact hdst
  | cons vg rest ih =>
    simp only [propagateVarGeLenAliases.go]
    have hvg := hvgs vg List.mem_cons_self
    unfold VarGeVarFact.holds at hvg
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hvgs g (List.mem_cons_of_mem vg hg)
    apply ih hrest
    by_cases heq : vg.loVar = hiVar
    · simp only [heq, ↓reduceIte]
      apply propagateLenAliasLtMargins_go_sound srcFt.lenAliases hsrc.lenAliases_ok hdst
      rw [heq] at hvg
      cases isInc <;> simp at hbound ⊢ <;> omega
    · simp only [heq, ↓reduceIte]
      exact hdst

/-- Propagates `halfVar` upper bound (`iterVar < hiVar / 2`, exclusive) across
    all collections aliased to `hiVar` with `off = 0`, recording BOTH
    `scaledLtMargin` (`2 * iterVar + 1 < p.len(d)`) and `ltMargin` (`iterVar < p.len(d)`). -/
def propagateHalfVarAliases (srcFt dstFt : UnifiedFactTable) (hiVar iterVar : VarId) :
    UnifiedFactTable :=
  go srcFt.lenAliases dstFt
where
  go : List LenAliasFact → UnifiedFactTable → UnifiedFactTable
    | [], acc => acc
    | f :: rest, acc =>
      let acc' :=
        if f.var = hiVar ∧ f.off = 0 then
          let a1 := recordScaledLtMargin acc f.path f.dim iterVar 1
          recordLtMargin a1 f.path f.dim iterVar 0
        else acc
      go rest acc'

theorem propagateHalfVarAliases_go_sound {st : RuntimeState}
    (fs : List LenAliasFact) (hfs : ∀ f ∈ fs, f.holds st)
    {dstFt : UnifiedFactTable} (hdst : dstFt.Satisfies st)
    {hiVar iterVar : VarId}
    (hbound : st.varVal iterVar < st.varVal hiVar / 2) :
    (propagateHalfVarAliases.go hiVar iterVar fs dstFt).Satisfies st := by
  induction fs generalizing dstFt with
  | nil => exact hdst
  | cons f rest ih =>
    simp only [propagateHalfVarAliases.go]
    have hf := hfs f List.mem_cons_self
    unfold LenAliasFact.holds at hf
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    apply ih hrest
    by_cases hcond : f.var = hiVar ∧ f.off = 0
    · simp only [hcond, and_self, ↓reduceIte]
      rcases hcond with ⟨hvar, hoff⟩
      rw [hvar, hoff] at hf
      simp only [Int.ofNat_eq_natCast] at hf
      have hlt2 : 2 * st.varVal iterVar + 1 < Int.ofNat (st.collLen f.path f.dim) := by
        simp only [Int.ofNat_eq_natCast]; omega
      have hlt1 : st.varVal iterVar + 0 < Int.ofNat (st.collLen f.path f.dim) := by
        simp only [Int.ofNat_eq_natCast]; omega
      exact recordLtMargin_satisfies (recordScaledLtMargin_satisfies hdst hlt2) hlt1
    · simp only [hcond, ↓reduceIte]
      exact hdst

/-- Unified Stage 1 S67 `for i in lo..<hi` / `for i in lo..=hi` fact propagation:
    1. Infers lower bound `lo` on `iterVar`.
    2. Infers constant upper bound `hi` on `iterVar`.
    3. Records direct `ltMargin` / `scaledLtMargin` for `collLenOff` and `halfCollLen`.
    4. Propagates `lenAliases`, `ltMargins`, `varGeVars`, and `halfVar` aliases! -/
def addForRangeFacts (ft0 : UnifiedFactTable) (spec : ForRangeSpec) : UnifiedFactTable :=
  let v := spec.iterVar
  let ft1 :=
    match inferLenExprLo ft0 spec.loExpr with
    | some lo => recordLo ft0 v lo
    | none => ft0
  let ft2 :=
    match inferLenExprHi ft0 spec.hiExpr with
    | some hi =>
      let maxI := if spec.isInclusive then hi else hi - 1
      recordHi ft1 v maxI
    | none => ft1
  match spec.hiExpr with
  | .constInt _ => ft2
  | .collLenOff p d off =>
    let m := 0 - off - (if spec.isInclusive then 1 else 0)
    recordLtMargin ft2 p d v m
  | .varOff hiVar hiOff =>
    let ft3 := propagateLenAliasLtMargins ft0 ft2 hiVar hiOff v spec.isInclusive
    let ft4 := propagateHiLtMargins ft0 ft3 hiVar hiOff v spec.isInclusive
    propagateVarGeLenAliases ft0 ft4 hiVar hiOff v spec.isInclusive
  | .halfCollLen p d =>
    if spec.isInclusive then ft2
    else
      let ft3 := recordScaledLtMargin ft2 p d v 1
      recordLtMargin ft3 p d v 0
  | .halfVar hiVar =>
    if spec.isInclusive then ft2
    else propagateHalfVarAliases ft0 ft2 hiVar v

/-- Soundness of `addForRangeFacts`: for any fresh `iterVar` and any concrete
    iteration value `k` within the loop range, `addForRangeFacts ft0 spec` is
    satisfied in `st.setVar spec.iterVar k`. -/
theorem addForRangeFacts_sound {ft0 : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft0.Satisfies st) (spec : ForRangeSpec)
    (hfr : varFreshInFacts spec.iterVar ft0 = true)
    (k : Int)
    (hlo : evalLenExpr st spec.loExpr ≤ k)
    (hhi : if spec.isInclusive then k ≤ evalLenExpr st spec.hiExpr
           else k < evalLenExpr st spec.hiExpr) :
    (addForRangeFacts ft0 spec).Satisfies (st.setVar spec.iterVar k) := by
  let st' := st.setVar spec.iterVar k
  have hs0 : ft0.Satisfies st' := satisfies_setVar_of_fresh k hs hfr
  have hvk : st'.varVal spec.iterVar = k := RuntimeState.setVar_same st spec.iterVar k
  have hs1 : (match inferLenExprLo ft0 spec.loExpr with
      | some lo => recordLo ft0 spec.iterVar lo
      | none => ft0).Satisfies st' := by
    cases h : inferLenExprLo ft0 spec.loExpr with
    | none => exact hs0
    | some lo =>
      apply recordLo_satisfies hs0
      have h1 := inferLenExprLo_sound hwf hs h
      rw [hvk]; omega
  let ft1 := match inferLenExprLo ft0 spec.loExpr with
    | some lo => recordLo ft0 spec.iterVar lo
    | none => ft0
  have hs2 : (match inferLenExprHi ft0 spec.hiExpr with
      | some hi => recordHi ft1 spec.iterVar (if spec.isInclusive then hi else hi - 1)
      | none => ft1).Satisfies st' := by
    cases h : inferLenExprHi ft0 spec.hiExpr with
    | none => exact hs1
    | some hi =>
      apply recordHi_satisfies hs1
      have h2 := inferLenExprHi_sound hwf hs h
      rw [hvk]
      cases hinc : spec.isInclusive <;> simp [hinc] at hhi ⊢ <;> omega
  let ft2 := match inferLenExprHi ft0 spec.hiExpr with
    | some hi => recordHi ft1 spec.iterVar (if spec.isInclusive then hi else hi - 1)
    | none => ft1
  unfold addForRangeFacts
  cases hhi_e : spec.hiExpr with
  | constInt _ =>
    simpa [hhi_e] using hs2
  | collLenOff p d off =>
    apply recordLtMargin_satisfies (by simpa [hhi_e] using hs2)
    simp only [hhi_e, evalLenExpr] at hhi
    rw [hvk]
    show k + (0 - off - if spec.isInclusive = true then 1 else 0) < Int.ofNat (st.collLen p d)
    cases hinc : spec.isInclusive <;> simp [hinc] at hhi ⊢ <;> omega
  | varOff hiVar hiOff =>
    simp only [hhi_e, evalLenExpr] at hhi
    by_cases hsame : hiVar = spec.iterVar
    · have hfr' := hfr
      unfold varFreshInFacts at hfr'
      simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr'
      rcases hfr' with ⟨⟨⟨⟨⟨⟨_, hlen_fr⟩, _⟩, _⟩, hlt_fr⟩, _⟩, hvge_fr⟩
      have hnoop1 : ∀ dst, propagateLenAliasLtMargins ft0 dst hiVar hiOff spec.iterVar spec.isInclusive = dst := by
        intro dst
        unfold propagateLenAliasLtMargins
        suffices ∀ fs, (∀ f ∈ fs, f.var ≠ hiVar) →
            propagateLenAliasLtMargins.go hiVar hiOff spec.iterVar spec.isInclusive fs dst = dst by
          exact this ft0.lenAliases (by intro f hf; rw [hsame]; exact hlen_fr f hf)
        intro fs hfs
        induction fs with
        | nil => rfl
        | cons f rest ih =>
          simp only [propagateLenAliasLtMargins.go]
          have hne : f.var ≠ hiVar := hfs f List.mem_cons_self
          simp only [hne, ↓reduceIte]
          exact ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))
      have hnoop2 : ∀ dst, propagateHiLtMargins ft0 dst hiVar hiOff spec.iterVar spec.isInclusive = dst := by
        intro dst
        unfold propagateHiLtMargins
        suffices ∀ fs, (∀ f ∈ fs, f.var ≠ hiVar) →
            propagateHiLtMargins.go hiVar hiOff spec.iterVar spec.isInclusive fs dst = dst by
          exact this ft0.ltMargins (by intro f hf; rw [hsame]; exact hlt_fr f hf)
        intro fs hfs
        induction fs with
        | nil => rfl
        | cons f rest ih =>
          simp only [propagateHiLtMargins.go]
          have hne : f.var ≠ hiVar := hfs f List.mem_cons_self
          simp only [hne, ↓reduceIte]
          exact ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))
      have hnoop3 : ∀ dst, propagateVarGeLenAliases ft0 dst hiVar hiOff spec.iterVar spec.isInclusive = dst := by
        intro dst
        unfold propagateVarGeLenAliases
        suffices ∀ fs, (∀ f ∈ fs, f.loVar ≠ hiVar) →
            propagateVarGeLenAliases.go ft0 hiVar hiOff spec.iterVar spec.isInclusive fs dst = dst by
          exact this ft0.varGeVars (by intro f hf; rw [hsame]; exact (hvge_fr f hf).2)
        intro fs hfs
        induction fs with
        | nil => rfl
        | cons f rest ih =>
          simp only [propagateVarGeLenAliases.go]
          have hne : f.loVar ≠ hiVar := hfs f List.mem_cons_self
          simp only [hne, ↓reduceIte]
          exact ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))
      dsimp only
      rw [hnoop1, hnoop2, hnoop3]
      simpa [hhi_e] using hs2
    · have hhi_val : st'.varVal hiVar = st.varVal hiVar :=
        RuntimeState.setVar_other st hsame k
      have hbound' : if spec.isInclusive then st'.varVal spec.iterVar ≤ st'.varVal hiVar + hiOff
                     else st'.varVal spec.iterVar < st'.varVal hiVar + hiOff := by
        rw [hvk, hhi_val]; exact hhi
      have hs3 := propagateLenAliasLtMargins_go_sound ft0.lenAliases hs0.lenAliases_ok
        (by simpa [hhi_e] using hs2) hbound'
      have hs4 := propagateHiLtMargins_go_sound ft0.ltMargins hs0.ltMargins_ok hs3 hbound'
      exact propagateVarGeLenAliases_go_sound ft0 hs0 ft0.varGeVars hs0.varGeVars_ok hs4 hbound'
  | halfCollLen p d =>
    simp only [hhi_e, evalLenExpr] at hhi
    cases hinc : spec.isInclusive with
    | true => simpa [hhi_e, hinc] using hs2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hhi
      have hs2' : (match inferLenExprHi ft0 (.halfCollLen p d) with
        | some hi => recordHi ft1 spec.iterVar (hi - 1)
        | none => ft1).Satisfies st' := by simpa [hhi_e, hinc] using hs2
      have hsc : 2 * st'.varVal spec.iterVar + 1 < Int.ofNat (st'.collLen p d) := by
        rw [hvk]
        exact int_lt_half_implies_two_mul_plus_one_lt hhi
      have hlt : st'.varVal spec.iterVar + 0 < Int.ofNat (st'.collLen p d) := by
        rw [hvk]
        show k + 0 < Int.ofNat (st.collLen p d)
        have := int_lt_half_implies_lt_full hhi
        omega
      exact recordLtMargin_satisfies (recordScaledLtMargin_satisfies hs2' hsc) hlt
  | halfVar hiVar =>
    simp only [hhi_e, evalLenExpr] at hhi
    cases hinc : spec.isInclusive with
    | true => simpa [hhi_e, hinc] using hs2
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      simp only [hinc, Bool.false_eq_true, ↓reduceIte] at hhi
      have hs2' : (match inferLenExprHi ft0 (.halfVar hiVar) with
        | some hi => recordHi ft1 spec.iterVar (hi - 1)
        | none => ft1).Satisfies st' := by simpa [hhi_e, hinc] using hs2
      by_cases hsame : hiVar = spec.iterVar
      · have hfr' := hfr
        unfold varFreshInFacts at hfr'
        simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfr'
        rcases hfr' with ⟨⟨⟨⟨⟨⟨_, hlen_fr⟩, _⟩, _⟩, _⟩, _⟩, _⟩
        have hnoop : ∀ dst, propagateHalfVarAliases ft0 dst hiVar spec.iterVar = dst := by
          intro dst
          unfold propagateHalfVarAliases
          suffices ∀ fs, (∀ f ∈ fs, f.var ≠ hiVar) →
              propagateHalfVarAliases.go hiVar spec.iterVar fs dst = dst by
            exact this ft0.lenAliases (by intro f hf; rw [hsame]; exact hlen_fr f hf)
          intro fs hfs
          induction fs with
          | nil => rfl
          | cons f rest ih =>
            simp only [propagateHalfVarAliases.go]
            have hne : f.var ≠ hiVar := hfs f List.mem_cons_self
            simp only [hne, false_and, ↓reduceIte]
            exact ih (fun g hg => hfs g (List.mem_cons_of_mem f hg))
        rw [hnoop]
        exact hs2'
      · have hhi_val : st'.varVal hiVar = st.varVal hiVar :=
          RuntimeState.setVar_other st hsame k
        have hbound' : st'.varVal spec.iterVar < st'.varVal hiVar / 2 := by
          rw [hvk, hhi_val]; exact hhi
        exact propagateHalfVarAliases_go_sound ft0.lenAliases hs0.lenAliases_ok hs2' hbound'

/-- Stage 1 S67 `for k -> v in coll` iterator fact propagation (`0 ≤ k < coll.len`). -/
def addForIterFacts (ft0 : UnifiedFactTable) (iterVar : VarId) (coll : CollPath) :
    UnifiedFactTable :=
  recordLtMargin (recordLo ft0 iterVar 0) coll .elemLen iterVar 0

theorem addForIterFacts_sound {ft0 : UnifiedFactTable} {st : RuntimeState}
    (hs : ft0.Satisfies st) (iterVar : VarId) (coll : CollPath)
    (hfr : varFreshInFacts iterVar ft0 = true)
    (k : Int) (hlo : 0 ≤ k) (hhi : k < Int.ofNat (st.collLen coll .elemLen)) :
    (addForIterFacts ft0 iterVar coll).Satisfies (st.setVar iterVar k) := by
  have hs0 := satisfies_setVar_of_fresh k hs hfr
  have hvk := RuntimeState.setVar_same st iterVar k
  unfold addForIterFacts
  apply recordLtMargin_satisfies
  · apply recordLo_satisfies hs0
    rw [hvk]; exact hlo
  · rw [hvk]
    show k + 0 < Int.ofNat (st.collLen coll .elemLen)
    omega

/-! ### 4.1 Boolean Guard Conditions & Polarity-Aware Refinement (`if` and `loop while`) -/

/-- Guard condition language shared by `if` branches and `loop ... while cond`. -/
inductive CondExpr where
  | geVarConst (v : VarId) (off : Int) (c : Int)
  | gtVarConst (v : VarId) (off : Int) (c : Int)
  | ltVarConst (v : VarId) (off : Int) (c : Int)
  | leVarConst (v : VarId) (off : Int) (c : Int)
  | ltVarLen (v : VarId) (off : Int) (hi : LenExpr)
  | leVarLen (v : VarId) (off : Int) (hi : LenExpr)
  | ltScale2Len (v : VarId) (off : Int) (p : CollPath) (d : LengthDim)
  | geLenConst (p : CollPath) (d : LengthDim) (c : Int)
  | neLenZero (p : CollPath) (d : LengthDim)
  | eqLenLen (p1 p2 : CollPath) (d : LengthDim)
  | geLenLen (hiPath loPath : CollPath) (d : LengthDim) (off : Int)
  | geVarVar (hiVar loVar : VarId) (off : Int)
  | andCond (c1 c2 : CondExpr)
  | orCond (c1 c2 : CondExpr)
  | notCond (c : CondExpr)
  deriving DecidableEq, Repr

/-- Concrete boolean evaluation of a `CondExpr` in `RuntimeState`. -/
def evalCond (st : RuntimeState) : CondExpr → Bool
  | .geVarConst v off c => decide (c ≤ st.varVal v + off)
  | .gtVarConst v off c => decide (c < st.varVal v + off)
  | .ltVarConst v off c => decide (st.varVal v + off < c)
  | .leVarConst v off c => decide (st.varVal v + off ≤ c)
  | .ltVarLen v off hi => decide (st.varVal v + off < evalLenExpr st hi)
  | .leVarLen v off hi => decide (st.varVal v + off ≤ evalLenExpr st hi)
  | .ltScale2Len v off p d => decide (2 * st.varVal v + off < Int.ofNat (st.collLen p d))
  | .geLenConst p d c => decide (c ≤ Int.ofNat (st.collLen p d))
  | .neLenZero p d => decide (st.collLen p d ≠ 0)
  | .eqLenLen p1 p2 d => decide (st.collLen p1 d = st.collLen p2 d)
  | .geLenLen hiP loP d off =>
    decide (Int.ofNat (st.collLen loP d) + off ≤ Int.ofNat (st.collLen hiP d))
  | .geVarVar hiV loV off => decide (st.varVal loV + off ≤ st.varVal hiV)
  | .andCond c1 c2 => evalCond st c1 && evalCond st c2
  | .orCond c1 c2 => evalCond st c1 || evalCond st c2
  | .notCond c => !(evalCond st c)

/-- Records upper-bound facts from `v + off < hi` or `v + off ≤ hi`. -/
def recordVarUpperLen (ft : UnifiedFactTable) (v : VarId) (off : Int)
    (hi : LenExpr) (isLe : Bool) : UnifiedFactTable :=
  let (bv, boff) := resolveAff ft v off
  match hi with
  | .constInt c =>
    recordHi ft bv ((if isLe then c else c - 1) - boff)
  | .collLenOff p d loff =>
    let m := boff - loff - (if isLe then 1 else 0)
    recordLtMargin ft p d bv m
  | .varOff hiVar hiOff =>
    let effOff := hiOff - boff
    let ft1 := propagateLenAliasLtMargins ft ft hiVar effOff bv isLe
    let ft2 := propagateHiLtMargins ft ft1 hiVar effOff bv isLe
    propagateVarGeLenAliases ft ft2 hiVar effOff bv isLe
  | .halfCollLen p d =>
    if isLe || boff ≠ 0 then ft
    else
      let ft1 := recordScaledLtMargin ft p d bv 1
      recordLtMargin ft1 p d bv 0
  | .halfVar hiVar =>
    if isLe || boff ≠ 0 then ft
    else propagateHalfVarAliases ft ft hiVar bv

theorem recordVarUpperLen_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) (v : VarId) (off : Int) (hi : LenExpr) (isLe : Bool)
    (hcmp : if isLe then st.varVal v + off ≤ evalLenExpr st hi
            else st.varVal v + off < evalLenExpr st hi) :
    (recordVarUpperLen ft v off hi isLe).Satisfies st := by
  unfold recordVarUpperLen
  have hra := resolveAff_sound hs v off
  generalize hr : resolveAff ft v off = r at hra ⊢
  have hcmp' : if isLe then st.varVal r.1 + r.2 ≤ evalLenExpr st hi
               else st.varVal r.1 + r.2 < evalLenExpr st hi := by
    rw [← hra]; exact hcmp
  cases hi with
  | constInt c =>
    simp only [evalLenExpr] at hcmp'
    apply recordHi_satisfies hs
    cases isLe <;> simp at hcmp' ⊢ <;> omega
  | collLenOff p d loff =>
    simp only [evalLenExpr] at hcmp'
    apply recordLtMargin_satisfies hs
    cases isLe <;> simp at hcmp' ⊢ <;> omega
  | varOff hiVar hiOff =>
    simp only [evalLenExpr] at hcmp'
    have hbound : if isLe then st.varVal r.1 ≤ st.varVal hiVar + (hiOff - r.2)
                  else st.varVal r.1 < st.varVal hiVar + (hiOff - r.2) := by
      cases isLe <;> simp at hcmp' ⊢ <;> omega
    have hs1 := propagateLenAliasLtMargins_go_sound ft.lenAliases hs.lenAliases_ok hs hbound
    have hs2 := propagateHiLtMargins_go_sound ft.ltMargins hs.ltMargins_ok hs1 hbound
    exact propagateVarGeLenAliases_go_sound ft hs ft.varGeVars hs.varGeVars_ok hs2 hbound
  | halfCollLen p d =>
    simp only [evalLenExpr] at hcmp'
    cases isLe with
    | true => simp; exact hs
    | false =>
      by_cases h2 : r.2 = 0
      · simp only [h2, ne_eq, not_true_eq_false, decide_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcmp'
        have hcmp'' : st.varVal r.1 < Int.ofNat (st.collLen p d) / 2 := by omega
        have hsc : 2 * st.varVal r.1 + 1 < Int.ofNat (st.collLen p d) :=
          int_lt_half_implies_two_mul_plus_one_lt hcmp''
        have hlt : st.varVal r.1 + 0 < Int.ofNat (st.collLen p d) := by
          have := int_lt_half_implies_lt_full hcmp''
          omega
        exact recordLtMargin_satisfies (recordScaledLtMargin_satisfies hs hsc) hlt
      · simp [h2]
        exact hs
  | halfVar hiVar =>
    simp only [evalLenExpr] at hcmp'
    cases isLe with
    | true => simp; exact hs
    | false =>
      by_cases h2 : r.2 = 0
      · simp only [h2, ne_eq, not_true_eq_false, decide_false, Bool.or_self,
          Bool.false_eq_true, ↓reduceIte]
        simp only [h2, Bool.false_eq_true, ↓reduceIte] at hcmp'
        have hcmp'' : st.varVal r.1 < st.varVal hiVar / 2 := by omega
        exact propagateHalfVarAliases_go_sound ft.lenAliases hs.lenAliases_ok hs hcmp''
      · simp [h2]
        exact hs

/-- Polarity-aware flow-sensitive guard fact refinement for `if` (`isElse = false`
    for `then`, `isElse = true` for `else`) and `loop ... while cond`
    (`isElse = false`), matching `add_guard_facts_for_cond_tbl` in
    `lower_guard_facts.zed:261-318`. Strictly fail-closed on `!(c1 && c2)` and
    `(c1 || c2)`. -/
def refineFactsForCond (ft : UnifiedFactTable) (c : CondExpr) (isElse : Bool) :
    UnifiedFactTable :=
  match c with
  | .notCond inner => refineFactsForCond ft inner (!isElse)
  | .andCond c1 c2 =>
    if !isElse then
      refineFactsForCond (refineFactsForCond ft c1 false) c2 false
    else ft
  | .orCond c1 c2 =>
    if isElse then
      refineFactsForCond (refineFactsForCond ft c1 true) c2 true
    else ft
  | .geVarConst v off k =>
    let (bv, boff) := resolveAff ft v off
    if !isElse then recordLo ft bv (k - boff)
    else recordHi ft bv (k - 1 - boff)
  | .gtVarConst v off k =>
    let (bv, boff) := resolveAff ft v off
    if !isElse then recordLo ft bv (k + 1 - boff)
    else recordHi ft bv (k - boff)
  | .ltVarConst v off k =>
    let (bv, boff) := resolveAff ft v off
    if !isElse then recordHi ft bv (k - 1 - boff)
    else recordLo ft bv (k - boff)
  | .leVarConst v off k =>
    let (bv, boff) := resolveAff ft v off
    if !isElse then recordHi ft bv (k - boff)
    else recordLo ft bv (k + 1 - boff)
  | .ltVarLen v off hi =>
    if !isElse then recordVarUpperLen ft v off hi false else ft
  | .leVarLen v off hi =>
    if !isElse then recordVarUpperLen ft v off hi true else ft
  | .ltScale2Len v off p d =>
    if !isElse then
      let (bv, boff) := resolveAff ft v 0
      recordScaledLtMargin ft p d bv (2 * boff + off)
    else ft
  | .geLenConst p d k =>
    if !isElse then recordMinLen ft p d k else ft
  | .neLenZero p d =>
    if !isElse then recordMinLen ft p d 1 else ft
  | .eqLenLen p1 p2 d =>
    if !isElse then recordLenEq ft p1 p2 d else ft
  | .geLenLen hiP loP d off =>
    if !isElse then recordLenGe ft hiP loP d off else ft
  | .geVarVar hiV loV off =>
    if !isElse then recordVarGeVar ft hiV loV off else ft

theorem refineFactsForCond_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hs : ft.Satisfies st) (c : CondExpr) (isElse : Bool)
    (heval : evalCond st c = !isElse) :
    (refineFactsForCond ft c isElse).Satisfies st := by
  induction c generalizing ft isElse with
  | notCond inner ih =>
    simp only [refineFactsForCond]
    simp only [evalCond] at heval
    apply ih hs (!isElse)
    cases isElse <;> simp at heval ⊢ <;> exact heval
  | andCond c1 c2 ih1 ih2 =>
    simp only [refineFactsForCond]
    cases isElse with
    | true => exact hs
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, Bool.and_eq_true] at heval
      exact ih2 (ih1 hs false heval.1) false heval.2
  | orCond c1 c2 ih1 ih2 =>
    simp only [refineFactsForCond]
    cases isElse with
    | false => exact hs
    | true =>
      simp only [↓reduceIte]
      simp only [evalCond, Bool.not_true, Bool.or_eq_false_iff] at heval
      exact ih2 (ih1 hs true heval.1) true heval.2
  | geVarConst v off k =>
    simp only [refineFactsForCond]
    have hra := resolveAff_sound hs v off
    generalize hr : resolveAff ft v off = r at hra ⊢
    cases isElse with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      apply recordLo_satisfies hs; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [evalCond, Bool.not_true, decide_eq_false_iff_not] at heval
      apply recordHi_satisfies hs; omega
  | gtVarConst v off k =>
    simp only [refineFactsForCond]
    have hra := resolveAff_sound hs v off
    generalize hr : resolveAff ft v off = r at hra ⊢
    cases isElse with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      apply recordLo_satisfies hs; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [evalCond, Bool.not_true, decide_eq_false_iff_not] at heval
      apply recordHi_satisfies hs; omega
  | ltVarConst v off k =>
    simp only [refineFactsForCond]
    have hra := resolveAff_sound hs v off
    generalize hr : resolveAff ft v off = r at hra ⊢
    cases isElse with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      apply recordHi_satisfies hs; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [evalCond, Bool.not_true, decide_eq_false_iff_not] at heval
      apply recordLo_satisfies hs; omega
  | leVarConst v off k =>
    simp only [refineFactsForCond]
    have hra := resolveAff_sound hs v off
    generalize hr : resolveAff ft v off = r at hra ⊢
    cases isElse with
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      apply recordHi_satisfies hs; omega
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      simp only [evalCond, Bool.not_true, decide_eq_false_iff_not] at heval
      apply recordLo_satisfies hs; omega
  | ltVarLen v off hi =>
    simp only [refineFactsForCond]
    cases isElse with
    | true => exact hs
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      exact recordVarUpperLen_sound hs v off hi false heval
  | leVarLen v off hi =>
    simp only [refineFactsForCond]
    cases isElse with
    | true => exact hs
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      exact recordVarUpperLen_sound hs v off hi true heval
  | ltScale2Len v off p d =>
    simp only [refineFactsForCond]
    cases isElse with
    | true => exact hs
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      have hra := resolveAff_sound hs v 0
      generalize hr : resolveAff ft v 0 = r at hra ⊢
      apply recordScaledLtMargin_satisfies hs
      omega
  | geLenConst p d k =>
    simp only [refineFactsForCond]
    cases isElse with
    | true => exact hs
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      exact recordMinLen_satisfies hs heval
  | neLenZero p d =>
    simp only [refineFactsForCond]
    cases isElse with
    | true => exact hs
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      apply recordMinLen_satisfies hs
      simp only [Int.ofNat_eq_natCast]
      omega
  | eqLenLen p1 p2 d =>
    simp only [refineFactsForCond]
    cases isElse with
    | true => exact hs
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      exact recordLenEq_satisfies hs heval
  | geLenLen hiP loP d off =>
    simp only [refineFactsForCond]
    cases isElse with
    | true => exact hs
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      exact recordLenGe_satisfies hs heval
  | geVarVar hiV loV off =>
    simp only [refineFactsForCond]
    cases isElse with
    | true => exact hs
    | false =>
      simp only [Bool.not_false, ↓reduceIte]
      simp only [evalCond, Bool.not_false, decide_eq_true_eq] at heval
      exact recordVarGeVar_satisfies hs heval

/-- Unified `loop j { initial ...; while cond; body }` fact propagation:
    records step-counter `j ≥ 0` and refines with `while` condition `cond`
    (matching `add_loop_guard_facts_tbl` in `lower_guard_facts.zed:325-336`). -/
def addLoopFacts (ft0 : UnifiedFactTable) (stepVar : VarId) (cond : CondExpr) :
    UnifiedFactTable :=
  refineFactsForCond (recordLo ft0 stepVar 0) cond false

theorem addLoopFacts_sound {ft0 : UnifiedFactTable} {st : RuntimeState}
    (hs : ft0.Satisfies st) (stepVar : VarId) (cond : CondExpr)
    (hfr : varFreshInFacts stepVar ft0 = true)
    (k : Int) (hk : 0 ≤ k)
    (hcond : evalCond (st.setVar stepVar k) cond = true) :
    (addLoopFacts ft0 stepVar cond).Satisfies (st.setVar stepVar k) := by
  have hs0 := satisfies_setVar_of_fresh k hs hfr
  have hvk := RuntimeState.setVar_same st stepVar k
  unfold addLoopFacts
  apply refineFactsForCond_sound
  · apply recordLo_satisfies hs0
    rw [hvk]; exact hk
  · exact hcond

/-- Records `bluestein_core` padding facts when `mVar = next_power_of_two(2 * nVar - 1)`
    with `nVar ≥ 1` (proven in `ft0`): guarantees `mVar ≥ nVar` (`varGeVar mVar nVar 0`)
    and `mVar ≥ 1` (`lo mVar 1`). -/
def addBluesteinPadFacts (ft0 : UnifiedFactTable) (mVar nVar : VarId) : UnifiedFactTable :=
  recordLo (recordVarGeVar ft0 mVar nVar 0) mVar 1

theorem addBluesteinPadFacts_sound {ft0 : UnifiedFactTable} {st : RuntimeState}
    (hs : ft0.Satisfies st) (mVar nVar : VarId)
    (hfr : varFreshInFacts mVar ft0 = true)
    (hne : mVar ≠ nVar)
    (hn : 1 ≤ st.varVal nVar)
    (m : Int) (hm : 2 * st.varVal nVar - 1 ≤ m) :
    (addBluesteinPadFacts ft0 mVar nVar).Satisfies (st.setVar mVar m) := by
  have hs0 := satisfies_setVar_of_fresh m hs hfr
  have hvm := RuntimeState.setVar_same st mVar m
  have hvn := RuntimeState.setVar_other st hne.symm m
  unfold addBluesteinPadFacts
  apply recordLo_satisfies
  · apply recordVarGeVar_satisfies hs0
    rw [hvm, hvn]; omega
  · rw [hvm]; omega

/-- Records facts for allocating a fresh collection `p` with length equal to
    `lenVar` (`p.len(d) = lenVar`, e.g., `zeros_f(m)` or `for j in 0..<n { ... }`):
    records `lenAlias lenVar p d 0`, plus `lenEq` with any collection already
    aliased to `lenVar` at `off = 0`! -/
def addAllocLenFacts (ft0 : UnifiedFactTable) (p : CollPath) (d : LengthDim) (lenVar : VarId) :
    UnifiedFactTable :=
  let ft1 := recordLenAlias ft0 lenVar p d 0
  go ft0.lenAliases ft1
where
  go : List LenAliasFact → UnifiedFactTable → UnifiedFactTable
    | [], acc => acc
    | f :: rest, acc =>
      let acc' :=
        if f.var = lenVar ∧ f.dim = d ∧ f.off = 0 then
          recordLenEq acc p f.path d
        else acc
      go rest acc'

theorem addAllocLenFacts_go_sound {st : RuntimeState}
    (fs : List LenAliasFact) (hfs : ∀ f ∈ fs, f.holds st)
    {dstFt : UnifiedFactTable} (hdst : dstFt.Satisfies st)
    {p : CollPath} {d : LengthDim} {lenVar : VarId}
    (hp : st.varVal lenVar = Int.ofNat (st.collLen p d)) :
    (addAllocLenFacts.go p d lenVar fs dstFt).Satisfies st := by
  induction fs generalizing dstFt with
  | nil => exact hdst
  | cons f rest ih =>
    simp only [addAllocLenFacts.go]
    have hf := hfs f List.mem_cons_self
    unfold LenAliasFact.holds at hf
    have hrest : ∀ g ∈ rest, g.holds st := fun g hg => hfs g (List.mem_cons_of_mem f hg)
    apply ih hrest
    by_cases hcond : f.var = lenVar ∧ f.dim = d ∧ f.off = 0
    · simp only [hcond, and_self, ↓reduceIte]
      rcases hcond with ⟨hvar, hdim, hoff⟩
      apply recordLenEq_satisfies hdst
      rw [hvar, hdim, hoff] at hf
      simp only [Int.ofNat_eq_natCast] at hf hp
      omega
    · simp only [hcond, ↓reduceIte]
      exact hdst

theorem addAllocLenFacts_sound {ft0 : UnifiedFactTable} {st : RuntimeState}
    (hs : ft0.Satisfies st) (p : CollPath) (d : LengthDim) (lenVar : VarId)
    (hfr : collFreshInFacts p ft0 = true)
    (hlen_nn : 0 ≤ st.varVal lenVar) :
    (addAllocLenFacts ft0 p d lenVar).Satisfies
      (st.setCollLen p d (Int.toNat (st.varVal lenVar))) := by
  let st' := st.setCollLen p d (Int.toNat (st.varVal lenVar))
  have hs0 : ft0.Satisfies st' := satisfies_setCollLen_of_fresh d _ hs hfr
  have hlen_eq : st'.varVal lenVar = Int.ofNat (st'.collLen p d) := by
    show st.varVal lenVar = Int.ofNat ((st.setCollLen p d (Int.toNat (st.varVal lenVar))).collLen p d)
    rw [RuntimeState.setCollLen_same, Int.ofNat_eq_natCast]
    omega
  unfold addAllocLenFacts
  have hs1 : (recordLenAlias ft0 lenVar p d 0).Satisfies st' := by
    apply recordLenAlias_satisfies hs0
    omega
  exact addAllocLenFacts_go_sound ft0.lenAliases hs0.lenAliases_ok hs1 hlen_eq

/-! ## 5. Unified Total-Index Checker & S53 Fail-Closed Gate -/

/-- Case 1 checker: constant index `0 ≤ k < minLen`. -/
def checkConstTotal (ft : UnifiedFactTable) (op : AccessOp) : Bool :=
  match evalConstIdx op.idx with
  | some k => decide (0 ≤ k ∧ k < lookupMinLen ft op.path op.dim)
  | none => false

theorem checkConstTotal_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) (op : AccessOp)
    (h : checkConstTotal ft op = true) : op.InBounds st := by
  unfold checkConstTotal at h
  unfold AccessOp.InBounds
  have hminL := lookupMinLen_sound hwf hs op.path op.dim
  cases hc : evalConstIdx op.idx with
  | none => simp [hc] at h
  | some k =>
    simp only [hc, decide_eq_true_eq] at h
    have hev := evalConstIdx_sound st op.idx k hc
    rw [hev]; omega

/-- Case 2 checker: affine index `v + off`. -/
def checkAffTotal (ft : UnifiedFactTable) (op : AccessOp) : Bool :=
  match peelIdxOffset op.idx with
  | none => false
  | some (v0, off0) =>
    let (bv, boff) := resolveAff ft v0 off0
    let loGe0 := match lookupLo ft bv with
      | some lv => decide (0 ≤ lv + boff)
      | none => false
    let hiLtMin := match lookupHi ft bv with
      | some hv => decide (hv + boff < lookupMinLen ft op.path op.dim)
      | none => false
    (loGe0 && hiLtMin) || (loGe0 && ltMarginGuarded ft op.path op.dim bv boff)

theorem checkAffTotal_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) (op : AccessOp)
    (h : checkAffTotal ft op = true) : op.InBounds st := by
  unfold checkAffTotal at h
  unfold AccessOp.InBounds
  have hminL := lookupMinLen_sound hwf hs op.path op.dim
  cases hp : peelIdxOffset op.idx with
  | none => simp [hp] at h
  | some pair =>
    rcases pair with ⟨v0, off0⟩
    simp only [hp] at h
    have hev := peelIdxOffset_sound st op.idx v0 off0 hp
    have hra := resolveAff_sound hs v0 off0
    generalize hr : resolveAff ft v0 off0 = r at hra h
    rcases r with ⟨bv, boff⟩
    dsimp only at hra h
    have hev' : evalIdx st op.idx = st.varVal bv + boff := by omega
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hlo, hhi⟩ | ⟨hlo, hlt⟩
    · cases hl : lookupLo ft bv with
      | none => simp [hl] at hlo
      | some lv =>
        simp only [hl, decide_eq_true_eq] at hlo
        have hlv := lookupLo_sound hs hl
        cases hh : lookupHi ft bv with
        | none => simp [hh] at hhi
        | some hv =>
          simp only [hh, decide_eq_true_eq] at hhi
          have hhv := lookupHi_sound hs hh
          rw [hev']; omega
    · cases hl : lookupLo ft bv with
      | none => simp [hl] at hlo
      | some lv =>
        simp only [hl, decide_eq_true_eq] at hlo
        have hlv := lookupLo_sound hs hl
        have hlt' := ltMarginGuarded_sound hwf hs hlt
        rw [hev']; omega

/-- Case 3 checker: scaled-by-2 index `2 * v + off`. -/
def checkScale2Total (ft : UnifiedFactTable) (op : AccessOp) : Bool :=
  match peelScale2Offset op.idx with
  | none => false
  | some (v0, off0) =>
    let (bv, aoff) := resolveAff ft v0 0
    let effOff := 2 * aoff + off0
    let loGe0 := match lookupLo ft bv with
      | some lv => decide (0 ≤ 2 * lv + effOff)
      | none => false
    let hiLtMin := match lookupHi ft bv with
      | some hv => decide (2 * hv + effOff < lookupMinLen ft op.path op.dim)
      | none => false
    (loGe0 && hiLtMin) || (loGe0 && scaledLtMarginGuarded ft op.path op.dim bv effOff)

theorem checkScale2Total_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) (op : AccessOp)
    (h : checkScale2Total ft op = true) : op.InBounds st := by
  unfold checkScale2Total at h
  unfold AccessOp.InBounds
  have hminL := lookupMinLen_sound hwf hs op.path op.dim
  cases hp : peelScale2Offset op.idx with
  | none => simp [hp] at h
  | some pair =>
    rcases pair with ⟨v0, off0⟩
    simp only [hp] at h
    have hev := peelScale2Offset_sound st op.idx v0 off0 hp
    have hra := resolveAff_sound hs v0 0
    generalize hr : resolveAff ft v0 0 = r at hra h
    rcases r with ⟨bv, aoff⟩
    dsimp only at hra h
    have hev' : evalIdx st op.idx = 2 * st.varVal bv + (2 * aoff + off0) := by omega
    simp only [Bool.or_eq_true, Bool.and_eq_true] at h
    rcases h with ⟨hlo, hhi⟩ | ⟨hlo, hlt⟩
    · cases hl : lookupLo ft bv with
      | none => simp [hl] at hlo
      | some lv =>
        simp only [hl, decide_eq_true_eq] at hlo
        have hlv := lookupLo_sound hs hl
        cases hh : lookupHi ft bv with
        | none => simp [hh] at hhi
        | some hv =>
          simp only [hh, decide_eq_true_eq] at hhi
          have hhv := lookupHi_sound hs hh
          rw [hev']; omega
    · cases hl : lookupLo ft bv with
      | none => simp [hl] at hlo
      | some lv =>
        simp only [hl, decide_eq_true_eq] at hlo
        have hlv := lookupLo_sound hs hl
        have hlt' := scaledLtMarginGuarded_sound hwf hs hlt
        rw [hev']; omega

/-- Case 4 checker: halved index `(v + ioff) / 2 + ooff`. -/
def checkDiv2Total (ft : UnifiedFactTable) (op : AccessOp) : Bool :=
  match peelDiv2Offset op.idx with
  | none => false
  | some (v0, ioff0, ooff) =>
    let (bv, aoff) := resolveAff ft v0 ioff0
    let loOk := match lookupLo ft bv with
      | some lv => decide (0 ≤ lv + aoff ∧ 0 ≤ (lv + aoff) / 2 + ooff)
      | none => false
    let upperOk :=
      if ooff ≤ 0 then ltMarginGuarded ft op.path op.dim bv aoff
      else ltMarginGuarded ft op.path op.dim bv (aoff + ooff)
    loOk && upperOk

theorem checkDiv2Total_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) (op : AccessOp)
    (h : checkDiv2Total ft op = true) : op.InBounds st := by
  unfold checkDiv2Total at h
  unfold AccessOp.InBounds
  cases hp : peelDiv2Offset op.idx with
  | none => simp [hp] at h
  | some triple =>
    rcases triple with ⟨v0, ioff0, ooff⟩
    simp only [hp] at h
    have hev := peelDiv2Offset_sound st op.idx v0 ioff0 ooff hp
    have hra := resolveAff_sound hs v0 ioff0
    generalize hr : resolveAff ft v0 ioff0 = r at hra h
    rcases r with ⟨bv, aoff⟩
    dsimp only at hra h
    simp only [Bool.and_eq_true] at h
    rcases h with ⟨hlo, hup⟩
    have hev' : evalIdx st op.idx = (st.varVal bv + aoff) / 2 + ooff := by
      rw [hev, hra]
    cases hl : lookupLo ft bv with
    | none => simp [hl] at hlo
    | some lv =>
      simp only [hl, decide_eq_true_eq] at hlo
      have hlv := lookupLo_sound hs hl
      by_cases ho : ooff ≤ 0
      · simp only [ho, ↓reduceIte] at hup
        have hlt' := ltMarginGuarded_sound hwf hs hup
        rw [hev']; omega
      · simp only [ho, ↓reduceIte] at hup
        have hlt' := ltMarginGuarded_sound hwf hs hup
        rw [hev']; omega

/-- Case 5 checker: reverse indexing `p.len + off - sub` and `m + off - sub`. -/
def checkRevTotal (ft : UnifiedFactTable) (op : AccessOp) : Bool :=
  match op.idx with
  | .subFromLen p' d' off sub =>
    if p' = op.path ∧ (d' = op.dim ∨ op.path.kind = .bytes) then
      match peelIdxOffset sub with
      | none => false
      | some (v0, voff0) =>
        let (bv, boff) := resolveAff ft v0 voff0
        let upperOk := match lookupLo ft bv with
          | some lv => decide (off < lv + boff)
          | none => false
        let lowerOk := ltMarginGuarded ft op.path op.dim bv (boff - off - 1)
        upperOk && lowerOk
    else false
  | .subFromVar base off sub =>
    match lookupLenAliasFor ft base op.path op.dim with
    | none => false
    | some moff =>
      let effOff := moff + off
      match peelIdxOffset sub with
      | none => false
      | some (v0, voff0) =>
        let (bv, boff) := resolveAff ft v0 voff0
        let upperOk := match lookupLo ft bv with
          | some lv => decide (effOff < lv + boff)
          | none => false
        let lowerOk := ltMarginGuarded ft op.path op.dim bv (boff - effOff - 1)
        upperOk && lowerOk
  | _ => false

theorem checkRevTotal_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) (op : AccessOp)
    (h : checkRevTotal ft op = true) : op.InBounds st := by
  unfold checkRevTotal at h
  unfold AccessOp.InBounds
  cases hix : op.idx with
  | const _ => simp [hix] at h
  | var _ => simp [hix] at h
  | addConst _ _ => simp [hix] at h
  | scale2 _ => simp [hix] at h
  | div2 _ => simp [hix] at h
  | subFromLen p' d' off sub =>
    simp only [hix] at h
    by_cases hpd : p' = op.path ∧ (d' = op.dim ∨ op.path.kind = .bytes)
    · simp only [hpd, and_self, ↓reduceIte] at h
      rcases hpd with ⟨rfl, hdim⟩
      cases hp : peelIdxOffset sub with
      | none => simp [hp] at h
      | some pair =>
        rcases pair with ⟨v0, voff0⟩
        simp only [hp] at h
        have hsub := peelIdxOffset_sound st sub v0 voff0 hp
        have hra := resolveAff_sound hs v0 voff0
        generalize hr : resolveAff ft v0 voff0 = r at hra h
        rcases r with ⟨bv, boff⟩
        dsimp only at hra h
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨hup, hlo⟩
        have hsub' : evalIdx st sub = st.varVal bv + boff := by omega
        have hdim_eq := bytes_collLen_eq hwf hdim
        cases hl : lookupLo ft bv with
        | none => simp [hl] at hup
        | some lv =>
          simp only [hl, decide_eq_true_eq] at hup
          have hlv := lookupLo_sound hs hl
          have hlt' := ltMarginGuarded_sound hwf hs hlo
          simp only [evalIdx, hdim_eq, hsub']
          omega
    · simp only [hpd, ↓reduceIte] at h
      cases h
  | subFromVar base off sub =>
    simp only [hix] at h
    cases hml : lookupLenAliasFor ft base op.path op.dim with
    | none => simp [hml] at h
    | some moff =>
      simp only [hml] at h
      have hbase := lookupLenAliasFor_sound hwf hs hml
      cases hp : peelIdxOffset sub with
      | none => simp [hp] at h
      | some pair =>
        rcases pair with ⟨v0, voff0⟩
        simp only [hp] at h
        have hsub := peelIdxOffset_sound st sub v0 voff0 hp
        have hra := resolveAff_sound hs v0 voff0
        generalize hr : resolveAff ft v0 voff0 = r at hra h
        rcases r with ⟨bv, boff⟩
        dsimp only at hra h
        simp only [Bool.and_eq_true] at h
        rcases h with ⟨hup, hlo⟩
        have hsub' : evalIdx st sub = st.varVal bv + boff := by omega
        cases hl : lookupLo ft bv with
        | none => simp [hl] at hup
        | some lv =>
          simp only [hl, decide_eq_true_eq] at hup
          have hlv := lookupLo_sound hs hl
          have hlt' := ltMarginGuarded_sound hwf hs hlo
          simp only [evalIdx, hbase, hsub']
          omega

/-- Unified total-index checker `isAccessProvenTotal ft op` combining all five
    sound index families: constant, affine (`v + off`), scaled (`2*v + off`),
    halved (`(v + ioff)/2 + ooff`), and reverse (`p.len + off - sub` /
    `m + off - sub`). -/
def isAccessProvenTotal (ft : UnifiedFactTable) (op : AccessOp) : Bool :=
  checkConstTotal ft op ||
  checkAffTotal ft op ||
  checkScale2Total ft op ||
  checkDiv2Total ft op ||
  checkRevTotal ft op

/-- Master soundness theorem for `isAccessProvenTotal`:
    If `isAccessProvenTotal ft op = true`, then for EVERY well-formed runtime
    state `st` satisfying `ft`, `op` is strictly in bounds (`evalAccessChecked st op = .ok`). -/
theorem isAccessProvenTotal_sound {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) (op : AccessOp)
    (hprov : isAccessProvenTotal ft op = true) :
    evalAccessChecked st op = .ok := by
  rw [evalAccessChecked_eq_ok_iff]
  unfold isAccessProvenTotal at hprov
  simp only [Bool.or_eq_true] at hprov
  rcases hprov with (((h1 | h2) | h3) | h4) | h5
  · exact checkConstTotal_sound hwf hs op h1
  · exact checkAffTotal_sound hwf hs op h2
  · exact checkScale2Total_sound hwf hs op h3
  · exact checkDiv2Total_sound hwf hs op h4
  · exact checkRevTotal_sound hwf hs op h5

/-- Stage 1 S53 fail-closed gate decision for an `AccessOp`. -/
inductive S53Decision where
  | elidedTotal
  | checkedWithHandler
  | rejectedUnhandledOob
  deriving DecidableEq, Repr

/-- Stage 1 S53 fail-closed gate: elides the bounds check ONLY when
    `isAccessProvenTotal` returns `true`; otherwise requires an explicit `else`
    handler (`hasElse = true`) or rejects at compile time. -/
def s53CheckAccess (ft : UnifiedFactTable) (op : AccessOp) (hasElse : Bool) : S53Decision :=
  if isAccessProvenTotal ft op then .elidedTotal
  else if hasElse then .checkedWithHandler
  else .rejectedUnhandledOob

/-- S67 + S53 Elision Safety: an elided access NEVER traps in any well-formed
    state satisfying `ft`. -/
theorem s53CheckAccess_elided_never_traps {ft : UnifiedFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : ft.Satisfies st) (op : AccessOp) (hasElse : Bool)
    (hel : s53CheckAccess ft op hasElse = .elidedTotal) :
    evalAccessChecked st op = .ok := by
  unfold s53CheckAccess at hel
  by_cases h : isAccessProvenTotal ft op = true
  · exact isAccessProvenTotal_sound hwf hs op h
  · simp [h] at hel
    split at hel <;> cases hel

/-- S53 Fail-Closed Preservation: any unproven access without an explicit `else`
    handler is strictly rejected at compile time. -/
theorem s53CheckAccess_unproven_rejected (ft : UnifiedFactTable) (op : AccessOp)
    (hunp : isAccessProvenTotal ft op = false) :
    s53CheckAccess ft op false = .rejectedUnhandledOob := by
  simp [s53CheckAccess, hunp]

/-! ## 6. Unified Compositional Statement Language & Soundness -/

/-- Unified statement language modelling Stage 1 lowering over `for`, `loop`,
    `if`, `let` bindings, length-preserving allocations (`zeros_f(m)`,
    `for`-comprehension result arrays), `bluestein_core` power-of-two padding,
    and bounds-checked collection accesses. -/
inductive Stmt where
  | skip
  | seq (s1 s2 : Stmt)
  | access (op : AccessOp) (hasElse : Bool)
  | letLenAlias (v : VarId) (p : CollPath) (d : LengthDim) (off : Int) (body : Stmt)
  | letAff (v : VarId) (base : VarId) (off : Int) (body : Stmt)
  | letBluesteinPad (mVar : VarId) (nVar : VarId) (body : Stmt)
  | letAllocLen (p : CollPath) (d : LengthDim) (lenVar : VarId) (body : Stmt)
  | forRange (spec : ForRangeSpec) (body : Stmt)
  | forIter (iterVar : VarId) (coll : CollPath) (body : Stmt)
  | whileLoop (stepVar : VarId) (cond : CondExpr) (body : Stmt)
  | ifGuard (cond : CondExpr) (thenBranch elseBranch : Stmt)
  deriving DecidableEq, Repr

/-- Unified Stage 1 S67 + S53 static bounds-fact checker over `Stmt`.
    Verifies SSA/collection freshness, propagates facts through every construct,
    and rejects any unproven access lacking an `else` handler. -/
def checkStmtUnified (ft : UnifiedFactTable) : Stmt → Bool
  | .skip => true
  | .seq s1 s2 => checkStmtUnified ft s1 && checkStmtUnified ft s2
  | .access op hasElse =>
    match s53CheckAccess ft op hasElse with
    | .elidedTotal => true
    | .checkedWithHandler => true
    | .rejectedUnhandledOob => false
  | .letLenAlias v p d off body =>
    if varFreshInFacts v ft then
      let ft1 := recordLenAlias ft v p d off
      let ft2 := recordLo ft1 v (lookupMinLen ft p d + off)
      checkStmtUnified ft2 body
    else false
  | .letAff v base off body =>
    if varFreshInFacts v ft && decide (v ≠ base) then
      let ft1 := recordAff ft v base off
      checkStmtUnified ft1 body
    else false
  | .letBluesteinPad mVar nVar body =>
    let nGe1 := match lookupLo ft nVar with
      | some lv => decide (1 ≤ lv)
      | none => false
    if varFreshInFacts mVar ft && decide (mVar ≠ nVar) && nGe1 then
      checkStmtUnified (addBluesteinPadFacts ft mVar nVar) body
    else false
  | .letAllocLen p d lenVar body =>
    let lenNonNeg := match lookupLo ft lenVar with
      | some lv => decide (0 ≤ lv)
      | none => false
    if collFreshInFacts p ft && lenNonNeg then
      checkStmtUnified (addAllocLenFacts ft p d lenVar) body
    else false
  | .forRange spec body =>
    if varFreshInFacts spec.iterVar ft then
      checkStmtUnified (addForRangeFacts ft spec) body
    else false
  | .forIter iterVar coll body =>
    if varFreshInFacts iterVar ft then
      checkStmtUnified (addForIterFacts ft iterVar coll) body
    else false
  | .whileLoop stepVar cond body =>
    if varFreshInFacts stepVar ft then
      checkStmtUnified (addLoopFacts ft stepVar cond) body
    else false
  | .ifGuard cond thenBranch elseBranch =>
    checkStmtUnified (refineFactsForCond ft cond false) thenBranch &&
    checkStmtUnified (refineFactsForCond ft cond true) elseBranch

/-- Big-step concrete bounds safety semantics `StmtSafe st s`:
    Asserts that every elided (no-`else`) access executed along any concrete
    reachable path, loop iteration, or branch of `s` evaluates to `.ok`
    (zero bounds violations). -/
inductive StmtSafe : RuntimeState → Stmt → Prop where
  | skip {st} : StmtSafe st .skip
  | seq {st s1 s2} : StmtSafe st s1 → StmtSafe st s2 → StmtSafe st (.seq s1 s2)
  | accessElided {st op hasElse} :
      evalAccessChecked st op = .ok → StmtSafe st (.access op hasElse)
  | accessHandled {st op} :
      StmtSafe st (.access op true)
  | letLenAlias {st v p d off body} :
      StmtSafe (st.setVar v (Int.ofNat (st.collLen p d) + off)) body →
      StmtSafe st (.letLenAlias v p d off body)
  | letAff {st v base off body} :
      StmtSafe (st.setVar v (st.varVal base + off)) body →
      StmtSafe st (.letAff v base off body)
  | letBluesteinPad {st mVar nVar body} :
      (∀ m : Int, 2 * st.varVal nVar - 1 ≤ m → StmtSafe (st.setVar mVar m) body) →
      StmtSafe st (.letBluesteinPad mVar nVar body)
  | letAllocLen {st p d lenVar body} :
      0 ≤ st.varVal lenVar →
      StmtSafe (st.setCollLen p d (Int.toNat (st.varVal lenVar))) body →
      StmtSafe st (.letAllocLen p d lenVar body)
  | forRange {st spec body} :
      (∀ k : Int,
        evalLenExpr st spec.loExpr ≤ k →
        (if spec.isInclusive then k ≤ evalLenExpr st spec.hiExpr
         else k < evalLenExpr st spec.hiExpr) →
        StmtSafe (st.setVar spec.iterVar k) body) →
      StmtSafe st (.forRange spec body)
  | forIter {st iterVar coll body} :
      (∀ k : Int, 0 ≤ k → k < Int.ofNat (st.collLen coll .elemLen) →
        StmtSafe (st.setVar iterVar k) body) →
      StmtSafe st (.forIter iterVar coll body)
  | whileLoop {st stepVar cond body} :
      (∀ k : Int, 0 ≤ k → evalCond (st.setVar stepVar k) cond = true →
        StmtSafe (st.setVar stepVar k) body) →
      StmtSafe st (.whileLoop stepVar cond body)
  | ifGuard {st cond thenBranch elseBranch} :
      (evalCond st cond = true → StmtSafe st thenBranch) →
      (evalCond st cond = false → StmtSafe st elseBranch) →
      StmtSafe st (.ifGuard cond thenBranch elseBranch)

/-- Master Compositional Soundness Theorem for Stage 1 S67 Unified Bounds Facts:
    If `checkStmtUnified ft s = true`, then for EVERY well-formed runtime state
    `st` satisfying `ft`, `StmtSafe st s` holds (zero bounds violations across
    all `for`, `loop`, `if`, `Bytes`, `2*i`, `div 2`, reverse indexing, and
    `bluestein_core` patterns). -/
theorem checkStmtUnified_sound (s : Stmt) :
    ∀ (ft : UnifiedFactTable) (st : RuntimeState),
      st.wf → ft.Satisfies st → checkStmtUnified ft s = true → StmtSafe st s := by
  induction s with
  | skip =>
    intro _ _ _ _ _
    exact .skip
  | seq s1 s2 ih1 ih2 =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified, Bool.and_eq_true] at hchk
    exact .seq (ih1 ft st hwf hs hchk.1) (ih2 ft st hwf hs hchk.2)
  | access op hasElse =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified] at hchk
    cases hdec : s53CheckAccess ft op hasElse with
    | elidedTotal =>
      exact .accessElided (s53CheckAccess_elided_never_traps hwf hs op hasElse hdec)
    | checkedWithHandler =>
      unfold s53CheckAccess at hdec
      by_cases hp : isAccessProvenTotal ft op = true
      · simp [hp] at hdec
      · simp only [hp, Bool.false_eq_true, ↓reduceIte] at hdec
        cases he : hasElse with
        | true => exact .accessHandled
        | false => simp [he] at hdec
    | rejectedUnhandledOob =>
      simp [hdec] at hchk
  | letLenAlias v p d off body ih =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified] at hchk
    cases hfr : varFreshInFacts v ft with
    | false => simp [hfr] at hchk
    | true =>
      simp only [hfr, ↓reduceIte] at hchk
      apply StmtSafe.letLenAlias
      let st' := st.setVar v (Int.ofNat (st.collLen p d) + off)
      have hwf' : st'.wf := RuntimeState.setVar_wf hwf v _
      have hs0 : ft.Satisfies st' := satisfies_setVar_of_fresh _ hs hfr
      have hvv : st'.varVal v = Int.ofNat (st.collLen p d) + off :=
        RuntimeState.setVar_same st v _
      have hs1 : (recordLenAlias ft v p d off).Satisfies st' :=
        recordLenAlias_satisfies hs0 hvv
      have hml := lookupMinLen_sound hwf hs p d
      have hs2 : (recordLo (recordLenAlias ft v p d off) v (lookupMinLen ft p d + off)).Satisfies st' := by
        apply recordLo_satisfies hs1
        rw [hvv]; omega
      exact ih _ st' hwf' hs2 hchk
  | letAff v base off body ih =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified] at hchk
    cases hfr : varFreshInFacts v ft with
    | false => simp [hfr] at hchk
    | true =>
      by_cases hne : v ≠ base
      · simp [hfr, hne] at hchk
        apply StmtSafe.letAff
        let st' := st.setVar v (st.varVal base + off)
        have hwf' : st'.wf := RuntimeState.setVar_wf hwf v _
        have hs0 : ft.Satisfies st' := satisfies_setVar_of_fresh _ hs hfr
        have hs1 : (recordAff ft v base off).Satisfies st' := by
          apply recordAff_satisfies hs0
          rw [RuntimeState.setVar_same, RuntimeState.setVar_other st hne.symm]
        exact ih _ st' hwf' hs1 hchk
      · simp [hfr, hne] at hchk
  | letBluesteinPad mVar nVar body ih =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified] at hchk
    cases hfr : varFreshInFacts mVar ft with
    | false => simp [hfr] at hchk
    | true =>
      by_cases hne : mVar ≠ nVar
      · cases hlo : lookupLo ft nVar with
        | none => simp [hfr, hne, hlo] at hchk
        | some lv =>
          by_cases h1 : 1 ≤ lv
          · simp [hfr, hne, hlo, h1] at hchk
            have hlv := lookupLo_sound hs hlo
            have hn : 1 ≤ st.varVal nVar := by omega
            apply StmtSafe.letBluesteinPad
            intro m hm
            have hwf' := RuntimeState.setVar_wf hwf mVar m
            have hs' := addBluesteinPadFacts_sound hs mVar nVar hfr hne hn m hm
            exact ih _ (st.setVar mVar m) hwf' hs' hchk
          · simp [hfr, hne, hlo, h1] at hchk
      · simp [hfr, hne] at hchk
  | letAllocLen p d lenVar body ih =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified] at hchk
    cases hfr : collFreshInFacts p ft with
    | false => simp [hfr] at hchk
    | true =>
      cases hlo : lookupLo ft lenVar with
      | none => simp [hfr, hlo] at hchk
      | some lv =>
        by_cases h0 : 0 ≤ lv
        · simp only [hfr, hlo, h0, decide_true, Bool.and_self, ↓reduceIte] at hchk
          have hlv := lookupLo_sound hs hlo
          have hnn : 0 ≤ st.varVal lenVar := by omega
          apply StmtSafe.letAllocLen hnn
          have hnc := collFreshInFacts_not_constArr hfr
          have hwf' := RuntimeState.setCollLen_wf hwf hnc d (Int.toNat (st.varVal lenVar))
          have hs' := addAllocLenFacts_sound hs p d lenVar hfr hnn
          exact ih _ _ hwf' hs' hchk
        · simp [hfr, hlo, h0] at hchk
  | forRange spec body ih =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified] at hchk
    cases hfr : varFreshInFacts spec.iterVar ft with
    | false => simp [hfr] at hchk
    | true =>
      simp only [hfr, ↓reduceIte] at hchk
      apply StmtSafe.forRange
      intro k hlo hhi
      have hwf' := RuntimeState.setVar_wf hwf spec.iterVar k
      have hs' := addForRangeFacts_sound hwf hs spec hfr k hlo hhi
      exact ih _ (st.setVar spec.iterVar k) hwf' hs' hchk
  | forIter iterVar coll body ih =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified] at hchk
    cases hfr : varFreshInFacts iterVar ft with
    | false => simp [hfr] at hchk
    | true =>
      simp only [hfr, ↓reduceIte] at hchk
      apply StmtSafe.forIter
      intro k hlo hhi
      have hwf' := RuntimeState.setVar_wf hwf iterVar k
      have hs' := addForIterFacts_sound hs iterVar coll hfr k hlo hhi
      exact ih _ (st.setVar iterVar k) hwf' hs' hchk
  | whileLoop stepVar cond body ih =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified] at hchk
    cases hfr : varFreshInFacts stepVar ft with
    | false => simp [hfr] at hchk
    | true =>
      simp only [hfr, ↓reduceIte] at hchk
      apply StmtSafe.whileLoop
      intro k hk hcond
      have hwf' := RuntimeState.setVar_wf hwf stepVar k
      have hs' := addLoopFacts_sound hs stepVar cond hfr k hk hcond
      exact ih _ (st.setVar stepVar k) hwf' hs' hchk
  | ifGuard cond thenBranch elseBranch ih1 ih2 =>
    intro ft st hwf hs hchk
    simp only [checkStmtUnified, Bool.and_eq_true] at hchk
    apply StmtSafe.ifGuard
    · intro htrue
      have hs1 := refineFactsForCond_sound hs cond false (by simpa using htrue)
      exact ih1 _ st hwf hs1 hchk.1
    · intro hfalse
      have hs2 := refineFactsForCond_sound hs cond true (by simpa using hfalse)
      exact ih2 _ st hwf hs2 hchk.2

/-- S53 Fail-Closed Statement Gate: an unproven unguarded access statement is
    strictly rejected (`checkStmtUnified ft (.access op false) = false`). -/
theorem checkStmtUnified_rejects_unproven (ft : UnifiedFactTable) (op : AccessOp)
    (hunp : isAccessProvenTotal ft op = false) :
    checkStmtUnified ft (.access op false) = false := by
  simp [checkStmtUnified, s53CheckAccess, hunp]

/-! ## 7. Universal Symbolic Soundness Theorems (All S67 Features & `bluestein_core`) -/

/-- Helper: any closed statement accepted by `checkStmtUnified .empty` is
    universally bounds-safe for every well-formed `RuntimeState`. -/
theorem checkStmtUnified_empty_sound (s : Stmt)
    (hchk : checkStmtUnified .empty s = true) :
    ∀ st : RuntimeState, st.wf → StmtSafe st s := fun st hwf =>
  checkStmtUnified_sound s .empty st hwf (UnifiedFactTable.empty_satisfies st) hchk

/-- Universal Theorem 1 (`for` with `i - 1`):
    `for i in 1..<xs.len { xs[i - 1] }` is universally bounds-safe. -/
theorem s67_unified_for_i_minus_1_sound (st : RuntimeState) (hwf : st.wf) :
    let xs : CollPath := .var .arr 0
    StmtSafe st
      (.forRange
        { iterVar := 1, loExpr := .constInt 1, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex xs (.addConst (.var 1) (-1))) false)) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 2 (`for` with `i + 1`):
    `for i in 0..<xs.len - 1 { xs[i + 1] }` is universally bounds-safe. -/
theorem s67_unified_for_i_plus_1_sound (st : RuntimeState) (hwf : st.wf) :
    let xs : CollPath := .var .arr 0
    StmtSafe st
      (.forRange
        { iterVar := 1, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen (-1),
          isInclusive := false }
        (.access (.arrIndex xs (.addConst (.var 1) 1)) false)) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 3 (`for` inclusive range `0..=xs.len - 1`):
    `for i in 0..=xs.len - 1 { xs[i] }` is universally bounds-safe. -/
theorem s67_unified_for_inclusive_sound (st : RuntimeState) (hwf : st.wf) :
    let xs : CollPath := .var .arr 0
    StmtSafe st
      (.forRange
        { iterVar := 1, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen (-1),
          isInclusive := true }
        (.access (.arrIndex xs (.var 1)) false)) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 4 (`for k -> v in arr/bytes` iterator generator):
    `for k -> v in b { b.byte_at(k) }` is universally bounds-safe. -/
theorem s67_unified_for_iter_bytes_sound (st : RuntimeState) (hwf : st.wf) :
    let b : CollPath := .var .bytes 0
    StmtSafe st
      (.forIter 1 b (.access (.bytesGet b (.var 1)) false)) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 5 (`Bytes` dimension coincidence):
    For `Bytes`, both `for i in 0..<b.len { b.byte_at(i) }` AND
    `for i in 0..<b.byte_len { b[i] }` are universally bounds-safe. -/
theorem s67_unified_bytes_len_and_byte_len_sound (st : RuntimeState) (hwf : st.wf) :
    let b : CollPath := .var .bytes 0
    StmtSafe st
      (.seq
        (.forRange
          { iterVar := 1, loExpr := .constInt 0, hiExpr := .collLenOff b .elemLen 0,
            isInclusive := false }
          (.access (.bytesGet b (.var 1)) false))
        (.forRange
          { iterVar := 2, loExpr := .constInt 0, hiExpr := .collLenOff b .byteLen 0,
            isInclusive := false }
          (.access (.bytesGet b (.var 2)) false))) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 6 (`2 * i` and `2 * i + 1` via `0..<xs.len / 2`):
    `for i in 0..<xs.len / 2 { xs[2*i]; xs[2*i + 1] }` is universally
    bounds-safe for every array length (even, odd, 0, or 1). -/
theorem s67_unified_scale2_half_len_sound (st : RuntimeState) (hwf : st.wf) :
    let xs : CollPath := .var .arr 0
    StmtSafe st
      (.forRange
        { iterVar := 1, loExpr := .constInt 0, hiExpr := .halfCollLen xs .elemLen,
          isInclusive := false }
        (.seq
          (.access (.arrIndex xs (.scale2 (.var 1))) false)
          (.access (.arrIndex xs (.addConst (.scale2 (.var 1)) 1)) false))) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 7 (`2 * i` and `2 * i + 1` via length alias `n = xs.len; 0..<n / 2`):
    Universally bounds-safe for every array length. -/
theorem s67_unified_scale2_half_alias_sound (st : RuntimeState) (hwf : st.wf) :
    let xs : CollPath := .var .arr 0
    StmtSafe st
      (.letLenAlias 5 xs .elemLen 0
        (.forRange
          { iterVar := 1, loExpr := .constInt 0, hiExpr := .halfVar 5,
            isInclusive := false }
          (.seq
            (.access (.arrIndex xs (.scale2 (.var 1))) false)
            (.access (.arrIndex xs (.addConst (.scale2 (.var 1)) 1)) false)))) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 8 (`div 2` index `xs[i / 2]`):
    `for i in 0..<xs.len { xs[i / 2] }` is universally bounds-safe. -/
theorem s67_unified_div2_index_sound (st : RuntimeState) (hwf : st.wf) :
    let xs : CollPath := .var .arr 0
    StmtSafe st
      (.forRange
        { iterVar := 1, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex xs (.div2 (.var 1))) false)) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 9 (Reverse Indexing `xs[xs.len - 1 - i]`):
    `for i in 0..<xs.len { xs[xs.len - 1 - i] }` (matching `cbor.zed` / `asn1_der.zed`
    RTG suites) is universally bounds-safe. -/
theorem s67_unified_reverse_index_for_sound (st : RuntimeState) (hwf : st.wf) :
    let xs : CollPath := .var .arr 0
    StmtSafe st
      (.forRange
        { iterVar := 1, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex xs (.subFromLen xs .elemLen (-1) (.var 1))) false)) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 10 (Reverse Indexing via Length Alias `n = xs.len; xs[n - 1 - i]`):
    Universally bounds-safe for every array length. -/
theorem s67_unified_reverse_index_alias_sound (st : RuntimeState) (hwf : st.wf) :
    let xs : CollPath := .var .arr 0
    StmtSafe st
      (.letLenAlias 5 xs .elemLen 0
        (.forRange
          { iterVar := 1, loExpr := .constInt 0, hiExpr := .varOff 5 0,
            isInclusive := false }
          (.access (.arrIndex xs (.subFromVar 5 (-1) (.var 1))) false))) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 11 (`loop` construct with step counter & `while i + 1 < ms.len`):
    Matches `diff_fuzzy.zed` / `audit_claude_s67_lib_bounds_rtg_tests.zed:184-188`:
    `loop i { while i + 1 < ms.len; ms[i]; ms[i + 1] }` is universally bounds-safe. -/
theorem s67_unified_while_loop_i_plus_1_sound (st : RuntimeState) (hwf : st.wf) :
    let ms : CollPath := .var .arr 0
    StmtSafe st
      (.whileLoop 1 (.ltVarLen 1 1 (.collLenOff ms .elemLen 0))
        (.seq
          (.access (.arrIndex ms (.var 1)) false)
          (.access (.arrIndex ms (.addConst (.var 1) 1)) false))) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 12 (`loop` with `2 * k + 1 < dom.len`):
    Matches `int_ranges_in_bounds` in `lower_guard_facts_types.zed:46-49`:
    `loop k { while 2*k + 1 < dom.len; dom[2*k]; dom[2*k + 1] }` is universally
    bounds-safe. -/
theorem s67_unified_while_loop_scale2_sound (st : RuntimeState) (hwf : st.wf) :
    let dom : CollPath := .var .arr 0
    StmtSafe st
      (.whileLoop 1 (.ltScale2Len 1 1 dom .elemLen)
        (.seq
          (.access (.arrIndex dom (.scale2 (.var 1))) false)
          (.access (.arrIndex dom (.addConst (.scale2 (.var 1)) 1)) false))) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 13 (Nested `if` + `lenEq` + nested struct fields):
    `if st.a.b.len == st.a.c.len { for i in 0..<st.a.b.len { st.a.b[i]; st.a.c[i] } }`
    is universally bounds-safe. -/
theorem s67_unified_nested_struct_len_eq_sound (st : RuntimeState) (hwf : st.wf) :
    let f1 : CollPath := .nestedField .arr 1 0 1
    let f2 : CollPath := .nestedField .arr 1 0 2
    StmtSafe st
      (.ifGuard (.eqLenLen f1 f2 .elemLen)
        (.forRange
          { iterVar := 2, loExpr := .constInt 0, hiExpr := .collLenOff f1 .elemLen 0,
            isInclusive := false }
          (.seq
            (.access (.arrIndex f1 (.var 2)) false)
            (.access (.arrIndex f2 (.var 2)) false)))
        .skip) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Universal Theorem 14 (Nested Triangular `for` Loop):
    `for i in 0..<xs.len { for j in 0..<i { xs[j]; xs[i] } }` is universally
    bounds-safe via transitive `propagateHiLtMargins`. -/
theorem s67_unified_nested_triangular_for_sound (st : RuntimeState) (hwf : st.wf) :
    let xs : CollPath := .var .arr 0
    StmtSafe st
      (.forRange
        { iterVar := 1, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.forRange
          { iterVar := 2, loExpr := .constInt 0, hiExpr := .varOff 1 0,
            isInclusive := false }
          (.seq
            (.access (.arrIndex xs (.var 2)) false)
            (.access (.arrIndex xs (.var 1)) false)))) := by
  exact checkStmtUnified_empty_sound _ (by decide) st hwf

/-- Exact formal model of `bluestein_core` (`zed/lib/math/complex_fft_poly.zed:347-392`):
    - Entry guard: `xs.len != 0` (from `fft`/`ifft` lines 396/406)
    - `n = xs.len` (var 10)
    - `m = next_power_of_two(2 * n - 1)` (var 11, guaranteeing `m ≥ 2 * n - 1 ≥ n ≥ 1`)
    - Allocations:
      - `w_re` (coll 1), `w_im` (coll 2) of length `n`
      - `br` (coll 3), `bi` (coll 4), `c_re` (coll 5), `c_im` (coll 6) of length `m`
    - Phase 1 (`a_re` / `a_im` comprehension):
      `for j in 0..<m { if j < n { xs[j]; w_re[j]; w_im[j] } else { skip } }`
    - Phase 2 (`b_st` chirp-filter loop):
      `loop j { while j < n; w_re[j]; w_im[j]; br[j]; bi[j]; if j > 0 { br[m - j]; bi[m - j] } }`
    - Phase 3 (final output comprehension):
      `for k in 0..<n { c_re[k]; c_im[k]; w_re[k]; w_im[k] }` -/
def bluesteinCoreProg : Stmt :=
  let xs : CollPath := .var .arr 0
  let w_re : CollPath := .var .arr 1
  let w_im : CollPath := .var .arr 2
  let br : CollPath := .var .arr 3
  let bi : CollPath := .var .arr 4
  let c_re : CollPath := .var .arr 5
  let c_im : CollPath := .var .arr 6
  let nVar : VarId := 10
  let mVar : VarId := 11
  let j1Var : VarId := 12
  let j2Var : VarId := 13
  let kVar : VarId := 14
  .ifGuard (.neLenZero xs .elemLen)
    (.letLenAlias nVar xs .elemLen 0
      (.letBluesteinPad mVar nVar
        (.letAllocLen w_re .elemLen nVar
          (.letAllocLen w_im .elemLen nVar
            (.letAllocLen br .elemLen mVar
              (.letAllocLen bi .elemLen mVar
                (.letAllocLen c_re .elemLen mVar
                  (.letAllocLen c_im .elemLen mVar
                    (.seq
                      -- Phase 1: for j in 0..<m { if j < n { xs[j]; w_re[j]; w_im[j] } }
                      (.forRange
                        { iterVar := j1Var, loExpr := .constInt 0, hiExpr := .varOff mVar 0,
                          isInclusive := false }
                        (.ifGuard (.ltVarLen j1Var 0 (.varOff nVar 0))
                          (.seq (.access (.arrIndex xs (.var j1Var)) false)
                            (.seq (.access (.arrIndex w_re (.var j1Var)) false)
                                  (.access (.arrIndex w_im (.var j1Var)) false)))
                          .skip))
                      (.seq
                        -- Phase 2: loop j { while j < n; w_re[j]; w_im[j]; br[j]; bi[j];
                        --                   if j > 0 { br[m - j]; bi[m - j] } }
                        (.whileLoop j2Var (.ltVarLen j2Var 0 (.varOff nVar 0))
                          (.seq (.access (.arrIndex w_re (.var j2Var)) false)
                            (.seq (.access (.arrIndex w_im (.var j2Var)) false)
                              (.seq (.access (.arrIndex br (.var j2Var)) false)
                                (.seq (.access (.arrIndex bi (.var j2Var)) false)
                                  (.ifGuard (.gtVarConst j2Var 0 0)
                                    (.seq (.access (.arrIndex br (.subFromVar mVar 0 (.var j2Var))) false)
                                          (.access (.arrIndex bi (.subFromVar mVar 0 (.var j2Var))) false))
                                    .skip))))))
                        -- Phase 3: for k in 0..<n { c_re[k]; c_im[k]; w_re[k]; w_im[k] }
                        (.forRange
                          { iterVar := kVar, loExpr := .constInt 0, hiExpr := .varOff nVar 0,
                            isInclusive := false }
                          (.seq (.access (.arrIndex c_re (.var kVar)) false)
                            (.seq (.access (.arrIndex c_im (.var kVar)) false)
                              (.seq (.access (.arrIndex w_re (.var kVar)) false)
                                    (.access (.arrIndex w_im (.var kVar)) false)))))))))))))))
    .skip

/-- Universal Theorem 15 (`bluestein_core` End-to-End Soundness):
    The complete `bluestein_core` program passes `checkStmtUnified .empty` and
    is universally bounds-safe (zero bounds violations across all 13 array
    reads/writes, including `br[m - j]` and `bi[m - j]` reverse indexing) for
    EVERY well-formed `RuntimeState` and EVERY input length `xs.len`! -/
theorem s67_unified_bluestein_core_checked :
    checkStmtUnified .empty bluesteinCoreProg = true := by
  decide

theorem s67_unified_bluestein_core_sound (st : RuntimeState) (hwf : st.wf) :
    StmtSafe st bluesteinCoreProg :=
  checkStmtUnified_empty_sound bluesteinCoreProg s67_unified_bluestein_core_checked st hwf

/-! ## 8. Executable `decide` Positive Witnesses & 100% S53 Negative Refutations -/

/-- Concrete sample runtime state used to exhibit concrete `.oobTrap`
    counterexamples for every S53 fail-closed negative rejection. -/
def sampleState : RuntimeState :=
  { varVal := fun v =>
      match v with
      | 10 => 5   -- out-of-bounds read index for `xs` (len 3)
      | 11 => 0   -- `i = 0` for `i - 1`, `m - j`, `xs.len - i` traps
      | 12 => 2   -- `i = 2` for `i + 1` on len 3, `char_at` on UTF-8 charLen 2, `2*i` on len 3
      | 13 => 3   -- `i = 3` for `0..=xs.len` on len 3, `st.a.c[3]` on len 2
      | 14 => 16  -- `i = 16` for constArr(16)
      | 15 => 1   -- `i = 1` for `2*i + 2` on len 4 (`2*1 + 2 = 4`)
      | 20 => 4   -- `m = 4` (Bluestein padded len for `n = 3`)
      | _ => 0
    collLen := fun p d =>
      match p, d with
      | .var .arr 0, .elemLen => 3
      | .var .arr 3, .elemLen => 4
      | .var .bytes 1, _ => 4
      | .var .utf8Str 2, .elemLen => 2
      | .var .utf8Str 2, .byteLen => 4
      | .nestedField .arr 1 0 1, .elemLen => 5
      | .nestedField .arr 1 0 2, .elemLen => 2
      | .constArr _ k, .elemLen => k
      | _, _ => 0 }

theorem sampleState_wf : sampleState.wf := by
  refine ⟨?_, ?_⟩
  · intro cid k
    rfl
  · intro p hp
    cases p with
    | var k v =>
      simp [CollPath.kind] at hp
      subst hp
      cases v with
      | zero => rfl
      | succ n => cases n <;> rfl
    | field k _ _ =>
      simp [CollPath.kind] at hp
      subst hp
      rfl
    | nestedField k _ _ _ =>
      simp [CollPath.kind] at hp
      subst hp
      rfl
    | constArr _ _ =>
      simp [CollPath.kind] at hp

/-- Positive Witness 1: `for` + `if` + `Bytes` + `2*i` + `div 2` + reverse
    indexing combined in a single unified program. -/
theorem witness_s67_unified_all_features_accepted :
    let xs : CollPath := .var .arr 0
    let bs : CollPath := .var .bytes 1
    let prog : Stmt :=
      .seq
        (.forRange
          { iterVar := 5, loExpr := .constInt 0, hiExpr := .halfCollLen xs .elemLen,
            isInclusive := false }
          (.seq (.access (.arrIndex xs (.scale2 (.var 5))) false)
                (.access (.arrIndex xs (.addConst (.scale2 (.var 5)) 1)) false)))
        (.seq
          (.forRange
            { iterVar := 6, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
              isInclusive := false }
            (.seq (.access (.arrIndex xs (.div2 (.var 6))) false)
                  (.access (.arrIndex xs (.subFromLen xs .elemLen (-1) (.var 6))) false)))
          (.forRange
            { iterVar := 7, loExpr := .constInt 0, hiExpr := .collLenOff bs .byteLen 0,
              isInclusive := false }
            (.access (.bytesGet bs (.var 7)) false)))
    checkStmtUnified .empty prog = true := by
  decide

/-- Positive Witness 2: `loop` with `while` guard + `if j > 0` reverse indexing. -/
theorem witness_s67_unified_loop_reverse_accepted :
    let xs : CollPath := .var .arr 0
    let prog : Stmt :=
      .whileLoop 5 (.ltVarLen 5 0 (.collLenOff xs .elemLen 0))
        (.ifGuard (.gtVarConst 5 0 0)
          (.access (.arrIndex xs (.subFromLen xs .elemLen 0 (.var 5))) false)
          .skip)
    checkStmtUnified .empty prog = true := by
  decide

/-- Positive Witness 3: `constArr 16` bounded by `0..<16` with `2*i + 1` via `0..<8`. -/
theorem witness_s67_unified_const_arr_scale2_accepted :
    let tab : CollPath := .constArr 0 16
    let prog : Stmt :=
      .forRange
        { iterVar := 5, loExpr := .constInt 0, hiExpr := .halfCollLen tab .elemLen,
          isInclusive := false }
        (.seq (.access (.arrIndex tab (.scale2 (.var 5))) false)
              (.access (.arrIndex tab (.addConst (.scale2 (.var 5)) 1)) false))
    checkStmtUnified .empty prog = true := by
  decide

/-! ### S53 Fail-Closed Negative Refutations (100% Preservation) -/

/-- Negative Refutation 1 (S53): Unguarded read outside loop is strictly
    rejected, while an explicit `else` handler is accepted; traps at `v10 = 5`. -/
theorem refutation_s53_unguarded_read_rejected :
    let op := AccessOp.arrIndex (.var .arr 0) (.var 10)
    s53CheckAccess .empty op false = .rejectedUnhandledOob ∧
    s53CheckAccess .empty op true = .checkedWithHandler ∧
    evalAccessChecked sampleState op = .oobTrap := by
  decide

/-- Negative Refutation 2 (S53): `for i in 0..<xs.len { xs[i - 1] }` without
    `lo ≥ 1` or `i > 0` is strictly rejected and traps at `i = 0` (`-1 < 0`). -/
theorem refutation_s53_i_minus_1_from_zero_rejected :
    let xs : CollPath := .var .arr 0
    let prog : Stmt :=
      .forRange
        { iterVar := 11, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex xs (.addConst (.var 11) (-1))) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.addConst (.var 11) (-1))) = .oobTrap := by
  decide

/-- Negative Refutation 3 (S53): `for i in 0..<xs.len { xs[i + 1] }` without
    `len - 1` or `i + 1 < len` is strictly rejected and traps at `i = 2` (`3 ≥ 3`). -/
theorem refutation_s53_i_plus_1_without_margin_rejected :
    let xs : CollPath := .var .arr 0
    let prog : Stmt :=
      .forRange
        { iterVar := 12, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex xs (.addConst (.var 12) 1)) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.addConst (.var 12) 1)) = .oobTrap := by
  decide

/-- Negative Refutation 4 (S53): Inclusive `for i in 0..=xs.len { xs[i] }`
    off-by-one is strictly rejected and traps at `i = 3 = xs.len`. -/
theorem refutation_s53_inclusive_range_to_len_rejected :
    let xs : CollPath := .var .arr 0
    let prog : Stmt :=
      .forRange
        { iterVar := 13, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := true }
        (.access (.arrIndex xs (.var 13)) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.var 13)) = .oobTrap := by
  decide

/-- Negative Refutation 5 (S53): `Utf8String.byte_len` does NOT prove
    `Utf8String.char_at` (dimension separation preserved while `Bytes` bridges
    `.len == .byte_len`), and traps at `i = 2` (`charLen = 2, byteLen = 4`). -/
theorem refutation_s53_utf8_byte_len_does_not_prove_char_at :
    let s : CollPath := .var .utf8Str 2
    let prog : Stmt :=
      .forRange
        { iterVar := 12, loExpr := .constInt 0, hiExpr := .collLenOff s .byteLen 0,
          isInclusive := false }
        (.access (.strCharAt s (.var 12)) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.strCharAt s (.var 12)) = .oobTrap := by
  decide

/-- Negative Refutation 6 (S53): Unrelated struct field `st.a.c[i]` inside
    `for i in 0..<st.a.b.len` without `lenEq` is strictly rejected and traps. -/
theorem refutation_s53_wrong_struct_field_rejected :
    let f1 : CollPath := .nestedField .arr 1 0 1
    let f2 : CollPath := .nestedField .arr 1 0 2
    let prog : Stmt :=
      .forRange
        { iterVar := 13, loExpr := .constInt 0, hiExpr := .collLenOff f1 .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex f2 (.var 13)) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex f2 (.var 13)) = .oobTrap := by
  decide

/-- Negative Refutation 7 (S53): Constant array loop off-by-one `0..<17` on
    `constArr 16` is strictly rejected and traps at `i = 16`. -/
theorem refutation_s53_const_arr_oob_loop_rejected :
    let tab : CollPath := .constArr 0 16
    let prog : Stmt :=
      .forRange
        { iterVar := 14, loExpr := .constInt 0, hiExpr := .constInt 17, isInclusive := false }
        (.access (.arrIndex tab (.var 14)) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex tab (.var 14)) = .oobTrap := by
  decide

/-- Negative Refutation 8 (S53): Negated conjunction `else` branch of
    `if i < 1 && i < 0` is fail-closed (never assumes `i ≥ 1`), strictly
    rejecting `xs[i - 1]` and trapping at `i = 0`. -/
theorem refutation_s53_negated_conjunction_fail_closed :
    let xs : CollPath := .var .arr 0
    let prog : Stmt :=
      .forRange
        { iterVar := 11, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.ifGuard (.andCond (.ltVarConst 11 0 1) (.ltVarConst 11 0 0))
          .skip
          (.access (.arrIndex xs (.addConst (.var 11) (-1))) false))
    checkStmtUnified .empty prog = false ∧
    evalCond sampleState (.andCond (.ltVarConst 11 0 1) (.ltVarConst 11 0 0)) = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.addConst (.var 11) (-1))) = .oobTrap := by
  decide

/-- Negative Refutation 9 (S53): `2 * i` inside `for i in 0..<xs.len` (missing
    `/ 2`) is strictly rejected and traps at `i = 2` (`2 * 2 = 4 ≥ 3`). -/
theorem refutation_s53_scale2_without_half_len_rejected :
    let xs : CollPath := .var .arr 0
    let prog : Stmt :=
      .forRange
        { iterVar := 12, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex xs (.scale2 (.var 12))) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.scale2 (.var 12))) = .oobTrap := by
  decide

/-- Negative Refutation 10 (S53): `2 * i + 2` inside `for i in 0..<br.len / 2`
    exceeds `margin = 1` and is strictly rejected, trapping at `i = 1, len = 4`
    (`2 * 1 + 2 = 4 ≥ 4`). -/
theorem refutation_s53_scale2_plus_2_in_half_len_rejected :
    let br : CollPath := .var .arr 3
    let prog : Stmt :=
      .forRange
        { iterVar := 15, loExpr := .constInt 0, hiExpr := .halfCollLen br .elemLen,
          isInclusive := false }
        (.access (.arrIndex br (.addConst (.scale2 (.var 15)) 2)) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex br (.addConst (.scale2 (.var 15)) 2)) = .oobTrap := by
  decide

/-- Negative Refutation 11 (S53): Reverse indexing `xs[xs.len - i]` inside
    `for i in 0..<xs.len` (missing `- 1` and missing `i > 0` guard) is strictly
    rejected and traps at `i = 0` (`xs.len - 0 = 3 ≥ 3`). -/
theorem refutation_s53_reverse_missing_minus_one_rejected :
    let xs : CollPath := .var .arr 0
    let prog : Stmt :=
      .forRange
        { iterVar := 11, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex xs (.subFromLen xs .elemLen 0 (.var 11))) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.subFromLen xs .elemLen 0 (.var 11))) = .oobTrap := by
  decide

/-- Negative Refutation 12 (S53): `bluestein_core` reverse write `br[m - j]`
    WITHOUT `if j > 0` guard is strictly rejected and traps at `j = 0`
    (`m - 0 = 4 = br.len`). -/
theorem refutation_s53_bluestein_reverse_without_j_gt_0_rejected :
    let xs : CollPath := .var .arr 0
    let br : CollPath := .var .arr 3
    let prog : Stmt :=
      .ifGuard (.neLenZero xs .elemLen)
        (.letLenAlias 10 xs .elemLen 0
          (.letBluesteinPad 20 10
            (.letAllocLen br .elemLen 20
              (.whileLoop 11 (.ltVarLen 11 0 (.varOff 10 0))
                (.access (.arrIndex br (.subFromVar 20 0 (.var 11))) false)))))
        .skip
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex br (.subFromVar 20 0 (.var 11))) = .oobTrap := by
  decide

/-- Negative Refutation 13 (S53): `bluestein_core` Phase 1 `for j in 0..<m { xs[j] }`
    WITHOUT `if j < n` guard is strictly rejected and traps at `j = 3 = xs.len < m = 4`. -/
theorem refutation_s53_bluestein_phase1_without_j_lt_n_rejected :
    let xs : CollPath := .var .arr 0
    let prog : Stmt :=
      .ifGuard (.neLenZero xs .elemLen)
        (.letLenAlias 10 xs .elemLen 0
          (.letBluesteinPad 20 10
            (.forRange
              { iterVar := 13, loExpr := .constInt 0, hiExpr := .varOff 20 0,
                isInclusive := false }
              (.access (.arrIndex xs (.var 13)) false))))
        .skip
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.var 13)) = .oobTrap := by
  decide

/-- Negative Refutation 14 (S53): `loop` without an upper-bound `while` guard
    (`loop j { while j >= 0; xs[j] }`) is strictly rejected and traps at `j = 3`. -/
theorem refutation_s53_while_loop_without_upper_bound_rejected :
    let xs : CollPath := .var .arr 0
    let prog : Stmt :=
      .whileLoop 13 (.geVarConst 13 0 0)
        (.access (.arrIndex xs (.var 13)) false)
    checkStmtUnified .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.var 13)) = .oobTrap := by
  decide

end ZedVerify.Stage1S67UnifiedForLoopBoundsFactsSound
