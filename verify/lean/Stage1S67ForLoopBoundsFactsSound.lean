/-
  Wave 60 — Stage 1 S67 `for i in lo..<hi` Linear Bounds & Length-Alias Fact
  Propagation Soundness (`verify/lean/Stage1S67ForLoopBoundsFactsSound.lean`).

  NOTE ON SCOPE:
  This file is a formal soundness proof about a self-contained Lean 4 model of
  the Zed compiler invariant and pass corresponding to `CLAUDE_AUDIT S67` HIGH
  (`for i in lo..<hi` linear bounds and length-alias fact propagation across
  `i - 1`, `i + 1`, struct fields, `Bytes`, `byte_at`, constant arrays, and
  nested `if` guards, preserving `S53` fail-closed rejection of unguarded reads)
  in `zed/selfhost/stage1_driver/lower_for_s53.zed` and
  `zed/selfhost/stage1_driver/lower_guard_facts.zed`.

  Zero external dependencies (pure Lean 4 `Init` only; zero Mathlib imports).
  Zero trust assumptions: every theorem is constructively proved without
  unverified escape hatches and verified under `lean --trust=0 -DwarningAsError=true`
  and `leanchecker --fresh`.

  Contents:
  1. Core identifiers, structured collection paths (local vars, struct fields,
     nested struct fields, constant arrays), length dimensions (`elemLen` vs
     `byteLen`), and concrete runtime store (`RuntimeState`).
  2. Affine index expressions (`i`, `i - 1`, `i + 1`, `xs.len - k`), length
     expressions, access operations (`arr[ix]`, `bytes.byte_at(ix)`,
     `str.byte_at(ix)`, `str.char_at(ix)`), and checked operational semantics.
  3. Typed `GuardFactTable` abstract domain (affine aliases, length aliases,
     `lo`/`hi` bounds, `minLen`, `ltMargin`, `lenEq`) and semantic satisfaction
     relation `Satisfies`, with constructive lookup/tightening soundness.
  4. S67 `for i in lo..<hi` / `for i in lo..=hi` fact propagation
     (`addForRangeFacts`), including length-alias resolution, lower/upper bound
     inference, and transitive `ltMargin` propagation for nested loops.
  5. Nested `if` guard refinement (`refineFactsForCond`) with both `then` and
     fail-closed `else` polarity handling.
  6. S67 total-index checker (`isAccessProvenTotal`) and S53 fail-closed gate
     (`s53CheckAccess`), proving that elided bounds checks never trap and
     unguarded reads are strictly rejected.
  7. Compositional statement-level soundness (`checkStmtS67_sound`) over nested
     `let`, `for`, `if`, sequence, and access statements.
  8. Universal symbolic theorems covering every S67 feature (`i - 1`, `i + 1`,
     struct fields, `Bytes`, `byte_at`, constant arrays, nested `if`, `lenEq`,
     and nested triangular loops).
  9. Executable `decide` positive witnesses and S53 fail-closed negative
     counterexamples with concrete out-of-bounds trapping states.
-/

namespace ZedVerify.Stage1S67ForLoopBoundsFactsSound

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
    | succ b' => simp [natEq]
  | succ a' ih =>
    cases b with
    | zero => simp [natEq]
    | succ b' =>
      simp only [natEq, ih]
      omega

theorem natEq_refl (a : Nat) : natEq a a = true :=
  (natEq_iff a a).mpr rfl

/-- Length dimension separating element/codepoint length (`.len`) from UTF-8
    byte length (`.byte_len`). For `Bytes`, both `b[i]` and `b.byte_at(i)` use
    `elemLen` (matching `lower_guard_facts.zed`); for `Utf8String`, `char_at`
    uses `elemLen` while `byte_at` uses `byteLen`. -/
inductive LengthDim where
  | elemLen
  | byteLen
  deriving DecidableEq, Repr

/-- Structured collection receiver path supporting local variables, single- and
    two-level struct fields (`st.buf`, `a.b.c`), and compile-time constant
    arrays of known static length. -/
inductive CollPath where
  | var (v : VarId)
  | field (base : VarId) (fld : FieldId)
  | nestedField (base : VarId) (f1 f2 : FieldId)
  | constArr (cid : CollId) (staticLen : Nat)
  deriving DecidableEq, Repr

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

/-- Well-formedness invariant: every constant array's concrete `.elemLen` equals
    its compile-time `staticLen`. -/
def RuntimeState.wf (st : RuntimeState) : Prop :=
  ∀ cid k, st.collLen (.constArr cid k) .elemLen = k

/-- Updating a single scalar variable in `RuntimeState`. -/
def RuntimeState.setVar (st : RuntimeState) (v : VarId) (val : Int) : RuntimeState :=
  { varVal := fun x => if x = v then val else st.varVal x
    collLen := st.collLen }

theorem RuntimeState.setVar_wf {st : RuntimeState} (hwf : st.wf) (v : VarId) (val : Int) :
    (st.setVar v val).wf :=
  hwf

theorem RuntimeState.setVar_same (st : RuntimeState) (v : VarId) (val : Int) :
    (st.setVar v val).varVal v = val := by
  simp [RuntimeState.setVar]

theorem RuntimeState.setVar_other (st : RuntimeState) {v x : VarId} (h : x ≠ v) (val : Int) :
    (st.setVar v val).varVal x = st.varVal x := by
  simp [RuntimeState.setVar, h]

/-! ## 2. Affine Index Expressions, Length Expressions, and Access Semantics -/

/-- Index expression language supporting constants, variables, arbitrary chains
    of constant additions/subtractions (`i - 1`, `i + 1`, `(i + 2) - 1`), and
    length-relative offsets (`xs.len - 1`). -/
inductive IdxExpr where
  | const (k : Int)
  | var (v : VarId)
  | addConst (e : IdxExpr) (c : Int)
  | subLen (p : CollPath) (d : LengthDim) (off : Int)
  deriving DecidableEq, Repr

/-- Concrete integer evaluation of an index expression. -/
def evalIdx (st : RuntimeState) : IdxExpr → Int
  | .const k => k
  | .var v => st.varVal v
  | .addConst e c => evalIdx st e + c
  | .subLen p d off => Int.ofNat (st.collLen p d) + off

/-- Constant-only folding for index expressions (matches `eval_guard_int_const`). -/
def evalConstIdx : IdxExpr → Option Int
  | .const k => some k
  | .addConst e c =>
    match evalConstIdx e with
    | some k => some (k + c)
    | none => none
  | _ => none

theorem evalConstIdx_sound (st : RuntimeState) (e : IdxExpr) (k : Int)
    (h : evalConstIdx e = some k) :
    evalIdx st e = k := by
  induction e generalizing k with
  | const c =>
    simp [evalConstIdx] at h
    simp [evalIdx, h]
  | var _ =>
    simp [evalConstIdx] at h
  | addConst e' c ih =>
    simp only [evalConstIdx] at h
    cases hc : evalConstIdx e' with
    | none => simp [hc] at h
    | some k' =>
      simp [hc] at h
      have he := ih k' hc
      simp [evalIdx, he, ← h]
  | subLen _ _ _ =>
    simp [evalConstIdx] at h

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
      simp only [evalIdx, he]
      omega
  | subLen _ _ _ => simp [peelIdxOffset] at h

/-- Peels a length-relative index expression `p.len + off` (e.g., `xs.len - 1`). -/
def peelIdxLenOffset : IdxExpr → Option (CollPath × LengthDim × Int)
  | .subLen p d off => some (p, d, off)
  | .addConst e c =>
    match peelIdxLenOffset e with
    | some (p, d, off) => some (p, d, off + c)
    | none => none
  | _ => none

theorem peelIdxLenOffset_sound (st : RuntimeState) (e : IdxExpr)
    (p : CollPath) (d : LengthDim) (off : Int)
    (h : peelIdxLenOffset e = some (p, d, off)) :
    evalIdx st e = Int.ofNat (st.collLen p d) + off := by
  induction e generalizing off with
  | const _ => simp [peelIdxLenOffset] at h
  | var _ => simp [peelIdxLenOffset] at h
  | addConst e' c ih =>
    simp only [peelIdxLenOffset] at h
    cases hp : peelIdxLenOffset e' with
    | none => simp [hp] at h
    | some triple =>
      rcases triple with ⟨p', d', off'⟩
      simp [hp] at h
      rcases h with ⟨rfl, rfl, rfl⟩
      have he := ih off' hp
      simp only [evalIdx, he]
      omega
  | subLen p' d' off' =>
    simp [peelIdxLenOffset] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    simp [evalIdx]

/-- Range endpoint / length-comparison expression (`const`, `v + off`, or
    `p.len + off` / `p.byte_len + off`). -/
inductive LenExpr where
  | constInt (k : Int)
  | varOff (v : VarId) (off : Int)
  | collLenOff (p : CollPath) (d : LengthDim) (off : Int)
  deriving DecidableEq, Repr

/-- Concrete integer evaluation of a `LenExpr`. -/
def evalLenExpr (st : RuntimeState) : LenExpr → Int
  | .constInt k => k
  | .varOff v off => st.varVal v + off
  | .collLenOff p d off => Int.ofNat (st.collLen p d) + off

/-- Collection element/byte read operations covered by S67 and S53. -/
inductive AccessOp where
  | arrIndex (p : CollPath) (ix : IdxExpr)
  | byteAtBytes (p : CollPath) (ix : IdxExpr)
  | byteAtStr (p : CollPath) (ix : IdxExpr)
  | charAtStr (p : CollPath) (ix : IdxExpr)
  deriving DecidableEq, Repr

/-- Target collection path of an access operation. -/
def AccessOp.targetPath : AccessOp → CollPath
  | .arrIndex p _ => p
  | .byteAtBytes p _ => p
  | .byteAtStr p _ => p
  | .charAtStr p _ => p

/-- Target length dimension checked at runtime for an access operation.
    Crucially, `byteAtBytes` uses `elemLen` (byte count of `Bytes`), whereas
    `byteAtStr` uses `byteLen` and `charAtStr` uses `elemLen`. -/
def AccessOp.targetDim : AccessOp → LengthDim
  | .arrIndex _ _ => .elemLen
  | .byteAtBytes _ _ => .elemLen
  | .byteAtStr _ _ => .byteLen
  | .charAtStr _ _ => .elemLen

/-- Index expression evaluated by an access operation. -/
def AccessOp.indexExpr : AccessOp → IdxExpr
  | .arrIndex _ ix => ix
  | .byteAtBytes _ ix => ix
  | .byteAtStr _ ix => ix
  | .charAtStr _ ix => ix

/-- Concrete runtime in-bounds predicate for an access operation. -/
def accessInBounds (st : RuntimeState) (op : AccessOp) : Prop :=
  0 ≤ evalIdx st op.indexExpr ∧
  evalIdx st op.indexExpr < Int.ofNat (st.collLen op.targetPath op.targetDim)

/-- Runtime checked evaluation outcome (`.ok` vs S53 `#outOfBounds` trap). -/
inductive EvalOutcome where
  | ok
  | oobTrap
  deriving DecidableEq, Repr

/-- Executable runtime bounds check matching Zed's checked indexing semantics. -/
def evalAccessChecked (st : RuntimeState) (op : AccessOp) : EvalOutcome :=
  let idx := evalIdx st op.indexExpr
  let len := Int.ofNat (st.collLen op.targetPath op.targetDim)
  if 0 ≤ idx && idx < len then .ok else .oobTrap

theorem evalAccessChecked_ok_iff (st : RuntimeState) (op : AccessOp) :
    evalAccessChecked st op = .ok ↔ accessInBounds st op := by
  unfold evalAccessChecked accessInBounds
  dsimp only
  split <;> simp_all

theorem evalAccessChecked_trap_iff (st : RuntimeState) (op : AccessOp) :
    evalAccessChecked st op = .oobTrap ↔ ¬ accessInBounds st op := by
  unfold evalAccessChecked accessInBounds
  dsimp only
  split <;> simp_all

/-! ## 3. Typed `GuardFactTable` Abstract Domain & Semantic Satisfaction -/

/-- Affine alias fact: `val(src) = val(base) + off`. -/
structure AffAlias where
  src : VarId
  base : VarId
  off : Int
  deriving DecidableEq, Repr

/-- Length alias fact: `val(var) = len(path, dim) + off`. -/
structure LenAlias where
  var : VarId
  path : CollPath
  dim : LengthDim
  off : Int
  deriving DecidableEq, Repr

/-- Proven inclusive lower bound: `val(var) ≥ lo`. -/
structure LoFact where
  var : VarId
  lo : Int
  deriving DecidableEq, Repr

/-- Proven inclusive upper bound: `val(var) ≤ hi`. -/
structure HiFact where
  var : VarId
  hi : Int
  deriving DecidableEq, Repr

/-- Proven minimum collection length: `len(path, dim) ≥ minK`. -/
structure MinLenFact where
  path : CollPath
  dim : LengthDim
  minK : Int
  deriving DecidableEq, Repr

/-- Proven upper-bound margin: `val(var) + margin < len(path, dim)`, meaning
    every offset `off ≤ margin` satisfies `val(var) + off < len(path, dim)`. -/
structure LtMarginFact where
  path : CollPath
  dim : LengthDim
  var : VarId
  margin : Int
  deriving DecidableEq, Repr

/-- Proven collection length equality: `len(p1, dim) = len(p2, dim)`. -/
structure LenEqFact where
  p1 : CollPath
  p2 : CollPath
  dim : LengthDim
  deriving DecidableEq, Repr

/-- Typed flow-sensitive fact table mirroring `GuardFactTable` in
    `zed/selfhost/stage1_driver/lower_guard_facts_types.zed`. -/
structure GuardFactTable where
  affs : List AffAlias := []
  lenAliases : List LenAlias := []
  los : List LoFact := []
  his : List HiFact := []
  minLens : List MinLenFact := []
  ltMargins : List LtMarginFact := []
  lenEqs : List LenEqFact := []
  deriving DecidableEq, Repr

/-- Empty fact table with zero assumptions. -/
def GuardFactTable.empty : GuardFactTable := {}

/-- Individual fact semantic validity in concrete state `st`. -/
def AffAlias.holds (f : AffAlias) (st : RuntimeState) : Prop :=
  st.varVal f.src = st.varVal f.base + f.off

def LenAlias.holds (f : LenAlias) (st : RuntimeState) : Prop :=
  st.varVal f.var = Int.ofNat (st.collLen f.path f.dim) + f.off

def LoFact.holds (f : LoFact) (st : RuntimeState) : Prop :=
  f.lo ≤ st.varVal f.var

def HiFact.holds (f : HiFact) (st : RuntimeState) : Prop :=
  st.varVal f.var ≤ f.hi

def MinLenFact.holds (f : MinLenFact) (st : RuntimeState) : Prop :=
  f.minK ≤ Int.ofNat (st.collLen f.path f.dim)

def LtMarginFact.holds (f : LtMarginFact) (st : RuntimeState) : Prop :=
  st.varVal f.var + f.margin < Int.ofNat (st.collLen f.path f.dim)

def LenEqFact.holds (f : LenEqFact) (st : RuntimeState) : Prop :=
  st.collLen f.p1 f.dim = st.collLen f.p2 f.dim

/-- Semantic satisfaction of an entire `GuardFactTable` in `RuntimeState`. -/
structure GuardFactTable.Satisfies (gf : GuardFactTable) (st : RuntimeState) : Prop where
  affs_ok : ∀ f ∈ gf.affs, f.holds st
  lenAliases_ok : ∀ f ∈ gf.lenAliases, f.holds st
  los_ok : ∀ f ∈ gf.los, f.holds st
  his_ok : ∀ f ∈ gf.his, f.holds st
  minLens_ok : ∀ f ∈ gf.minLens, f.holds st
  ltMargins_ok : ∀ f ∈ gf.ltMargins, f.holds st
  lenEqs_ok : ∀ f ∈ gf.lenEqs, f.holds st

theorem GuardFactTable.empty_satisfies (st : RuntimeState) :
    GuardFactTable.empty.Satisfies st := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro f hf <;> cases hf

/-! ### 3.1 Constructive Fact Table Queries & Soundness -/

/-- Finds the first affine alias matching `src = v`. -/
def lookupAff (gf : GuardFactTable) (v : VarId) : Option (VarId × Int) :=
  go gf.affs
where
  go : List AffAlias → Option (VarId × Int)
    | [] => none
    | f :: rest => if f.src = v then some (f.base, f.off) else go rest

theorem lookupAff_go_sound {st : RuntimeState} {v base : VarId} {off : Int}
    (fs : List AffAlias) (hs : ∀ f ∈ fs, f.holds st)
    (hl : lookupAff.go v fs = some (base, off)) :
    st.varVal v = st.varVal base + off := by
  induction fs with
  | nil => simp [lookupAff.go] at hl
  | cons f rest ih =>
    simp only [lookupAff.go] at hl
    by_cases heq : f.src = v
    · simp [heq] at hl
      rcases hl with ⟨rfl, rfl⟩
      have hf := hs f (List.mem_cons_self)
      unfold AffAlias.holds at hf
      rw [← heq]
      exact hf
    · simp [heq] at hl
      exact ih (fun g hg => hs g (List.mem_cons_of_mem f hg)) hl

theorem lookupAff_sound {gf : GuardFactTable} {st : RuntimeState} {v base : VarId} {off : Int}
    (hs : gf.Satisfies st) (hl : lookupAff gf v = some (base, off)) :
    st.varVal v = st.varVal base + off :=
  lookupAff_go_sound gf.affs hs.affs_ok hl

/-- Finds the first length alias matching `var = v`. -/
def lookupLenAlias (gf : GuardFactTable) (v : VarId) : Option (CollPath × LengthDim × Int) :=
  go gf.lenAliases
where
  go : List LenAlias → Option (CollPath × LengthDim × Int)
    | [] => none
    | f :: rest => if f.var = v then some (f.path, f.dim, f.off) else go rest

theorem lookupLenAlias_go_sound {st : RuntimeState} {v : VarId}
    {p : CollPath} {d : LengthDim} {off : Int}
    (fs : List LenAlias) (hs : ∀ f ∈ fs, f.holds st)
    (hl : lookupLenAlias.go v fs = some (p, d, off)) :
    st.varVal v = Int.ofNat (st.collLen p d) + off := by
  induction fs with
  | nil => simp [lookupLenAlias.go] at hl
  | cons f rest ih =>
    simp only [lookupLenAlias.go] at hl
    by_cases heq : f.var = v
    · simp [heq] at hl
      rcases hl with ⟨rfl, rfl, rfl⟩
      have hf := hs f (List.mem_cons_self)
      unfold LenAlias.holds at hf
      rw [← heq]
      exact hf
    · simp [heq] at hl
      exact ih (fun g hg => hs g (List.mem_cons_of_mem f hg)) hl

theorem lookupLenAlias_sound {gf : GuardFactTable} {st : RuntimeState} {v : VarId}
    {p : CollPath} {d : LengthDim} {off : Int}
    (hs : gf.Satisfies st) (hl : lookupLenAlias gf v = some (p, d, off)) :
    st.varVal v = Int.ofNat (st.collLen p d) + off :=
  lookupLenAlias_go_sound gf.lenAliases hs.lenAliases_ok hl

/-- Returns the tightest (maximum) proven inclusive lower bound for `v`. -/
def lookupLo (gf : GuardFactTable) (v : VarId) : Option Int :=
  go gf.los none
where
  go : List LoFact → Option Int → Option Int
    | [], acc => acc
    | f :: rest, acc =>
      if f.var = v then
        let acc' := match acc with
          | none => some f.lo
          | some prev => some (if f.lo > prev then f.lo else prev)
        go rest acc'
      else go rest acc

theorem lookupLo_go_sound {st : RuntimeState} {v : VarId} {lb : Int}
    (fs : List LoFact) (acc : Option Int)
    (hacc : ∀ a, acc = some a → a ≤ st.varVal v)
    (hs : ∀ f ∈ fs, f.holds st)
    (hl : lookupLo.go v fs acc = some lb) :
    lb ≤ st.varVal v := by
  induction fs generalizing acc with
  | nil =>
    simp [lookupLo.go] at hl
    exact hacc lb hl
  | cons f rest ih =>
    simp only [lookupLo.go] at hl
    by_cases heq : f.var = v
    · simp only [heq, ↓reduceIte] at hl
      have hf : f.lo ≤ st.varVal v := by
        have h := hs f List.mem_cons_self
        unfold LoFact.holds at h
        rw [← heq]
        exact h
      apply ih _ _ (fun g hg => hs g (List.mem_cons_of_mem f hg)) hl
      intro a ha
      cases acc with
      | none =>
        simp at ha
        omega
      | some prev =>
        have hp := hacc prev rfl
        simp at ha
        split at ha <;> omega
    · simp only [heq, ↓reduceIte] at hl
      exact ih acc hacc (fun g hg => hs g (List.mem_cons_of_mem f hg)) hl

theorem lookupLo_sound {gf : GuardFactTable} {st : RuntimeState} {v : VarId} {lb : Int}
    (hs : gf.Satisfies st) (hl : lookupLo gf v = some lb) :
    lb ≤ st.varVal v :=
  lookupLo_go_sound gf.los none (by intro a h; cases h) hs.los_ok hl

/-- Returns the tightest (minimum) proven inclusive upper bound for `v`. -/
def lookupHi (gf : GuardFactTable) (v : VarId) : Option Int :=
  go gf.his none
where
  go : List HiFact → Option Int → Option Int
    | [], acc => acc
    | f :: rest, acc =>
      if f.var = v then
        let acc' := match acc with
          | none => some f.hi
          | some prev => some (if f.hi < prev then f.hi else prev)
        go rest acc'
      else go rest acc

theorem lookupHi_go_sound {st : RuntimeState} {v : VarId} {hb : Int}
    (fs : List HiFact) (acc : Option Int)
    (hacc : ∀ a, acc = some a → st.varVal v ≤ a)
    (hs : ∀ f ∈ fs, f.holds st)
    (hl : lookupHi.go v fs acc = some hb) :
    st.varVal v ≤ hb := by
  induction fs generalizing acc with
  | nil =>
    simp [lookupHi.go] at hl
    exact hacc hb hl
  | cons f rest ih =>
    simp only [lookupHi.go] at hl
    by_cases heq : f.var = v
    · simp only [heq, ↓reduceIte] at hl
      have hf : st.varVal v ≤ f.hi := by
        have h := hs f List.mem_cons_self
        unfold HiFact.holds at h
        rw [← heq]
        exact h
      apply ih _ _ (fun g hg => hs g (List.mem_cons_of_mem f hg)) hl
      intro a ha
      cases acc with
      | none =>
        simp at ha
        omega
      | some prev =>
        have hp := hacc prev rfl
        simp at ha
        split at ha <;> omega
    · simp only [heq, ↓reduceIte] at hl
      exact ih acc hacc (fun g hg => hs g (List.mem_cons_of_mem f hg)) hl

theorem lookupHi_sound {gf : GuardFactTable} {st : RuntimeState} {v : VarId} {hb : Int}
    (hs : gf.Satisfies st) (hl : lookupHi gf v = some hb) :
    st.varVal v ≤ hb :=
  lookupHi_go_sound gf.his none (by intro a h; cases h) hs.his_ok hl

/-- Returns the tightest (maximum) proven minimum length for `(p, d)`, floored at `0`. -/
def lookupMinLen (gf : GuardFactTable) (p : CollPath) (d : LengthDim) : Int :=
  go gf.minLens 0
where
  go : List MinLenFact → Int → Int
    | [], acc => acc
    | f :: rest, acc =>
      if f.path = p ∧ f.dim = d then
        go rest (if f.minK > acc then f.minK else acc)
      else go rest acc

theorem lookupMinLen_go_sound {st : RuntimeState} {p : CollPath} {d : LengthDim}
    (fs : List MinLenFact) (acc : Int)
    (hacc : acc ≤ Int.ofNat (st.collLen p d))
    (hs : ∀ f ∈ fs, f.holds st) :
    lookupMinLen.go p d fs acc ≤ Int.ofNat (st.collLen p d) := by
  induction fs generalizing acc with
  | nil => exact hacc
  | cons f rest ih =>
    simp only [lookupMinLen.go]
    by_cases heq : f.path = p ∧ f.dim = d
    · simp only [heq, and_self, ↓reduceIte]
      have hf : f.minK ≤ Int.ofNat (st.collLen p d) := by
        have h := hs f List.mem_cons_self
        unfold MinLenFact.holds at h
        rw [← heq.1, ← heq.2]
        exact h
      apply ih
      · split <;> omega
      · exact fun g hg => hs g (List.mem_cons_of_mem f hg)
    · simp only [heq, ↓reduceIte]
      exact ih acc hacc (fun g hg => hs g (List.mem_cons_of_mem f hg))

theorem lookupMinLen_sound {gf : GuardFactTable} {st : RuntimeState}
    (hs : gf.Satisfies st) (p : CollPath) (d : LengthDim) :
    lookupMinLen gf p d ≤ Int.ofNat (st.collLen p d) :=
  lookupMinLen_go_sound gf.minLens 0 (Int.natCast_nonneg (st.collLen p d)) hs.minLens_ok

/-- Effective minimum length combining dynamic `minLen` facts and compile-time
    constant array static lengths. -/
def effectiveMinLen (gf : GuardFactTable) (p : CollPath) (d : LengthDim) : Int :=
  let ml := lookupMinLen gf p d
  match p.staticElemLen d with
  | some k => if Int.ofNat k > ml then Int.ofNat k else ml
  | none => ml

theorem effectiveMinLen_sound {gf : GuardFactTable} {st : RuntimeState}
    (hwf : st.wf) (hs : gf.Satisfies st) (p : CollPath) (d : LengthDim) :
    effectiveMinLen gf p d ≤ Int.ofNat (st.collLen p d) := by
  unfold effectiveMinLen
  have hml := lookupMinLen_sound hs p d
  cases p with
  | var _ => simp [CollPath.staticElemLen]; exact hml
  | field _ _ => simp [CollPath.staticElemLen]; exact hml
  | nestedField _ _ _ => simp [CollPath.staticElemLen]; exact hml
  | constArr cid k =>
    cases d with
    | byteLen => simp [CollPath.staticElemLen]; exact hml
    | elemLen =>
      simp only [CollPath.staticElemLen]
      have hk := hwf cid k
      rw [hk]
      rw [hk] at hml
      split
      · exact Int.le_refl (Int.ofNat k)
      · exact hml

/-- Returns the largest (strongest) proven `ltMargin` for `(p, d, v)`. -/
def lookupLtMargin (gf : GuardFactTable) (p : CollPath) (d : LengthDim) (v : VarId) : Option Int :=
  go gf.ltMargins none
where
  go : List LtMarginFact → Option Int → Option Int
    | [], acc => acc
    | f :: rest, acc =>
      if f.path = p ∧ f.dim = d ∧ f.var = v then
        let acc' := match acc with
          | none => some f.margin
          | some prev => some (if f.margin > prev then f.margin else prev)
        go rest acc'
      else go rest acc

theorem lookupLtMargin_go_sound {st : RuntimeState}
    {p : CollPath} {d : LengthDim} {v : VarId} {m : Int}
    (fs : List LtMarginFact) (acc : Option Int)
    (hacc : ∀ a, acc = some a → st.varVal v + a < Int.ofNat (st.collLen p d))
    (hs : ∀ f ∈ fs, f.holds st)
    (hl : lookupLtMargin.go p d v fs acc = some m) :
    st.varVal v + m < Int.ofNat (st.collLen p d) := by
  induction fs generalizing acc with
  | nil =>
    simp [lookupLtMargin.go] at hl
    exact hacc m hl
  | cons f rest ih =>
    simp only [lookupLtMargin.go] at hl
    by_cases heq : f.path = p ∧ f.dim = d ∧ f.var = v
    · simp only [heq, and_self, ↓reduceIte] at hl
      have hf : st.varVal v + f.margin < Int.ofNat (st.collLen p d) := by
        have h := hs f List.mem_cons_self
        unfold LtMarginFact.holds at h
        rw [← heq.1, ← heq.2.1, ← heq.2.2]
        exact h
      apply ih _ _ (fun g hg => hs g (List.mem_cons_of_mem f hg)) hl
      intro a ha
      cases acc with
      | none =>
        simp at ha
        omega
      | some prev =>
        have hp := hacc prev rfl
        simp at ha
        split at ha <;> omega
    · simp only [heq, ↓reduceIte] at hl
      exact ih acc hacc (fun g hg => hs g (List.mem_cons_of_mem f hg)) hl

theorem lookupLtMargin_sound {gf : GuardFactTable} {st : RuntimeState}
    {p : CollPath} {d : LengthDim} {v : VarId} {m : Int}
    (hs : gf.Satisfies st) (hl : lookupLtMargin gf p d v = some m) :
    st.varVal v + m < Int.ofNat (st.collLen p d) :=
  lookupLtMargin_go_sound gf.ltMargins none (by intro a h; cases h) hs.ltMargins_ok hl

/-- Checks whether `(p, d, v)` has an `ltMargin` `m ≥ off` directly or via a
    proven `lenEq` peer collection `p2`. -/
def ltMarginGuarded (gf : GuardFactTable) (p : CollPath) (d : LengthDim)
    (v : VarId) (off : Int) : Bool :=
  let direct := match lookupLtMargin gf p d v with
    | some m => decide (off ≤ m)
    | none => false
  if direct then true else goPeers gf.lenEqs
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
        match lookupLtMargin gf peer d v with
        | some m => if off ≤ m then true else goPeers rest
        | none => goPeers rest
      | none => goPeers rest

theorem ltMarginGuarded_goPeers_sound {gf : GuardFactTable} {st : RuntimeState}
    {p : CollPath} {d : LengthDim} {v : VarId} {off : Int}
    (hs : gf.Satisfies st) (eqs : List LenEqFact)
    (heqs : ∀ e ∈ eqs, e.holds st)
    (hg : ltMarginGuarded.goPeers gf p d v off eqs = true) :
    st.varVal v + off < Int.ofNat (st.collLen p d) := by
  induction eqs with
  | nil => simp [ltMarginGuarded.goPeers] at hg
  | cons eq rest ih =>
    simp only [ltMarginGuarded.goPeers] at hg
    have heq_holds := heqs eq List.mem_cons_self
    unfold LenEqFact.holds at heq_holds
    by_cases h1 : eq.dim = d ∧ eq.p1 = p
    · simp only [h1, and_self, ↓reduceIte] at hg
      cases hm : lookupLtMargin gf eq.p2 d v with
      | none =>
        simp [hm] at hg
        exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
      | some m =>
        simp only [hm] at hg
        by_cases hoff : off ≤ m
        · have hlt := lookupLtMargin_sound hs hm
          rw [← h1.1, ← h1.2, heq_holds, h1.1]
          omega
        · simp [hoff] at hg
          exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
    · simp only [h1, ↓reduceIte] at hg
      by_cases h2 : eq.dim = d ∧ eq.p2 = p
      · simp only [h2, and_self, ↓reduceIte] at hg
        cases hm : lookupLtMargin gf eq.p1 d v with
        | none =>
          simp [hm] at hg
          exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
        | some m =>
          simp only [hm] at hg
          by_cases hoff : off ≤ m
          · have hlt := lookupLtMargin_sound hs hm
            rw [← h2.1, ← h2.2, ← heq_holds, h2.1]
            omega
          · simp [hoff] at hg
            exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg
      · simp only [h2, ↓reduceIte] at hg
        exact ih (fun g hg' => heqs g (List.mem_cons_of_mem eq hg')) hg

theorem ltMarginGuarded_sound {gf : GuardFactTable} {st : RuntimeState}
    {p : CollPath} {d : LengthDim} {v : VarId} {off : Int}
    (hs : gf.Satisfies st) (hg : ltMarginGuarded gf p d v off = true) :
    st.varVal v + off < Int.ofNat (st.collLen p d) := by
  unfold ltMarginGuarded at hg
  cases hm : lookupLtMargin gf p d v with
  | none =>
    simp [hm] at hg
    exact ltMarginGuarded_goPeers_sound hs gf.lenEqs hs.lenEqs_ok hg
  | some m =>
    simp only [hm] at hg
    by_cases hoff : off ≤ m
    · have hlt := lookupLtMargin_sound hs hm
      omega
    · simp [hoff] at hg
      exact ltMarginGuarded_goPeers_sound hs gf.lenEqs hs.lenEqs_ok hg

/-! ### 3.2 Fact Recording Operations & Satisfaction Preservation -/

def recordAff (gf : GuardFactTable) (src base : VarId) (off : Int) : GuardFactTable :=
  { gf with affs := { src := src, base := base, off := off } :: gf.affs }

def recordLenAlias (gf : GuardFactTable) (v : VarId) (p : CollPath) (d : LengthDim)
    (off : Int) : GuardFactTable :=
  { gf with lenAliases := { var := v, path := p, dim := d, off := off } :: gf.lenAliases }

def recordLo (gf : GuardFactTable) (v : VarId) (lo : Int) : GuardFactTable :=
  { gf with los := { var := v, lo := lo } :: gf.los }

def recordHi (gf : GuardFactTable) (v : VarId) (hi : Int) : GuardFactTable :=
  { gf with his := { var := v, hi := hi } :: gf.his }

def recordMinLen (gf : GuardFactTable) (p : CollPath) (d : LengthDim) (k : Int) :
    GuardFactTable :=
  if k ≤ 0 then gf
  else { gf with minLens := { path := p, dim := d, minK := k } :: gf.minLens }

def recordLtMargin (gf : GuardFactTable) (p : CollPath) (d : LengthDim) (v : VarId)
    (margin : Int) : GuardFactTable :=
  { gf with ltMargins := { path := p, dim := d, var := v, margin := margin } :: gf.ltMargins }

def recordLenEq (gf : GuardFactTable) (p1 p2 : CollPath) (d : LengthDim) : GuardFactTable :=
  { gf with lenEqs := { p1 := p1, p2 := p2, dim := d } :: gf.lenEqs }

theorem recordAff_satisfies {gf : GuardFactTable} {st : RuntimeState}
    (hs : gf.Satisfies st) {src base : VarId} {off : Int}
    (h : st.varVal src = st.varVal base + off) :
    (recordAff gf src base off).Satisfies st := by
  refine ⟨?_, hs.lenAliases_ok, hs.los_ok, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok, hs.lenEqs_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.affs_ok f hmem

theorem recordLenAlias_satisfies {gf : GuardFactTable} {st : RuntimeState}
    (hs : gf.Satisfies st) {v : VarId} {p : CollPath} {d : LengthDim} {off : Int}
    (h : st.varVal v = Int.ofNat (st.collLen p d) + off) :
    (recordLenAlias gf v p d off).Satisfies st := by
  refine ⟨hs.affs_ok, ?_, hs.los_ok, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok, hs.lenEqs_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.lenAliases_ok f hmem

theorem recordLo_satisfies {gf : GuardFactTable} {st : RuntimeState}
    (hs : gf.Satisfies st) {v : VarId} {lo : Int}
    (h : lo ≤ st.varVal v) :
    (recordLo gf v lo).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, ?_, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok, hs.lenEqs_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.los_ok f hmem

theorem recordHi_satisfies {gf : GuardFactTable} {st : RuntimeState}
    (hs : gf.Satisfies st) {v : VarId} {hi : Int}
    (h : st.varVal v ≤ hi) :
    (recordHi gf v hi).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, ?_, hs.minLens_ok, hs.ltMargins_ok, hs.lenEqs_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.his_ok f hmem

theorem recordMinLen_satisfies {gf : GuardFactTable} {st : RuntimeState}
    (hs : gf.Satisfies st) {p : CollPath} {d : LengthDim} {k : Int}
    (h : k ≤ Int.ofNat (st.collLen p d)) :
    (recordMinLen gf p d k).Satisfies st := by
  unfold recordMinLen
  split
  · exact hs
  · refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, hs.his_ok, ?_, hs.ltMargins_ok, hs.lenEqs_ok⟩
    intro f hf
    rcases List.mem_cons.mp hf with rfl | hmem
    · exact h
    · exact hs.minLens_ok f hmem

theorem recordLtMargin_satisfies {gf : GuardFactTable} {st : RuntimeState}
    (hs : gf.Satisfies st) {p : CollPath} {d : LengthDim} {v : VarId} {m : Int}
    (h : st.varVal v + m < Int.ofNat (st.collLen p d)) :
    (recordLtMargin gf p d v m).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, hs.his_ok, hs.minLens_ok, ?_, hs.lenEqs_ok⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.ltMargins_ok f hmem

theorem recordLenEq_satisfies {gf : GuardFactTable} {st : RuntimeState}
    (hs : gf.Satisfies st) {p1 p2 : CollPath} {d : LengthDim}
    (h : st.collLen p1 d = st.collLen p2 d) :
    (recordLenEq gf p1 p2 d).Satisfies st := by
  refine ⟨hs.affs_ok, hs.lenAliases_ok, hs.los_ok, hs.his_ok, hs.minLens_ok, hs.ltMargins_ok, ?_⟩
  intro f hf
  rcases List.mem_cons.mp hf with rfl | hmem
  · exact h
  · exact hs.lenEqs_ok f hmem

/-! ### 3.3 SSA Variable Freshness & Frame Preservation -/

/-- Decidable check that SSA variable `v` does not appear in any existing fact
    in `gf` (modelling Stage 1's SSA-stamped signatures `name@cur_i`). -/
def varFreshInFacts (v : VarId) (gf : GuardFactTable) : Bool :=
  gf.affs.all (fun f => decide (f.src ≠ v ∧ f.base ≠ v)) &&
  gf.lenAliases.all (fun f => decide (f.var ≠ v)) &&
  gf.los.all (fun f => decide (f.var ≠ v)) &&
  gf.his.all (fun f => decide (f.var ≠ v)) &&
  gf.ltMargins.all (fun f => decide (f.var ≠ v))

theorem setVar_preserves_satisfies {gf : GuardFactTable} {st : RuntimeState}
    {v : VarId} (val : Int)
    (hs : gf.Satisfies st) (hfresh : varFreshInFacts v gf = true) :
    gf.Satisfies (st.setVar v val) := by
  unfold varFreshInFacts at hfresh
  simp only [Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at hfresh
  rcases hfresh with ⟨⟨⟨⟨haff, hlen⟩, hlo⟩, hhi⟩, hlt⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro f hf
    have hne := haff f hf
    unfold AffAlias.holds
    rw [RuntimeState.setVar_other st hne.1, RuntimeState.setVar_other st hne.2]
    exact hs.affs_ok f hf
  · intro f hf
    have hne := hlen f hf
    unfold LenAlias.holds
    rw [RuntimeState.setVar_other st hne]
    exact hs.lenAliases_ok f hf
  · intro f hf
    have hne := hlo f hf
    unfold LoFact.holds
    rw [RuntimeState.setVar_other st hne]
    exact hs.los_ok f hf
  · intro f hf
    have hne := hhi f hf
    unfold HiFact.holds
    rw [RuntimeState.setVar_other st hne]
    exact hs.his_ok f hf
  · intro f hf
    exact hs.minLens_ok f hf
  · intro f hf
    have hne := hlt f hf
    unfold LtMarginFact.holds
    rw [RuntimeState.setVar_other st hne]
    exact hs.ltMargins_ok f hf
  · intro f hf
    exact hs.lenEqs_ok f hf

/-! ## 4. S67 `for i in lo..<hi` / `lo..=hi` Linear Bounds & Length-Alias Propagation -/

/-- Specification of a `for iterVar in loExpr ..< hiExpr` (or `..=`) loop header. -/
structure ForRangeSpec where
  iterVar : VarId
  loExpr : LenExpr
  hiExpr : LenExpr
  isInclusive : Bool
  deriving DecidableEq, Repr

/-- Concrete runtime range invariant holding on every iteration of `spec`. -/
def ForRangeSpec.inRange (st0 : RuntimeState) (spec : ForRangeSpec) (iterVal : Int) : Prop :=
  evalLenExpr st0 spec.loExpr ≤ iterVal ∧
  (if spec.isInclusive then iterVal ≤ evalLenExpr st0 spec.hiExpr
   else iterVal < evalLenExpr st0 spec.hiExpr)

/-- Resolves a `LenExpr` into `(path, dim, totalOff)` via direct `.len`/`.byte_len`
    or a recorded `LenAlias` (mirrors `for_len_off` in `lower_for_s53.zed`). -/
def resolveLenAlias (gf : GuardFactTable) (e : LenExpr) : Option (CollPath × LengthDim × Int) :=
  match e with
  | .constInt _ => none
  | .collLenOff p d off => some (p, d, off)
  | .varOff v off =>
    match lookupLenAlias gf v with
    | some (p, d, laOff) => some (p, d, laOff + off)
    | none => none

theorem resolveLenAlias_sound {gf : GuardFactTable} {st : RuntimeState} {e : LenExpr}
    {p : CollPath} {d : LengthDim} {off : Int}
    (hs : gf.Satisfies st) (hr : resolveLenAlias gf e = some (p, d, off)) :
    evalLenExpr st e = Int.ofNat (st.collLen p d) + off := by
  cases e with
  | constInt _ => simp [resolveLenAlias] at hr
  | collLenOff p' d' off' =>
    simp [resolveLenAlias] at hr
    rcases hr with ⟨rfl, rfl, rfl⟩
    simp [evalLenExpr]
  | varOff v off' =>
    simp only [resolveLenAlias] at hr
    cases hl : lookupLenAlias gf v with
    | none => simp [hl] at hr
    | some triple =>
      rcases triple with ⟨p', d', laOff⟩
      simp [hl] at hr
      rcases hr with ⟨rfl, rfl, rfl⟩
      have hv := lookupLenAlias_sound hs hl
      simp only [evalLenExpr, hv]
      omega

/-- Infers a sound inclusive lower bound for `lo` (mirrors `infer_for_lo_bound`). -/
def inferLoBound (gf : GuardFactTable) (lo : LenExpr) : Option Int :=
  match lo with
  | .constInt k => some k
  | .varOff v off =>
    match lookupLo gf v with
    | some lv => some (lv + off)
    | none => none
  | .collLenOff p d off => some (effectiveMinLen gf p d + off)

theorem inferLoBound_sound {gf : GuardFactTable} {st : RuntimeState} {lo : LenExpr} {lb : Int}
    (hwf : st.wf) (hs : gf.Satisfies st) (hi : inferLoBound gf lo = some lb) :
    lb ≤ evalLenExpr st lo := by
  cases lo with
  | constInt k =>
    simp [inferLoBound] at hi
    simp [evalLenExpr, ← hi]
  | varOff v off =>
    simp only [inferLoBound] at hi
    cases hl : lookupLo gf v with
    | none => simp [hl] at hi
    | some lv =>
      simp [hl] at hi
      have hlv := lookupLo_sound hs hl
      simp only [evalLenExpr]
      omega
  | collLenOff p d off =>
    simp [inferLoBound] at hi
    have hml := effectiveMinLen_sound hwf hs p d
    simp only [evalLenExpr]
    omega

/-- Infers a sound inclusive upper bound for `hi` (constants, bounded vars,
    and constant arrays). -/
def inferHiBound (gf : GuardFactTable) (hi : LenExpr) : Option Int :=
  match hi with
  | .constInt k => some k
  | .varOff v off =>
    match lookupHi gf v with
    | some hv => some (hv + off)
    | none => none
  | .collLenOff p d off =>
    match p.staticElemLen d with
    | some k => some (Int.ofNat k + off)
    | none => none

theorem inferHiBound_sound {gf : GuardFactTable} {st : RuntimeState} {hi : LenExpr} {hb : Int}
    (hwf : st.wf) (hs : gf.Satisfies st) (hh : inferHiBound gf hi = some hb) :
    evalLenExpr st hi ≤ hb := by
  cases hi with
  | constInt k =>
    simp [inferHiBound] at hh
    simp [evalLenExpr, ← hh]
  | varOff v off =>
    simp only [inferHiBound] at hh
    cases hl : lookupHi gf v with
    | none => simp [hl] at hh
    | some hv =>
      simp [hl] at hh
      have hhv := lookupHi_sound hs hl
      simp only [evalLenExpr]
      omega
  | collLenOff p d off =>
    cases p with
    | var _ => simp [inferHiBound, CollPath.staticElemLen] at hh
    | field _ _ => simp [inferHiBound, CollPath.staticElemLen] at hh
    | nestedField _ _ _ => simp [inferHiBound, CollPath.staticElemLen] at hh
    | constArr cid k =>
      cases d with
      | byteLen => simp [inferHiBound, CollPath.staticElemLen] at hh
      | elemLen =>
        simp [inferHiBound, CollPath.staticElemLen] at hh
        have hk := hwf cid k
        simp only [evalLenExpr, hk, ← hh]
        exact Int.le_refl _

/-- Transitive `ltMargin` propagation from `hiVar` to `iterVar` across all
    margins in `gf0.ltMargins` (mirrors `propagate_hi_lt_map` in `lower_for_s53.zed`). -/
def propagateHiLtMargins (srcMargins : List LtMarginFact) (gf : GuardFactTable)
    (hiVar : VarId) (hiOff : Int) (iterVar : VarId) (isInc : Bool) : GuardFactTable :=
  match srcMargins with
  | [] => gf
  | f :: rest =>
    let gf' :=
      if f.var = hiVar then
        let newMargin := f.margin - hiOff + (if isInc then 0 else 1)
        recordLtMargin gf f.path f.dim iterVar newMargin
      else gf
    propagateHiLtMargins rest gf' hiVar hiOff iterVar isInc

theorem propagateHiLtMargins_sound {st : RuntimeState}
    (srcMargins : List LtMarginFact) (gf : GuardFactTable)
    (hiVar iterVar : VarId) (hiOff : Int) (isInc : Bool)
    (hsrc : ∀ f ∈ srcMargins, f.holds st)
    (hgf : gf.Satisfies st)
    (hbound : if isInc then st.varVal iterVar ≤ st.varVal hiVar + hiOff
              else st.varVal iterVar < st.varVal hiVar + hiOff) :
    (propagateHiLtMargins srcMargins gf hiVar hiOff iterVar isInc).Satisfies st := by
  induction srcMargins generalizing gf with
  | nil => exact hgf
  | cons f rest ih =>
    simp only [propagateHiLtMargins]
    apply ih _ (fun g hg => hsrc g (List.mem_cons_of_mem f hg))
    by_cases heq : f.var = hiVar
    · simp only [heq, ↓reduceIte]
      apply recordLtMargin_satisfies hgf
      have hf := hsrc f List.mem_cons_self
      unfold LtMarginFact.holds at hf
      rw [heq] at hf
      cases isInc <;> simp [Int.ofNat_eq_natCast] at hf hbound ⊢ <;> omega
    · simp only [heq, ↓reduceIte]
      exact hgf

/-- Main S67 `for i in lo..<hi` / `lo..=hi` fact propagation pass
    (mirrors `attach_for_range_guard_facts` in `zed/selfhost/stage1_driver/lower_for_s53.zed`). -/
def addForRangeFacts (gf0 : GuardFactTable) (spec : ForRangeSpec) : GuardFactTable :=
  let g1 := match inferLoBound gf0 spec.loExpr with
    | some loV => recordLo gf0 spec.iterVar loV
    | none => gf0
  let g2 := match inferHiBound gf0 spec.hiExpr with
    | some hiV =>
      let maxI := if spec.isInclusive then hiV else hiV - 1
      recordHi g1 spec.iterVar maxI
    | none => g1
  let g3 := match resolveLenAlias gf0 spec.hiExpr with
    | some (p, d, loff) =>
      let m := -loff - (if spec.isInclusive then 1 else 0)
      recordLtMargin g2 p d spec.iterVar m
    | none => g2
  match spec.hiExpr with
  | .varOff hiVar hiOff =>
    propagateHiLtMargins gf0.ltMargins g3 hiVar hiOff spec.iterVar spec.isInclusive
  | _ => g3

/-- Soundness of `addForRangeFacts`: for any well-formed state `st0` satisfying
    `gf0`, fresh SSA loop variable `spec.iterVar`, and iteration value `iterVal`
    inside `spec`, the updated table `addForRangeFacts gf0 spec` is satisfied by
    `st0.setVar spec.iterVar iterVal`. -/
theorem addForRangeFacts_sound {gf0 : GuardFactTable} {st0 : RuntimeState}
    {spec : ForRangeSpec} {iterVal : Int}
    (hwf : st0.wf)
    (hs0 : gf0.Satisfies st0)
    (hfresh : varFreshInFacts spec.iterVar gf0 = true)
    (hhiNotIter : match spec.hiExpr with
      | .varOff hiVar _ => hiVar ≠ spec.iterVar
      | _ => True)
    (hrange : spec.inRange st0 iterVal) :
    (addForRangeFacts gf0 spec).Satisfies (st0.setVar spec.iterVar iterVal) := by
  let st := st0.setVar spec.iterVar iterVal
  have hst0 : gf0.Satisfies st := setVar_preserves_satisfies iterVal hs0 hfresh
  have hval : st.varVal spec.iterVar = iterVal := RuntimeState.setVar_same st0 spec.iterVar iterVal
  unfold addForRangeFacts
  -- Step 1: lower bound
  have hg1 : (match inferLoBound gf0 spec.loExpr with
      | some loV => recordLo gf0 spec.iterVar loV
      | none => gf0).Satisfies st := by
    cases hlo : inferLoBound gf0 spec.loExpr with
    | none => exact hst0
    | some loV =>
      apply recordLo_satisfies hst0
      have hlb := inferLoBound_sound hwf hs0 hlo
      have hlo_r := hrange.1
      rw [hval]
      omega
  -- Step 2: upper bound
  let g1 := match inferLoBound gf0 spec.loExpr with
    | some loV => recordLo gf0 spec.iterVar loV
    | none => gf0
  have hg2 : (match inferHiBound gf0 spec.hiExpr with
      | some hiV => recordHi g1 spec.iterVar (if spec.isInclusive then hiV else hiV - 1)
      | none => g1).Satisfies st := by
    cases hhi : inferHiBound gf0 spec.hiExpr with
    | none => exact hg1
    | some hiV =>
      apply recordHi_satisfies hg1
      have hhb := inferHiBound_sound hwf hs0 hhi
      have hhi_r := hrange.2
      rw [hval]
      cases hinc : spec.isInclusive <;> simp [hinc] at hhi_r ⊢ <;> omega
  -- Step 3: length-alias ltMargin
  let g2 := match inferHiBound gf0 spec.hiExpr with
    | some hiV => recordHi g1 spec.iterVar (if spec.isInclusive then hiV else hiV - 1)
    | none => g1
  have hg3 : (match resolveLenAlias gf0 spec.hiExpr with
      | some (p, d, loff) =>
        recordLtMargin g2 p d spec.iterVar (-loff - (if spec.isInclusive then 1 else 0))
      | none => g2).Satisfies st := by
    cases hla : resolveLenAlias gf0 spec.hiExpr with
    | none => exact hg2
    | some triple =>
      rcases triple with ⟨p, d, loff⟩
      apply recordLtMargin_satisfies hg2
      have hlen := resolveLenAlias_sound hs0 hla
      have hhi_r := hrange.2
      rw [hval]
      change iterVal + (-loff - (if spec.isInclusive then 1 else 0)) < Int.ofNat (st0.collLen p d)
      cases hinc : spec.isInclusive <;> simp [hinc, Int.ofNat_eq_natCast] at hhi_r hlen ⊢ <;> omega
  -- Step 4: transitive hiVar ltMargin propagation
  let g3 := match resolveLenAlias gf0 spec.hiExpr with
    | some (p, d, loff) =>
      recordLtMargin g2 p d spec.iterVar (-loff - (if spec.isInclusive then 1 else 0))
    | none => g2
  change (match spec.hiExpr with
    | .varOff hiVar hiOff =>
      propagateHiLtMargins gf0.ltMargins g3 hiVar hiOff spec.iterVar spec.isInclusive
    | _ => g3).Satisfies st
  cases hspec : spec.hiExpr with
  | constInt _ => exact hg3
  | collLenOff _ _ _ => exact hg3
  | varOff hiVar hiOff =>
    rw [hspec] at hhiNotIter
    apply propagateHiLtMargins_sound gf0.ltMargins g3 hiVar spec.iterVar hiOff spec.isInclusive
      hst0.ltMargins_ok hg3
    have hhi_r := hrange.2
    rw [hspec] at hhi_r
    simp only [evalLenExpr] at hhi_r
    rw [hval, RuntimeState.setVar_other st0 hhiNotIter]
    exact hhi_r

/-! ## 5. Nested `if` Guard Refinement & Polarity-Safe Branch Propagation -/

/-- Guard condition AST supporting comparisons against constants, lengths,
    length aliases, minimum lengths, collection length equalities, conjunctions,
    and logical negation (for `else` branches). -/
inductive GuardCond where
  | ltVarConst (v : VarId) (off : Int) (k : Int)
  | leVarConst (v : VarId) (off : Int) (k : Int)
  | gtVarConst (v : VarId) (off : Int) (k : Int)
  | geVarConst (v : VarId) (off : Int) (k : Int)
  | ltVarLen (v : VarId) (off : Int) (rhs : LenExpr)
  | leVarLen (v : VarId) (off : Int) (rhs : LenExpr)
  | geCollLen (p : CollPath) (d : LengthDim) (k : Int)
  | eqCollLen (p1 p2 : CollPath) (d : LengthDim)
  | andCond (c1 c2 : GuardCond)
  | notCond (c : GuardCond)
  deriving DecidableEq, Repr

/-- Concrete boolean evaluation of a `GuardCond` in `RuntimeState`. -/
def evalCond (st : RuntimeState) : GuardCond → Bool
  | .ltVarConst v off k => decide (st.varVal v + off < k)
  | .leVarConst v off k => decide (st.varVal v + off ≤ k)
  | .gtVarConst v off k => decide (st.varVal v + off > k)
  | .geVarConst v off k => decide (st.varVal v + off ≥ k)
  | .ltVarLen v off rhs => decide (st.varVal v + off < evalLenExpr st rhs)
  | .leVarLen v off rhs => decide (st.varVal v + off ≤ evalLenExpr st rhs)
  | .geCollLen p d k => decide (Int.ofNat (st.collLen p d) ≥ k)
  | .eqCollLen p1 p2 d => decide (st.collLen p1 d = st.collLen p2 d)
  | .andCond c1 c2 => evalCond st c1 && evalCond st c2
  | .notCond c => !(evalCond st c)

/-- Refines `gf` under `evalCond st c = pol` (where `pol = true` is the `then`
    branch and `pol = false` is the `else` branch). Negated conjunctions
    `!(c1 && c2)` are fail-closed (no unsound branch facts added). -/
def refineFactsForCond (gf : GuardFactTable) (c : GuardCond) (pol : Bool) : GuardFactTable :=
  match c, pol with
  | .ltVarConst v off k, true => recordHi gf v (k - off - 1)
  | .ltVarConst v off k, false => recordLo gf v (k - off)
  | .leVarConst v off k, true => recordHi gf v (k - off)
  | .leVarConst v off k, false => recordLo gf v (k - off + 1)
  | .gtVarConst v off k, true => recordLo gf v (k - off + 1)
  | .gtVarConst v off k, false => recordHi gf v (k - off)
  | .geVarConst v off k, true => recordLo gf v (k - off)
  | .geVarConst v off k, false => recordHi gf v (k - off - 1)
  | .ltVarLen v off rhs, true =>
    let g1 := match resolveLenAlias gf rhs with
      | some (p, d, loff) => recordLtMargin gf p d v (off - loff)
      | none => gf
    match inferHiBound gf rhs with
    | some hb => recordHi g1 v (hb - off - 1)
    | none => g1
  | .ltVarLen v off rhs, false =>
    match inferLoBound gf rhs with
    | some lb => recordLo gf v (lb - off)
    | none => gf
  | .leVarLen v off rhs, true =>
    let g1 := match resolveLenAlias gf rhs with
      | some (p, d, loff) => recordLtMargin gf p d v (off - loff - 1)
      | none => gf
    match inferHiBound gf rhs with
    | some hb => recordHi g1 v (hb - off)
    | none => g1
  | .leVarLen v off rhs, false =>
    match inferLoBound gf rhs with
    | some lb => recordLo gf v (lb - off + 1)
    | none => gf
  | .geCollLen p d k, true => recordMinLen gf p d k
  | .geCollLen _ _ _, false => gf
  | .eqCollLen p1 p2 d, true => recordLenEq gf p1 p2 d
  | .eqCollLen _ _ _, false => gf
  | .andCond c1 c2, true =>
    let g1 := refineFactsForCond gf c1 true
    refineFactsForCond g1 c2 true
  | .andCond _ _, false => gf
  | .notCond c', pol => refineFactsForCond gf c' (!pol)

/-- Soundness of nested `if` guard refinement across both `then` (`pol = true`)
    and `else` (`pol = false`) branches. -/
theorem refineFactsForCond_sound {gf : GuardFactTable} {st : RuntimeState}
    {c : GuardCond} {pol : Bool}
    (hwf : st.wf) (hs : gf.Satisfies st) (hc : evalCond st c = pol) :
    (refineFactsForCond gf c pol).Satisfies st := by
  induction c generalizing gf pol with
  | ltVarConst v off k =>
    cases pol <;> simp [evalCond, refineFactsForCond] at hc ⊢
    · exact recordLo_satisfies hs (by omega)
    · exact recordHi_satisfies hs (by omega)
  | leVarConst v off k =>
    cases pol <;> simp [evalCond, refineFactsForCond] at hc ⊢
    · exact recordLo_satisfies hs (by omega)
    · exact recordHi_satisfies hs (by omega)
  | gtVarConst v off k =>
    cases pol <;> simp [evalCond, refineFactsForCond] at hc ⊢
    · exact recordHi_satisfies hs (by omega)
    · exact recordLo_satisfies hs (by omega)
  | geVarConst v off k =>
    cases pol <;> simp [evalCond, refineFactsForCond] at hc ⊢
    · exact recordHi_satisfies hs (by omega)
    · exact recordLo_satisfies hs (by omega)
  | ltVarLen v off rhs =>
    cases pol
    · simp only [evalCond, decide_eq_false_iff_not, Int.not_lt] at hc
      simp only [refineFactsForCond]
      cases hlo : inferLoBound gf rhs with
      | none => exact hs
      | some lb =>
        apply recordLo_satisfies hs
        have hlb := inferLoBound_sound hwf hs hlo
        omega
    · simp only [evalCond, decide_eq_true_eq] at hc
      simp only [refineFactsForCond]
      have hg1 : (match resolveLenAlias gf rhs with
          | some (p, d, loff) => recordLtMargin gf p d v (off - loff)
          | none => gf).Satisfies st := by
        cases hla : resolveLenAlias gf rhs with
        | none => exact hs
        | some triple =>
          rcases triple with ⟨p, d, loff⟩
          apply recordLtMargin_satisfies hs
          have hlen := resolveLenAlias_sound hs hla
          omega
      let g1 := match resolveLenAlias gf rhs with
        | some (p, d, loff) => recordLtMargin gf p d v (off - loff)
        | none => gf
      cases hhi : inferHiBound gf rhs with
      | none => exact hg1
      | some hb =>
        apply recordHi_satisfies hg1
        have hhb := inferHiBound_sound hwf hs hhi
        omega
  | leVarLen v off rhs =>
    cases pol
    · simp only [evalCond, decide_eq_false_iff_not, Int.not_le] at hc
      simp only [refineFactsForCond]
      cases hlo : inferLoBound gf rhs with
      | none => exact hs
      | some lb =>
        apply recordLo_satisfies hs
        have hlb := inferLoBound_sound hwf hs hlo
        omega
    · simp only [evalCond, decide_eq_true_eq] at hc
      simp only [refineFactsForCond]
      have hg1 : (match resolveLenAlias gf rhs with
          | some (p, d, loff) => recordLtMargin gf p d v (off - loff - 1)
          | none => gf).Satisfies st := by
        cases hla : resolveLenAlias gf rhs with
        | none => exact hs
        | some triple =>
          rcases triple with ⟨p, d, loff⟩
          apply recordLtMargin_satisfies hs
          have hlen := resolveLenAlias_sound hs hla
          omega
      let g1 := match resolveLenAlias gf rhs with
        | some (p, d, loff) => recordLtMargin gf p d v (off - loff - 1)
        | none => gf
      cases hhi : inferHiBound gf rhs with
      | none => exact hg1
      | some hb =>
        apply recordHi_satisfies hg1
        have hhb := inferHiBound_sound hwf hs hhi
        omega
  | geCollLen p d k =>
    cases pol <;> simp [evalCond, refineFactsForCond] at hc ⊢
    · exact hs
    · exact recordMinLen_satisfies hs (by omega)
  | eqCollLen p1 p2 d =>
    cases pol <;> simp [evalCond, refineFactsForCond] at hc ⊢
    · exact hs
    · exact recordLenEq_satisfies hs hc
  | andCond c1 c2 ih1 ih2 =>
    cases pol
    · simp only [refineFactsForCond]
      exact hs
    · simp only [evalCond, Bool.and_eq_true] at hc
      simp only [refineFactsForCond]
      exact ih2 (ih1 hs hc.1) hc.2
  | notCond c' ih =>
    simp only [evalCond] at hc
    simp only [refineFactsForCond]
    apply ih hs
    cases hce : evalCond st c' <;> cases pol <;> simp [hce] at hc ⊢

/-! ## 6. S67 Bounds Checker & S53 Fail-Closed Rejection Gate -/

/-- Resolves an index expression into `(baseVar, totalOff)` by peeling constant
    offsets and following a 1-hop `AffAlias` (mirrors `extract_aff` + `resolve_aff`). -/
def resolveIdxAff (gf : GuardFactTable) (e : IdxExpr) : Option (VarId × Int) :=
  match peelIdxOffset e with
  | none => none
  | some (v, off) =>
    match lookupAff gf v with
    | some (base, aoff) => some (base, aoff + off)
    | none => some (v, off)

theorem resolveIdxAff_sound {gf : GuardFactTable} {st : RuntimeState}
    {e : IdxExpr} {base : VarId} {off : Int}
    (hs : gf.Satisfies st) (hr : resolveIdxAff gf e = some (base, off)) :
    evalIdx st e = st.varVal base + off := by
  unfold resolveIdxAff at hr
  cases hp : peelIdxOffset e with
  | none => simp [hp] at hr
  | some pair =>
    rcases pair with ⟨v, off0⟩
    simp only [hp] at hr
    have he := peelIdxOffset_sound st e v off0 hp
    cases ha : lookupAff gf v with
    | none =>
      simp [ha] at hr
      rcases hr with ⟨rfl, rfl⟩
      exact he
    | some ap =>
      rcases ap with ⟨b, aoff⟩
      simp [ha] at hr
      rcases hr with ⟨rfl, rfl⟩
      have hva := lookupAff_sound hs ha
      omega

/-- S67 static total-index discharge predicate (mirrors `is_arr_idx_core` and
    `is_method_idx_guarded` in `zed/selfhost/stage1_driver/lower_guard_facts.zed`).

    Returns `true` iff one of four sound proof paths establishes `0 ≤ idx < len`:
    1. Constant index `k` with `0 ≤ k < effectiveMinLen gf p d`.
    2. Length-relative index `p.len + ixOff` with `ixOff < 0` and `-ixOff ≤ effectiveMinLen gf p d`.
    3. Affine index `base + off` with `0 ≤ lo(base) + off` AND `hi(base) + off < effectiveMinLen gf p d`.
    4. Affine index `base + off` with `0 ≤ lo(base) + off` AND `ltMarginGuarded gf p d base off`. -/
def isAccessProvenTotal (gf : GuardFactTable) (op : AccessOp) : Bool :=
  let p := op.targetPath
  let d := op.targetDim
  let ix := op.indexExpr
  let minL := effectiveMinLen gf p d
  let constOk := match evalConstIdx ix with
    | some k => decide (0 ≤ k ∧ k < minL)
    | none => false
  let lenSubOk := match peelIdxLenOffset ix with
    | some (p', d', ixOff) =>
      decide (p' = p ∧ d' = d ∧ ixOff < 0 ∧ -ixOff ≤ minL)
    | none => false
  let affOk := match resolveIdxAff gf ix with
    | none => false
    | some (base, off) =>
      match lookupLo gf base with
      | none => false
      | some lv =>
        if !(decide (0 ≤ lv + off)) then false
        else
          let hiOk := match lookupHi gf base with
            | some hv => decide (hv + off < minL)
            | none => false
          hiOk || ltMarginGuarded gf p d base off
  constOk || lenSubOk || affOk

/-- Main S67 Bounds-Check Soundness Theorem:
    Whenever `isAccessProvenTotal gf op = true` in a well-formed state `st`
    satisfying `gf`, the access is guaranteed in-bounds (`0 ≤ idx < len`). -/
theorem isAccessProvenTotal_sound {gf : GuardFactTable} {st : RuntimeState} {op : AccessOp}
    (hwf : st.wf) (hs : gf.Satisfies st) (htot : isAccessProvenTotal gf op = true) :
    accessInBounds st op := by
  unfold isAccessProvenTotal at htot
  simp only [Bool.or_eq_true] at htot
  have hml := effectiveMinLen_sound hwf hs op.targetPath op.targetDim
  rcases htot with (hconst | hlenSub) | haff
  · -- Path 1: Constant index
    cases hc : evalConstIdx op.indexExpr with
    | none => simp [hc] at hconst
    | some k =>
      simp only [hc, decide_eq_true_eq] at hconst
      have hev := evalConstIdx_sound st op.indexExpr k hc
      unfold accessInBounds
      rw [hev]
      omega
  · -- Path 2: Length-relative index `p.len + ixOff`
    cases hp : peelIdxLenOffset op.indexExpr with
    | none => simp [hp] at hlenSub
    | some triple =>
      rcases triple with ⟨p', d', ixOff⟩
      simp only [hp, decide_eq_true_eq] at hlenSub
      rcases hlenSub with ⟨rfl, rfl, hneg, hge⟩
      have hev := peelIdxLenOffset_sound st op.indexExpr op.targetPath op.targetDim ixOff hp
      unfold accessInBounds
      rw [hev]
      omega
  · -- Path 3 & 4: Affine index `base + off`
    cases hr : resolveIdxAff gf op.indexExpr with
    | none => simp [hr] at haff
    | some pair =>
      rcases pair with ⟨base, off⟩
      simp only [hr] at haff
      have hev := resolveIdxAff_sound hs hr
      cases hlo : lookupLo gf base with
      | none => simp [hlo] at haff
      | some lv =>
        simp only [hlo] at haff
        have hlv := lookupLo_sound hs hlo
        by_cases hge0 : 0 ≤ lv + off
        · simp only [hge0, decide_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte,
            Bool.or_eq_true] at haff
          unfold accessInBounds
          rw [hev]
          rcases haff with hhiOk | hltOk
          · cases hhi : lookupHi gf base with
            | none => simp [hhi] at hhiOk
            | some hv =>
              simp only [hhi, decide_eq_true_eq] at hhiOk
              have hhv := lookupHi_sound hs hhi
              omega
          · have hlt := ltMarginGuarded_sound hs hltOk
            omega
        · simp [hge0] at haff

/-- S53 compile-time gate decision for an access site (mirrors
    `unwrap_total_index_arg` in `zed/selfhost/stage1_driver/lower_display_s53.zed`). -/
inductive S53Decision where
  | totalElided
  | checkedWithHandler
  | rejectedUnhandledOob
  deriving DecidableEq, Repr

/-- S53 fail-closed compile-time access validator. -/
def s53CheckAccess (gf : GuardFactTable) (op : AccessOp) (hasElseHandler : Bool) : S53Decision :=
  if isAccessProvenTotal gf op then .totalElided
  else if hasElseHandler then .checkedWithHandler
  else .rejectedUnhandledOob

/-- S53 Total-Elision Soundness: any access accepted as `.totalElided` evaluates
    to `.ok` (never traps with `#outOfBounds`). -/
theorem s53CheckAccess_total_never_traps {gf : GuardFactTable} {st : RuntimeState}
    {op : AccessOp} {hasElse : Bool}
    (hwf : st.wf) (hs : gf.Satisfies st)
    (hdec : s53CheckAccess gf op hasElse = .totalElided) :
    evalAccessChecked st op = .ok := by
  unfold s53CheckAccess at hdec
  cases ht : isAccessProvenTotal gf op with
  | false =>
    simp [ht] at hdec
    cases hasElse <;> simp at hdec
  | true =>
    exact (evalAccessChecked_ok_iff st op).mpr (isAccessProvenTotal_sound hwf hs ht)

/-- S53 Fail-Closed Rejection Preservation: any access NOT proven total by S67
    and lacking an explicit `else` handler is strictly rejected at compile time. -/
theorem s53CheckAccess_unguarded_rejected {gf : GuardFactTable} {op : AccessOp}
    (hnot : isAccessProvenTotal gf op = false) :
    s53CheckAccess gf op false = .rejectedUnhandledOob := by
  simp [s53CheckAccess, hnot]

/-! ## 7. Compositional Statement-Level Soundness (`Stmt` & `checkStmtS67`) -/

/-- Mini-AST representing Zed statement sequences combining length-alias bindings,
    affine bindings, `for i in lo..<hi` / `lo..=hi` loops, nested `if` guards,
    and indexed collection accesses. -/
inductive Stmt where
  | skip
  | letLenAlias (v : VarId) (p : CollPath) (d : LengthDim) (off : Int) (body : Stmt)
  | letAffAlias (v : VarId) (base : VarId) (off : Int) (body : Stmt)
  | forRange (spec : ForRangeSpec) (body : Stmt)
  | ifGuard (cond : GuardCond) (thenBody : Stmt) (elseBody : Stmt)
  | access (op : AccessOp) (hasElse : Bool)
  | seq (s1 s2 : Stmt)
  deriving DecidableEq, Repr

/-- Decidable freshness check that `v` does not match `hiVar` in `spec.hiExpr`. -/
def hiExprDisjoint (spec : ForRangeSpec) : Bool :=
  match spec.hiExpr with
  | .varOff hiVar _ => decide (hiVar ≠ spec.iterVar)
  | _ => true

/-- S67 + S53 static checker over `Stmt`. Returns `true` iff every unguarded
    access in `s` is proven total and SSA freshness holds at every binder. -/
def checkStmtS67 (gf : GuardFactTable) : Stmt → Bool
  | .skip => true
  | .letLenAlias v p d off body =>
    varFreshInFacts v gf &&
    checkStmtS67 (recordLenAlias gf v p d off) body
  | .letAffAlias v base off body =>
    varFreshInFacts v gf &&
    decide (base ≠ v) &&
    checkStmtS67 (recordAff gf v base off) body
  | .forRange spec body =>
    varFreshInFacts spec.iterVar gf &&
    hiExprDisjoint spec &&
    checkStmtS67 (addForRangeFacts gf spec) body
  | .ifGuard cond thenBody elseBody =>
    checkStmtS67 (refineFactsForCond gf cond true) thenBody &&
    checkStmtS67 (refineFactsForCond gf cond false) elseBody
  | .access op hasElse =>
    match s53CheckAccess gf op hasElse with
    | .rejectedUnhandledOob => false
    | _ => true
  | .seq s1 s2 =>
    checkStmtS67 gf s1 && checkStmtS67 gf s2

/-- Concrete dynamic safety judgment: every unguarded (`hasElse = false`) access
    executed when running `s` from `st` succeeds without trapping (`evalAccessChecked = .ok`). -/
def stmtAllUnguardedSafe : RuntimeState → Stmt → Prop
  | _, .skip => True
  | st, .letLenAlias v p d off body =>
    stmtAllUnguardedSafe (st.setVar v (Int.ofNat (st.collLen p d) + off)) body
  | st, .letAffAlias v base off body =>
    stmtAllUnguardedSafe (st.setVar v (st.varVal base + off)) body
  | st, .forRange spec body =>
    ∀ iterVal : Int, spec.inRange st iterVal →
      stmtAllUnguardedSafe (st.setVar spec.iterVar iterVal) body
  | st, .ifGuard cond thenBody elseBody =>
    if evalCond st cond then stmtAllUnguardedSafe st thenBody
    else stmtAllUnguardedSafe st elseBody
  | st, .access op hasElse =>
    hasElse = false → evalAccessChecked st op = .ok
  | st, .seq s1 s2 =>
    stmtAllUnguardedSafe st s1 ∧ stmtAllUnguardedSafe st s2

/-- End-to-End Compositional Soundness Theorem for S67 + S53:
    If `checkStmtS67 gf s = true` and `st` is well-formed and satisfies `gf`,
    then every unguarded collection access executed in `s` (across arbitrary
    nesting of `let`, `for`, `if`, and `seq`) is guaranteed in-bounds and never
    traps with `#outOfBounds`. -/
theorem checkStmtS67_sound {gf : GuardFactTable} {st : RuntimeState} {s : Stmt}
    (hwf : st.wf) (hs : gf.Satisfies st) (hchk : checkStmtS67 gf s = true) :
    stmtAllUnguardedSafe st s := by
  induction s generalizing gf st with
  | skip => trivial
  | letLenAlias v p d off body ih =>
    simp only [checkStmtS67, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hfresh, hbody⟩
    unfold stmtAllUnguardedSafe
    have hwf' := RuntimeState.setVar_wf hwf v (Int.ofNat (st.collLen p d) + off)
    have hs1 := setVar_preserves_satisfies (Int.ofNat (st.collLen p d) + off) hs hfresh
    have hs2 : (recordLenAlias gf v p d off).Satisfies
        (st.setVar v (Int.ofNat (st.collLen p d) + off)) := by
      apply recordLenAlias_satisfies hs1
      rw [RuntimeState.setVar_same]
      rfl
    exact ih hwf' hs2 hbody
  | letAffAlias v base off body ih =>
    simp only [checkStmtS67, Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨hfresh, hne⟩, hbody⟩
    unfold stmtAllUnguardedSafe
    have hwf' := RuntimeState.setVar_wf hwf v (st.varVal base + off)
    have hs1 := setVar_preserves_satisfies (st.varVal base + off) hs hfresh
    have hs2 : (recordAff gf v base off).Satisfies (st.setVar v (st.varVal base + off)) := by
      apply recordAff_satisfies hs1
      rw [RuntimeState.setVar_same, RuntimeState.setVar_other st hne]
    exact ih hwf' hs2 hbody
  | forRange spec body ih =>
    simp only [checkStmtS67, Bool.and_eq_true] at hchk
    rcases hchk with ⟨⟨hfresh, hdisj⟩, hbody⟩
    intro iterVal hrange
    have hwf' := RuntimeState.setVar_wf hwf spec.iterVar iterVal
    have hhiNotIter : match spec.hiExpr with
        | .varOff hiVar _ => hiVar ≠ spec.iterVar
        | _ => True := by
      unfold hiExprDisjoint at hdisj
      cases h : spec.hiExpr with
      | constInt _ => trivial
      | collLenOff _ _ _ => trivial
      | varOff hiVar _ =>
        simp [h] at hdisj
        exact hdisj
    have hs' := addForRangeFacts_sound hwf hs hfresh hhiNotIter hrange
    exact ih hwf' hs' hbody
  | ifGuard cond thenBody elseBody ihThen ihElse =>
    simp only [checkStmtS67, Bool.and_eq_true] at hchk
    rcases hchk with ⟨hThen, hElse⟩
    unfold stmtAllUnguardedSafe
    cases hc : evalCond st cond with
    | true =>
      simp only [↓reduceIte]
      exact ihThen hwf (refineFactsForCond_sound hwf hs hc) hThen
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      exact ihElse hwf (refineFactsForCond_sound hwf hs hc) hElse
  | access op hasElse =>
    simp only [checkStmtS67] at hchk
    intro hnoElse
    subst hnoElse
    unfold s53CheckAccess at hchk
    cases ht : isAccessProvenTotal gf op with
    | false => simp [ht] at hchk
    | true =>
      exact (evalAccessChecked_ok_iff st op).mpr (isAccessProvenTotal_sound hwf hs ht)
  | seq s1 s2 ih1 ih2 =>
    simp only [checkStmtS67, Bool.and_eq_true] at hchk
    exact ⟨ih1 hwf hs hchk.1, ih2 hwf hs hchk.2⟩

/-! ## 8. Universal Symbolic S67 Feature Theorems -/

/-- Helper lemma: an affine access with proven lower bound `0 ≤ lo + off` and
    proven `ltMarginGuarded` is discharged by `isAccessProvenTotal`. -/
theorem isAccessProvenTotal_of_ltMargin {gf : GuardFactTable} {op : AccessOp}
    {base : VarId} {off lv : Int}
    (haff : resolveIdxAff gf op.indexExpr = some (base, off))
    (hlo : lookupLo gf base = some lv)
    (hge0 : 0 ≤ lv + off)
    (hlt : ltMarginGuarded gf op.targetPath op.targetDim base off = true) :
    isAccessProvenTotal gf op = true := by
  unfold isAccessProvenTotal
  simp [haff, hlo, hge0, hlt]

/-- Helper lemma: an affine access with proven lower bound `0 ≤ lo + off` and
    upper bound `hi + off < effectiveMinLen` is discharged by `isAccessProvenTotal`. -/
theorem isAccessProvenTotal_of_lo_hi {gf : GuardFactTable} {op : AccessOp}
    {base : VarId} {off lv hv : Int}
    (haff : resolveIdxAff gf op.indexExpr = some (base, off))
    (hlo : lookupLo gf base = some lv)
    (hge0 : 0 ≤ lv + off)
    (hhi : lookupHi gf base = some hv)
    (hlt : hv + off < effectiveMinLen gf op.targetPath op.targetDim) :
    isAccessProvenTotal gf op = true := by
  unfold isAccessProvenTotal
  simp [haff, hlo, hhi, hge0, hlt]

/-- Helper lemma: `lookupLo` sees a head entry matching `v` (returning at least `lo`). -/
theorem lookupLo_go_ge_acc (v : VarId) (fs : List LoFact) (a : Int) :
    ∃ r, lookupLo.go v fs (some a) = some r ∧ a ≤ r := by
  induction fs generalizing a with
  | nil => exact ⟨a, rfl, Int.le_refl a⟩
  | cons f rest ih =>
    simp only [lookupLo.go]
    by_cases h : f.var = v
    · simp only [h, ↓reduceIte]
      by_cases hgt : f.lo > a
      · simp only [hgt, ↓reduceIte]
        rcases ih f.lo with ⟨r, hr, hle⟩
        exact ⟨r, hr, by omega⟩
      · simp only [hgt, ↓reduceIte]
        exact ih a
    · simp only [h, ↓reduceIte]
      exact ih a

theorem lookupLo_cons_self (gf : GuardFactTable) (v : VarId) (lo : Int) :
    ∃ r, lookupLo (recordLo gf v lo) v = some r ∧ lo ≤ r := by
  unfold lookupLo recordLo
  simp only [lookupLo.go, ↓reduceIte]
  exact lookupLo_go_ge_acc v gf.los lo

/-- Helper lemma: `lookupLtMargin` sees a head entry matching `(p, d, v)`. -/
theorem lookupLtMargin_go_ge_acc (p : CollPath) (d : LengthDim) (v : VarId)
    (fs : List LtMarginFact) (a : Int) :
    ∃ m, lookupLtMargin.go p d v fs (some a) = some m ∧ a ≤ m := by
  induction fs generalizing a with
  | nil => exact ⟨a, rfl, Int.le_refl a⟩
  | cons f rest ih =>
    simp only [lookupLtMargin.go]
    by_cases h : f.path = p ∧ f.dim = d ∧ f.var = v
    · simp only [h, and_self, ↓reduceIte]
      by_cases hgt : f.margin > a
      · simp only [hgt, ↓reduceIte]
        rcases ih f.margin with ⟨m, hm, hle⟩
        exact ⟨m, hm, by omega⟩
      · simp only [hgt, ↓reduceIte]
        exact ih a
    · simp only [h, ↓reduceIte]
      exact ih a

theorem lookupLtMargin_cons_self (gf : GuardFactTable) (p : CollPath) (d : LengthDim)
    (v : VarId) (m : Int) :
    ∃ m', lookupLtMargin (recordLtMargin gf p d v m) p d v = some m' ∧ m ≤ m' := by
  unfold lookupLtMargin recordLtMargin
  simp only [lookupLtMargin.go, and_self, ↓reduceIte]
  exact lookupLtMargin_go_ge_acc p d v gf.ltMargins m

theorem ltMarginGuarded_of_lookup {gf : GuardFactTable} {p : CollPath} {d : LengthDim}
    {v : VarId} {off m : Int}
    (hl : lookupLtMargin gf p d v = some m) (hle : off ≤ m) :
    ltMarginGuarded gf p d v off = true := by
  unfold ltMarginGuarded
  rw [hl]
  simp [hle]

/-- Feature 1 (`i - 1` inside `for i in 1..<xs.len`):
    Both `xs[i - 1]` and `xs[i]` are proven total and never trap for every
    well-formed state `st`, every collection path `p`, and every `1 ≤ i < p.len`. -/
theorem s67_for_i_minus_1_from_1_sound (st : RuntimeState) (hwf : st.wf)
    (p : CollPath) (iVar : VarId) :
    let spec : ForRangeSpec :=
      { iterVar := iVar, loExpr := .constInt 1, hiExpr := .collLenOff p .elemLen 0,
        isInclusive := false }
    let prog : Stmt :=
      .forRange spec
        (.seq (.access (.arrIndex p (.addConst (.var iVar) (-1))) false)
              (.access (.arrIndex p (.var iVar)) false))
    checkStmtS67 .empty prog = true ∧ stmtAllUnguardedSafe st prog := by
  intro spec prog
  have hchk : checkStmtS67 .empty prog = true := by
    simp only [prog, spec, checkStmtS67, varFreshInFacts, hiExprDisjoint, addForRangeFacts,
      inferLoBound, inferHiBound, resolveLenAlias, GuardFactTable.empty, List.all_nil,
      Bool.and_true, Bool.true_and]
    cases p.staticElemLen .elemLen with
    | none =>
      simp [recordLo, recordLtMargin, s53CheckAccess, isAccessProvenTotal, evalConstIdx,
        peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
        lookupLo, lookupLo.go, lookupHi, lookupHi.go, ltMarginGuarded, lookupLtMargin,
        lookupLtMargin.go, AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr]
    | some k =>
      simp [recordLo, recordHi, recordLtMargin, s53CheckAccess, isAccessProvenTotal, evalConstIdx,
        peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
        lookupLo, lookupLo.go, lookupHi, lookupHi.go, ltMarginGuarded, lookupLtMargin,
        lookupLtMargin.go, AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr]
  exact ⟨hchk, checkStmtS67_sound hwf (GuardFactTable.empty_satisfies st) hchk⟩

/-- Feature 2 (`i + 1` inside `for i in 0..<(xs.len - 1)`):
    Both `xs[i]` and `xs[i + 1]` are proven total and never trap for every
    well-formed state `st`, every collection path `p`, and every `0 ≤ i < p.len - 1`. -/
theorem s67_for_i_plus_1_to_len_minus_1_sound (st : RuntimeState) (hwf : st.wf)
    (p : CollPath) (iVar : VarId) :
    let spec : ForRangeSpec :=
      { iterVar := iVar, loExpr := .constInt 0, hiExpr := .collLenOff p .elemLen (-1),
        isInclusive := false }
    let prog : Stmt :=
      .forRange spec
        (.seq (.access (.arrIndex p (.var iVar)) false)
              (.access (.arrIndex p (.addConst (.var iVar) 1)) false))
    checkStmtS67 .empty prog = true ∧ stmtAllUnguardedSafe st prog := by
  intro spec prog
  have hchk : checkStmtS67 .empty prog = true := by
    simp only [prog, spec, checkStmtS67, varFreshInFacts, hiExprDisjoint, addForRangeFacts,
      inferLoBound, inferHiBound, resolveLenAlias, GuardFactTable.empty, List.all_nil,
      Bool.and_true, Bool.true_and]
    cases p.staticElemLen .elemLen with
    | none =>
      simp [recordLo, recordLtMargin, s53CheckAccess, isAccessProvenTotal, evalConstIdx,
        peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
        lookupLo, lookupLo.go, lookupHi, lookupHi.go, ltMarginGuarded, lookupLtMargin,
        lookupLtMargin.go, AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr]
    | some k =>
      simp [recordLo, recordHi, recordLtMargin, s53CheckAccess, isAccessProvenTotal, evalConstIdx,
        peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
        lookupLo, lookupLo.go, lookupHi, lookupHi.go, ltMarginGuarded, lookupLtMargin,
        lookupLtMargin.go, AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr]
  exact ⟨hchk, checkStmtS67_sound hwf (GuardFactTable.empty_satisfies st) hchk⟩

/-- Feature 3 (Struct field + length alias `n = st.fld.len; for i in 0..<(n - 1)`):
    Length-alias propagation through a struct field proves `st.fld[i + 1]` total
    for arbitrary `base`, `fld`, and distinct `nVar ≠ iVar`. -/
theorem s67_struct_field_len_alias_i_plus_1_sound (st : RuntimeState) (hwf : st.wf)
    (base : VarId) (fld : FieldId) (nVar iVar : VarId) (hne : nVar ≠ iVar) :
    let p : CollPath := .field base fld
    let spec : ForRangeSpec :=
      { iterVar := iVar, loExpr := .constInt 0, hiExpr := .varOff nVar (-1),
        isInclusive := false }
    let prog : Stmt :=
      .letLenAlias nVar p .elemLen 0
        (.forRange spec (.access (.arrIndex p (.addConst (.var iVar) 1)) false))
    checkStmtS67 .empty prog = true ∧ stmtAllUnguardedSafe st prog := by
  intro p spec prog
  have hchk : checkStmtS67 .empty prog = true := by
    simp [prog, spec, p, checkStmtS67, varFreshInFacts, hiExprDisjoint, addForRangeFacts,
      inferLoBound, inferHiBound, resolveLenAlias, recordLenAlias, recordLo,
      recordLtMargin, propagateHiLtMargins, s53CheckAccess, isAccessProvenTotal,
      evalConstIdx, peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
      lookupLenAlias, lookupLenAlias.go, lookupLo, lookupLo.go, lookupHi, lookupHi.go,
      ltMarginGuarded, lookupLtMargin, lookupLtMargin.go, GuardFactTable.empty,
      AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr, hne]
  exact ⟨hchk, checkStmtS67_sound hwf (GuardFactTable.empty_satisfies st) hchk⟩

/-- Feature 4 (`Bytes` and `byte_at` on both `Bytes` and `Utf8String`):
    - `n = buf.len; for i in 0..<n { buf.byte_at(i) }` is proven total.
    - `m = s.byte_len; for i in 0..<m { s.byte_at(i) }` is proven total. -/
theorem s67_bytes_and_utf8_byte_at_sound (st : RuntimeState) (hwf : st.wf)
    (bufPath strPath : CollPath) (nVar iVar : VarId) (hne : nVar ≠ iVar) :
    let progBytes : Stmt :=
      .letLenAlias nVar bufPath .elemLen 0
        (.forRange
          { iterVar := iVar, loExpr := .constInt 0, hiExpr := .varOff nVar 0,
            isInclusive := false }
          (.access (.byteAtBytes bufPath (.var iVar)) false))
    let progStr : Stmt :=
      .letLenAlias nVar strPath .byteLen 0
        (.forRange
          { iterVar := iVar, loExpr := .constInt 0, hiExpr := .varOff nVar 0,
            isInclusive := false }
          (.access (.byteAtStr strPath (.var iVar)) false))
    (checkStmtS67 .empty progBytes = true ∧ stmtAllUnguardedSafe st progBytes) ∧
    (checkStmtS67 .empty progStr = true ∧ stmtAllUnguardedSafe st progStr) := by
  intro progBytes progStr
  have h1 : checkStmtS67 .empty progBytes = true := by
    simp [progBytes, checkStmtS67, varFreshInFacts, hiExprDisjoint, addForRangeFacts,
      inferLoBound, inferHiBound, resolveLenAlias, recordLenAlias, recordLo,
      recordLtMargin, propagateHiLtMargins, s53CheckAccess, isAccessProvenTotal,
      evalConstIdx, peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
      lookupLenAlias, lookupLenAlias.go, lookupLo, lookupLo.go, lookupHi, lookupHi.go,
      ltMarginGuarded, lookupLtMargin, lookupLtMargin.go, GuardFactTable.empty,
      AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr, hne]
  have h2 : checkStmtS67 .empty progStr = true := by
    simp [progStr, checkStmtS67, varFreshInFacts, hiExprDisjoint, addForRangeFacts,
      inferLoBound, inferHiBound, resolveLenAlias, recordLenAlias, recordLo,
      recordLtMargin, propagateHiLtMargins, s53CheckAccess, isAccessProvenTotal,
      evalConstIdx, peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
      lookupLenAlias, lookupLenAlias.go, lookupLo, lookupLo.go, lookupHi, lookupHi.go,
      ltMarginGuarded, lookupLtMargin, lookupLtMargin.go, GuardFactTable.empty,
      AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr, hne]
  exact ⟨⟨h1, checkStmtS67_sound hwf (GuardFactTable.empty_satisfies st) h1⟩,
         ⟨h2, checkStmtS67_sound hwf (GuardFactTable.empty_satisfies st) h2⟩⟩

/-- Feature 5 (Constant arrays with static length `k`):
    `for i in 1..<k { CONST_ARR[i - 1]; CONST_ARR[i] }` is proven total for
    every constant array `(cid, k)` with `k > 0`. -/
theorem s67_const_array_static_len_sound (st : RuntimeState) (hwf : st.wf)
    (cid : CollId) (k : Nat) (hk : 0 < k) (iVar : VarId) :
    let p : CollPath := .constArr cid k
    let spec : ForRangeSpec :=
      { iterVar := iVar, loExpr := .constInt 1, hiExpr := .constInt (Int.ofNat k),
        isInclusive := false }
    let prog : Stmt :=
      .forRange spec
        (.seq (.access (.arrIndex p (.addConst (.var iVar) (-1))) false)
              (.access (.arrIndex p (.var iVar)) false))
    checkStmtS67 .empty prog = true ∧ stmtAllUnguardedSafe st prog := by
  intro p spec prog
  have hchk : checkStmtS67 .empty prog = true := by
    have hk_int : (k : Int) > 0 := by omega
    have h2 : (k : Int) - 1 + -1 < (k : Int) := by omega
    have h4 : (k : Int) - 1 < (k : Int) := by omega
    simp only [prog, spec, p, checkStmtS67, varFreshInFacts, hiExprDisjoint, addForRangeFacts,
      inferLoBound, inferHiBound, resolveLenAlias, recordLo, recordHi,
      s53CheckAccess, isAccessProvenTotal, evalConstIdx, peelIdxLenOffset, resolveIdxAff,
      peelIdxOffset, lookupAff, lookupAff.go, lookupLo, lookupLo.go, lookupHi, lookupHi.go,
      effectiveMinLen, lookupMinLen, lookupMinLen.go, CollPath.staticElemLen,
      GuardFactTable.empty, AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr,
      List.all_nil, Bool.and_true, Bool.true_and, Bool.false_or, Int.ofNat_eq_natCast,
      hk_int, ↓reduceIte]
    simp [h2, h4]
  exact ⟨hchk, checkStmtS67_sound hwf (GuardFactTable.empty_satisfies st) hchk⟩

/-- Feature 6 (Nested `if` guards inside `for i in 0..<n`):
    With `n = p.len`, inside `for i in 0..<n`:
    - `if i > 0 { p[i - 1] }` is proven total.
    - `if i + 1 < n { p[i + 1] }` is proven total. -/
theorem s67_nested_if_guards_in_for_sound (st : RuntimeState) (hwf : st.wf)
    (p : CollPath) (nVar iVar : VarId) (hne : nVar ≠ iVar) :
    let spec : ForRangeSpec :=
      { iterVar := iVar, loExpr := .constInt 0, hiExpr := .varOff nVar 0,
        isInclusive := false }
    let prog : Stmt :=
      .letLenAlias nVar p .elemLen 0
        (.forRange spec
          (.seq
            (.ifGuard (.gtVarConst iVar 0 0)
              (.access (.arrIndex p (.addConst (.var iVar) (-1))) false)
              .skip)
            (.ifGuard (.ltVarLen iVar 1 (.varOff nVar 0))
              (.access (.arrIndex p (.addConst (.var iVar) 1)) false)
              .skip)))
    checkStmtS67 .empty prog = true ∧ stmtAllUnguardedSafe st prog := by
  intro spec prog
  have hchk : checkStmtS67 .empty prog = true := by
    simp [prog, spec, checkStmtS67, varFreshInFacts, hiExprDisjoint, addForRangeFacts,
      inferLoBound, inferHiBound, resolveLenAlias, recordLenAlias, recordLo,
      recordLtMargin, propagateHiLtMargins, refineFactsForCond, s53CheckAccess,
      isAccessProvenTotal, evalConstIdx, peelIdxLenOffset, resolveIdxAff, peelIdxOffset,
      lookupAff, lookupAff.go, lookupLenAlias, lookupLenAlias.go, lookupLo, lookupLo.go,
      lookupHi, lookupHi.go, ltMarginGuarded, lookupLtMargin, lookupLtMargin.go,
      GuardFactTable.empty, AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr, hne]
  exact ⟨hchk, checkStmtS67_sound hwf (GuardFactTable.empty_satisfies st) hchk⟩

/-- Feature 7 (`lenEq` peer transfer):
    `if a.len == b.len { for i in 0..<a.len { b[i] } }` is proven total for all
    collection paths `a`, `b`. -/
theorem s67_len_eq_peer_transfer_sound (st : RuntimeState) (hwf : st.wf)
    (a b : CollPath) (iVar : VarId) :
    let spec : ForRangeSpec :=
      { iterVar := iVar, loExpr := .constInt 0, hiExpr := .collLenOff a .elemLen 0,
        isInclusive := false }
    let prog : Stmt :=
      .ifGuard (.eqCollLen a b .elemLen)
        (.forRange spec (.access (.arrIndex b (.var iVar)) false))
        .skip
    checkStmtS67 .empty prog = true ∧ stmtAllUnguardedSafe st prog := by
  intro spec prog
  have hchk : checkStmtS67 .empty prog = true := by
    simp only [prog, spec, checkStmtS67, varFreshInFacts, hiExprDisjoint, addForRangeFacts,
      inferLoBound, inferHiBound, resolveLenAlias, refineFactsForCond, recordLenEq,
      GuardFactTable.empty, List.all_nil, Bool.and_true, Bool.true_and]
    cases a.staticElemLen .elemLen with
    | none =>
      by_cases hab : a = b
      · subst hab
        simp [recordLo, recordLtMargin, s53CheckAccess, isAccessProvenTotal, evalConstIdx,
          peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
          lookupLo, lookupLo.go, lookupHi, lookupHi.go, ltMarginGuarded, lookupLtMargin,
          lookupLtMargin.go, AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr]
      · simp [recordLo, recordLtMargin, s53CheckAccess, isAccessProvenTotal, evalConstIdx,
          peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
          lookupLo, lookupLo.go, lookupHi, lookupHi.go, ltMarginGuarded, ltMarginGuarded.goPeers,
          lookupLtMargin, lookupLtMargin.go, AccessOp.targetPath, AccessOp.targetDim,
          AccessOp.indexExpr, hab]
    | some k =>
      by_cases hab : a = b
      · subst hab
        simp [recordLo, recordHi, recordLtMargin, s53CheckAccess, isAccessProvenTotal, evalConstIdx,
          peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
          lookupLo, lookupLo.go, lookupHi, lookupHi.go, ltMarginGuarded, lookupLtMargin,
          lookupLtMargin.go, AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr]
      · simp [recordLo, recordHi, recordLtMargin, s53CheckAccess, isAccessProvenTotal, evalConstIdx,
          peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
          lookupLo, lookupLo.go, lookupHi, lookupHi.go, ltMarginGuarded, ltMarginGuarded.goPeers,
          lookupLtMargin, lookupLtMargin.go, AccessOp.targetPath, AccessOp.targetDim,
          AccessOp.indexExpr, hab]
  exact ⟨hchk, checkStmtS67_sound hwf (GuardFactTable.empty_satisfies st) hchk⟩

/-- Feature 8 (Nested triangular loop transitive `ltMargin` propagation):
    `for i in 0..<p.len { for j in 0..<i { p[j]; p[j + 1] } }` proves BOTH
    `p[j]` and `p[j + 1]` total because `j < i < p.len` implies `j + 1 < p.len`! -/
theorem s67_nested_for_transitive_hi_sound (st : RuntimeState) (hwf : st.wf)
    (p : CollPath) (iVar jVar : VarId) (hne : iVar ≠ jVar) :
    let outerSpec : ForRangeSpec :=
      { iterVar := iVar, loExpr := .constInt 0, hiExpr := .collLenOff p .elemLen 0,
        isInclusive := false }
    let innerSpec : ForRangeSpec :=
      { iterVar := jVar, loExpr := .constInt 0, hiExpr := .varOff iVar 0,
        isInclusive := false }
    let prog : Stmt :=
      .forRange outerSpec
        (.forRange innerSpec
          (.seq (.access (.arrIndex p (.var jVar)) false)
                (.access (.arrIndex p (.addConst (.var jVar) 1)) false)))
    checkStmtS67 .empty prog = true ∧ stmtAllUnguardedSafe st prog := by
  intro outerSpec innerSpec prog
  have hchk : checkStmtS67 .empty prog = true := by
    simp only [prog, outerSpec, innerSpec, checkStmtS67, varFreshInFacts, hiExprDisjoint,
      addForRangeFacts, inferLoBound, inferHiBound, resolveLenAlias, GuardFactTable.empty,
      List.all_nil, Bool.and_true, Bool.true_and]
    cases p.staticElemLen .elemLen with
    | none =>
      simp [recordLo, recordLtMargin, propagateHiLtMargins, s53CheckAccess, isAccessProvenTotal,
        evalConstIdx, peelIdxLenOffset, resolveIdxAff, peelIdxOffset, lookupAff, lookupAff.go,
        lookupLenAlias, lookupLenAlias.go, lookupLo, lookupLo.go, lookupHi, lookupHi.go,
        ltMarginGuarded, lookupLtMargin, lookupLtMargin.go, AccessOp.targetPath,
        AccessOp.targetDim, AccessOp.indexExpr, hne]
    | some k =>
      simp [recordLo, recordHi, recordLtMargin, propagateHiLtMargins, s53CheckAccess,
        isAccessProvenTotal, evalConstIdx, peelIdxLenOffset, resolveIdxAff, peelIdxOffset,
        lookupAff, lookupAff.go, lookupLenAlias, lookupLenAlias.go, lookupLo, lookupLo.go,
        lookupHi, lookupHi.go, ltMarginGuarded, lookupLtMargin, lookupLtMargin.go,
        AccessOp.targetPath, AccessOp.targetDim, AccessOp.indexExpr, hne]
  exact ⟨hchk, checkStmtS67_sound hwf (GuardFactTable.empty_satisfies st) hchk⟩

/-! ## 9. Executable Positive Witnesses & S53 Fail-Closed Negative Counterexamples -/

/-- Sample concrete runtime state for executable `decide` counterexamples:
    - `var 0` (`xs`): elemLen = 3
    - `nestedField 1 0 1` (`st.a.b`): elemLen = 5
    - `nestedField 1 0 2` (`st.a.c`): elemLen = 2
    - `var 2` (`s` UTF-8 string): byteLen = 4, elemLen (chars) = 2
    - `constArr 0 16`: elemLen = 16
    - `varVal 10 = 5`, `varVal 11 = 0`, `varVal 12 = 2`, `varVal 13 = 3`, `varVal 14 = 16`. -/
def sampleState : RuntimeState where
  varVal
    | 10 => 5
    | 11 => 0
    | 12 => 2
    | 13 => 3
    | 14 => 16
    | _ => 0
  collLen
    | .var 0, .elemLen => 3
    | .nestedField 1 0 1, .elemLen => 5
    | .nestedField 1 0 2, .elemLen => 2
    | .var 2, .byteLen => 4
    | .var 2, .elemLen => 2
    | .constArr _ k, .elemLen => k
    | _, _ => 0

theorem sampleState_wf : sampleState.wf := by
  intro cid k
  rfl

/-- Positive Witness 1: `for i in 1..<xs.len` reading `xs[i - 1]` and `xs[i]`,
    plus affine local `j = i - 1; xs[j]`. -/
theorem witness_s67_for_i_minus_1_and_aff_alias :
    let xs : CollPath := .var 0
    let prog : Stmt :=
      .forRange
        { iterVar := 1, loExpr := .constInt 1, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.letAffAlias 2 1 (-1)
          (.seq (.access (.arrIndex xs (.var 2)) false)
                (.access (.arrIndex xs (.addConst (.var 1) (-1))) false)))
    checkStmtS67 .empty prog = true := by
  decide

/-- Positive Witness 2: Nested struct field `pkt.hdr.payload` + `Bytes.byte_at(i + 1)`
    via length alias `n = pkt.hdr.payload.len; for i in 0..<(n - 1)`. -/
theorem witness_s67_nested_struct_bytes_byte_at :
    let payload : CollPath := .nestedField 1 0 1
    let prog : Stmt :=
      .letLenAlias 5 payload .elemLen 0
        (.forRange
          { iterVar := 6, loExpr := .constInt 0, hiExpr := .varOff 5 (-1),
            isInclusive := false }
          (.seq (.access (.byteAtBytes payload (.var 6)) false)
                (.access (.byteAtBytes payload (.addConst (.var 6) 1)) false)))
    checkStmtS67 .empty prog = true := by
  decide

/-- Positive Witness 3: `Utf8String` `byte_len` alias proves `s.byte_at(i)` and
    nested `if i > 0 { s.byte_at(i - 1) }`. -/
theorem witness_s67_utf8_byte_at_nested_if :
    let s : CollPath := .var 2
    let prog : Stmt :=
      .letLenAlias 5 s .byteLen 0
        (.forRange
          { iterVar := 6, loExpr := .constInt 0, hiExpr := .varOff 5 0,
            isInclusive := false }
          (.seq (.access (.byteAtStr s (.var 6)) false)
                (.ifGuard (.gtVarConst 6 0 0)
                  (.access (.byteAtStr s (.addConst (.var 6) (-1))) false)
                  .skip)))
    checkStmtS67 .empty prog = true := by
  decide

/-- Positive Witness 4: Constant array `constArr 0 16` indexed by `for i in 0..<16`
    and `for i in 0..=15` (inclusive upper bound!). -/
theorem witness_s67_const_arr_exclusive_and_inclusive :
    let tab : CollPath := .constArr 0 16
    let prog : Stmt :=
      .seq
        (.forRange
          { iterVar := 1, loExpr := .constInt 0, hiExpr := .constInt 16, isInclusive := false }
          (.access (.arrIndex tab (.var 1)) false))
        (.forRange
          { iterVar := 2, loExpr := .constInt 0, hiExpr := .constInt 15, isInclusive := true }
          (.access (.arrIndex tab (.var 2)) false))
    checkStmtS67 .empty prog = true := by
  decide

/-- Positive Witness 5: Negated `else`-branch guard (`if i < 1 { ... } else { xs[i - 1] }`)
    inside `for i in 0..<xs.len` refines `i ≥ 1` in the `else` branch! -/
theorem witness_s67_else_branch_negated_lt_guard :
    let xs : CollPath := .var 0
    let prog : Stmt :=
      .forRange
        { iterVar := 1, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.ifGuard (.ltVarConst 1 0 1)
          (.access (.arrIndex xs (.var 1)) false)
          (.access (.arrIndex xs (.addConst (.var 1) (-1))) false))
    checkStmtS67 .empty prog = true := by
  decide

/-- Positive Witness 6: Combined conjunction `if i >= 1 && i + 1 < n` inside
    `for i in 0..<n` proves both `xs[i - 1]` and `xs[i + 1]` simultaneously. -/
theorem witness_s67_conjunction_guard_neighbors :
    let xs : CollPath := .var 0
    let prog : Stmt :=
      .letLenAlias 5 xs .elemLen 0
        (.forRange
          { iterVar := 6, loExpr := .constInt 0, hiExpr := .varOff 5 0,
            isInclusive := false }
          (.ifGuard (.andCond (.geVarConst 6 0 1) (.ltVarLen 6 1 (.varOff 5 0)))
            (.seq (.access (.arrIndex xs (.addConst (.var 6) (-1))) false)
                  (.access (.arrIndex xs (.addConst (.var 6) 1)) false))
            .skip))
    checkStmtS67 .empty prog = true := by
  decide

/-- Counterexample 1 (S53 Fail-Closed: Unguarded Read Outside Loop):
    Reading `xs[v10]` with no facts is strictly rejected by S53 (and traps at
    `v10 = 5, xs.len = 3`), whereas adding an explicit `else` handler is accepted. -/
theorem refutation_s53_unguarded_read_rejected :
    let op := AccessOp.arrIndex (.var 0) (.var 10)
    s53CheckAccess .empty op false = .rejectedUnhandledOob ∧
    s53CheckAccess .empty op true = .checkedWithHandler ∧
    evalAccessChecked sampleState op = .oobTrap := by
  decide

/-- Counterexample 2 (S53 Fail-Closed: `i - 1` Without `lo ≥ 1` or `i > 0` Guard):
    `for i in 0..<xs.len { xs[i - 1] }` is strictly rejected by S53, and traps
    at `i = 0` (`var 11 = 0`, index `-1 < 0`). -/
theorem refutation_s53_i_minus_1_from_zero_rejected :
    let xs : CollPath := .var 0
    let prog : Stmt :=
      .forRange
        { iterVar := 11, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex xs (.addConst (.var 11) (-1))) false)
    checkStmtS67 .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.addConst (.var 11) (-1))) = .oobTrap := by
  decide

/-- Counterexample 3 (S53 Fail-Closed: `i + 1` Without `len - 1` or `i + 1 < len` Guard):
    `for i in 0..<xs.len { xs[i + 1] }` is strictly rejected by S53, and traps
    at `i = 2` (`var 12 = 2`, index `3 ≥ 3 = xs.len`). -/
theorem refutation_s53_i_plus_1_without_margin_rejected :
    let xs : CollPath := .var 0
    let prog : Stmt :=
      .forRange
        { iterVar := 12, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex xs (.addConst (.var 12) 1)) false)
    checkStmtS67 .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.addConst (.var 12) 1)) = .oobTrap := by
  decide

/-- Counterexample 4 (S53 Fail-Closed: Inclusive Range `0..=xs.len` Off-by-One):
    `for i in 0..=xs.len { xs[i] }` has `margin = -1 < 0`, so it is strictly
    rejected by S53 and traps at `i = 3` (`var 13 = 3 = xs.len`). -/
theorem refutation_s53_inclusive_range_to_len_rejected :
    let xs : CollPath := .var 0
    let prog : Stmt :=
      .forRange
        { iterVar := 13, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := true }
        (.access (.arrIndex xs (.var 13)) false)
    checkStmtS67 .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.var 13)) = .oobTrap := by
  decide

/-- Counterexample 5 (S53 Fail-Closed: `byte_len` Does NOT Prove `char_at`):
    For UTF-8 string `s` with `byte_len = 4` and `char_len = 2`,
    `for i in 0..<s.byte_len { s.char_at(i) }` is strictly rejected by S53 due
    to length-dimension separation (`byteLen ≠ elemLen`), and traps at `i = 2`. -/
theorem refutation_s53_byte_len_does_not_prove_char_at :
    let s : CollPath := .var 2
    let prog : Stmt :=
      .forRange
        { iterVar := 12, loExpr := .constInt 0, hiExpr := .collLenOff s .byteLen 0,
          isInclusive := false }
        (.access (.charAtStr s (.var 12)) false)
    checkStmtS67 .empty prog = false ∧
    evalAccessChecked sampleState (.charAtStr s (.var 12)) = .oobTrap := by
  decide

/-- Counterexample 6 (S53 Fail-Closed: Unrelated Struct Field Rejected):
    `for i in 0..<st.a.b.len { st.a.c[i] }` without `st.a.b.len == st.a.c.len`
    is strictly rejected by S53, and traps at `i = 3` (`st.a.b.len = 5`, `st.a.c.len = 2`). -/
theorem refutation_s53_wrong_struct_field_rejected :
    let f1 : CollPath := .nestedField 1 0 1
    let f2 : CollPath := .nestedField 1 0 2
    let prog : Stmt :=
      .forRange
        { iterVar := 13, loExpr := .constInt 0, hiExpr := .collLenOff f1 .elemLen 0,
          isInclusive := false }
        (.access (.arrIndex f2 (.var 13)) false)
    checkStmtS67 .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex f2 (.var 13)) = .oobTrap := by
  decide

/-- Counterexample 7 (S53 Fail-Closed: Constant Array Loop Off-by-One Rejected):
    `for i in 0..<17 { constArr_16[i] }` is strictly rejected by S53, and traps
    at `i = 16` (`var 14 = 16 ≥ 16`). -/
theorem refutation_s53_const_arr_oob_loop_rejected :
    let tab : CollPath := .constArr 0 16
    let prog : Stmt :=
      .forRange
        { iterVar := 14, loExpr := .constInt 0, hiExpr := .constInt 17, isInclusive := false }
        (.access (.arrIndex tab (.var 14)) false)
    checkStmtS67 .empty prog = false ∧
    evalAccessChecked sampleState (.arrIndex tab (.var 14)) = .oobTrap := by
  decide

/-- Counterexample 8 (S53 Fail-Closed: Negated Conjunction `else` Branch):
    In `for i in 0..<xs.len { if i < 1 && i < 2 { ... } else { xs[i - 1] } }`,
    the `else` branch of `!(c1 && c2)` does NOT assume `!c1` (fail-closed),
    preventing unsoundness if `c2` were the false conjunct! -/
theorem refutation_s53_negated_conjunction_fail_closed :
    let xs : CollPath := .var 0
    let prog : Stmt :=
      .forRange
        { iterVar := 11, loExpr := .constInt 0, hiExpr := .collLenOff xs .elemLen 0,
          isInclusive := false }
        (.ifGuard (.andCond (.ltVarConst 11 0 1) (.ltVarConst 11 0 0))
          .skip
          (.access (.arrIndex xs (.addConst (.var 11) (-1))) false))
    checkStmtS67 .empty prog = false ∧
    evalCond sampleState (.andCond (.ltVarConst 11 0 1) (.ltVarConst 11 0 0)) = false ∧
    evalAccessChecked sampleState (.arrIndex xs (.addConst (.var 11) (-1))) = .oobTrap := by
  decide

end ZedVerify.Stage1S67ForLoopBoundsFactsSound
