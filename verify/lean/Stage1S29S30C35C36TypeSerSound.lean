/-
  Proof #444 — Stage 1 S29/S30 & C35/C36 Type Inference, Memoized Serializer, and `alg_pow` Soundness.

  Formally models and proves soundness of four `CLAUDE_AUDIT` closures in `zed/selfhost/stage1_driver`:
  1. **S29 / S30 — Body-First Lambda Return-Type Inference & RC Ownership Preservation**
     (`lam_ret_body.zed`, `lam_ret_infer.zed`, `lower_closure.zed`):
     - Models `S1Type`, RC ownership predicates (`isRcOwned`), lambda body ASTs (tagged union
       constructors `#tag(rc_val)`, array indexing `arr[i]`, map lookup `map[k]`, branches,
       and let-bindings), and an abstract RC heap with call-boundary retain/release semantics.
     - Proves body-first inference preserves exact payload types and the RC-owned bit across call
       boundaries, eliminating use-after-free (UAF) / dangling payload reads on `#tag(rc_val)` and
       raw-address leaks on indexed array/map elements.
     - Exhibits constructive counterexamples where legacy default-`tInt` inference causes UAF
       (`refCount = 0`) and raw-address leakage.
  2. **C35 — Memoized Per-Type Recursive Serializer (`emitTypeSer`)**
     (`lower_serialize_text.zed`):
     - Models recursive/cyclic algebraic data types (including 4-way branching `N4` trees and
       deep linked lists of arbitrary depth `n > 12`) and memoized per-type serializer generation.
     - Proves **Linear Code Size**: emitted helper count is bounded by `|TypeDecls|` regardless of
       recursion branching factor `k` or runtime depth `d`, vs. exponential `≥ k^d` inlining blowup.
     - Proves **Depth-Unbounded Fidelity**: every `f64` leaf at arbitrary depth `n` (including all
       `n > 12`) formats as a canonical float token (`tokF64`), never falling back to raw IEEE-754
       bit integers (`tokRawBits`), with an explicit separation witness against `MAX_SER_DEPTH = 12`.
     - Proves **Control-Char Escape Injectivity**: canonical byte-level escaping for `0x00..0x1F`
       (and `"`, `\`, `0x7F`) emits zero raw control bytes, satisfies prefix-free round-trip
       `parseOneEscaped (escapeByte b ++ rest) = some (b, rest)` and
       `unescapeBytes (escapeBytes bs) = some bs`, and is globally injective.
  3. **C36 — Integer-Algebra `alg_pow(base, exp)` `#invalidExponent` Totality**
     (`lower_num_alg.zed`, `lower_num_alg_check.zed`):
     - Models integer Hurwitz division algebras (`ComplexInt`, `QuatInt`, `OctInt`) and the
       checked `alg_pow : AlgVal → Int → AlgPowResult` returning `AlgVal | #invalidExponent`.
     - Proves totality over all `exp : Int`, exact negative-exponent rejection
       (`exp < 0 ↔ algPow base exp = .invalidExponent`), exact repeated-multiplication semantics
       for all `exp ≥ 0`, fast binary exponentiation equivalence for `ComplexInt`,
       and static union-type soundness (`#union([#struct(sn), #atom("invalidExponent")])`).
  4. **Master Soundness Theorem**: combines all S29/S30, C35, and C36 guarantees.

  Standalone zero-trust Lean 4.36 proof: zero imports, zero `sorry`/`admit`/`axiom`/`unsafe`/
  `opaque`/`partial`/`noncomputable`/`native_decide`.
-/

namespace ZedVerify.Stage1S29S30C35C36TypeSerSound

/-! ============================================================================
    PART 1: S29 / S30 — `S1Type`, LAMBDA BODY INFERENCE, AND RC OWNERSHIP
    ============================================================================ -/

/-- Static Stage 1 types relevant to S29/S30 lambda return-type inference and RC ownership. -/
inductive S1Type where
  | tInt
  | tF64
  | tBool
  | tAtom (name : String)
  | tStr
  | tBigInt
  | tArr (elem : S1Type)
  | tMap (key : S1Type) (val : S1Type)
  | tSet (elem : S1Type)
  | tStruct (name : String)
  | tTagged (tag : String) (payload : S1Type)
  | tUnion (lhs : S1Type) (rhs : S1Type)
  deriving Repr, DecidableEq

/-- Whether a runtime value of type `τ` owns (or may contain) an RC-managed heap allocation. -/
def isRcOwned : S1Type → Bool
  | .tInt          => false
  | .tF64          => false
  | .tBool         => false
  | .tAtom _       => false
  | .tStr          => true
  | .tBigInt       => true
  | .tArr _        => true
  | .tMap _ _      => true
  | .tSet _        => true
  | .tStruct _     => true
  | .tTagged _ p   => isRcOwned p
  | .tUnion l r    => isRcOwned l || isRcOwned r

/-- Lambda body expression AST covering S29/S30 return shapes. -/
inductive LamExpr where
  | eInt (n : Int)
  | eF64 (bits : UInt64)
  | eBool (b : Bool)
  | eStr (s : String)
  | eVar (idx : Nat)
  | eTag (tag : String) (payload : LamExpr)
  | eArrIdx (arr : LamExpr) (idx : LamExpr)
  | eMapGet (map : LamExpr) (key : LamExpr)
  | eIf (cond : LamExpr) (thenE : LamExpr) (elseE : LamExpr)
  | eLet (rhs : LamExpr) (body : LamExpr)
  deriving Repr, DecidableEq

/-- Typing environment mapping de Bruijn variable indices to `S1Type`. -/
abbrev TyEnv := List S1Type

def lookupTy : TyEnv → Nat → Option S1Type
  | [], _          => none
  | t :: _, 0      => some t
  | _ :: ts, n + 1 => lookupTy ts n

/-- Join two branch return types cleanly into a single `S1Type`. -/
def joinType (t1 t2 : S1Type) : S1Type :=
  if t1 == t2 then t1 else .tUnion t1 t2

/-- Body-first lambda return-type inference (`S29`/`S30` fix). -/
def inferBodyFirst (Γ : TyEnv) : LamExpr → Option S1Type
  | .eInt _          => some .tInt
  | .eF64 _          => some .tF64
  | .eBool _         => some .tBool
  | .eStr _          => some .tStr
  | .eVar i          => lookupTy Γ i
  | .eTag tag e      =>
      match inferBodyFirst Γ e with
      | some pt => some (.tTagged tag pt)
      | none    => none
  | .eArrIdx arr idx =>
      match inferBodyFirst Γ arr, inferBodyFirst Γ idx with
      | some (.tArr elem), some .tInt => some elem
      | _, _                          => none
  | .eMapGet mp key  =>
      match inferBodyFirst Γ mp, inferBodyFirst Γ key with
      | some (.tMap kt vt), some k => if k == kt then some vt else none
      | _, _                       => none
  | .eIf c t e       =>
      match inferBodyFirst Γ c, inferBodyFirst Γ t, inferBodyFirst Γ e with
      | some .tBool, some tt, some et => some (joinType tt et)
      | _, _, _                       => none
  | .eLet rhs body   =>
      match inferBodyFirst Γ rhs with
      | some rt => inferBodyFirst (rt :: Γ) body
      | none    => none

/-- Legacy (pre-S29/S30) return-type inference that defaulted tagged/indexed results to `tInt`. -/
def inferLegacy (Γ : TyEnv) : LamExpr → Option S1Type
  | .eInt _        => some .tInt
  | .eF64 _        => some .tF64
  | .eBool _       => some .tBool
  | .eStr _        => some .tStr
  | .eVar i        => lookupTy Γ i
  | .eTag _ _      => some .tInt
  | .eArrIdx _ _   => some .tInt
  | .eMapGet _ _   => some .tInt
  | .eIf _ _ _     => some .tInt
  | .eLet rhs body =>
      match inferLegacy Γ rhs with
      | some rt => inferLegacy (rt :: Γ) body
      | none    => none

/-- Runtime values with explicit RC heap pointer identities. -/
abbrev HeapAddr := Nat

inductive RtVal where
  | vInt (n : Int)
  | vF64 (bits : UInt64)
  | vBool (b : Bool)
  | vAtom (name : String)
  | vRcPtr (addr : HeapAddr) (ty : S1Type)
  | vTagged (tag : String) (payload : RtVal)
  deriving Repr, DecidableEq

/-- Actual runtime type of a value. -/
def rtValType : RtVal → S1Type
  | .vInt _        => .tInt
  | .vF64 _        => .tF64
  | .vBool _       => .tBool
  | .vAtom n       => .tAtom n
  | .vRcPtr _ ty   => ty
  | .vTagged t p   => .tTagged t (rtValType p)

/-- Whether a runtime value directly or via a tag carries an RC heap pointer. -/
def rtValHasRc : RtVal → Bool
  | .vRcPtr _ _  => true
  | .vTagged _ p => rtValHasRc p
  | _            => false

/-- Extract the optional RC heap address owned by a runtime value. -/
def rtValAddr? : RtVal → Option HeapAddr
  | .vRcPtr a _  => some a
  | .vTagged _ p => rtValAddr? p
  | _            => none

/-- Abstract reference-count heap mapping addresses to their current refcounts. -/
abbrev RcHeap := HeapAddr → Nat

def rcRetainAddr (h : RcHeap) (a : HeapAddr) : RcHeap :=
  fun x => if x == a then h x + 1 else h x

def rcReleaseAddr (h : RcHeap) (a : HeapAddr) : RcHeap :=
  fun x => if x == a then h x - 1 else h x

/-- Call-boundary transfer parameterized by the inferred return type `retTy`:
    if `isRcOwned retTy` is true, the callee retains the returned RC payload before releasing
    its own local frame; otherwise it skips retain and releases the frame directly. -/
def transferAcrossCallBoundary (h : RcHeap) (retTy : S1Type) (v : RtVal) : RcHeap :=
  match rtValAddr? v with
  | none => h
  | some a =>
      let hRetained := if isRcOwned retTy then rcRetainAddr h a else h
      rcReleaseAddr hRetained a

/-- Well-typedness of a runtime value relative to an `S1Type` (including union subsumption). -/
inductive HasRtType : RtVal → S1Type → Prop where
  | vInt    : HasRtType (.vInt n) .tInt
  | vF64    : HasRtType (.vF64 b) .tF64
  | vBool   : HasRtType (.vBool b) .tBool
  | vAtom   : HasRtType (.vAtom s) (.tAtom s)
  | vRcPtr  : isRcOwned ty = true → HasRtType (.vRcPtr a ty) ty
  | vTagged : HasRtType p pt → HasRtType (.vTagged tag p) (.tTagged tag pt)
  | vUnionL : HasRtType v l → HasRtType v (.tUnion l r)
  | vUnionR : HasRtType v r → HasRtType v (.tUnion l r)

/-- Theorem 1: `joinType` preserves RC ownership whenever either branch is RC-owned. -/
theorem joinType_rc_left (t1 t2 : S1Type) (h : isRcOwned t1 = true) :
    isRcOwned (joinType t1 t2) = true := by
  unfold joinType
  split
  · exact h
  · simp [isRcOwned, h]

/-- Theorem 2: `joinType` preserves RC ownership from the right branch. -/
theorem joinType_rc_right (t1 t2 : S1Type) (h : isRcOwned t2 = true) :
    isRcOwned (joinType t1 t2) = true := by
  unfold joinType
  split
  · rename_i heq
    have hEq : t1 = t2 := eq_of_beq heq
    rw [hEq]
    exact h
  · simp [isRcOwned, h]

/-- Theorem 3: `joinType` subsumes both left and right runtime values. -/
theorem hasRtType_join_left {v : RtVal} {t1 t2 : S1Type} (h : HasRtType v t1) :
    HasRtType v (joinType t1 t2) := by
  unfold joinType
  split
  · exact h
  · exact .vUnionL h

/-- Theorem 4: `joinType` subsumes right branch runtime values. -/
theorem hasRtType_join_right {v : RtVal} {t1 t2 : S1Type} (h : HasRtType v t2) :
    HasRtType v (joinType t1 t2) := by
  unfold joinType
  split
  · rename_i heq
    have hEq : t1 = t2 := eq_of_beq heq
    rw [hEq]
    exact h
  · exact .vUnionR h

/-- Theorem 5: Every well-typed RC-carrying runtime value has `isRcOwned τ = true`. -/
theorem hasRtType_implies_isRcOwned {v : RtVal} {τ : S1Type}
    (ht : HasRtType v τ) (hrc : rtValHasRc v = true) :
    isRcOwned τ = true := by
  induction ht with
  | vInt => simp [rtValHasRc] at hrc
  | vF64 => simp [rtValHasRc] at hrc
  | vBool => simp [rtValHasRc] at hrc
  | vAtom => simp [rtValHasRc] at hrc
  | vRcPtr hown => exact hown
  | vTagged _ ih =>
      simp [rtValHasRc] at hrc
      simp [isRcOwned, ih hrc]
  | vUnionL _ ih =>
      simp [isRcOwned, ih hrc]
  | vUnionR _ ih =>
      simp [isRcOwned, ih hrc]

/-- Theorem 6: `rtValAddr? v = some a` implies `rtValHasRc v = true`. -/
theorem rtValAddr_some_implies_hasRc {v : RtVal} {a : HeapAddr}
    (h : rtValAddr? v = some a) : rtValHasRc v = true := by
  induction v with
  | vInt _ => simp [rtValAddr?] at h
  | vF64 _ => simp [rtValAddr?] at h
  | vBool _ => simp [rtValAddr?] at h
  | vAtom _ => simp [rtValAddr?] at h
  | vRcPtr _ _ => rfl
  | vTagged _ p ih =>
      simp [rtValAddr?] at h
      simp [rtValHasRc, ih h]

/-- Theorem 7 (S29/S30 Core Call-Boundary No-UAF): When `v` is well-typed at the inferred
    return type `τ` and live (`h a ≥ 1`) before return, transferring `v` across the call
    boundary with `τ` preserves exact refcount (`h' a = h a ≥ 1`), eliminating UAF. -/
theorem call_boundary_preserves_liveness (h : RcHeap) (v : RtVal) (τ : S1Type) (a : HeapAddr)
    (ht : HasRtType v τ) (haddr : rtValAddr? v = some a) (hlive : h a ≥ 1) :
    transferAcrossCallBoundary h τ v a = h a ∧ transferAcrossCallBoundary h τ v a ≥ 1 := by
  have hrc : rtValHasRc v = true := rtValAddr_some_implies_hasRc haddr
  have hown : isRcOwned τ = true := hasRtType_implies_isRcOwned ht hrc
  have heq : transferAcrossCallBoundary h τ v a = h a := by
    simp [transferAcrossCallBoundary, haddr, hown, rcRetainAddr, rcReleaseAddr]
  exact ⟨heq, by omega⟩

/-- Theorem 8 (S29 Tagged RC Payload Preservation): Body-first inference on `#tag(e)` where
    `e` has type `pt` infers `.tTagged tag pt` and preserves `isRcOwned pt`. -/
theorem inferBodyFirst_tagged_preserves_payload (Γ : TyEnv) (tag : String) (e : LamExpr)
    (pt : S1Type) (h : inferBodyFirst Γ e = some pt) :
    inferBodyFirst Γ (.eTag tag e) = some (.tTagged tag pt) ∧
    isRcOwned (.tTagged tag pt) = isRcOwned pt := by
  simp [inferBodyFirst, h, isRcOwned]

/-- Theorem 9 (S30 Array Indexing Preservation): Body-first inference on `arr[idx]` where
    `arr : tArr elem` and `idx : tInt` returns exact `elem` (never coercing RC elements to `tInt`). -/
theorem inferBodyFirst_arrIdx_exact (Γ : TyEnv) (arr idx : LamExpr) (elem : S1Type)
    (harr : inferBodyFirst Γ arr = some (.tArr elem))
    (hidx : inferBodyFirst Γ idx = some .tInt) :
    inferBodyFirst Γ (.eArrIdx arr idx) = some elem := by
  simp [inferBodyFirst, harr, hidx]

/-- Theorem 10 (S30 Map Lookup Preservation): Body-first inference on `mp[key]` where
    `mp : tMap kt vt` and `key : kt` returns exact `vt` (eliminating raw-address `tInt` leaks). -/
theorem inferBodyFirst_mapGet_exact (Γ : TyEnv) (mp key : LamExpr) (kt vt : S1Type)
    (hmp : inferBodyFirst Γ mp = some (.tMap kt vt))
    (hkey : inferBodyFirst Γ key = some kt) :
    inferBodyFirst Γ (.eMapGet mp key) = some vt := by
  simp [inferBodyFirst, hmp, hkey]

/-- Theorem 11 (S29/S30 Legacy Counterexample — UAF & Raw-Address Leak):
    1. Legacy inference on `#ok(s)` with `s : tStr` infers `tInt`, causing `transferAcrossCallBoundary`
       to drop the sole reference (`refCount` drops `1 → 0`, immediate UAF).
    2. Legacy inference on `m[k]` with `m : tMap tInt tStr` infers `tInt` (raw-address leak),
       whereas body-first infers `tStr` (`isRcOwned = true`) and preserves `refCount = 1`. -/
theorem legacy_uaf_and_raw_addr_leak_witness :
    let Γ_tag : TyEnv := [.tStr]
    let e_tag : LamExpr := .eTag "ok" (.eVar 0)
    let v_tag : RtVal := .vTagged "ok" (.vRcPtr 42 .tStr)
    let h0 : RcHeap := fun a => if a == 42 then 1 else 0
    let Γ_map : TyEnv := [.tMap .tInt .tStr, .tInt]
    let e_map : LamExpr := .eMapGet (.eVar 0) (.eVar 1)
    inferLegacy Γ_tag e_tag = some .tInt ∧
    transferAcrossCallBoundary h0 .tInt v_tag 42 = 0 ∧
    inferBodyFirst Γ_tag e_tag = some (.tTagged "ok" .tStr) ∧
    transferAcrossCallBoundary h0 (.tTagged "ok" .tStr) v_tag 42 = 1 ∧
    inferLegacy Γ_map e_map = some .tInt ∧
    inferBodyFirst Γ_map e_map = some .tStr := by
  decide

/-! ============================================================================
    PART 2: C35 — MEMOIZED PER-TYPE RECURSIVE SERIALIZER (`emitTypeSer`)
    ============================================================================ -/

/-- Type identifier for algebraic data type declarations. -/
abbrev TypeId := Nat

/-- Field descriptor inside a recursive ADT declaration. -/
inductive FieldKind where
  | fInt
  | fF64
  | fBool
  | fStr
  | fRec (target : TypeId)
  deriving Repr, DecidableEq

/-- An algebraic data type declaration (e.g., `N4` with 4 recursive fields, or `ListNode`). -/
structure TypeDecl where
  id     : TypeId
  fields : List FieldKind
  deriving Repr, DecidableEq

/-- A single emitted per-type serializer function stub. -/
structure EmittedSerFn where
  forType    : TypeId
  fieldCount : Nat
  deriving Repr, DecidableEq

/-- Memoized per-type serializer emission (`emitTypeSer`):
    emits at most one serializer function per distinct `TypeId` in `decls`,
    dispatching recursive fields via direct calls to `ser_<target>` rather than inlining. -/
def emitTypeSerAcc (seen : List TypeId) (acc : List EmittedSerFn) :
    List TypeDecl → List EmittedSerFn
  | [] => acc
  | d :: ds =>
      if seen.contains d.id then
        emitTypeSerAcc seen acc ds
      else
        emitTypeSerAcc (d.id :: seen) ({ forType := d.id, fieldCount := d.fields.length } :: acc) ds

def emitTypeSer (decls : List TypeDecl) : List EmittedSerFn :=
  emitTypeSerAcc [] [] decls

/-- Theorem 12 (Helper): `emitTypeSerAcc` adds at most `decls.length` functions to `acc`. -/
theorem emitTypeSerAcc_length_le (seen : List TypeId) (acc : List EmittedSerFn)
    (decls : List TypeDecl) :
    (emitTypeSerAcc seen acc decls).length ≤ acc.length + decls.length := by
  induction decls generalizing seen acc with
  | nil => simp [emitTypeSerAcc]
  | cons d ds ih =>
      unfold emitTypeSerAcc
      split
      · have h := ih seen acc
        simp only [List.length_cons]
        omega
      · have h := ih (d.id :: seen) ({ forType := d.id, fieldCount := d.fields.length } :: acc)
        simp only [List.length_cons] at h ⊢
        omega

/-- Theorem 13 (C35 Linear Code Size): Memoized `emitTypeSer` emits at most `|decls|`
    serializer functions, completely independent of recursion branching factor `k` or depth `d`. -/
theorem emitTypeSer_linear_code_size (decls : List TypeDecl) :
    (emitTypeSer decls).length ≤ decls.length := by
  have h := emitTypeSerAcc_length_le [] [] decls
  simpa [emitTypeSer] using h

/-- Theorem 14 (C35 Memo Idempotence / No Duplicate Functions):
    Duplicate declarations of the same `TypeId` emit zero additional functions. -/
theorem emitTypeSer_duplicate_no_growth (d : TypeDecl) :
    (emitTypeSer [d, d]).length = 1 := by
  simp [emitTypeSer, emitTypeSerAcc]

/-- Inlined serializer AST node count for a `k`-way branching recursive type expanded to depth `d`:
    `inlineSerSize k 0 = 1`, `inlineSerSize k (d + 1) = 1 + k * inlineSerSize k d`. -/
def inlineSerSize (k : Nat) : Nat → Nat
  | 0     => 1
  | d + 1 => 1 + k * inlineSerSize k d

/-- Theorem 15 (Exponential Inlining Lower Bound):
    For any branching factor `k` and depth `d`, recursive inlining produces at least `k ^ d`
    nodes (`O(k^d)` blowup). -/
theorem inlineSerSize_ge_pow (k d : Nat) :
    inlineSerSize k d ≥ k ^ d := by
  induction d with
  | zero =>
      simp [inlineSerSize]
  | succ d ih =>
      have hmul : k * inlineSerSize k d ≥ k * (k ^ d) := Nat.mul_le_mul_left k ih
      have hpow : k ^ (d + 1) = k ^ d * k := Nat.pow_succ k d
      have hcomm : k * (k ^ d) = k ^ d * k := Nat.mul_comm k (k ^ d)
      simp only [inlineSerSize]
      omega

/-- Theorem 16 (Concrete 4-Way Branching `N4` Separation at `MAX_SER_DEPTH = 12`):
    Inlining `N4` (`k = 4`) to depth `12` explodes to `> 16,777,216` nodes, while memoized
    `emitTypeSer` emits exactly `1` function! -/
theorem n4_memo_vs_inline_separation :
    let n4Decl : TypeDecl := { id := 1, fields := [.fRec 1, .fRec 1, .fRec 1, .fRec 1] }
    (emitTypeSer [n4Decl]).length = 1 ∧ inlineSerSize 4 12 > 16777216 := by
  decide

/-! ----------------------------------------------------------------------------
    C35 DEPTH-UNBOUNDED `f64` SERIALIZATION FIDELITY (VS `MAX_SER_DEPTH = 12`)
    ---------------------------------------------------------------------------- -/

/-- Legacy serializer depth cap (`lower_serialize_text.zed` line 61). -/
def MAX_SER_DEPTH : Nat := 12

/-- Recursive runtime values: `f64` leaves, linked list nodes, and 4-way `N4` tree nodes. -/
inductive RecVal where
  | vF64 (bits : UInt64)
  | vInt (n : Int)
  | vNil
  | vCons (head : RecVal) (tail : RecVal)
  | vN4 (c0 c1 c2 c3 : RecVal)
  deriving Repr, DecidableEq

/-- Output tokens of the serializer, distinguishing proper float formatting (`tokF64`)
    from legacy depth-cutoff raw IEEE-754 bit-integer fallback (`tokRawBits`). -/
inductive SerTok where
  | tokF64 (bits : UInt64)
  | tokInt (n : Int)
  | tokNil
  | tokOpen (ctor : String)
  | tokClose
  | tokRawBits (bits : UInt64)
  deriving Repr, DecidableEq

/-- Depth-unbounded memoized serializer execution (structural recursion on `RecVal`,
    no artificial depth cutoff). -/
def execMemoSer : RecVal → List SerTok
  | .vF64 b     => [.tokF64 b]
  | .vInt n     => [.tokInt n]
  | .vNil       => [.tokNil]
  | .vCons h t  => [.tokOpen "Cons"] ++ execMemoSer h ++ execMemoSer t ++ [.tokClose]
  | .vN4 a b c d =>
      [.tokOpen "N4"] ++ execMemoSer a ++ execMemoSer b ++
      execMemoSer c ++ execMemoSer d ++ [.tokClose]

/-- Legacy depth-capped serializer execution: once `fuel = 0`, falls back to raw IEEE-754 bits
    (`tokRawBits`) instead of formatting `f64` properly. -/
def execCappedSer : Nat → RecVal → List SerTok
  | 0, .vF64 b       => [.tokRawBits b]
  | 0, .vInt n       => [.tokInt n]
  | 0, .vNil         => [.tokNil]
  | 0, .vCons _ _    => [.tokRawBits 0]
  | 0, .vN4 _ _ _ _  => [.tokRawBits 0]
  | _ + 1, .vF64 b   => [.tokF64 b]
  | _ + 1, .vInt n   => [.tokInt n]
  | _ + 1, .vNil     => [.tokNil]
  | d + 1, .vCons h t =>
      [.tokOpen "Cons"] ++ execCappedSer d h ++ execCappedSer d t ++ [.tokClose]
  | d + 1, .vN4 a b c e =>
      [.tokOpen "N4"] ++ execCappedSer d a ++ execCappedSer d b ++
      execCappedSer d c ++ execCappedSer d e ++ [.tokClose]

/-- Predicate: a token stream contains zero raw IEEE-754 bit-fallback tokens. -/
def noRawBits : List SerTok → Prop
  | [] => True
  | t :: ts => (∀ b, t ≠ .tokRawBits b) ∧ noRawBits ts

/-- Theorem 17 (Helper): `noRawBits` distributes over list append. -/
theorem noRawBits_append {xs ys : List SerTok} (hx : noRawBits xs) (hy : noRawBits ys) :
    noRawBits (xs ++ ys) := by
  induction xs with
  | nil => exact hy
  | cons x xs ih =>
      exact ⟨hx.1, ih hx.2⟩

/-- Theorem 18 (C35 Depth-Unbounded Fidelity — Zero Raw-Bit Fallbacks):
    For EVERY recursive value `v` of arbitrary depth, `execMemoSer v` NEVER emits `tokRawBits`. -/
theorem execMemoSer_no_raw_bits (v : RecVal) : noRawBits (execMemoSer v) := by
  induction v with
  | vF64 b =>
      simp [execMemoSer, noRawBits]
  | vInt n =>
      simp [execMemoSer, noRawBits]
  | vNil =>
      simp [execMemoSer, noRawBits]
  | vCons h t ihh iht =>
      unfold execMemoSer
      apply noRawBits_append
      · apply noRawBits_append
        · apply noRawBits_append
          · simp [noRawBits]
          · exact ihh
        · exact iht
      · simp [noRawBits]
  | vN4 a b c d iha ihb ihc ihd =>
      unfold execMemoSer
      apply noRawBits_append
      · apply noRawBits_append
        · apply noRawBits_append
          · apply noRawBits_append
            · apply noRawBits_append
              · simp [noRawBits]
              · exact iha
            · exact ihb
          · exact ihc
        · exact ihd
      · simp [noRawBits]

/-- Build a linked list of depth `n` terminating in a single `f64` leaf `bits`. -/
def deepF64List (bits : UInt64) : Nat → RecVal
  | 0     => .vF64 bits
  | n + 1 => .vCons (.vInt (Int.ofNat n)) (deepF64List bits n)

/-- Theorem 19 (C35 Exact `f64` Leaf Fidelity at Arbitrary Depth `n`, Including All `n > 12`):
    For EVERY `n : Nat` and EVERY `f64` bitpattern `bits`, `execMemoSer (deepF64List bits n)`
    contains `.tokF64 bits` and contains zero `.tokRawBits`. -/
theorem execMemoSer_deep_f64_present (bits : UInt64) (n : Nat) :
    SerTok.tokF64 bits ∈ execMemoSer (deepF64List bits n) ∧
    noRawBits (execMemoSer (deepF64List bits n)) := by
  refine ⟨?_, execMemoSer_no_raw_bits _⟩
  induction n with
  | zero =>
      simp [deepF64List, execMemoSer]
  | succ k ih =>
      simp only [deepF64List, execMemoSer, List.mem_append, List.mem_cons]
      left
      right
      exact ih

/-- Theorem 20 (Concrete Depth-13 Separation vs `MAX_SER_DEPTH = 12`):
    On a depth-13 linked list terminating in `0.5` (`0x3FE0000000000000`), legacy
    `execCappedSer MAX_SER_DEPTH` emits `tokRawBits` and omits `tokF64`, whereas
    `execMemoSer` emits `tokF64 0x3FE0000000000000` with zero `tokRawBits`. -/
theorem depth13_memo_vs_capped_separation :
    let bits : UInt64 := 0x3FE0000000000000
    let v13 : RecVal := deepF64List bits 13
    (execCappedSer MAX_SER_DEPTH v13).contains (.tokRawBits 0) = true ∧
    (execCappedSer MAX_SER_DEPTH v13).contains (.tokF64 bits) = false ∧
    (execMemoSer v13).contains (.tokF64 bits) = true ∧
    (execMemoSer v13).contains (.tokRawBits 0) = false := by
  decide

/-! ============================================================================
    PART 3: C35 — CONTROL-CHAR ESCAPE INJECTIVITY (`0x00..0x1F`)
    ============================================================================ -/

def B_TAB    : UInt8 := 0x09
def B_LF     : UInt8 := 0x0A
def B_CR     : UInt8 := 0x0D
def B_SPACE  : UInt8 := 0x20
def B_QUOTE  : UInt8 := 0x22
def B_ZERO   : UInt8 := 0x30
def B_NINE   : UInt8 := 0x39
def B_BSLASH : UInt8 := 0x5C
def B_A_LO   : UInt8 := 0x61
def B_F_LO   : UInt8 := 0x66
def B_N_LO   : UInt8 := 0x6E
def B_R_LO   : UInt8 := 0x72
def B_T_LO   : UInt8 := 0x74
def B_X_LO   : UInt8 := 0x78
def B_DEL    : UInt8 := 0x7F

/-- Lowercase hex nibble encoder (`0..15 → '0'..'9', 'a'..'f'`). -/
def hexNibble (n : UInt8) : UInt8 :=
  if n < 10 then B_ZERO + n else B_A_LO + (n - 10)

/-- Inverse lowercase hex nibble decoder. -/
def parseHexNibble (b : UInt8) : Option UInt8 :=
  if B_ZERO ≤ b && b ≤ B_NINE then some (b - B_ZERO)
  else if B_A_LO ≤ b && b ≤ B_F_LO then some (b - B_A_LO + 10)
  else none

/-- Canonical byte-level string escaper for C35:
    - `"` → `\"`, `\` → `\\`, `\n` → `\n`, `\r` → `\r`, `\t` → `\t`
    - All remaining ASCII control bytes `< 0x20` and `0x7F` → `\xHH`
    - Printable ASCII (`0x20..0x7E` except `"` and `\`) and UTF-8 bytes (`≥ 0x80`) → `[b]`. -/
def escapeByte (b : UInt8) : List UInt8 :=
  if b == B_QUOTE then [B_BSLASH, B_QUOTE]
  else if b == B_BSLASH then [B_BSLASH, B_BSLASH]
  else if b == B_LF then [B_BSLASH, B_N_LO]
  else if b == B_CR then [B_BSLASH, B_R_LO]
  else if b == B_TAB then [B_BSLASH, B_T_LO]
  else if b < B_SPACE || b == B_DEL then
    [B_BSLASH, B_X_LO, hexNibble (b / 16), hexNibble (b % 16)]
  else
    [b]

def escapeBytes : List UInt8 → List UInt8
  | []      => []
  | b :: bs => escapeByte b ++ escapeBytes bs

/-- Single-byte streaming unescaper matching `escapeByte`. -/
def parseOneEscaped : List UInt8 → Option (UInt8 × List UInt8)
  | [] => none
  | b :: rest =>
      if b == B_BSLASH then
        match rest with
        | c :: rest1 =>
            if c == B_QUOTE then some (B_QUOTE, rest1)
            else if c == B_BSLASH then some (B_BSLASH, rest1)
            else if c == B_N_LO then some (B_LF, rest1)
            else if c == B_R_LO then some (B_CR, rest1)
            else if c == B_T_LO then some (B_TAB, rest1)
            else if c == B_X_LO then
              match rest1 with
              | hi :: lo :: rest2 =>
                  match parseHexNibble hi, parseHexNibble lo with
                  | some h, some l => some (h * 16 + l, rest2)
                  | _, _ => none
              | _ => none
            else none
        | [] => none
      else if b == B_QUOTE || b < B_SPACE || b == B_DEL then
        none
      else
        some (b, rest)

/-- Streaming unescaper for an entire escaped byte sequence (terminates on list length). -/
def unescapeBytes : List UInt8 → Option (List UInt8)
  | [] => some []
  | b :: rest =>
      match parseOneEscaped (b :: rest) with
      | none => none
      | some (out, rem) =>
          if rem.length < (b :: rest).length then
            match unescapeBytes rem with
            | none => none
            | some outs => some (out :: outs)
          else
            none
termination_by xs => xs.length

/-- Theorem 21 (Helper): `parseHexNibble (hexNibble n) = some n` for all nibbles `n < 16`. -/
theorem parseHexNibble_hexNibble (n : UInt8) (hn : n < 16) :
    parseHexNibble (hexNibble n) = some n := by
  have hcheck : ∀ x : Fin 16, parseHexNibble (hexNibble (UInt8.ofNat x.val)) =
      some (UInt8.ofNat x.val) := by decide
  have hlt : n.toNat < 16 := hn
  have h := hcheck ⟨n.toNat, hlt⟩
  simpa using h

/-- Helper: every `hexNibble n` for `n < 16` is a printable ASCII character `≥ 0x20`. -/
theorem hexNibble_ge_space (n : UInt8) (hn : n < 16) :
    hexNibble n ≥ B_SPACE := by
  have hcheck : ∀ x : Fin 16, hexNibble (UInt8.ofNat x.val) ≥ B_SPACE := by decide
  have hlt : n.toNat < 16 := hn
  have h := hcheck ⟨n.toNat, hlt⟩
  simpa using h

/-- Helper: `(b / 16) * 16 + (b % 16) = b` for all `b : UInt8`. -/
theorem uint8_div_mod_16 (b : UInt8) : (b / 16) * 16 + (b % 16) = b := by
  apply UInt8.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  change (((b / 16) * 16 + (b % 16)).toNat) = b.toNat
  simp only [UInt8.toNat_add, UInt8.toNat_mul, UInt8.toNat_div, UInt8.toNat_mod]
  change ((b.toNat / 16 * 16 % 256) + b.toNat % 16) % 256 = b.toNat
  omega

/-- Helper: `b / 16 < 16` and `b % 16 < 16` for all `b : UInt8`. -/
theorem uint8_div_mod_16_lt (b : UInt8) : b / 16 < 16 ∧ b % 16 < 16 := by
  have hlt : b.toNat < 256 := b.toBitVec.isLt
  constructor
  · change (b / 16).toNat < (16 : UInt8).toNat
    simp only [UInt8.toNat_div]
    change b.toNat / 16 < 16
    omega
  · change (b % 16).toNat < (16 : UInt8).toNat
    simp only [UInt8.toNat_mod]
    change b.toNat % 16 < 16
    omega

/-- Theorem 22 (Single-Byte Streaming Round-Trip):
    For EVERY byte `b : UInt8` and arbitrary trailing bytes `rest`,
    `parseOneEscaped (escapeByte b ++ rest) = some (b, rest)`. -/
theorem parseOneEscaped_escapeByte (b : UInt8) (rest : List UInt8) :
    parseOneEscaped (escapeByte b ++ rest) = some (b, rest) := by
  unfold escapeByte
  split
  · rename_i hq
    have hb : b = B_QUOTE := eq_of_beq hq
    subst hb
    simp [parseOneEscaped, B_QUOTE, B_BSLASH]
  · split
    · rename_i hbs
      have hb : b = B_BSLASH := eq_of_beq hbs
      subst hb
      simp [parseOneEscaped, B_QUOTE, B_BSLASH]
    · split
      · rename_i hlf
        have hb : b = B_LF := eq_of_beq hlf
        subst hb
        simp [parseOneEscaped, B_QUOTE, B_BSLASH, B_N_LO, B_LF]
      · split
        · rename_i hcr
          have hb : b = B_CR := eq_of_beq hcr
          subst hb
          simp [parseOneEscaped, B_QUOTE, B_BSLASH, B_N_LO, B_R_LO, B_CR]
        · split
          · rename_i htab
            have hb : b = B_TAB := eq_of_beq htab
            subst hb
            simp [parseOneEscaped, B_QUOTE, B_BSLASH, B_N_LO, B_R_LO, B_T_LO, B_TAB]
          · split
            · have ⟨hhi, hlo⟩ := uint8_div_mod_16_lt b
              have hp1 := parseHexNibble_hexNibble (b / 16) hhi
              have hp2 := parseHexNibble_hexNibble (b % 16) hlo
              simp [parseOneEscaped, B_QUOTE, B_BSLASH, B_N_LO, B_R_LO, B_T_LO, B_X_LO,
                    hp1, hp2, uint8_div_mod_16]
            · rename_i hq hbs _ _ _ hctrl
              simp only [List.cons_append, List.nil_append]
              unfold parseOneEscaped
              have hnotbs : (b == B_BSLASH) = false := by
                cases h : (b == B_BSLASH)
                · rfl
                · exact absurd h hbs
              have hnotq : (b == B_QUOTE) = false := by
                cases h : (b == B_QUOTE)
                · rfl
                · exact absurd h hq
              have hnotctrl : (decide (b < B_SPACE) || (b == B_DEL)) = false := by
                cases h : (decide (b < B_SPACE) || (b == B_DEL))
                · rfl
                · exact absurd h hctrl
              have hcond : ((b == B_QUOTE) || decide (b < B_SPACE) || (b == B_DEL)) = false := by
                simp only [hnotq, hnotctrl, Bool.false_or]
              simp [hnotbs, hcond]

/-- Theorem 23 (Zero Raw Control Bytes in Escaped Output):
    For EVERY `b : UInt8`, no byte emitted by `escapeByte b` is a control byte `< 0x20`. -/
theorem escapeByte_no_raw_ctrl (b : UInt8) :
    (escapeByte b).all (fun c => decide (c ≥ B_SPACE)) = true := by
  unfold escapeByte
  split
  · decide
  · split
    · decide
    · split
      · decide
      · split
        · decide
        · split
          · decide
          · split
            · have ⟨hhi, hlo⟩ := uint8_div_mod_16_lt b
              have hg1 : hexNibble (b / 16) ≥ B_SPACE := hexNibble_ge_space (b / 16) hhi
              have hg2 : hexNibble (b % 16) ≥ B_SPACE := hexNibble_ge_space (b % 16) hlo
              simp only [List.all, hg1, hg2, decide_true, Bool.and_true]
              decide
            · rename_i _ _ _ _ _ hctrl
              have hnotlt : ¬ (b < B_SPACE) := by
                intro hlt
                have htrue : (decide (b < B_SPACE) || (b == B_DEL)) = true := by
                  simp [hlt]
                exact hctrl htrue
              have hge : b ≥ B_SPACE := by
                change B_SPACE.toNat ≤ b.toNat
                have : ¬ (b.toNat < B_SPACE.toNat) := hnotlt
                omega
              simp [List.all, hge]

/-- Helper: `escapeByte b` is always non-empty. -/
theorem escapeByte_ne_nil (b : UInt8) : escapeByte b ≠ [] := by
  unfold escapeByte
  split
  · simp
  · split
    · simp
    · split
      · simp
      · split
        · simp
        · split
          · simp
          · split <;> simp

/-- Theorem 24 (Full Sequence Round-Trip):
    `unescapeBytes (escapeBytes bs) = some bs` for ALL byte strings `bs`. -/
theorem unescapeBytes_escapeBytes (bs : List UInt8) :
    unescapeBytes (escapeBytes bs) = some bs := by
  induction bs with
  | nil =>
      simp [escapeBytes, unescapeBytes]
  | cons b bs ih =>
      have hne : escapeByte b ≠ [] := escapeByte_ne_nil b
      cases hesc : escapeByte b with
      | nil => exact absurd hesc hne
      | cons c cs =>
          have hparse : parseOneEscaped (c :: (cs ++ escapeBytes bs)) =
              some (b, escapeBytes bs) := by
            have h1 := parseOneEscaped_escapeByte b (escapeBytes bs)
            rwa [hesc, List.cons_append] at h1
          have hlen : (escapeBytes bs).length < (c :: (cs ++ escapeBytes bs)).length := by
            simp only [List.length_cons, List.length_append]
            omega
          simp only [escapeBytes, hesc, List.cons_append]
          conv => lhs; unfold unescapeBytes
          simp only [hparse, hlen, ↓reduceIte, ih]

/-- Theorem 25 (Global Escape Injectivity):
    `escapeBytes` is injective on all byte sequences `List UInt8`. -/
theorem escapeBytes_injective {bs1 bs2 : List UInt8}
    (h : escapeBytes bs1 = escapeBytes bs2) : bs1 = bs2 := by
  have h1 := unescapeBytes_escapeBytes bs1
  have h2 := unescapeBytes_escapeBytes bs2
  rw [h] at h1
  rw [h1] at h2
  exact Option.some.inj h2

/-- Theorem 26 (Control-Char Escape Injectivity on `0x00..0x1F`):
    Any two distinct control bytes in `0x00..0x1F` produce distinct escaped byte sequences. -/
theorem ctrl_escape_injective (b1 b2 : UInt8) (_h1 : b1 < B_SPACE) (_h2 : b2 < B_SPACE)
    (heq : escapeByte b1 = escapeByte b2) : b1 = b2 := by
  have h : escapeBytes [b1] = escapeBytes [b2] := by
    simp [escapeBytes, heq]
  have hlist := escapeBytes_injective h
  exact (List.cons.inj hlist).1

/-! ============================================================================
    PART 4: C36 — INTEGER-ALGEBRA `alg_pow(base, exp)` `#invalidExponent` TOTALITY
    ============================================================================ -/

/-- Integer Hurwitz division algebra kinds supported by Stage 1 `lower_num_alg.zed`. -/
inductive AlgKind where
  | complexInt
  | quatInt
  | octInt
  deriving Repr, DecidableEq

/-- Integer Hurwitz division algebra values (`ComplexInt`, `QuatInt`, `OctInt`). -/
inductive AlgVal where
  | mkComplex (r i : Int)
  | mkQuat (r i j k : Int)
  | mkOct (e0 e1 e2 e3 e4 e5 e6 e7 : Int)
  deriving Repr, DecidableEq

def AlgVal.kind : AlgVal → AlgKind
  | .mkComplex _ _             => .complexInt
  | .mkQuat _ _ _ _            => .quatInt
  | .mkOct _ _ _ _ _ _ _ _     => .octInt

def AlgKind.structName : AlgKind → String
  | .complexInt => "ComplexInt"
  | .quatInt    => "QuatInt"
  | .octInt     => "OctInt"

/-- Multiplicative identity for each integer Hurwitz algebra. -/
def algOne : AlgKind → AlgVal
  | .complexInt => .mkComplex 1 0
  | .quatInt    => .mkQuat 1 0 0 0
  | .octInt     => .mkOct 1 0 0 0 0 0 0 0

/-- Exact integer Hurwitz multiplication (Hamilton product for `QuatInt`, Cayley-Dickson for `OctInt`). -/
def algMul : AlgVal → AlgVal → AlgVal
  | .mkComplex a b, .mkComplex c d =>
      .mkComplex (a * c - b * d) (a * d + b * c)
  | .mkQuat a b c d, .mkQuat e f g h =>
      .mkQuat
        (a * e - b * f - c * g - d * h)
        (a * f + b * e + c * h - d * g)
        (a * g - b * h + c * e + d * f)
        (a * h + b * g - c * f + d * e)
  | .mkOct a0 a1 a2 a3 a4 a5 a6 a7, .mkOct b0 b1 b2 b3 b4 b5 b6 b7 =>
      .mkOct
        (a0*b0 - a1*b1 - a2*b2 - a3*b3 - a4*b4 - a5*b5 - a6*b6 - a7*b7)
        (a0*b1 + a1*b0 + a2*b3 - a3*b2 + a4*b5 - a5*b4 - a6*b7 + a7*b6)
        (a0*b2 - a1*b3 + a2*b0 + a3*b1 + a4*b6 + a5*b7 - a6*b4 - a7*b5)
        (a0*b3 + a1*b2 - a2*b1 + a3*b0 + a4*b7 - a5*b6 + a6*b5 - a7*b4)
        (a0*b4 - a1*b5 - a2*b6 - a3*b7 + a4*b0 + a5*b1 + a6*b2 + a7*b3)
        (a0*b5 + a1*b4 - a2*b7 + a3*b6 - a4*b1 + a5*b0 - a6*b3 + a7*b2)
        (a0*b6 + a1*b7 + a2*b4 - a3*b5 - a4*b2 + a5*b3 + a6*b0 - a7*b1)
        (a0*b7 - a1*b6 + a2*b5 + a3*b4 - a4*b3 - a5*b2 + a6*b1 + a7*b0)
  | x, _ => x

/-- Reference repeated multiplication `base ^ n` for natural-number exponents `n : Nat`. -/
def algPowNat (base : AlgVal) : Nat → AlgVal
  | 0     => algOne base.kind
  | n + 1 => algMul base (algPowNat base n)

/-- Fast exponentiation by squaring for natural-number exponents. -/
def algPowFast (base : AlgVal) : Nat → AlgVal
  | 0 => algOne base.kind
  | n + 1 =>
      let m := n + 1
      if m % 2 == 0 then
        let h := algPowFast base (m / 2)
        algMul h h
      else
        algMul base (algPowFast base n)
termination_by n => n

/-- Exact result type of checked integer `alg_pow`: `AlgVal | #invalidExponent`. -/
inductive AlgPowResult where
  | ok (v : AlgVal)
  | invalidExponent
  deriving Repr, DecidableEq

/-- Checked `alg_pow(base, exp)` (`emit_int_alg_pow_checked` in `lower_num_alg.zed`):
    total over all `exp : Int`; returns `#invalidExponent` iff `exp < 0`. -/
def algPow (base : AlgVal) (exp : Int) : AlgPowResult :=
  if exp < 0 then
    .invalidExponent
  else
    .ok (algPowNat base exp.toNat)

/-- Static Stage 1 return type emitted by `emit_int_alg_pow_checked`:
    `#union([#struct(sn), #atom("invalidExponent")])`. -/
def algPowReturnType (k : AlgKind) : S1Type :=
  .tUnion (.tStruct k.structName) (.tAtom "invalidExponent")

/-- Map `AlgPowResult` into Stage 1 `RtVal` tagged union representation. -/
def algPowResultToRtVal (addr : HeapAddr) : AlgPowResult → RtVal
  | .ok v            => .vRcPtr addr (.tStruct v.kind.structName)
  | .invalidExponent => .vAtom "invalidExponent"

/-- Theorem 27 (Left Identity of `algOne`): `algMul (algOne x.kind) x = x`. -/
theorem algMul_one_left (x : AlgVal) : algMul (algOne x.kind) x = x := by
  cases x with
  | mkComplex r i =>
      simp [AlgVal.kind, algOne, algMul]
  | mkQuat r i j k =>
      simp [AlgVal.kind, algOne, algMul]
  | mkOct e0 e1 e2 e3 e4 e5 e6 e7 =>
      simp [AlgVal.kind, algOne, algMul]

/-- Theorem 28 (Right Identity of `algOne`): `algMul x (algOne x.kind) = x`. -/
theorem algMul_one_right (x : AlgVal) : algMul x (algOne x.kind) = x := by
  cases x with
  | mkComplex r i =>
      simp [AlgVal.kind, algOne, algMul]
  | mkQuat r i j k =>
      simp [AlgVal.kind, algOne, algMul]
  | mkOct e0 e1 e2 e3 e4 e5 e6 e7 =>
      simp [AlgVal.kind, algOne, algMul]

/-- Theorem 29 (Kind Preservation of `algMul` and `algPowNat`):
    `algPowNat base n` always stays in the same Hurwitz algebra kind `base.kind`. -/
theorem algPowNat_kind (base : AlgVal) (n : Nat) :
    (algPowNat base n).kind = base.kind := by
  induction n with
  | zero =>
      cases base <;> rfl
  | succ k ih =>
      simp only [algPowNat]
      cases base <;> cases h : algPowNat _ k <;> simp_all [AlgVal.kind, algMul]

/-- Theorem 30 (C36 Negative Exponent Always `#invalidExponent`):
    For EVERY algebra value `base` and EVERY `exp < 0`, `algPow base exp = .invalidExponent`. -/
theorem algPow_neg_invalid (base : AlgVal) (exp : Int) (hneg : exp < 0) :
    algPow base exp = .invalidExponent := by
  simp [algPow, hneg]

/-- Theorem 31 (C36 Non-Negative Exponent Exact Repeated Multiplication):
    For EVERY algebra value `base` and EVERY `n : Nat`,
    `algPow base (Int.ofNat n) = .ok (algPowNat base n)`. -/
theorem algPow_nonneg_exact (base : AlgVal) (n : Nat) :
    algPow base (Int.ofNat n) = .ok (algPowNat base n) := by
  simp [algPow]

/-- Theorem 32 (C36 Exact Characterization & Totality):
    `algPow base exp = .invalidExponent ↔ exp < 0`, and for every `exp : Int` either
    `exp < 0 ∧ algPow base exp = .invalidExponent` or
    `∃ n : Nat, exp = Int.ofNat n ∧ algPow base exp = .ok (algPowNat base n)`. -/
theorem algPow_total_iff (base : AlgVal) (exp : Int) :
    (algPow base exp = .invalidExponent ↔ exp < 0) ∧
    ((exp < 0 ∧ algPow base exp = .invalidExponent) ∨
     (∃ n : Nat, exp = Int.ofNat n ∧ algPow base exp = .ok (algPowNat base n))) := by
  cases exp with
  | ofNat n =>
      constructor
      · constructor
        · intro h
          simp [algPow] at h
        · intro hneg
          exact absurd hneg (by simp)
      · right
        exact ⟨n, rfl, algPow_nonneg_exact base n⟩
  | negSucc n =>
      have hneg : Int.negSucc n < 0 := Int.negSucc_lt_zero n
      constructor
      · constructor
        · intro _
          exact hneg
        · intro _
          exact algPow_neg_invalid base (Int.negSucc n) hneg
      · left
        exact ⟨hneg, algPow_neg_invalid base (Int.negSucc n) hneg⟩

/-- Theorem 33 (`algPow` Base Cases `0` and `1`):
    `algPow base 0 = .ok (algOne base.kind)` and `algPow base 1 = .ok base`. -/
theorem algPow_zero_and_one (base : AlgVal) :
    algPow base 0 = .ok (algOne base.kind) ∧ algPow base 1 = .ok base := by
  constructor
  · exact algPow_nonneg_exact base 0
  · have h1 : algPow base 1 = .ok (algPowNat base 1) := algPow_nonneg_exact base 1
    rw [h1]
    simp [algPowNat, algMul_one_right]

/-- Theorem 34 (Associativity of `ComplexInt` Multiplication). -/
theorem algMul_complex_assoc (a b c d e f : Int) :
    algMul (algMul (.mkComplex a b) (.mkComplex c d)) (.mkComplex e f) =
    algMul (.mkComplex a b) (algMul (.mkComplex c d) (.mkComplex e f)) := by
  simp only [algMul, AlgVal.mkComplex.injEq]
  constructor <;> simp [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul, Int.mul_assoc] <;> omega

/-- Theorem 35 (Power Addition Law for `ComplexInt`):
    `algMul (algPowNat z m) (algPowNat z n) = algPowNat z (m + n)`. -/
theorem algPowNat_complex_add (r i : Int) (m n : Nat) :
    algMul (algPowNat (.mkComplex r i) m) (algPowNat (.mkComplex r i) n) =
    algPowNat (.mkComplex r i) (m + n) := by
  induction m with
  | zero =>
      simp only [algPowNat, Nat.zero_add]
      have hk : (algPowNat (.mkComplex r i) n).kind = .complexInt :=
        algPowNat_kind (.mkComplex r i) n
      have h1 := algMul_one_left (algPowNat (.mkComplex r i) n)
      rwa [hk] at h1
  | succ k ih =>
      simp only [algPowNat, Nat.succ_add]
      have hkm : ∃ a b, algPowNat (.mkComplex r i) k = .mkComplex a b := by
        have hk := algPowNat_kind (.mkComplex r i) k
        cases h : algPowNat (.mkComplex r i) k <;> simp_all [AlgVal.kind]
      have hkn : ∃ c d, algPowNat (.mkComplex r i) n = .mkComplex c d := by
        have hk := algPowNat_kind (.mkComplex r i) n
        cases h : algPowNat (.mkComplex r i) n <;> simp_all [AlgVal.kind]
      rcases hkm with ⟨a, b, ha⟩
      rcases hkn with ⟨c, d, hc⟩
      rw [ha, hc] at ih ⊢
      rw [algMul_complex_assoc, ih]

/-- Theorem 36 (Fast Binary Exponentiation Equals Repeated Multiplication for `ComplexInt`):
    For EVERY `z = mkComplex r i` and EVERY `n : Nat`, `algPowFast z n = algPowNat z n`. -/
theorem algPowFast_eq_algPowNat_complex (r i : Int) (n : Nat) :
    algPowFast (.mkComplex r i) n = algPowNat (.mkComplex r i) n := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
      cases n with
      | zero =>
          simp [algPowFast, algPowNat]
      | succ k =>
          conv => lhs; unfold algPowFast
          dsimp only
          split
          · rename_i heven
            have hmod : (k + 1) % 2 = 0 := eq_of_beq heven
            have hlt : (k + 1) / 2 < k + 1 := by omega
            have hhalf := ih ((k + 1) / 2) hlt
            rw [hhalf, algPowNat_complex_add]
            have hsum : (k + 1) / 2 + (k + 1) / 2 = k + 1 := by omega
            rw [hsum]
          · have hlt : k < k + 1 := Nat.lt_succ_self k
            rw [ih k hlt]
            rfl

/-- Theorem 37 (C36 Static Return-Type Soundness):
    For EVERY `base : AlgVal`, `exp : Int`, and heap address `addr`, the runtime value produced
    by `algPow base exp` is well-typed at `algPowReturnType base.kind = #union([#struct(sn), #atom("invalidExponent")])`. -/
theorem algPow_static_type_sound (base : AlgVal) (exp : Int) (addr : HeapAddr) :
    HasRtType (algPowResultToRtVal addr (algPow base exp)) (algPowReturnType base.kind) := by
  unfold algPow algPowReturnType
  split
  · simp only [algPowResultToRtVal]
    exact .vUnionR .vAtom
  · simp only [algPowResultToRtVal]
    have hk : (algPowNat base exp.toNat).kind = base.kind := algPowNat_kind base exp.toNat
    rw [hk]
    exact .vUnionL (.vRcPtr rfl)

/-- Theorem 38 (Concrete C36 Witnesses across `ComplexInt`, `QuatInt`, and `OctInt`):
    Verifies `i^4 = 1`, `j^2 = -1`, `e1^2 = -1`, and negative exponents return `#invalidExponent`. -/
theorem algPow_concrete_witnesses :
    algPow (.mkComplex 0 1) 4 = .ok (.mkComplex 1 0) ∧
    algPow (.mkComplex 0 1) (-1) = .invalidExponent ∧
    algPow (.mkQuat 0 0 1 0) 2 = .ok (.mkQuat (-1) 0 0 0) ∧
    algPow (.mkQuat 0 0 1 0) (-5) = .invalidExponent ∧
    algPow (.mkOct 0 1 0 0 0 0 0 0) 2 = .ok (.mkOct (-1) 0 0 0 0 0 0 0) ∧
    algPow (.mkOct 0 1 0 0 0 0 0 0) (-99) = .invalidExponent := by
  decide

/-! ============================================================================
    PART 5: UNIFIED MASTER SOUNDNESS THEOREM (S29 / S30 / C35 / C36)
    ============================================================================ -/

/-- Theorem 39 (Master Soundness Theorem for Stage 1 S29/S30 & C35/C36):
    Combines all four verified guarantees:
    1. **S29/S30**: Body-first return-type inference preserves RC liveness across call boundaries
       (no UAF on `#tag(rc_val)` and no raw-address leak on indexed `arr[i]` / `map[k]`).
    2. **C35 Linear Code Size**: Memoized `emitTypeSer` emits `≤ |decls|` functions vs `≥ k^d` inlining.
    3. **C35 Depth-Unbounded Fidelity & Escape Injectivity**: Every `f64` leaf at arbitrary depth `n`
       formats as `tokF64` (zero `tokRawBits`), and byte/control-char escaping is globally injective.
    4. **C36 `alg_pow` Totality**: `algPow base exp` is total on `Int`, returns `#invalidExponent`
       iff `exp < 0`, matches exact repeated multiplication for `exp ≥ 0`, and satisfies its static
       union type `#union([#struct(sn), #atom("invalidExponent")])`. -/
theorem stage1_s29_s30_c35_c36_master_soundness :
    -- (1) S29/S30 call-boundary RC liveness
    (∀ (h : RcHeap) (v : RtVal) (τ : S1Type) (a : HeapAddr),
      HasRtType v τ → rtValAddr? v = some a → h a ≥ 1 →
      transferAcrossCallBoundary h τ v a = h a ∧ transferAcrossCallBoundary h τ v a ≥ 1) ∧
    -- (2) C35 linear code size vs exponential inlining
    (∀ (decls : List TypeDecl), (emitTypeSer decls).length ≤ decls.length) ∧
    (∀ (k d : Nat), inlineSerSize k d ≥ k ^ d) ∧
    -- (3) C35 depth-unbounded f64 fidelity & escape injectivity
    (∀ (bits : UInt64) (n : Nat),
      SerTok.tokF64 bits ∈ execMemoSer (deepF64List bits n) ∧
      noRawBits (execMemoSer (deepF64List bits n))) ∧
    (∀ (bs1 bs2 : List UInt8), escapeBytes bs1 = escapeBytes bs2 → bs1 = bs2) ∧
    -- (4) C36 alg_pow totality, exactness, and static type soundness
    (∀ (base : AlgVal) (exp : Int) (addr : HeapAddr),
      (algPow base exp = .invalidExponent ↔ exp < 0) ∧
      HasRtType (algPowResultToRtVal addr (algPow base exp)) (algPowReturnType base.kind)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h v τ a ht haddr hlive
    exact call_boundary_preserves_liveness h v τ a ht haddr hlive
  · exact emitTypeSer_linear_code_size
  · exact inlineSerSize_ge_pow
  · exact execMemoSer_deep_f64_present
  · intro bs1 bs2 heq
    exact escapeBytes_injective heq
  · intro base exp addr
    exact ⟨(algPow_total_iff base exp).1, algPow_static_type_sound base exp addr⟩

end ZedVerify.Stage1S29S30C35C36TypeSerSound
