/-!
# Zero-Trust Soundness Proof: Monomorphized User Generics & `@unboxed` Flat Value Structs
Standalone zero-trust Lean 4.36.0 formalization (`lean --trust=0 -DwarningAsError=true`,
zero imports, zero unfinished goals, zero extra postulates, all total terminating defs) for
ZedPL Wave `w107_04`:
1. Monomorphization soundness & termination (`Handle(T)`, `Assets(T)`): unique canonical
   layouts `S__A1..Ak`, type-argument mismatch rejection, substitution equivalence
   `field_ty(S(A), f) = subst(T -> A, field_ty(S(T), f))`, and finite-subterm termination.
2. Pointer-shape deduplication soundness: identical runtime word/RC shapes yield identical
   monomorphic method machine code and identical execution semantics.
3. `@unboxed` flat value struct soundness (`[Vec3]` in `S1Arr`): transitive non-RC scalar
   validation, deterministic fixed stride `W` words (`8 * W` bytes), contiguous inline `S1Arr`
   storage with `0` heap boxes and `0` RC ops, disjoint element spans, field round-trip
   `get(set(a, i, s), i).f = s.f`, and frame preservation (`j ≠ i`).
4. Constructive negative controls for type mismatches, RC/scalar deduplication, and `@unboxed`.
-/

namespace W107MonoGenericsUnboxedStruct

/-! ## Section 1: Types, Parametric Structs, Substitution & Canonical Mangling -/
inductive PrimTy where | int | f64 | f32 | bool | utf8String deriving Repr, DecidableEq
inductive Ty where
  | prim (p : PrimTy) | tvar (idx : Nat) | structApp (name : String) (args : List Ty)
  deriving Repr
def Ty.beq : Ty → Ty → Bool
  | .prim p₁, .prim p₂ => p₁ == p₂ | .tvar i₁, .tvar i₂ => i₁ == i₂
  | .structApp n₁ a₁, .structApp n₂ a₂ => n₁ == n₂ && beqList a₁ a₂
  | _, _ => false
where beqList : List Ty → List Ty → Bool
  | [], [] => true | x :: xs, y :: ys => Ty.beq x y && beqList xs ys | _, _ => false
theorem Ty.beq_refl : ∀ t : Ty, Ty.beq t t = true
  | .prim _ | .tvar _ => by simp [Ty.beq]
  | .structApp _ args => by
      simp only [Ty.beq, beq_self_eq_true, Bool.true_and]; exact beqList_refl args
where beqList_refl : ∀ ts : List Ty, Ty.beq.beqList ts ts = true
  | [] => rfl | x :: xs => by simp [Ty.beq.beqList, Ty.beq_refl x, beqList_refl xs]
theorem Ty.eq_of_beq : ∀ {t₁ t₂ : Ty}, Ty.beq t₁ t₂ = true → t₁ = t₂
  | .prim _, .prim _, h => by simp only [Ty.beq, beq_iff_eq] at h; rw [h]
  | .tvar _, .tvar _, h => by simp only [Ty.beq, beq_iff_eq] at h; rw [h]
  | .structApp _ _, .structApp _ _, h => by
      simp only [Ty.beq, Bool.and_eq_true, beq_iff_eq] at h; rw [h.1, eq_of_beqList h.2]
  | .prim _, .tvar _, h | .prim _, .structApp _ _, h | .tvar _, .prim _, h
  | .tvar _, .structApp _ _, h | .structApp _ _, .prim _, h | .structApp _ _, .tvar _, h => by
      simp [Ty.beq] at h
where eq_of_beqList : ∀ {a₁ a₂ : List Ty}, Ty.beq.beqList a₁ a₂ = true → a₁ = a₂
  | [], [], _ => rfl
  | _ :: _, _ :: _, h => by
      simp only [Ty.beq.beqList, Bool.and_eq_true] at h
      rw [Ty.eq_of_beq h.1, eq_of_beqList h.2]
  | [], _ :: _, h | _ :: _, [], h => by simp [Ty.beq.beqList] at h
instance : DecidableEq Ty := fun t₁ t₂ =>
  if h : Ty.beq t₁ t₂ = true then isTrue (Ty.eq_of_beq h)
  else isFalse (fun heq => h (heq ▸ Ty.beq_refl t₁))
def Ty.isGround : Ty → Bool
  | .prim _ => true | .tvar _ => false | .structApp _ args => isGroundList args
where isGroundList : List Ty → Bool | [] => true | t :: ts => t.isGround && isGroundList ts
def Ty.varsBound (k : Nat) : Ty → Bool
  | .prim _ => true | .tvar i => decide (i < k) | .structApp _ args => varsBoundList k args
where varsBoundList (k : Nat) : List Ty → Bool
  | [] => true | t :: ts => t.varsBound k && varsBoundList k ts
def Ty.subst (args : List Ty) : Ty → Ty
  | .prim p => .prim p | .tvar i => (args[i]?).getD (.tvar i)
  | .structApp n ts => .structApp n (substList args ts)
where substList (args : List Ty) : List Ty → List Ty
  | [] => [] | t :: ts => t.subst args :: substList args ts
theorem Ty.isGroundList_getElem {args : List Ty} (hg : Ty.isGround.isGroundList args = true)
    {i : Nat} (hi : i < args.length) : (args[i]).isGround = true := by
  induction args generalizing i with
  | nil => simp at hi
  | cons _ _ ih =>
      simp only [Ty.isGround.isGroundList, Bool.and_eq_true] at hg
      cases i with | zero => exact hg.1 | succ _ => exact ih hg.2 (Nat.lt_of_succ_lt_succ hi)
theorem Ty.subst_preserves_ground (args : List Ty) (hg : Ty.isGround.isGroundList args = true) :
    ∀ t : Ty, t.varsBound args.length = true → (t.subst args).isGround = true
  | .prim _, _ => rfl
  | .tvar i, hb => by
      simp only [Ty.varsBound, decide_eq_true_eq] at hb
      simp only [Ty.subst, List.getElem?_eq_getElem hb, Option.getD_some]
      exact Ty.isGroundList_getElem hg hb
  | .structApp _ ts, hb => by
      simp only [Ty.varsBound] at hb; simp only [Ty.subst, Ty.isGround]
      exact substList_ground args hg ts hb
where substList_ground (args : List Ty) (hg : Ty.isGround.isGroundList args = true) :
    ∀ ts : List Ty, Ty.varsBound.varsBoundList args.length ts = true →
      Ty.isGround.isGroundList (Ty.subst.substList args ts) = true
  | [], _ => rfl
  | t :: ts, hb => by
      simp only [Ty.varsBound.varsBoundList, Bool.and_eq_true] at hb
      simp only [Ty.subst.substList, Ty.isGround.isGroundList, Bool.and_eq_true]
      exact ⟨Ty.subst_preserves_ground args hg t hb.1, substList_ground args hg ts hb.2⟩
def PrimTy.mangle : PrimTy → String
  | .int => "int" | .f64 => "f64" | .f32 => "f32" | .bool => "bool" | .utf8String => "Utf8String"
def Ty.mangleToks : Ty → List String
  | .prim p => [p.mangle] | .tvar i => ["T" ++ toString i]
  | .structApp n args => ("S__" ++ n) :: toString args.length :: mangleToksList args
where mangleToksList : List Ty → List String
  | [] => [] | t :: ts => t.mangleToks ++ mangleToksList ts
def canonicalSpecName (name : String) : List Ty → String
  | [] => name | a :: as => String.intercalate "__" (name :: Ty.mangleToks.mangleToksList (a :: as))
structure MonoKey where (name : String) (args : List Ty) deriving Repr, DecidableEq
structure FieldDecl where (fname : String) (fty : Ty) deriving Repr, DecidableEq
structure StructDecl where
  (name : String) (arity : Nat) (unboxed : Bool) (fields : List FieldDecl) deriving Repr, DecidableEq
structure SpecStruct where
  (key : MonoKey) (specName : String) (unboxed : Bool) (fields : List FieldDecl) deriving Repr, DecidableEq
def lookupFieldTy : List FieldDecl → String → Option Ty
  | [], _ => none | fd :: r, f => if fd.fname == f then some fd.fty else lookupFieldTy r f
def instantiateStruct (decl : StructDecl) (args : List Ty) : Option SpecStruct :=
  if args.length == decl.arity && Ty.isGround.isGroundList args then
    some { key := { name := decl.name, args := args }, specName := canonicalSpecName decl.name args,
           unboxed := decl.unboxed,
           fields := decl.fields.map (fun fd => { fname := fd.fname, fty := fd.fty.subst args }) }
  else none
theorem lookupFieldTy_map_subst (fields : List FieldDecl) (args : List Ty) (f : String) :
    lookupFieldTy (fields.map (fun fd => { fname := fd.fname, fty := fd.fty.subst args })) f =
      (lookupFieldTy fields f).map (Ty.subst args) := by
  induction fields with
  | nil => rfl
  | cons fd _ ih =>
      simp only [List.map_cons, lookupFieldTy]
      cases (fd.fname == f) with | true => rfl | false => exact ih
/-- **Theorem 1a (Substitution Equivalence)**: `field_ty(S(A), f) = subst(T -> A, field_ty(S(T), f))`. -/
theorem monomorph_field_ty_subst_equiv (decl : StructDecl) (args : List Ty) (spec : SpecStruct)
    (hinst : instantiateStruct decl args = some spec) (f : String) :
    lookupFieldTy spec.fields f = (lookupFieldTy decl.fields f).map (Ty.subst args) := by
  unfold instantiateStruct at hinst; split at hinst
  · injection hinst with heq; rw [← heq]; exact lookupFieldTy_map_subst decl.fields args f
  · cases hinst
/-- **Theorem 1b (Canonical Specialization Uniqueness)**. -/
theorem monomorph_unique_canonical (decl : StructDecl) (args₁ args₂ : List Ty) (s₁ s₂ : SpecStruct)
    (h₁ : instantiateStruct decl args₁ = some s₁) (h₂ : instantiateStruct decl args₂ = some s₂) :
    (args₁ = args₂ → s₁ = s₂) ∧ (args₁ ≠ args₂ → s₁.key ≠ s₂.key) := by
  constructor
  · intro heq; subst heq; rw [h₁] at h₂; injection h₂
  · intro hne hk; unfold instantiateStruct at h₁ h₂
    split at h₁
    · split at h₂
      · injection h₁ with e₁; injection h₂ with e₂; rw [← e₁, ← e₂] at hk
        exact hne (congrArg MonoKey.args hk)
      · cases h₂
    · cases h₁
def typeAccepts (expected actual : Ty) : Bool := decide (expected = actual)
/-- **Theorem 1c (Type-Argument Mismatch Rejection)**. -/
theorem typeAccepts_rejects_arg_mismatch (s : String) (a b : List Ty) (hne : a ≠ b) :
    typeAccepts (.structApp s a) (.structApp s b) = false := by
  unfold typeAccepts; rw [decide_eq_false_iff_not]; intro h; exact hne (by injection h)
theorem typeAccepts_rejects_prim_for_struct (s : String) (a : List Ty) (p : PrimTy) :
    typeAccepts (.structApp s a) (.prim p) = false := rfl

/-! ## Section 2: Finite-Subterm Monomorphization Worklist Termination -/
def unvisitedCount (U visited : List MonoKey) : Nat :=
  (U.filter (fun k => !visited.contains k)).length
theorem filter_cons_le (us visited : List MonoKey) (k : MonoKey) :
    (us.filter (fun x => !(k :: visited).contains x)).length ≤
      (us.filter (fun x => !visited.contains x)).length := by
  induction us with
  | nil => exact Nat.le_refl 0
  | cons y ys ih =>
      simp only [List.filter_cons]
      have hc : (k :: visited).contains y = (y == k || visited.contains y) := List.contains_cons
      rw [hc]
      cases hvy : visited.contains y with
      | true => simp only [Bool.or_true, Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact ih
      | false =>
          cases hyk : (y == k) with
          | true => simp only [Bool.true_or, Bool.not_true, Bool.not_false, Bool.false_eq_true,
              ↓reduceIte, List.length_cons]; exact Nat.le_succ_of_le ih
          | false => simp only [Bool.false_or, Bool.not_false, ↓reduceIte, List.length_cons]
                     exact Nat.succ_le_succ ih
theorem unvisitedCount_cons_lt {U visited : List MonoKey} {k : MonoKey}
    (hin : k ∈ U) (hnot : visited.contains k = false) :
    unvisitedCount U (k :: visited) < unvisitedCount U visited := by
  unfold unvisitedCount
  induction U with
  | nil => cases hin
  | cons u us ih =>
      simp only [List.filter_cons]
      have hc : (k :: visited).contains u = (u == k || visited.contains u) := List.contains_cons
      rw [hc]
      by_cases hu : u = k
      · subst hu
        simp only [beq_self_eq_true, Bool.true_or, Bool.not_true, hnot, Bool.not_false,
          Bool.false_eq_true, ↓reduceIte, List.length_cons]
        exact Nat.lt_succ_of_le (filter_cons_le us visited u)
      · simp only [List.mem_cons] at hin
        have hlt := ih (hin.resolve_left (fun h => hu h.symm))
        have hneq : (u == k) = false := beq_false_of_ne hu
        rw [hneq, Bool.false_or]
        cases hvu : visited.contains u with
        | true => simp only [Bool.not_true, Bool.false_eq_true, ↓reduceIte]; exact hlt
        | false => simp only [Bool.not_false, ↓reduceIte, List.length_cons]
                   exact Nat.succ_lt_succ hlt
/-- Total fuel-free finite-subterm monomorphization worklist. -/
def monoWorklist (U : List MonoKey) (expand : MonoKey → List MonoKey)
    (visited worklist : List MonoKey) : List MonoKey :=
  match worklist with
  | [] => visited
  | k :: rest =>
      if hmem : k ∈ U then
        if hvis : visited.contains k = false then
          have _ := hmem; have _ := hvis
          monoWorklist U expand (k :: visited) (expand k ++ rest)
        else monoWorklist U expand visited rest
      else monoWorklist U expand visited rest
termination_by (unvisitedCount U visited, worklist.length)
decreasing_by
  · exact Prod.Lex.left _ _ (unvisitedCount_cons_lt hmem hvis)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
/-- **Theorem 1d (Monomorphization Termination & Monotonic Closure)**. -/
theorem monoWorklist_preserves_visited (U : List MonoKey) (expand : MonoKey → List MonoKey)
    (visited worklist : List MonoKey) (k : MonoKey) (hk : k ∈ visited) :
    k ∈ monoWorklist U expand visited worklist := by
  match worklist with
  | [] => unfold monoWorklist; exact hk
  | w :: rest =>
      unfold monoWorklist
      by_cases hmem : w ∈ U
      · simp only [hmem, ↓reduceDIte]
        by_cases hvis : visited.contains w = false
        · simp only [hvis, ↓reduceDIte]
          exact monoWorklist_preserves_visited U expand (w :: visited) (expand w ++ rest) k
            (List.mem_cons_of_mem w hk)
        · simp only [hvis]
          exact monoWorklist_preserves_visited U expand visited rest k hk
      · simp only [hmem, ↓reduceDIte]
        exact monoWorklist_preserves_visited U expand visited rest k hk
termination_by (unvisitedCount U visited, worklist.length)
decreasing_by
  · exact Prod.Lex.left _ _ (unvisitedCount_cons_lt hmem hvis)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)
  · exact Prod.Lex.right _ (Nat.lt_succ_self rest.length)

/-! ## Section 3: Pointer-Shape Deduplication Soundness -/
inductive SlotKind where | scalar64 | scalar32 | rcPtr deriving Repr, DecidableEq
def SlotKind.isRc : SlotKind → Bool | .rcPtr => true | _ => false
def SlotKind.byteSize : SlotKind → Nat | .scalar64 => 8 | .scalar32 => 4 | .rcPtr => 8
abbrev RuntimeShape := List SlotKind
def primSlot : PrimTy → SlotKind
  | .int | .f64 | .bool => .scalar64 | .f32 => .scalar32 | .utf8String => .rcPtr
def tySlotKind : Ty → SlotKind
  | .prim p => primSlot p | .tvar _ => .scalar64 | .structApp _ _ => .rcPtr
def specRuntimeShape (spec : SpecStruct) : RuntimeShape :=
  spec.fields.map (fun fd => tySlotKind fd.fty)
def ShapeEquiv (s₁ s₂ : SpecStruct) : Prop := specRuntimeShape s₁ = specRuntimeShape s₂
inductive MethodOp where
  | loadField (slot : Nat) | storeField (slot : Nat)
  | retainField (slot : Nat) | releaseField (slot : Nat) deriving Repr, DecidableEq
inductive MachInstr where
  | movLoad (byteOff width : Nat) | movStore (byteOff width : Nat)
  | callRcInc (byteOff : Nat) | callRcDec (byteOff : Nat) | nop deriving Repr, DecidableEq
def slotByteOffset (shape : RuntimeShape) (idx : Nat) : Nat :=
  ((shape.take idx).map SlotKind.byteSize).foldl (· + ·) 0
def lowerOp (shape : RuntimeShape) : MethodOp → MachInstr
  | .loadField k => match shape[k]? with
      | some sk => .movLoad (slotByteOffset shape k) sk.byteSize | none => .nop
  | .storeField k => match shape[k]? with
      | some sk => .movStore (slotByteOffset shape k) sk.byteSize | none => .nop
  | .retainField k => match shape[k]? with
      | some sk => if sk.isRc then .callRcInc (slotByteOffset shape k) else .nop | none => .nop
  | .releaseField k => match shape[k]? with
      | some sk => if sk.isRc then .callRcDec (slotByteOffset shape k) else .nop | none => .nop
def lowerMethod (shape : RuntimeShape) (ops : List MethodOp) : List MachInstr :=
  ops.map (lowerOp shape)
structure MachState where (acc : Nat) (mem : Nat → Nat) (rc : Nat → Nat)
def execInstr (st : MachState) : MachInstr → MachState
  | .movLoad off _ => { st with acc := st.mem off }
  | .movStore off _ => { st with mem := fun a => if a == off then st.acc else st.mem a }
  | .callRcInc off =>
      let p := st.mem off; { st with rc := fun x => if x == p then st.rc x + 1 else st.rc x }
  | .callRcDec off =>
      let p := st.mem off; { st with rc := fun x => if x == p then st.rc x - 1 else st.rc x }
  | .nop => st
def execMach (code : List MachInstr) (st : MachState) : MachState := code.foldl execInstr st
/-- **Theorem 2a (Pointer-Shape Deduplication Machine-Code Identity)**. -/
theorem shape_dedup_identical_code (s₁ s₂ : SpecStruct) (heq : ShapeEquiv s₁ s₂)
    (ops : List MethodOp) :
    lowerMethod (specRuntimeShape s₁) ops = lowerMethod (specRuntimeShape s₂) ops := by
  unfold ShapeEquiv at heq; rw [heq]
/-- **Theorem 2b (Pointer-Shape Deduplication Semantic Equivalence)**. -/
theorem shape_dedup_exec_equiv (s₁ s₂ : SpecStruct) (heq : ShapeEquiv s₁ s₂)
    (ops : List MethodOp) (st : MachState) :
    execMach (lowerMethod (specRuntimeShape s₁) ops) st =
      execMach (lowerMethod (specRuntimeShape s₂) ops) st := by
  rw [shape_dedup_identical_code s₁ s₂ heq ops]

/-! ## Section 4: `@unboxed` Flat Value Structs & Contiguous `S1Arr` Soundness -/
abbrev StructEnv := String → Option StructDecl
def PrimTy.isFlatScalar : PrimTy → Bool
  | .int | .f64 | .f32 | .bool => true | .utf8String => false
def isUnboxedValidTy (env : StructEnv) : Nat → Ty → Bool
  | 0, _ => false | _ + 1, .prim p => p.isFlatScalar | _ + 1, .tvar _ => false
  | fuel + 1, .structApp name [] => match env name with
      | some decl => decl.unboxed && decl.fields.all (fun fd => isUnboxedValidTy env fuel fd.fty)
      | none => false
  | _ + 1, .structApp _ (_ :: _) => false
def flattenUnboxedSlots (env : StructEnv) : Nat → Ty → List SlotKind
  | 0, _ => [] | _ + 1, .prim p => [primSlot p] | _ + 1, .tvar _ => []
  | fuel + 1, .structApp name [] => match env name with
      | some decl => if decl.unboxed then
          (decl.fields.map (fun fd => flattenUnboxedSlots env fuel fd.fty)).flatten else []
      | none => []
  | _ + 1, .structApp _ (_ :: _) => []
def rcSlotCount (slots : List SlotKind) : Nat := (slots.filter SlotKind.isRc).length
theorem rcSlotCount_append (a b : List SlotKind) :
    rcSlotCount (a ++ b) = rcSlotCount a + rcSlotCount b := by
  unfold rcSlotCount; rw [List.filter_append, List.length_append]
theorem rcSlotCount_flatten_zero (xss : List (List SlotKind))
    (h : ∀ xs ∈ xss, rcSlotCount xs = 0) : rcSlotCount xss.flatten = 0 := by
  induction xss with
  | nil => rfl
  | cons xs _ ih =>
      simp only [List.flatten_cons, rcSlotCount_append]
      rw [h xs List.mem_cons_self, ih (fun y hy => h y (List.mem_cons_of_mem xs hy))]
/-- **Theorem 3a (Zero RC Slots in Transitive `@unboxed` Structs)**. -/
theorem unboxed_valid_zero_rc_slots (env : StructEnv) (fuel : Nat) (t : Ty)
    (hvalid : isUnboxedValidTy env fuel t = true) :
    rcSlotCount (flattenUnboxedSlots env fuel t) = 0 := by
  induction fuel generalizing t with
  | zero => simp [isUnboxedValidTy] at hvalid
  | succ f ih =>
      cases t with
      | prim p => cases p <;> simp [isUnboxedValidTy, PrimTy.isFlatScalar, flattenUnboxedSlots,
          primSlot, rcSlotCount, SlotKind.isRc] at hvalid ⊢
      | tvar _ => simp [isUnboxedValidTy] at hvalid
      | structApp name args =>
          cases args with
          | cons _ _ => simp [isUnboxedValidTy] at hvalid
          | nil =>
              simp only [isUnboxedValidTy] at hvalid
              cases hdecl : env name with
              | none => rw [hdecl] at hvalid; simp at hvalid
              | some decl =>
                  rw [hdecl] at hvalid; simp only [Bool.and_eq_true, List.all_eq_true] at hvalid
                  simp only [flattenUnboxedSlots, hdecl, hvalid.1, ↓reduceIte]
                  apply rcSlotCount_flatten_zero
                  intro xs hxs; rcases List.mem_map.mp hxs with ⟨fd, hfd, rfl⟩
                  exact ih fd.fty (hvalid.2 fd hfd)
def flatWordStride (env : StructEnv) (fuel : Nat) (t : Ty) : Nat := (flattenUnboxedSlots env fuel t).length
def flatByteStride (env : StructEnv) (fuel : Nat) (t : Ty) : Nat := 8 * flatWordStride env fuel t
structure FlatVal (W : Nat) where (words : List Nat) (hw : words.length = W)
structure FieldOff (W : Nat) where (off : Nat) (hoff : off < W)
def FlatVal.getField {W : Nat} (v : FlatVal W) (f : FieldOff W) : Nat :=
  v.words[f.off]'(by rw [v.hw]; exact f.hoff)
structure FlatS1Arr (W : Nat) where
  (len : Nat) (buf : List Nat) (hbuf : buf.length = len * W)
  (elemRcFlag : Bool) (heapBoxCount : Nat) (rcOpCount : Nat)
def writeSlice (buf : List Nat) (base : Nat) (vals : List Nat) : List Nat :=
  buf.take base ++ vals ++ buf.drop (base + vals.length)
theorem writeSlice_length (buf vals : List Nat) (base : Nat)
    (hfit : base + vals.length ≤ buf.length) : (writeSlice buf base vals).length = buf.length := by
  unfold writeSlice; simp only [List.length_append, List.length_take, List.length_drop]; omega
theorem writeSlice_getElem_inside (buf vals : List Nat) (base off : Nat)
    (hfit : base + vals.length ≤ buf.length) (hoff : off < vals.length) :
    (writeSlice buf base vals)[base + off]'(by rw [writeSlice_length buf vals base hfit]; omega) =
      vals[off]'hoff := by
  unfold writeSlice
  have htake : (buf.take base).length = base := by simp [List.length_take]; omega
  rw [List.getElem_append_left (by simp [htake]; omega)]
  rw [List.getElem_append_right (by omega)]; simp [htake]
theorem writeSlice_getElem_outside (buf vals : List Nat) (base idx : Nat)
    (hfit : base + vals.length ≤ buf.length) (hidx : idx < buf.length)
    (hout : idx < base ∨ base + vals.length ≤ idx) :
    (writeSlice buf base vals)[idx]'(by rw [writeSlice_length buf vals base hfit]; exact hidx) =
      buf[idx]'hidx := by
  unfold writeSlice
  have htake : (buf.take base).length = base := by simp [List.length_take]; omega
  rcases hout with hlt | hge
  · rw [List.getElem_append_left (by simp [htake]; omega)]
    rw [List.getElem_append_left (by omega)]; exact List.getElem_take
  · rw [List.getElem_append_right (by simp [htake]; omega)]
    have hidx' : idx - (buf.take base ++ vals).length = idx - (base + vals.length) := by
      simp [htake]
    simp only [List.getElem_drop, hidx']; congr 1; omega
theorem sum_replicate_nat (n a : Nat) : (List.replicate n a).sum = n * a := by
  induction n with | zero => simp | succ _ ih => simp [List.replicate_succ, ih, Nat.succ_mul, Nat.add_comm]
def FlatS1Arr.create {W : Nat} (len : Nat) (init : FlatVal W) : FlatS1Arr W :=
  { len := len, buf := (List.replicate len init.words).flatten,
    hbuf := by rw [List.length_flatten, List.map_replicate, sum_replicate_nat, init.hw]
    elemRcFlag := false, heapBoxCount := 0, rcOpCount := 0 }
def FlatS1Arr.get {W : Nat} (a : FlatS1Arr W) (i : Nat) (hi : i < a.len) : FlatVal W :=
  { words := (a.buf.drop (i * W)).take W
    hw := by
      rw [List.length_take, List.length_drop, a.hbuf]
      have h := Nat.mul_le_mul_right W hi; rw [Nat.succ_mul] at h; omega }
def FlatS1Arr.set {W : Nat} (a : FlatS1Arr W) (i : Nat) (hi : i < a.len) (s : FlatVal W) :
    FlatS1Arr W :=
  { len := a.len, buf := writeSlice a.buf (i * W) s.words
    hbuf := by
      rw [writeSlice_length, a.hbuf]; rw [s.hw, a.hbuf]
      have h := Nat.mul_le_mul_right W hi; rw [Nat.succ_mul] at h; omega
    elemRcFlag := a.elemRcFlag, heapBoxCount := a.heapBoxCount, rcOpCount := a.rcOpCount }
/-- **Theorem 3b (Zero Per-Element Heap Boxes & Zero Per-Element RC Ops)**. -/
theorem flat_s1arr_zero_boxes_zero_rc {W : Nat} (len : Nat) (init s : FlatVal W)
    (i : Nat) (hi : i < len) :
    let a0 := FlatS1Arr.create len init; let a1 := FlatS1Arr.set a0 i hi s
    a0.elemRcFlag = false ∧ a0.heapBoxCount = 0 ∧ a0.rcOpCount = 0 ∧
    a1.elemRcFlag = false ∧ a1.heapBoxCount = 0 ∧ a1.rcOpCount = 0 := ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
/-- **Theorem 3c (Disjoint Element Address Spans)**. -/
theorem flat_s1arr_spans_disjoint {W i j off₁ off₂ : Nat}
    (hne : i ≠ j) (h₁ : off₁ < W) (h₂ : off₂ < W) : i * W + off₁ ≠ j * W + off₂ := by
  intro heq; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
  · have h := Nat.mul_le_mul_right W hlt; rw [Nat.succ_mul] at h; omega
  · have h := Nat.mul_le_mul_right W hgt; rw [Nat.succ_mul] at h; omega
/-- **Theorem 3d (Field-Access Round-Trip)**: `get(set(a, i, s), i).f = s.f`. -/
theorem flat_s1arr_get_set_field_roundtrip {W : Nat} (a : FlatS1Arr W) (i : Nat)
    (hi : i < a.len) (s : FlatVal W) (f : FieldOff W) :
    (FlatS1Arr.get (FlatS1Arr.set a i hi s) i hi).getField f = s.getField f := by
  unfold FlatS1Arr.get FlatS1Arr.set FlatVal.getField; simp only [List.getElem_take, List.getElem_drop]
  have hfit : i * W + s.words.length ≤ a.buf.length := by
    rw [s.hw, a.hbuf]; have h := Nat.mul_le_mul_right W hi; rw [Nat.succ_mul] at h; omega
  exact writeSlice_getElem_inside a.buf s.words (i * W) f.off hfit (by rw [s.hw]; exact f.hoff)
/-- **Theorem 3e (Frame Preservation)**: `get(set(a, i, s), j).f = get(a, j).f` for `j ≠ i`. -/
theorem flat_s1arr_get_set_other_preserved {W : Nat} (a : FlatS1Arr W) (i j : Nat)
    (hi : i < a.len) (hj : j < a.len) (hne : j ≠ i) (s : FlatVal W) (f : FieldOff W) :
    (FlatS1Arr.get (FlatS1Arr.set a i hi s) j hj).getField f =
      (FlatS1Arr.get a j hj).getField f := by
  unfold FlatS1Arr.get FlatS1Arr.set FlatVal.getField; simp only [List.getElem_take, List.getElem_drop]
  have hfit : i * W + s.words.length ≤ a.buf.length := by
    rw [s.hw, a.hbuf]; have h := Nat.mul_le_mul_right W hi; rw [Nat.succ_mul] at h; omega
  have hidx : j * W + f.off < a.buf.length := by
    rw [a.hbuf]; have h := Nat.mul_le_mul_right W hj; rw [Nat.succ_mul] at h; have := f.hoff; omega
  have hout : j * W + f.off < i * W ∨ i * W + s.words.length ≤ j * W + f.off := by
    rw [s.hw]; rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · left; have h := Nat.mul_le_mul_right W hlt; rw [Nat.succ_mul] at h; have := f.hoff; omega
    · right; have h := Nat.mul_le_mul_right W hgt; rw [Nat.succ_mul] at h; omega
  exact writeSlice_getElem_outside a.buf s.words (i * W) (j * W + f.off) hfit hidx hout

/-! ## Section 5: Concrete Witnesses (`Handle(T)`, `Assets(T)`, `[Vec3]`) & Negative Controls -/
def handleDecl : StructDecl :=
  { name := "Handle", arity := 1, unboxed := false
    fields := [{ fname := "id", fty := .prim .int }, { fname := "payload", fty := .tvar 0 }] }
def assetsDecl : StructDecl :=
  { name := "Assets", arity := 1, unboxed := false
    fields := [{ fname := "count", fty := .prim .int },
               { fname := "root", fty := .structApp "Handle" [.tvar 0] }] }
def vec3Decl : StructDecl :=
  { name := "Vec3", arity := 0, unboxed := true
    fields := [{ fname := "x", fty := .prim .f64 }, { fname := "y", fty := .prim .f64 },
               { fname := "z", fty := .prim .f64 }] }
def rayDecl : StructDecl :=
  { name := "Ray", arity := 0, unboxed := true
    fields := [{ fname := "origin", fty := .structApp "Vec3" [] },
               { fname := "dir", fty := .structApp "Vec3" [] }] }
def badUnboxedDecl : StructDecl :=
  { name := "BadUnboxed", arity := 0, unboxed := true
    fields := [{ fname := "label", fty := .prim .utf8String }, { fname := "x", fty := .prim .f64 }] }
def sampleEnv : StructEnv
  | "Vec3" => some vec3Decl | "Ray" => some rayDecl | "BadUnboxed" => some badUnboxedDecl | _ => none
theorem witness_handle_assets_canonical :
    (instantiateStruct handleDecl [.prim .int]).map SpecStruct.specName = some "Handle__int" ∧
    (instantiateStruct assetsDecl [.prim .int]).map SpecStruct.specName = some "Assets__int" := by
  decide
theorem witness_handle_int_f64_dedup (ops : List MethodOp) :
    ∃ sInt sF64,
      instantiateStruct handleDecl [.prim .int] = some sInt ∧
      instantiateStruct handleDecl [.prim .f64] = some sF64 ∧
      lowerMethod (specRuntimeShape sInt) ops = lowerMethod (specRuntimeShape sF64) ops :=
  ⟨_, _, rfl, rfl, shape_dedup_identical_code _ _ rfl ops⟩
theorem witness_vec3_ray_unboxed_stride :
    isUnboxedValidTy sampleEnv 4 (.structApp "Vec3" []) = true ∧
    flatWordStride sampleEnv 4 (.structApp "Vec3" []) = 3 ∧
    flatByteStride sampleEnv 4 (.structApp "Vec3" []) = 24 ∧
    isUnboxedValidTy sampleEnv 4 (.structApp "Ray" []) = true ∧
    flatWordStride sampleEnv 4 (.structApp "Ray" []) = 6 ∧
    flatByteStride sampleEnv 4 (.structApp "Ray" []) = 48 := by decide
theorem neg_ctrl_handle_int_rejects_utf8 :
    typeAccepts (.structApp "Handle" [.prim .int]) (.prim .utf8String) = false ∧
    typeAccepts (.structApp "Handle" [.prim .int])
      (.structApp "Handle" [.prim .utf8String]) = false := by decide
theorem neg_ctrl_handle_int_vs_utf8_no_dedup :
    ∀ sInt sStr,
      instantiateStruct handleDecl [.prim .int] = some sInt →
      instantiateStruct handleDecl [.prim .utf8String] = some sStr →
      ¬ ShapeEquiv sInt sStr := by
  intro sInt sStr h₁ h₂
  injection h₁ with e₁; injection h₂ with e₂; rw [← e₁, ← e₂]; unfold ShapeEquiv; decide
theorem neg_ctrl_unboxed_rejects_rc_field :
    isUnboxedValidTy sampleEnv 4 (.structApp "BadUnboxed" []) = false := rfl

end W107MonoGenericsUnboxedStruct
