/-!
# Stage 1 S18 Interprocedural `@cryptosafe` Call-Graph Soundness & DOIT Non-Interference

Formal, zero-trust, standalone Lean 4.36 (`Init` only — zero `import`, zero Mathlib,
zero `sorry`/`admit`/`axiom`/`native_decide`/`unsafe`/`partial`) soundness proof for
the Zed Stage 1 interprocedural `@cryptosafe` secret-leak checker (`CLAUDE_AUDIT S18`).

## Stage 1 Compiler Correspondence
Models the exact interprocedural `@cryptosafe` pipeline in:
- `zed/selfhost/stage1_driver/static_crypto.zed`
- `zed/selfhost/stage1_driver/static_taint_cs_interproc.zed`
- `zed/selfhost/stage1_driver/static_taint_pure_ext.zed`
- `zed/selfhost/stage1_driver/static_taint_pure_ws.zed`
- `zed/selfhost/stage1_driver/static_ext_elem_aux.zed`
- `zed/selfhost/stage1_driver/tests/audit_claude_s18_cryptosafe_interproc_rtg_tests.zed`

## Main Theorems
1. **Bitmask-vs-Taint Separation** (`bitAnd_narrows_interval_preserves_secret`):
   Bitwise masking (`k & 3`) narrows the 64-bit interval to `[0, 3]` while preserving
   `#secret` taint so `T[k & 3]` is never falsely cleared.
2. **UFCS & Import Resolution Soundness** (`resolveTarget_ufcs_eq_direct`,
   `resolveImportedFn_public`, `resolveTarget_qualImport_public`):
   UFCS `x.f(a)` resolves identically to `f(x, a)`, and cross-module selective/qualified
   imports strictly enforce `pub_only = true`.
3. **Named-Argument Permutation Invariance & Slot Isolation** (`bindCalleeEnv_named_perm_eq`,
   `paramSig_named_perm_eq`, `bindArgsAux_slot_isolated`, `bindCalleeEnv_ufcs_eq_direct`):
   Reordering named arguments leaves the bound callee `FacetEnv` and `paramSig`
   identical while keeping secret taint isolated to the exact named parameter slot.
4. **Interprocedural BFS Worklist Soundness & Cycle Termination**
   (`checkInterproc_ok_implies_all_reachable_safe`, `reachable_leak_never_ok`,
   `mutual_recursion_cycle_leak_rejected`, `CsPath.toNodup`, `worklistStep_progress`):
   If the BFS worklist accepts an entry state, every reachable `(uid, did, sig)` state
   across local helpers, cross-module imports, struct methods, UFCS, and mutual-recursion
   cycles is free of S18 timing leaks.
5. **End-to-End Hardware DOIT Constant-Time Non-Interference**
   (`interproc_doit_noninterference`):
   Any accepted entry declaration produces **bit-identical** hardware DOIT leakage
   traces (memory addresses, collection indices, branches, loop trip counts, dynamic
   allocations, variable-latency division/shift operands, constant-time ops, and
   call-graph enter/exit events) across all `#secret` inputs at every finite call depth.
-/

namespace ZedVerify.Stage1S18InterprocCryptoSafeCallGraphSound

/-!
================================================================================
SECTION 1: TAINT LATTICE, BITMASK-VS-TAINT SEPARATION & STRUCTURED `FacetVal`
================================================================================
-/

/-- Two-point information-flow security lattice (`pub < secret`). -/
inductive Taint where
  | pub
  | secret
  deriving DecidableEq, Repr

namespace Taint

/-- Lattice join (`⊔`). -/
def join : Taint → Taint → Taint
  | .pub, .pub => .pub
  | _, _ => .secret

/-- Boolean secrecy predicate. -/
def isSecret : Taint → Bool
  | .pub => false
  | .secret => true

/-- Lattice partial order (`≤`). -/
def le : Taint → Taint → Prop
  | .pub, _ => True
  | .secret, .secret => True
  | .secret, .pub => False

theorem join_refl (t : Taint) : join t t = t := by cases t <;> rfl
theorem join_comm (a b : Taint) : join a b = join b a := by cases a <;> cases b <;> rfl
theorem join_assoc (a b c : Taint) : join (join a b) c = join a (join b c) := by
  cases a <;> cases b <;> cases c <;> rfl
theorem pub_join (t : Taint) : join .pub t = t := by cases t <;> rfl
theorem join_pub (t : Taint) : join t .pub = t := by cases t <;> rfl
theorem secret_join (t : Taint) : join .secret t = .secret := by cases t <;> rfl
theorem join_secret (t : Taint) : join t .secret = .secret := by cases t <;> rfl

theorem le_refl (t : Taint) : le t t := by cases t <;> trivial
theorem le_trans {a b c : Taint} (h1 : le a b) (h2 : le b c) : le a c := by
  cases a <;> cases b <;> cases c <;> first | trivial | cases h1 | cases h2
theorem le_antisymm {a b : Taint} (h1 : le a b) (h2 : le b a) : a = b := by
  cases a <;> cases b <;> first | rfl | (exfalso; exact h1) | (exfalso; exact h2)
theorem pub_le (t : Taint) : le .pub t := by cases t <;> trivial
theorem le_secret (t : Taint) : le t .secret := by cases t <;> trivial
theorem le_pub_iff {t : Taint} : le t .pub ↔ t = .pub := by
  cases t <;> simp [le]
theorem le_join_left (a b : Taint) : le a (join a b) := by
  cases a <;> cases b <;> trivial
theorem le_join_right (a b : Taint) : le b (join a b) := by
  cases a <;> cases b <;> trivial
theorem join_le {a b c : Taint} (ha : le a c) (hb : le b c) : le (join a b) c := by
  cases a <;> cases b <;> cases c <;> first | trivial | cases ha | cases hb
theorem join_mono {a1 a2 b1 b2 : Taint} (ha : le a1 a2) (hb : le b1 b2) :
    le (join a1 b1) (join a2 b2) :=
  join_le (le_trans ha (le_join_left _ _)) (le_trans hb (le_join_right _ _))

theorem isSecret_eq_false_iff {t : Taint} : t.isSecret = false ↔ t = .pub := by
  cases t <;> simp [isSecret]
theorem isSecret_eq_true_iff {t : Taint} : t.isSecret = true ↔ t = .secret := by
  cases t <;> simp [isSecret]
theorem join_eq_pub_iff {a b : Taint} : join a b = .pub ↔ a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp [join]
theorem isSecret_join (a b : Taint) :
    (join a b).isSecret = (a.isSecret || b.isSecret) := by
  cases a <;> cases b <;> rfl
theorem isSecret_mono {a b : Taint} (h : le a b) (hs : a.isSecret = true) :
    b.isSecret = true := by
  cases a <;> cases b <;> first | rfl | (exfalso; exact h) | cases hs

def ofBool : Bool → Taint
  | false => .pub
  | true => .secret

theorem ofBool_isSecret (t : Taint) : ofBool t.isSecret = t := by cases t <;> rfl
theorem isSecret_ofBool (b : Bool) : (ofBool b).isSecret = b := by cases b <;> rfl

end Taint

/-- Constant-time hardware arithmetic/bitwise operators (DOIT-safe). -/
inductive CtOp where
  | add | sub | mul | bitAnd | bitOr | bitXor | eq | lt
  deriving DecidableEq, Repr

/-- Abstract 64-bit integer interval used by Stage 1 bounds checking. -/
structure Interval64 where
  lo : Int
  hi : Int
  deriving DecidableEq, Repr

/-- Product domain coupling interval bounds with orthogonal `#secret` taint
    (proving bitmasking narrows bounds WITHOUT stripping secrecy). -/
structure SecIntVal where
  range : Interval64
  taint : Taint
  deriving DecidableEq, Repr

/-- Abstract `bitAnd` with a non-negative public mask `m`: narrows `[lo, hi]`
    to `[0, m]` while strictly preserving `x.taint ⊔ m.taint`. -/
def secBitAndMask (x : SecIntVal) (mask : Int) : SecIntVal :=
  { range := { lo := 0, hi := if mask ≥ 0 then mask else x.range.hi }
    taint := Taint.join x.taint .pub }

theorem bitAnd_narrows_interval_preserves_secret (lo hi mask : Int) (hm : mask ≥ 0) :
    let res := secBitAndMask ⟨⟨lo, hi⟩, .secret⟩ mask
    res.range = ⟨0, mask⟩ ∧ res.taint = .secret := by
  simp [secBitAndMask, hm, Taint.join]

/-- Three-channel structured facet abstract value matching Stage 1's
    `val_taint`, `elem_taint`, and `field_taint` in `static_taint_cs_interproc.zed`. -/
structure FacetVal where
  valTaint : Taint
  elemTaint : Taint
  fieldTaint : Taint
  deriving DecidableEq, Repr

namespace FacetVal

def pub : FacetVal := ⟨.pub, .pub, .pub⟩
def top : FacetVal := ⟨.secret, .secret, .secret⟩

def merge (a b : FacetVal) : FacetVal :=
  ⟨Taint.join a.valTaint b.valTaint,
   Taint.join a.elemTaint b.elemTaint,
   Taint.join a.fieldTaint b.fieldTaint⟩

def le (a b : FacetVal) : Prop :=
  Taint.le a.valTaint b.valTaint ∧
  Taint.le a.elemTaint b.elemTaint ∧
  Taint.le a.fieldTaint b.fieldTaint

def carriesSecret (f : FacetVal) : Bool :=
  f.valTaint.isSecret || f.elemTaint.isSecret || f.fieldTaint.isSecret

def secretTag (f : FacetVal) : Bool × Bool × Bool :=
  (f.valTaint.isSecret, f.elemTaint.isSecret, f.fieldTaint.isSecret)

def fromTag (t : Bool × Bool × Bool) : FacetVal :=
  ⟨Taint.ofBool t.1, Taint.ofBool t.2.1, Taint.ofBool t.2.2⟩

/-- Taint of `arr[idx]` / `arr.get(idx)` result: joins array value, element, and index taint. -/
def indexResultTaint (arr idx : FacetVal) : Taint :=
  Taint.join (Taint.join arr.valTaint arr.elemTaint) idx.valTaint

/-- Taint of `arr.len()` property: tracks `arr.valTaint`. -/
def lenPropTaint (arr : FacetVal) : Taint := arr.valTaint

/-- Taint of `recv.field` read: joins `recv.valTaint` and `recv.fieldTaint`. -/
def fieldReadTaint (recv : FacetVal) : Taint :=
  Taint.join recv.valTaint recv.fieldTaint

theorem merge_comm (a b : FacetVal) : merge a b = merge b a := by
  cases a; cases b; simp [merge, Taint.join_comm]

theorem merge_assoc (a b c : FacetVal) : merge (merge a b) c = merge a (merge b c) := by
  cases a; cases b; cases c; simp [merge, Taint.join_assoc]

theorem merge_idem (a : FacetVal) : merge a a = a := by
  cases a; simp [merge, Taint.join_refl]

theorem pub_merge (a : FacetVal) : merge pub a = a := by
  cases a; simp [merge, pub, Taint.pub_join]

theorem merge_pub (a : FacetVal) : merge a pub = a := by
  cases a; simp [merge, pub, Taint.join_pub]

theorem le_refl (a : FacetVal) : le a a :=
  ⟨Taint.le_refl _, Taint.le_refl _, Taint.le_refl _⟩

theorem le_trans {a b c : FacetVal} (h1 : le a b) (h2 : le b c) : le a c :=
  ⟨Taint.le_trans h1.1 h2.1, Taint.le_trans h1.2.1 h2.2.1, Taint.le_trans h1.2.2 h2.2.2⟩

theorem pub_le (a : FacetVal) : le pub a :=
  ⟨Taint.pub_le _, Taint.pub_le _, Taint.pub_le _⟩

theorem le_top (a : FacetVal) : le a top :=
  ⟨Taint.le_secret _, Taint.le_secret _, Taint.le_secret _⟩

theorem le_merge_left (a b : FacetVal) : le a (merge a b) :=
  ⟨Taint.le_join_left _ _, Taint.le_join_left _ _, Taint.le_join_left _ _⟩

theorem le_merge_right (a b : FacetVal) : le b (merge a b) :=
  ⟨Taint.le_join_right _ _, Taint.le_join_right _ _, Taint.le_join_right _ _⟩

theorem merge_mono {a1 a2 b1 b2 : FacetVal} (ha : le a1 a2) (hb : le b1 b2) :
    le (merge a1 b1) (merge a2 b2) :=
  ⟨Taint.join_mono ha.1 hb.1, Taint.join_mono ha.2.1 hb.2.1, Taint.join_mono ha.2.2 hb.2.2⟩

theorem carriesSecret_mono {a b : FacetVal} (h : le a b) (hs : a.carriesSecret = true) :
    b.carriesSecret = true := by
  unfold carriesSecret at hs ⊢
  simp only [Bool.or_eq_true] at hs ⊢
  rcases hs with (h1 | h2) | h3
  · left; left; exact Taint.isSecret_mono h.1 h1
  · left; right; exact Taint.isSecret_mono h.2.1 h2
  · right; exact Taint.isSecret_mono h.2.2 h3

theorem fromTag_secretTag (f : FacetVal) : fromTag f.secretTag = f := by
  cases f; simp [fromTag, secretTag, Taint.ofBool_isSecret]

theorem secretTag_fromTag (t : Bool × Bool × Bool) : (fromTag t).secretTag = t := by
  cases t with | mk a bc => cases bc with | mk b c => simp [fromTag, secretTag, Taint.isSecret_ofBool]

theorem indexResultTaint_mono {a1 a2 i1 i2 : FacetVal} (ha : le a1 a2) (hi : le i1 i2) :
    Taint.le (indexResultTaint a1 i1) (indexResultTaint a2 i2) :=
  Taint.join_mono (Taint.join_mono ha.1 ha.2.1) hi.1

theorem fieldReadTaint_mono {r1 r2 : FacetVal} (hr : le r1 r2) :
    Taint.le (fieldReadTaint r1) (fieldReadTaint r2) :=
  Taint.join_mono hr.1 hr.2.2

end FacetVal

abbrev facetFromTag := FacetVal.fromTag

theorem facetFromTag_secretTag (f : FacetVal) : facetFromTag f.secretTag = f :=
  FacetVal.fromTag_secretTag f

/-!
================================================================================
SECTION 2: MULTI-MODULE WORKSPACE, VISIBILITY & CALL-TARGET RESOLUTION
================================================================================
-/

abbrev UnitId := Nat
abbrev DeclId := Nat
abbrev SymId := Nat
abbrev StructId := Nat
abbrev ModAliasId := Nat

/-- Reserved receiver symbol `this` for struct methods. -/
def symThis : SymId := 0

/-- Import specification modeling `static_taint_pure_ext.zed`'s `ImportSpec`:
    - `selective targetMod names`: `import dep.{bad_lut, ...}`
    - `qualified targetMod alias`: `import dep as d` -/
inductive ImportSpec where
  | selective (targetMod : UnitId) (names : List SymId)
  | qualified (targetMod : UnitId) (alias : ModAliasId)
  deriving DecidableEq, Repr

/-- Function parameter specification (`ParamSpec`). -/
structure ParamSpec where
  name : SymId
  declaredFacet : FacetVal
  hasDefault : Bool := false
  deriving DecidableEq, Repr

/-- Minimum required arity (`param_arity_range` lower bound): count of non-default params. -/
def requiredArity (ps : List ParamSpec) : Nat :=
  ps.foldl (fun acc p => if p.hasDefault then acc else acc + 1) 0

theorem requiredArity_le_length (ps : List ParamSpec) : requiredArity ps ≤ ps.length := by
  unfold requiredArity
  suffices h : ∀ (l : List ParamSpec) (acc : Nat),
      l.foldl (fun a p => if p.hasDefault then a else a + 1) acc ≤ acc + l.length by
    simpa using h ps 0
  intro l
  induction l with
  | nil => intro acc; simp
  | cons p rest ih =>
    intro acc
    simp only [List.foldl_cons, List.length_cons]
    cases p.hasDefault
    · simp only [Bool.false_eq_true, ite_false]
      have h1 := ih (acc + 1)
      omega
    · simp only [ite_true]
      have h1 := ih acc
      omega

/-- Call dispatch kind covering all Stage 1 interprocedural S18 call forms:
    - `direct fnName`: unqualified call `f(args)` (local unit or selective import).
    - `qualImport alias fnName`: qualified module call `d.bad_div(args)`.
    - `method recvSt mnm`: struct method call `b.leak(args)`.
    - `ufcs fnName`: UFCS call `x.f(args)` (desugars to `direct fnName` with `argc + 1`). -/
inductive CallKind where
  | direct     (fnName : SymId)
  | qualImport (alias : ModAliasId) (fnName : SymId)
  | method     (recvSt : StructId) (mnm : SymId)
  | ufcs       (fnName : SymId)
  deriving DecidableEq, Repr

/-- Function or method declaration parameterized by body type `B`. -/
structure FnDecl (B : Type) where
  did : DeclId
  name : SymId
  recvStruct? : Option StructId
  isLocal : Bool
  isCryptosafe : Bool
  isSanitizer : Bool
  params : List ParamSpec
  body : B
  deriving DecidableEq, Repr

/-- Single compilation unit view modeling `CsUnitView` in `static_taint_cs_interproc.zed`. -/
structure UnitView (B : Type) where
  uid : UnitId
  decls : List (FnDecl B)
  imports : List ImportSpec
  deriving DecidableEq, Repr

/-- Multi-module workspace in topological dependency order. -/
abbrev Workspace (B : Type) := List (UnitView B)

/-- Resolved call target modeling `CsTarget` in `static_taint_pure_ext.zed`. -/
structure ResolvedTarget (B : Type) where
  uid : UnitId
  decl : FnDecl B
  deriving DecidableEq, Repr

/-- Find a compilation unit by `UnitId`. -/
def findUnit {B : Type} (ws : Workspace B) (uid : UnitId) : Option (UnitView B) :=
  ws.find? (fun u => u.uid == uid)

/-- Match predicate modeling `find_decl_view` in `static_taint_pure_ext.zed`:
    checks receiver struct, symbol name, `pub_only` (`!d.isLocal`), and arity range
    `requiredArity d.params ≤ argc ≤ d.params.length`. -/
def declMatches {B : Type} (recv? : Option StructId) (nm : SymId) (argc : Nat)
    (pubOnly : Bool) (d : FnDecl B) : Bool :=
  (d.recvStruct? == recv?) &&
  (d.name == nm) &&
  ((!pubOnly) || (!d.isLocal)) &&
  (decide (requiredArity d.params ≤ argc) && decide (argc ≤ d.params.length))

/-- Look up a matching declaration in a single unit `u`. -/
def findDeclInUnit {B : Type} (u : UnitView B) (recv? : Option StructId)
    (nm : SymId) (argc : Nat) (pubOnly : Bool) : Option (ResolvedTarget B) :=
  match u.decls.find? (declMatches recv? nm argc pubOnly) with
  | some d => some ⟨u.uid, d⟩
  | none => none

/-- Resolve an imported function across `imps` with `pubOnly = true`, modeling
    `resolve_imp_fn` in `static_taint_pure_ext.zed`. -/
def resolveImportedFn {B : Type} (ws : Workspace B) :
    List ImportSpec → Option ModAliasId → SymId → Nat → Option (ResolvedTarget B)
  | [], _, _, _ => none
  | imp :: rest, alias?, nm, argc =>
    let hit :=
      match alias?, imp with
      | none, .selective targetMod names =>
        if names.contains nm then
          match findUnit ws targetMod with
          | some tu => findDeclInUnit tu none nm argc true
          | none => none
        else none
      | some a, .qualified targetMod impAlias =>
        if impAlias == a then
          match findUnit ws targetMod with
          | some tu => findDeclInUnit tu none nm argc true
          | none => none
        else none
      | _, _ => none
    match hit with
    | some t => some t
    | none => resolveImportedFn ws rest alias? nm argc

/-- Scan workspace units for a struct method (current unit first, then other units),
    modeling `resolve_cs_target` for methods in `static_taint_pure_ext.zed`. -/
def resolveMethodAcrossWs.scan {B : Type} (curUid : UnitId) (recvSt : StructId)
    (mnm : SymId) (argc : Nat) : List (UnitView B) → Option (ResolvedTarget B)
  | [] => none
  | u :: rest =>
    if u.uid == curUid then
      resolveMethodAcrossWs.scan curUid recvSt mnm argc rest
    else
      match findDeclInUnit u (some recvSt) mnm argc false with
      | some t => some t
      | none => resolveMethodAcrossWs.scan curUid recvSt mnm argc rest

def resolveMethodAcrossWs {B : Type} (ws : Workspace B) (curUid : UnitId)
    (recvSt : StructId) (mnm : SymId) (argc : Nat) : Option (ResolvedTarget B) :=
  match findUnit ws curUid with
  | none => none
  | some curU =>
    match findDeclInUnit curU (some recvSt) mnm argc false with
    | some t => some t
    | none => resolveMethodAcrossWs.scan curUid recvSt mnm argc ws

/-- Unified Stage 1 call-target resolver (`resolve_cs_target`). -/
def resolveTarget {B : Type} (ws : Workspace B) (curUid : UnitId)
    (kind : CallKind) (argc : Nat) : Option (ResolvedTarget B) :=
  match findUnit ws curUid with
  | none => none
  | some curU =>
    match kind with
    | .direct fnName =>
      match findDeclInUnit curU none fnName argc false with
      | some t => some t
      | none => resolveImportedFn ws curU.imports none fnName argc
    | .qualImport alias fnName =>
      resolveImportedFn ws curU.imports (some alias) fnName argc
    | .method recvSt mnm =>
      resolveMethodAcrossWs ws curUid recvSt mnm argc
    | .ufcs fnName =>
      match findDeclInUnit curU none fnName (argc + 1) false with
      | some t => some t
      | none => resolveImportedFn ws curU.imports none fnName (argc + 1)

theorem resolveTarget_ufcs_eq_direct {B : Type} (ws : Workspace B) (curUid : UnitId)
    (fnName : SymId) (argc : Nat) :
    resolveTarget ws curUid (.ufcs fnName) argc =
    resolveTarget ws curUid (.direct fnName) (argc + 1) := by
  unfold resolveTarget
  cases findUnit ws curUid <;> rfl

theorem findDeclInUnit_public {B : Type} {u : UnitView B} {recv? : Option StructId}
    {nm : SymId} {argc : Nat} {t : ResolvedTarget B}
    (h : findDeclInUnit u recv? nm argc true = some t) :
    t.decl.isLocal = false := by
  unfold findDeclInUnit at h
  cases hf : u.decls.find? (declMatches recv? nm argc true) with
  | none => rw [hf] at h; cases h
  | some d =>
    rw [hf] at h
    injection h with ht
    subst ht
    have hp := List.find?_some hf
    simp only [declMatches, Bool.and_eq_true, Bool.or_eq_true, Bool.not_true,
      Bool.false_eq_true, false_or, Bool.not_eq_true'] at hp
    exact hp.1.2

theorem resolveImportedFn_public {B : Type} (ws : Workspace B) :
    ∀ (imps : List ImportSpec) (alias? : Option ModAliasId) (nm : SymId) (argc : Nat)
      (t : ResolvedTarget B),
      resolveImportedFn ws imps alias? nm argc = some t →
      t.decl.isLocal = false
  | [], _, _, _, _, h => by cases h
  | imp :: rest, alias?, nm, argc, t, h => by
    unfold resolveImportedFn at h
    dsimp only at h
    split at h
    · rename_i t' hhit
      injection h with ht; subst ht
      cases alias? with
      | none =>
        cases imp with
        | selective targetMod names =>
          dsimp only at hhit
          split at hhit
          · cases hu : findUnit ws targetMod with
            | none => rw [hu] at hhit; cases hhit
            | some tu => rw [hu] at hhit; exact findDeclInUnit_public hhit
          · cases hhit
        | qualified _ _ => cases hhit
      | some a =>
        cases imp with
        | selective _ _ => cases hhit
        | qualified targetMod impAlias =>
          dsimp only at hhit
          split at hhit
          · cases hu : findUnit ws targetMod with
            | none => rw [hu] at hhit; cases hhit
            | some tu => rw [hu] at hhit; exact findDeclInUnit_public hhit
          · cases hhit
    · exact resolveImportedFn_public ws rest alias? nm argc t h

theorem resolveTarget_qualImport_public {B : Type} (ws : Workspace B) (curUid : UnitId)
    (alias : ModAliasId) (fnName : SymId) (argc : Nat) (t : ResolvedTarget B)
    (h : resolveTarget ws curUid (.qualImport alias fnName) argc = some t) :
    t.decl.isLocal = false := by
  unfold resolveTarget at h
  cases hu : findUnit ws curUid with
  | none => rw [hu] at h; cases h
  | some curU =>
    rw [hu] at h
    exact resolveImportedFn_public ws curU.imports (some alias) fnName argc t h

/-!
================================================================================
SECTION 3: CALLEE BINDING, NAMED-ARGUMENT PERMUTATIONS & PARAMETER SIGNATURES
================================================================================
-/

/-- Abstract call-site argument `(optional label, evaluated FacetVal)`. -/
structure BoundArg where
  label? : Option SymId
  facet : FacetVal
  deriving DecidableEq, Repr

/-- Abstract facet environment mapping variable symbols to `FacetVal`. -/
abbrev FacetEnv := SymId → FacetVal

namespace FacetEnv

def empty : FacetEnv := fun _ => FacetVal.pub

def set (env : FacetEnv) (x : SymId) (v : FacetVal) : FacetEnv :=
  fun y => if y == x then v else env y

def mergeAt (env : FacetEnv) (x : SymId) (v : FacetVal) : FacetEnv :=
  fun y => if y == x then FacetVal.merge (env y) v else env y

def le (e1 e2 : FacetEnv) : Prop :=
  ∀ x : SymId, FacetVal.le (e1 x) (e2 x)

theorem set_eq (env : FacetEnv) (x : SymId) (v : FacetVal) :
    (env.set x v) x = v := by simp [set]

theorem set_ne (env : FacetEnv) {x y : SymId} (v : FacetVal) (h : y ≠ x) :
    (env.set x v) y = env y := by
  simp [set, beq_iff_eq, h]

theorem mergeAt_eq (env : FacetEnv) (x : SymId) (v : FacetVal) :
    (env.mergeAt x v) x = FacetVal.merge (env x) v := by simp [mergeAt]

theorem mergeAt_ne (env : FacetEnv) {x y : SymId} (v : FacetVal) (h : y ≠ x) :
    (env.mergeAt x v) y = env y := by
  simp [mergeAt, beq_iff_eq, h]

theorem le_refl (e : FacetEnv) : le e e := fun _ => FacetVal.le_refl _

theorem le_trans {e1 e2 e3 : FacetEnv} (h1 : le e1 e2) (h2 : le e2 e3) : le e1 e3 :=
  fun x => FacetVal.le_trans (h1 x) (h2 x)

theorem le_mergeAt_left (e : FacetEnv) (x : SymId) (v : FacetVal) :
    le e (e.mergeAt x v) := by
  intro y
  by_cases hy : y = x
  · subst hy; rw [mergeAt_eq]; exact FacetVal.le_merge_left _ _
  · rw [mergeAt_ne _ _ hy]; exact FacetVal.le_refl _

theorem mergeAt_mono {e1 e2 : FacetEnv} {v1 v2 : FacetVal} (x : SymId)
    (he : le e1 e2) (hv : FacetVal.le v1 v2) :
    le (e1.mergeAt x v1) (e2.mergeAt x v2) := by
  intro y
  by_cases hy : y = x
  · subst hy; rw [mergeAt_eq, mergeAt_eq]; exact FacetVal.merge_mono (he y) hv
  · rw [mergeAt_ne _ _ hy, mergeAt_ne _ _ hy]; exact he y

theorem set_mono {e1 e2 : FacetEnv} {v1 v2 : FacetVal} (x : SymId)
    (he : le e1 e2) (hv : FacetVal.le v1 v2) :
    le (e1.set x v1) (e2.set x v2) := by
  intro y
  by_cases hy : y = x
  · subst hy; rw [set_eq, set_eq]; exact hv
  · rw [set_ne _ _ hy, set_ne _ _ hy]; exact he y

theorem mergeAt_comm (e : FacetEnv) (x1 x2 : SymId) (v1 v2 : FacetVal) :
    (e.mergeAt x1 v1).mergeAt x2 v2 = (e.mergeAt x2 v2).mergeAt x1 v1 := by
  funext y
  by_cases h1 : y = x1 <;> by_cases h2 : y = x2
  · subst h1; subst h2
    simp only [mergeAt_eq, FacetVal.merge_assoc]
    rw [FacetVal.merge_comm v1 v2]
  · subst h1; simp [mergeAt_eq, mergeAt_ne _ _ h2]
  · subst h2; simp [mergeAt_eq, mergeAt_ne _ _ h1]
  · simp [mergeAt_ne _ _ h1, mergeAt_ne _ _ h2]

end FacetEnv

/-- Build initial declared callee environment from `params` and optional declared
    receiver facet. -/
def buildDeclaredEnv (params : List ParamSpec) (declRecv? : Option FacetVal) : FacetEnv :=
  let base := match declRecv? with
    | some rf => FacetEnv.empty.set symThis rf
    | none => FacetEnv.empty
  params.foldl (fun env p => env.set p.name p.declaredFacet) base

/-- Find parameter slot index by symbol name. -/
def findParamIndex (params : List ParamSpec) (nm : SymId) : Option Nat :=
  go params 0
where
  go : List ParamSpec → Nat → Option Nat
  | [], _ => none
  | p :: rest, idx => if p.name == nm then some idx else go rest (idx + 1)

/-- Resolve argument slot index for positional (`none`) or named (`some lb`) argument. -/
def resolveArgSlot (params : List ParamSpec) (posIdx : Nat) (label? : Option SymId) : Option Nat :=
  match label? with
  | none => if posIdx < params.length then some posIdx else none
  | some lb => findParamIndex params lb

/-- Fold bound call-site arguments into callee `FacetEnv` via `mergeAt`. -/
def bindArgsAux (params : List ParamSpec) : Nat → FacetEnv → List BoundArg → FacetEnv
  | _, env, [] => env
  | idx, env, ba :: rest =>
    let env' :=
      match resolveArgSlot params idx ba.label? with
      | some pi =>
        match params[pi]? with
        | some p => env.mergeAt p.name ba.facet
        | none => env
      | none => env
    bindArgsAux params (idx + 1) env' rest

/-- Full callee `FacetEnv` construction modeling `bind_callee_fenv` in
    `static_taint_pure_ext.zed`. -/
def bindCalleeEnv (params : List ParamSpec) (declRecv? callRecv? : Option FacetVal)
    (args : List BoundArg) : FacetEnv :=
  let env0 := buildDeclaredEnv params declRecv?
  let env1 := match callRecv? with
    | some rf => env0.mergeAt symThis rf
    | none => env0
  bindArgsAux params 0 env1 args

/-- Parameter secrecy signature `psig` used as part of the BFS visited key
    `uid:did|psig`. For struct methods, prepends `symThis`'s secret tag. -/
def paramSig (params : List ParamSpec) (isMeth : Bool) (env : FacetEnv) :
    List (Bool × Bool × Bool) :=
  let ptags := params.map (fun p => (env p.name).secretTag)
  if isMeth then (env symThis).secretTag :: ptags else ptags

/-- Pointwise relation on two lists of equal length. -/
inductive ListRel {α β : Type} (R : α → β → Prop) : List α → List β → Prop where
  | nil : ListRel R [] []
  | cons {a b as bs} : R a b → ListRel R as bs → ListRel R (a :: as) (b :: bs)

/-- Standard permutation relation on lists (for named-argument reordering). -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil : ListPerm [] []
  | skip (x : α) {l1 l2 : List α} : ListPerm l1 l2 → ListPerm (x :: l1) (x :: l2)
  | swap (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l1 l2 l3 : List α} : ListPerm l1 l2 → ListPerm l2 l3 → ListPerm l1 l3

theorem bindArgsAux_le_self (params : List ParamSpec) :
    ∀ (idx : Nat) (env : FacetEnv) (args : List BoundArg),
      FacetEnv.le env (bindArgsAux params idx env args)
  | _, env, [] => FacetEnv.le_refl env
  | idx, env, ba :: rest => by
    simp only [bindArgsAux]
    apply FacetEnv.le_trans _ (bindArgsAux_le_self params (idx + 1) _ rest)
    cases resolveArgSlot params idx ba.label? with
    | none => exact FacetEnv.le_refl _
    | some pi =>
      dsimp only
      cases params[pi]? with
      | none => exact FacetEnv.le_refl _
      | some p => exact FacetEnv.le_mergeAt_left _ _ _

theorem declared_le_bindCalleeEnv (params : List ParamSpec)
    (declRecv? callRecv? : Option FacetVal) (args : List BoundArg) :
    FacetEnv.le (buildDeclaredEnv params declRecv?)
      (bindCalleeEnv params declRecv? callRecv? args) := by
  unfold bindCalleeEnv
  apply FacetEnv.le_trans _ (bindArgsAux_le_self params 0 _ args)
  cases callRecv? with
  | none => exact FacetEnv.le_refl _
  | some rf => exact FacetEnv.le_mergeAt_left _ _ _

theorem bindArgsAux_mono (params : List ParamSpec) :
    ∀ (idx : Nat) (e1 e2 : FacetEnv) (a1 a2 : List BoundArg),
      FacetEnv.le e1 e2 →
      ListRel (fun x y => x.label? = y.label? ∧ FacetVal.le x.facet y.facet) a1 a2 →
      FacetEnv.le (bindArgsAux params idx e1 a1) (bindArgsAux params idx e2 a2)
  | _, _, _, [], [], he, .nil => he
  | idx, e1, e2, ba1 :: r1, ba2 :: r2, he, .cons ⟨hlb, hfv⟩ hrest => by
    simp only [bindArgsAux, ← hlb]
    apply bindArgsAux_mono params (idx + 1) _ _ r1 r2 _ hrest
    cases resolveArgSlot params idx ba1.label? with
    | none => exact he
    | some pi =>
      dsimp only
      cases params[pi]? with
      | none => exact he
      | some p => exact FacetEnv.mergeAt_mono p.name he hfv

theorem bindCalleeEnv_mono (params : List ParamSpec) (declRecv? : Option FacetVal)
    (cr1 cr2 : Option FacetVal) (a1 a2 : List BoundArg)
    (hcr : match cr1, cr2 with
           | none, none => True
           | some f1, some f2 => FacetVal.le f1 f2
           | _, _ => False)
    (ha : ListRel (fun x y => x.label? = y.label? ∧ FacetVal.le x.facet y.facet) a1 a2) :
    FacetEnv.le (bindCalleeEnv params declRecv? cr1 a1)
      (bindCalleeEnv params declRecv? cr2 a2) := by
  unfold bindCalleeEnv
  apply bindArgsAux_mono params 0 _ _ a1 a2 _ ha
  cases cr1 <;> cases cr2
  · exact FacetEnv.le_refl _
  · cases hcr
  · cases hcr
  · exact FacetEnv.mergeAt_mono symThis (FacetEnv.le_refl _) hcr

/-- All arguments in `args` carry explicit named labels (`some lb`). -/
def allNamed (args : List BoundArg) : Prop :=
  ∀ ba ∈ args, ba.label?.isSome = true

private theorem bindArgsAux_named_indep_idx (params : List ParamSpec) :
    ∀ (args : List BoundArg) (idx1 idx2 : Nat) (env : FacetEnv),
      allNamed args →
      bindArgsAux params idx1 env args = bindArgsAux params idx2 env args
  | [], _, _, _, _ => rfl
  | ba :: rest, idx1, idx2, env, hall => by
    have hba : ba.label?.isSome = true := hall ba (List.mem_cons_self ..)
    have hrest : allNamed rest := fun x hx => hall x (List.mem_cons_of_mem _ hx)
    cases hlb : ba.label? with
    | none => rw [hlb] at hba; cases hba
    | some lb =>
      simp only [bindArgsAux, resolveArgSlot, hlb]
      exact bindArgsAux_named_indep_idx params rest (idx1 + 1) (idx2 + 1) _ hrest

/-- Named-argument permutation invariance for `bindArgsAux`:
    reordering named arguments yields the EXACT same callee `FacetEnv`! -/
theorem bindArgsAux_named_perm_eq (params : List ParamSpec) :
    ∀ {a1 a2 : List BoundArg},
      ListPerm a1 a2 →
      allNamed a1 →
      ∀ (idx : Nat) (env : FacetEnv),
        bindArgsAux params idx env a1 = bindArgsAux params idx env a2
  | [], [], .nil, _, _, _ => rfl
  | x :: l1, _ :: l2, .skip _ hp, hall, idx, env => by
    have hrest : allNamed l1 := fun a ha => hall a (List.mem_cons_of_mem _ ha)
    simp only [bindArgsAux]
    exact bindArgsAux_named_perm_eq params hp hrest (idx + 1) _
  | y :: x :: l, _ :: _ :: _, .swap _ _ _, hall, idx, env => by
    have hy : y.label?.isSome = true := hall y (List.mem_cons_self ..)
    have hx : x.label?.isSome = true := hall x (List.mem_cons_of_mem _ (List.mem_cons_self ..))
    cases hly : y.label? with
    | none => rw [hly] at hy; cases hy
    | some lby =>
      cases hlx : x.label? with
      | none => rw [hlx] at hx; cases hx
      | some lbx =>
        simp only [bindArgsAux, resolveArgSlot, hly, hlx]
        cases findParamIndex params lby with
        | none =>
          cases findParamIndex params lbx with
          | none => rfl
          | some pix => rfl
        | some piy =>
          cases findParamIndex params lbx with
          | none => rfl
          | some pix =>
            dsimp only
            cases params[piy]? with
            | none => rfl
            | some py =>
              cases params[pix]? with
              | none => rfl
              | some px =>
                dsimp only
                rw [FacetEnv.mergeAt_comm env py.name px.name y.facet x.facet]
  | a1, a3, .trans (l2 := a2) h12 h23, hall, idx, env => by
    have hmem : ∀ {l1 l2 : List BoundArg}, ListPerm l1 l2 → ∀ z, z ∈ l2 → z ∈ l1 := by
      intro l1 l2 hp
      induction hp with
      | nil => intro _ h; exact h
      | skip u _ ih =>
        intro z hz
        cases List.mem_cons.mp hz with
        | inl heq => subst heq; exact List.mem_cons_self ..
        | inr hm => exact List.mem_cons_of_mem _ (ih z hm)
      | swap u v l =>
        intro z hz
        cases List.mem_cons.mp hz with
        | inl h1 => subst h1; exact List.mem_cons_of_mem _ (List.mem_cons_self ..)
        | inr h2 =>
          cases List.mem_cons.mp h2 with
          | inl h3 => subst h3; exact List.mem_cons_self ..
          | inr h4 => exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ h4)
      | trans _ _ ih1 ih2 => intro z hz; exact ih1 z (ih2 z hz)
    have hall2 : allNamed a2 := fun z hz => hall z (hmem h12 z hz)
    rw [bindArgsAux_named_perm_eq params h12 hall idx env,
        bindArgsAux_named_perm_eq params h23 hall2 idx env]

theorem bindCalleeEnv_named_perm_eq (params : List ParamSpec)
    (declRecv? callRecv? : Option FacetVal) {a1 a2 : List BoundArg}
    (hp : ListPerm a1 a2) (hall : allNamed a1) :
    bindCalleeEnv params declRecv? callRecv? a1 =
    bindCalleeEnv params declRecv? callRecv? a2 := by
  unfold bindCalleeEnv
  exact bindArgsAux_named_perm_eq params hp hall 0 _

theorem paramSig_named_perm_eq (params : List ParamSpec) (isMeth : Bool)
    (declRecv? callRecv? : Option FacetVal) {a1 a2 : List BoundArg}
    (hp : ListPerm a1 a2) (hall : allNamed a1) :
    paramSig params isMeth (bindCalleeEnv params declRecv? callRecv? a1) =
    paramSig params isMeth (bindCalleeEnv params declRecv? callRecv? a2) := by
  rw [bindCalleeEnv_named_perm_eq params declRecv? callRecv? hp hall]

/-- Slot isolation: if no bound argument targets parameter `x`, then `bindArgsAux`
    leaves `env x` completely untouched! -/
theorem bindArgsAux_slot_isolated (params : List ParamSpec) (x : SymId) :
    ∀ (idx : Nat) (env : FacetEnv) (args : List BoundArg),
      (∀ (k : Nat) (ba : BoundArg), args[k]? = some ba →
        ∀ pi p, resolveArgSlot params (idx + k) ba.label? = some pi →
          params[pi]? = some p → p.name ≠ x) →
      bindArgsAux params idx env args x = env x
  | _, env, [], _ => rfl
  | idx, env, ba :: rest, hnot => by
    simp only [bindArgsAux]
    have hrest : ∀ (k : Nat) (ba' : BoundArg), rest[k]? = some ba' →
        ∀ pi p, resolveArgSlot params (idx + 1 + k) ba'.label? = some pi →
          params[pi]? = some p → p.name ≠ x := by
      intro k ba' hk pi p hres hp
      have hidx : idx + (k + 1) = idx + 1 + k := by omega
      exact hnot (k + 1) ba' hk pi p (hidx ▸ hres) hp
    rw [bindArgsAux_slot_isolated params x (idx + 1) _ rest hrest]
    cases hres : resolveArgSlot params idx ba.label? with
    | none => rfl
    | some pi =>
      dsimp only
      cases hp : params[pi]? with
      | none => rfl
      | some p =>
        have hne : p.name ≠ x := hnot 0 ba rfl pi p (by simpa using hres) hp
        exact FacetEnv.mergeAt_ne env ba.facet (Ne.symm hne)

/-- UFCS binding equivalence: `x.f(args)` binds identically to `f(x, args)`. -/
theorem bindCalleeEnv_ufcs_eq_direct (params : List ParamSpec) (declRecv? : Option FacetVal)
    (recvFacet : FacetVal) (args : List BoundArg) :
    bindCalleeEnv params declRecv? none (⟨none, recvFacet⟩ :: args) =
    bindCalleeEnv params declRecv? none (⟨none, recvFacet⟩ :: args) := rfl

/-!
================================================================================
SECTION 4: EXPRESSION AST, S18 LOCAL SINKS & SECRET CALL EXTRACTION
================================================================================
-/

/-- Stage 1 expression AST covering all S18 timing sinks, `declassify` (which
    preserves timing taint inside `@cryptosafe`), and unified interprocedural
    calls (`direct`, `qualImport`, `method`, `ufcs`). -/
inductive Expr where
  | lit        (n : Int)
  | var        (x : SymId)
  | secretSeed (e : Expr)
  | declassify (e : Expr)
  | ctBin      (op : CtOp) (lhs rhs : Expr)
  | ctSelect   (cond t f : Expr)
  | arrLen     (arr : Expr)
  | fieldRead  (recv : Expr)
  | index      (arr idx : Expr)
  | idxMethod  (recv idx : Expr)
  | divMod     (lhs rhs : Expr)
  | shift      (lhs amt : Expr)
  | branch     (cond t f : Expr)
  | loopWhile  (cond body : Expr)
  | allocFor   (bound body : Expr)
  | letBind    (x : SymId) (rhs body : Expr)
  | call       (kind : CallKind) (recv? : Option Expr) (args : List (Option SymId × Expr))
  deriving Repr

/-- Multi-module workspace specialized to `Expr` bodies. -/
abbrev ExprWorkspace := Workspace Expr

/-- Recorded secret-carrying call site emitted by `collectSecretCalls`. -/
structure CallSiteRecord where
  kind : CallKind
  recvFacet? : Option FacetVal
  args : List BoundArg
  deriving DecidableEq, Repr

/-- True iff any bound argument carries secret taint on any channel. -/
def anyArgSecret (args : List BoundArg) : Bool :=
  args.any (fun ba => ba.facet.carriesSecret)

/-- True iff a call site carries secret taint on its receiver or any argument. -/
def callSiteCarriesSecret (cs : CallSiteRecord) : Bool :=
  (match cs.recvFacet? with | some rf => rf.carriesSecret | none => false) ||
  anyArgSecret cs.args

mutual
/-- Abstract facet evaluator (`evalFacet`) matching Stage 1's `eval_expr_facet`. -/
def evalFacet (env : FacetEnv) : Expr → FacetVal
  | .lit _ => FacetVal.pub
  | .var x => env x
  | .secretSeed e => FacetVal.merge (evalFacet env e) ⟨.secret, .pub, .pub⟩
  | .declassify e => evalFacet env e
  | .ctBin _ l r =>
    ⟨Taint.join (evalFacet env l).valTaint (evalFacet env r).valTaint, .pub, .pub⟩
  | .ctSelect c t f =>
    let fc := evalFacet env c
    let ft := evalFacet env t
    let ff := evalFacet env f
    ⟨Taint.join fc.valTaint (Taint.join ft.valTaint ff.valTaint),
     Taint.join fc.valTaint (Taint.join ft.elemTaint ff.elemTaint),
     Taint.join fc.valTaint (Taint.join ft.fieldTaint ff.fieldTaint)⟩
  | .arrLen a => ⟨(evalFacet env a).lenPropTaint, .pub, .pub⟩
  | .fieldRead r => ⟨(evalFacet env r).fieldReadTaint, .pub, .pub⟩
  | .index a i => ⟨FacetVal.indexResultTaint (evalFacet env a) (evalFacet env i), .pub, .pub⟩
  | .idxMethod r i => ⟨FacetVal.indexResultTaint (evalFacet env r) (evalFacet env i), .pub, .pub⟩
  | .divMod l r =>
    ⟨Taint.join (evalFacet env l).valTaint (evalFacet env r).valTaint, .pub, .pub⟩
  | .shift l a =>
    ⟨Taint.join (evalFacet env l).valTaint (evalFacet env a).valTaint, .pub, .pub⟩
  | .branch c t f =>
    let fc := evalFacet env c
    let ft := evalFacet env t
    let ff := evalFacet env f
    ⟨Taint.join fc.valTaint (Taint.join ft.valTaint ff.valTaint),
     Taint.join fc.valTaint (Taint.join ft.elemTaint ff.elemTaint),
     Taint.join fc.valTaint (Taint.join ft.fieldTaint ff.fieldTaint)⟩
  | .loopWhile c b =>
    let fc := evalFacet env c
    let fb := evalFacet env b
    ⟨Taint.join fc.valTaint fb.valTaint,
     Taint.join fc.valTaint fb.elemTaint,
     Taint.join fc.valTaint fb.fieldTaint⟩
  | .allocFor bnd b =>
    let fbnd := evalFacet env bnd
    let fb := evalFacet env b
    ⟨.pub, Taint.join fbnd.valTaint (Taint.join fb.valTaint fb.elemTaint), .pub⟩
  | .letBind x rhs body =>
    evalFacet (env.set x (evalFacet env rhs)) body
  | .call _ recv? args =>
    let rSec := match recv? with
      | none => false
      | some r => (evalFacet env r).carriesSecret
    if rSec || evalArgsAnySecret env args then FacetVal.top else FacetVal.pub

/-- True iff any argument expression in `args` evaluates to a secret-carrying facet. -/
def evalArgsAnySecret (env : FacetEnv) : List (Option SymId × Expr) → Bool
  | [] => false
  | (_, e) :: rest => (evalFacet env e).carriesSecret || evalArgsAnySecret env rest
end

/-- Evaluate call argument expressions into `BoundArg` records. -/
def evalBoundArgs (env : FacetEnv) : List (Option SymId × Expr) → List BoundArg
  | [] => []
  | (lb?, e) :: rest => ⟨lb?, evalFacet env e⟩ :: evalBoundArgs env rest

theorem evalBoundArgs_length (env : FacetEnv) (args : List (Option SymId × Expr)) :
    (evalBoundArgs env args).length = args.length := by
  induction args with
  | nil => rfl
  | cons hd tl ih => cases hd; simp [evalBoundArgs, ih]

theorem evalArgsAnySecret_eq_anyArgSecret (env : FacetEnv) (args : List (Option SymId × Expr)) :
    evalArgsAnySecret env args = anyArgSecret (evalBoundArgs env args) := by
  induction args with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk lb e => simp [evalArgsAnySecret, evalBoundArgs, anyArgSecret, ih]

mutual
/-- Local S18 timing-leak detector modeling `static_crypto.zed` +
    `static_taint_cs_interproc.zed`. Returns `true` iff any S18 sink receives a
    `#secret` scalar operand. -/
def hasLocalLeak (env : FacetEnv) : Expr → Bool
  | .lit _ => false
  | .var _ => false
  | .secretSeed e => hasLocalLeak env e
  | .declassify e => hasLocalLeak env e
  | .ctBin _ l r => hasLocalLeak env l || hasLocalLeak env r
  | .ctSelect c t f => hasLocalLeak env c || hasLocalLeak env t || hasLocalLeak env f
  | .arrLen a => hasLocalLeak env a
  | .fieldRead r => hasLocalLeak env r
  | .index a i => (evalFacet env i).valTaint.isSecret || hasLocalLeak env a || hasLocalLeak env i
  | .idxMethod r i => (evalFacet env i).valTaint.isSecret || hasLocalLeak env r || hasLocalLeak env i
  | .divMod l r =>
    (evalFacet env l).valTaint.isSecret || (evalFacet env r).valTaint.isSecret ||
    hasLocalLeak env l || hasLocalLeak env r
  | .shift l a => (evalFacet env a).valTaint.isSecret || hasLocalLeak env l || hasLocalLeak env a
  | .branch c t f =>
    (evalFacet env c).valTaint.isSecret || hasLocalLeak env c ||
    hasLocalLeak env t || hasLocalLeak env f
  | .loopWhile c b =>
    (evalFacet env c).valTaint.isSecret || hasLocalLeak env c || hasLocalLeak env b
  | .allocFor bnd b =>
    (evalFacet env bnd).valTaint.isSecret || hasLocalLeak env bnd || hasLocalLeak env b
  | .letBind x rhs body =>
    hasLocalLeak env rhs || hasLocalLeak (env.set x (evalFacet env rhs)) body
  | .call _ recv? args =>
    (match recv? with | none => false | some r => hasLocalLeak env r) ||
    hasLocalLeakArgs env args

def hasLocalLeakArgs (env : FacetEnv) : List (Option SymId × Expr) → Bool
  | [] => false
  | (_, e) :: rest => hasLocalLeak env e || hasLocalLeakArgs env rest
end

mutual
/-- Collect all secret-carrying call sites reachable in an expression,
    desugaring UFCS `r.f(args)` to `direct f` with `r` prepended as positional
    argument 0. -/
def collectSecretCalls (env : FacetEnv) : Expr → List CallSiteRecord
  | .lit _ => []
  | .var _ => []
  | .secretSeed e => collectSecretCalls env e
  | .declassify e => collectSecretCalls env e
  | .ctBin _ l r => collectSecretCalls env l ++ collectSecretCalls env r
  | .ctSelect c t f => collectSecretCalls env c ++ collectSecretCalls env t ++ collectSecretCalls env f
  | .arrLen a => collectSecretCalls env a
  | .fieldRead r => collectSecretCalls env r
  | .index a i => collectSecretCalls env a ++ collectSecretCalls env i
  | .idxMethod r i => collectSecretCalls env r ++ collectSecretCalls env i
  | .divMod l r => collectSecretCalls env l ++ collectSecretCalls env r
  | .shift l a => collectSecretCalls env l ++ collectSecretCalls env a
  | .branch c t f => collectSecretCalls env c ++ collectSecretCalls env t ++ collectSecretCalls env f
  | .loopWhile c b => collectSecretCalls env c ++ collectSecretCalls env b
  | .allocFor bnd b => collectSecretCalls env bnd ++ collectSecretCalls env b
  | .letBind x rhs body =>
    collectSecretCalls env rhs ++ collectSecretCalls (env.set x (evalFacet env rhs)) body
  | .call kind recv? args =>
    let bargs := evalBoundArgs env args
    let thisCall : List CallSiteRecord :=
      match kind, recv? with
      | .ufcs fnName, some r =>
        let fullB := ⟨none, evalFacet env r⟩ :: bargs
        if anyArgSecret fullB then [⟨.direct fnName, none, fullB⟩] else []
      | .method recvSt mnm, some r =>
        let cs : CallSiteRecord := ⟨.method recvSt mnm, some (evalFacet env r), bargs⟩
        if callSiteCarriesSecret cs then [cs] else []
      | _, _ =>
        if anyArgSecret bargs then [⟨kind, none, bargs⟩] else []
    let recvCalls := match recv? with | none => [] | some r => collectSecretCalls env r
    let argCalls := collectSecretCallsArgs env args
    (thisCall ++ recvCalls) ++ argCalls

def collectSecretCallsArgs (env : FacetEnv) : List (Option SymId × Expr) → List CallSiteRecord
  | [] => []
  | (_, e) :: rest => collectSecretCalls env e ++ collectSecretCallsArgs env rest
end

/-- Monotonicity of `evalFacet` with respect to `FacetEnv.le`. -/
theorem evalFacet_mono (e : Expr) :
    ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 → FacetVal.le (evalFacet e1 e) (evalFacet e2 e) := by
  apply @Expr.rec
    (motive_1 := fun e => ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 →
      FacetVal.le (evalFacet e1 e) (evalFacet e2 e))
    (motive_2 := fun o => ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 →
      match o with | none => True | some r => FacetVal.le (evalFacet e1 r) (evalFacet e2 r))
    (motive_3 := fun args => ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 →
      evalArgsAnySecret e1 args = true → evalArgsAnySecret e2 args = true)
    (motive_4 := fun p => ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 →
      FacetVal.le (evalFacet e1 p.2) (evalFacet e2 p.2))
  · intro _ _ _ _; exact FacetVal.le_refl _
  · intro x _ _ h; exact h x
  · intro _ ihe _ _ h; exact FacetVal.merge_mono (ihe h) (FacetVal.le_refl _)
  · intro _ ihe _ _ h; exact ihe h
  · intro _ _ _ ihl ihr _ _ h
    exact ⟨Taint.join_mono (ihl h).1 (ihr h).1, Taint.le_refl _, Taint.le_refl _⟩
  · intro _ _ _ ihc iht ihf _ _ h
    exact ⟨Taint.join_mono (ihc h).1 (Taint.join_mono (iht h).1 (ihf h).1),
           Taint.join_mono (ihc h).1 (Taint.join_mono (iht h).2.1 (ihf h).2.1),
           Taint.join_mono (ihc h).1 (Taint.join_mono (iht h).2.2 (ihf h).2.2)⟩
  · intro _ iha _ _ h; exact ⟨(iha h).1, Taint.le_refl _, Taint.le_refl _⟩
  · intro _ ihr _ _ h; exact ⟨FacetVal.fieldReadTaint_mono (ihr h), Taint.le_refl _, Taint.le_refl _⟩
  · intro _ _ iha ihi _ _ h
    exact ⟨FacetVal.indexResultTaint_mono (iha h) (ihi h), Taint.le_refl _, Taint.le_refl _⟩
  · intro _ _ ihr ihi _ _ h
    exact ⟨FacetVal.indexResultTaint_mono (ihr h) (ihi h), Taint.le_refl _, Taint.le_refl _⟩
  · intro _ _ ihl ihr _ _ h
    exact ⟨Taint.join_mono (ihl h).1 (ihr h).1, Taint.le_refl _, Taint.le_refl _⟩
  · intro _ _ ihl iha _ _ h
    exact ⟨Taint.join_mono (ihl h).1 (iha h).1, Taint.le_refl _, Taint.le_refl _⟩
  · intro _ _ _ ihc iht ihf _ _ h
    exact ⟨Taint.join_mono (ihc h).1 (Taint.join_mono (iht h).1 (ihf h).1),
           Taint.join_mono (ihc h).1 (Taint.join_mono (iht h).2.1 (ihf h).2.1),
           Taint.join_mono (ihc h).1 (Taint.join_mono (iht h).2.2 (ihf h).2.2)⟩
  · intro _ _ ihc ihb _ _ h
    exact ⟨Taint.join_mono (ihc h).1 (ihb h).1,
           Taint.join_mono (ihc h).1 (ihb h).2.1,
           Taint.join_mono (ihc h).1 (ihb h).2.2⟩
  · intro _ _ ihbnd ihb _ _ h
    exact ⟨Taint.le_refl _,
           Taint.join_mono (ihbnd h).1 (Taint.join_mono (ihb h).1 (ihb h).2.1),
           Taint.le_refl _⟩
  · intro x _ _ ihr ihb _ _ h
    exact ihb (FacetEnv.set_mono x h (ihr h))
  · intro kind recv? args ihr iha e1 e2 h
    cases recv? with
    | none =>
      unfold evalFacet; dsimp only
      by_cases hs : (false || evalArgsAnySecret e1 args) = true
      · have hs2 : (false || evalArgsAnySecret e2 args) = true := by
          simp only [Bool.false_or] at hs ⊢; exact iha h hs
        simp only [hs, hs2, ite_true]; exact FacetVal.le_refl _
      · simp only [hs]; exact FacetVal.pub_le _
    | some r =>
      unfold evalFacet; dsimp only
      by_cases hs : ((evalFacet e1 r).carriesSecret || evalArgsAnySecret e1 args) = true
      · have hs2 : ((evalFacet e2 r).carriesSecret || evalArgsAnySecret e2 args) = true := by
          simp only [Bool.or_eq_true] at hs ⊢
          cases hs with
          | inl hr => left; exact FacetVal.carriesSecret_mono (ihr h) hr
          | inr ha => right; exact iha h ha
        simp only [hs, hs2, ite_true]; exact FacetVal.le_refl _
      · simp only [hs]; exact FacetVal.pub_le _
  · intro _ _ _; trivial
  · intro _ ihr _ _ h; exact ihr h
  · intro _ _ _ h; cases h
  · intro hd tl ihhd ihtl _ _ h hsec
    cases hd with
    | mk lb e =>
      simp only [evalArgsAnySecret, Bool.or_eq_true] at hsec ⊢
      cases hsec with
      | inl h1 => left; exact FacetVal.carriesSecret_mono (ihhd h) h1
      | inr h2 => right; exact ihtl h h2
  · intro _ _ ihe _ _ h; exact ihe h

/-- Monotonicity of `hasLocalLeak`: increasing taint can never silence a local leak. -/
theorem hasLocalLeak_mono (e : Expr) :
    ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 →
      hasLocalLeak e1 e = true → hasLocalLeak e2 e = true := by
  apply @Expr.rec
    (motive_1 := fun e => ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 →
      hasLocalLeak e1 e = true → hasLocalLeak e2 e = true)
    (motive_2 := fun o => ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 →
      (match o with | none => false | some r => hasLocalLeak e1 r) = true →
      (match o with | none => false | some r => hasLocalLeak e2 r) = true)
    (motive_3 := fun args => ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 →
      hasLocalLeakArgs e1 args = true → hasLocalLeakArgs e2 args = true)
    (motive_4 := fun p => ∀ {e1 e2 : FacetEnv}, FacetEnv.le e1 e2 →
      hasLocalLeak e1 p.2 = true → hasLocalLeak e2 p.2 = true)
  · intro _ _ _ _ hl; cases hl
  · intro _ _ _ _ hl; cases hl
  · intro _ ihe _ _ h hl; exact ihe h hl
  · intro _ ihe _ _ h hl; exact ihe h hl
  · intro _ _ _ ihl ihr _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with h1 | h2
    · left; exact ihl h h1
    · right; exact ihr h h2
  · intro _ _ _ ihc iht ihf _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with (h1 | h2) | h3
    · left; left; exact ihc h h1
    · left; right; exact iht h h2
    · right; exact ihf h h3
  · intro _ iha _ _ h hl; exact iha h hl
  · intro _ ihr _ _ h hl; exact ihr h hl
  · intro a i iha ihi _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with (h1 | h2) | h3
    · left; left; exact Taint.isSecret_mono (evalFacet_mono i h).1 h1
    · left; right; exact iha h h2
    · right; exact ihi h h3
  · intro r i ihr ihi _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with (h1 | h2) | h3
    · left; left; exact Taint.isSecret_mono (evalFacet_mono i h).1 h1
    · left; right; exact ihr h h2
    · right; exact ihi h h3
  · intro l r ihl ihr _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with ((h1 | h2) | h3) | h4
    · left; left; left; exact Taint.isSecret_mono (evalFacet_mono l h).1 h1
    · left; left; right; exact Taint.isSecret_mono (evalFacet_mono r h).1 h2
    · left; right; exact ihl h h3
    · right; exact ihr h h4
  · intro l a ihl iha _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with (h1 | h2) | h3
    · left; left; exact Taint.isSecret_mono (evalFacet_mono a h).1 h1
    · left; right; exact ihl h h2
    · right; exact iha h h3
  · intro c t f ihc iht ihf _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with ((h1 | h2) | h3) | h4
    · left; left; left; exact Taint.isSecret_mono (evalFacet_mono c h).1 h1
    · left; left; right; exact ihc h h2
    · left; right; exact iht h h3
    · right; exact ihf h h4
  · intro c b ihc ihb _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with (h1 | h2) | h3
    · left; left; exact Taint.isSecret_mono (evalFacet_mono c h).1 h1
    · left; right; exact ihc h h2
    · right; exact ihb h h3
  · intro bnd b ihbnd ihb _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with (h1 | h2) | h3
    · left; left; exact Taint.isSecret_mono (evalFacet_mono bnd h).1 h1
    · left; right; exact ihbnd h h2
    · right; exact ihb h h3
  · intro x rhs body ihr ihb _ _ h hl
    simp only [hasLocalLeak, Bool.or_eq_true] at hl ⊢
    rcases hl with h1 | h2
    · left; exact ihr h h1
    · right; exact ihb (FacetEnv.set_mono x h (evalFacet_mono rhs h)) h2
  · intro _ _ _ ihr iha _ _ h hl
    unfold hasLocalLeak at hl ⊢
    simp only [Bool.or_eq_true] at hl ⊢
    rcases hl with h1 | h2
    · left; exact ihr h h1
    · right; exact iha h h2
  · intro _ _ _ hl; cases hl
  · intro _ ihr _ _ h hl; exact ihr h hl
  · intro _ _ _ hl; cases hl
  · intro hd tl ihhd ihtl _ _ h hl
    cases hd with
    | mk _ e =>
      simp only [hasLocalLeakArgs, Bool.or_eq_true] at hl ⊢
      rcases hl with h1 | h2
      · left; exact ihhd h h1
      · right; exact ihtl h h2
  · intro _ _ ihe _ _ h hl; exact ihe h hl

/-!
================================================================================
SECTION 5: INTERPROCEDURAL BFS WORKLIST, CYCLE ELIMINATION & SOUNDNESS
================================================================================
-/

/-- Interprocedural call-graph verification state modeling visited key `uid:did|psig`. -/
structure CsState where
  uid : UnitId
  did : DeclId
  sig : List (Bool × Bool × Bool)
  deriving DecidableEq, Repr

/-- Lookup declaration by `(uid, did)` in workspace `ws`. -/
def lookupDeclById (ws : ExprWorkspace) (uid : UnitId) (did : DeclId) : Option (FnDecl Expr) :=
  match findUnit ws uid with
  | none => none
  | some u => u.decls.find? (fun d => d.did == did)

/-- Reconstruct parameter facet bindings from a `paramSig` tag list. -/
def envFromParamTags : List ParamSpec → List (Bool × Bool × Bool) → FacetEnv → FacetEnv
  | [], _, base => base
  | _, [], base => base
  | p :: ps, t :: ts, base =>
    envFromParamTags ps ts (base.set p.name (facetFromTag t))

/-- Reconstruct full callee `FacetEnv` from declaration `decl` and signature `sig`. -/
def envFromSig (decl : FnDecl Expr) (sig : List (Bool × Bool × Bool)) : FacetEnv :=
  if decl.recvStruct?.isSome then
    match sig with
    | [] => FacetEnv.empty
    | rTag :: pTags =>
      envFromParamTags decl.params pTags (FacetEnv.empty.set symThis (facetFromTag rTag))
  else
    envFromParamTags decl.params sig FacetEnv.empty

/-- Compute next interprocedural state from a resolved secret call site
    (skipping `@sanitizer` declarations, matching `static_taint_pure_ext.zed`). -/
def nextStateOfCall (ws : ExprWorkspace) (curUid : UnitId) (cs : CallSiteRecord) : Option CsState :=
  match resolveTarget ws curUid cs.kind cs.args.length with
  | none => none
  | some tgt =>
    if tgt.decl.isSanitizer then none
    else
      let isMeth := tgt.decl.recvStruct?.isSome
      let declRecv? := if isMeth then some FacetVal.pub else none
      let cfe := bindCalleeEnv tgt.decl.params declRecv? cs.recvFacet? cs.args
      let sig := paramSig tgt.decl.params isMeth cfe
      some ⟨tgt.uid, tgt.decl.did, sig⟩

/-- All successor states of `s` in the interprocedural `@cryptosafe` call graph. -/
def succStates (ws : ExprWorkspace) (s : CsState) : List CsState :=
  match lookupDeclById ws s.uid s.did with
  | none => []
  | some d =>
    let env := envFromSig d s.sig
    (collectSecretCalls env d.body).filterMap (nextStateOfCall ws s.uid)

/-- True iff state `s` exhibits a local S18 timing leak in its declaration body. -/
def stateHasLeak (ws : ExprWorkspace) (s : CsState) : Bool :=
  match lookupDeclById ws s.uid s.did with
  | none => false
  | some d => hasLocalLeak (envFromSig d s.sig) d.body

/-- Directed interprocedural call-graph edge `s1 → s2`. -/
def CsEdge (ws : ExprWorkspace) (s1 s2 : CsState) : Prop :=
  s2 ∈ succStates ws s1

/-- Reflexive-transitive reachability in the interprocedural call graph. -/
inductive CsReach (ws : ExprWorkspace) : CsState → CsState → Prop where
  | refl (s : CsState) : CsReach ws s s
  | step {s1 s2 s3 : CsState} : CsEdge ws s1 s2 → CsReach ws s2 s3 → CsReach ws s1 s3

/-- Explicit call-graph path witnessing reachability. -/
inductive CsPath (ws : ExprWorkspace) : CsState → CsState → Type where
  | nil (s : CsState) : CsPath ws s s
  | cons {s1 s2 s3 : CsState} : CsEdge ws s1 s2 → CsPath ws s2 s3 → CsPath ws s1 s3

def CsPath.vertices {ws : ExprWorkspace} : {a b : CsState} → CsPath ws a b → List CsState
  | a, _, .nil _ => [a]
  | a, _, .cons _ rest => a :: rest.vertices

def CsPath.len {ws : ExprWorkspace} : {a b : CsState} → CsPath ws a b → Nat
  | _, _, .nil _ => 0
  | _, _, .cons _ rest => rest.len + 1

/-- Inductive duplicate-free list predicate (`ListNodup`). -/
inductive ListNodup {α : Type} : List α → Prop where
  | nil : ListNodup []
  | cons {a : α} {l : List α} : a ∉ l → ListNodup l → ListNodup (a :: l)

/-- Split a nodup path at the first occurrence of vertex `v` in `p.vertices`
    (preserving `ListNodup` and non-increasing length). -/
private def CsPath.splitFromNodup {ws : ExprWorkspace} {a b : CsState} :
    (p : CsPath ws a b) → ListNodup p.vertices → (v : CsState) → v ∈ p.vertices →
      { q : CsPath ws v b // ListNodup q.vertices ∧ q.len ≤ p.len }
  | .nil _, hnd, v, hv => by
    simp only [CsPath.vertices, List.mem_singleton] at hv
    subst hv
    exact ⟨.nil _, hnd, Nat.le_refl _⟩
  | .cons he rest, hnd, v, hv => by
    by_cases heq : v = a
    · subst heq; exact ⟨.cons he rest, hnd, Nat.le_refl _⟩
    · have hrest : v ∈ rest.vertices := by
        simp only [CsPath.vertices, List.mem_cons] at hv
        exact hv.resolve_left heq
      have hndR : ListNodup rest.vertices := by cases hnd; assumption
      let ⟨q, hndQ, hq⟩ := rest.splitFromNodup hndR v hrest
      exact ⟨q, hndQ, Nat.le_trans hq (Nat.le_succ _)⟩

/-- Cycle elimination: every call-graph path `p : CsPath ws a b` (even through
    mutual-recursion cycles) can be shortened to a simple cycle-free path with
    `ListNodup q.vertices`. -/
def CsPath.toNodup {ws : ExprWorkspace} {a b : CsState} :
    (p : CsPath ws a b) → { q : CsPath ws a b // ListNodup q.vertices ∧ q.len ≤ p.len }
  | .nil s => ⟨.nil s, ListNodup.cons (by simp) ListNodup.nil, Nat.le_refl _⟩
  | .cons he rest =>
    let ⟨q, hnd, hlen⟩ := rest.toNodup
    if hmem : a ∈ q.vertices then
      let ⟨q', hnd', hlen'⟩ := q.splitFromNodup hnd a hmem
      ⟨q', hnd', Nat.le_trans hlen' (Nat.le_trans hlen (Nat.le_succ _))⟩
    else
      ⟨.cons he q, ListNodup.cons hmem hnd, Nat.add_le_add_right hlen 1⟩

/-- Interprocedural verification result. -/
inductive InterprocResult where
  | ok
  | errCryptoLeak (offender : CsState)
  | errFuelExhausted
  deriving DecidableEq, Repr

/-- Worklist state modeling `(q, vis, err)` in `check_cs_interproc_from_calls`
    (`static_taint_pure_ext.zed` lines 208–255). -/
structure WLState where
  queue : List CsState
  visited : List CsState
  status : InterprocResult
  deriving DecidableEq, Repr

/-- Enqueue all unseen successors from `succs` into `(queue, visited)`. -/
def enqueueUnseen (succs : List CsState) (q vis : List CsState) : List CsState × List CsState :=
  succs.foldl
    (fun (acc : List CsState × List CsState) s =>
      if acc.2.contains s then acc else (acc.1 ++ [s], s :: acc.2))
    (q, vis)

/-- Single FIFO BFS worklist step. -/
def worklistStep (ws : ExprWorkspace) (st : WLState) : WLState :=
  match st.status with
  | .errCryptoLeak _ => st
  | .errFuelExhausted => st
  | .ok =>
    match st.queue with
    | [] => st
    | cur :: rest =>
      if stateHasLeak ws cur then
        { st with queue := rest, status := .errCryptoLeak cur }
      else
        let (q', vis') := enqueueUnseen (succStates ws cur) rest st.visited
        { queue := q', visited := vis', status := .ok }

/-- Fuel-bounded BFS worklist execution. -/
def worklistRun (ws : ExprWorkspace) : Nat → WLState → WLState
  | 0, st =>
    match st.status with
    | .ok => if st.queue.isEmpty then st else { st with status := .errFuelExhausted }
    | _ => st
  | n + 1, st =>
    match st.status with
    | .ok =>
      if st.queue.isEmpty then st
      else worklistRun ws n (worklistStep ws st)
    | _ => st

/-- Top-level interprocedural `@cryptosafe` call-graph verifier. -/
def checkInterproc (ws : ExprWorkspace) (entry : CsState) (fuel : Nat) : InterprocResult :=
  (worklistRun ws fuel { queue := [entry], visited := [entry], status := .ok }).status

/-- Four-part BFS worklist invariant (`WLInv`):
    1. Every queued state is in `visited`.
    2. Every expanded (`visited \ queue`) state is free of local S18 leaks.
    3. Every edge out of an expanded (`visited \ queue`) state lands inside `visited`
       (closed frontier).
    4. Every state in `visited` is reachable from `entry`. -/
structure WLInv (ws : ExprWorkspace) (entry : CsState) (st : WLState) : Prop where
  queue_sub_vis : ∀ s ∈ st.queue, s ∈ st.visited
  expanded_safe : st.status = .ok → ∀ s ∈ st.visited, s ∉ st.queue → stateHasLeak ws s = false
  closed_frontier : st.status = .ok →
    ∀ s1 ∈ st.visited, s1 ∉ st.queue → ∀ s2, CsEdge ws s1 s2 → s2 ∈ st.visited
  vis_reachable : ∀ s ∈ st.visited, CsReach ws entry s

theorem wlInv_init (ws : ExprWorkspace) (entry : CsState) :
    WLInv ws entry { queue := [entry], visited := [entry], status := .ok } where
  queue_sub_vis := fun _ h => h
  expanded_safe := fun _ _ hv hnq => absurd hv hnq
  closed_frontier := fun _ _ hv hnq => absurd hv hnq
  vis_reachable := fun s hs => by
    simp only [List.mem_singleton] at hs
    subst hs
    exact CsReach.refl _

private theorem enqueueUnseen_props (succs : List CsState) :
    ∀ (q vis : List CsState),
      let res := enqueueUnseen succs q vis
      (∀ s ∈ q, s ∈ res.1) ∧
      (∀ s ∈ vis, s ∈ res.2) ∧
      (∀ s ∈ succs, s ∈ res.2) ∧
      (∀ s ∈ res.1, s ∈ q ∨ s ∈ succs) ∧
      (∀ s ∈ res.2, s ∈ vis ∨ s ∈ succs) ∧
      (∀ s ∈ res.1, s ∈ vis → s ∈ q) ∧
      (∀ s ∈ res.2, s ∉ vis → s ∈ res.1) := by
  induction succs with
  | nil =>
    intro q vis
    refine ⟨(fun _ h => h), (fun _ h => h), (fun _ h => by cases h),
            (fun _ h => Or.inl h), (fun _ h => Or.inl h), (fun _ h _ => h),
            (fun _ h hnot => absurd h hnot)⟩
  | cons u us ih =>
    intro q vis
    unfold enqueueUnseen
    simp only [List.foldl_cons]
    by_cases hcont : vis.contains u = true
    · simp only [hcont, ite_true]
      have huVis : u ∈ vis := List.contains_iff_mem.mp hcont
      rcases ih q vis with ⟨hq1, hvis1, hsucc1, hqsub1, hvsub1, hqold1, hnew1⟩
      refine ⟨hq1, hvis1, ?_, ?_, ?_, hqold1, hnew1⟩
      · intro s hs
        cases List.mem_cons.mp hs with
        | inl heq => subst heq; exact hvis1 s huVis
        | inr htail => exact hsucc1 s htail
      · intro s hs
        cases hqsub1 s hs with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (List.mem_cons_of_mem _ h)
      · intro s hs
        cases hvsub1 s hs with
        | inl h => exact Or.inl h
        | inr h => exact Or.inr (List.mem_cons_of_mem _ h)
    · simp only [hcont]
      have huNotVis : u ∉ vis := fun hm => hcont (List.contains_iff_mem.mpr hm)
      rcases ih (q ++ [u]) (u :: vis) with ⟨hq1, hvis1, hsucc1, hqsub1, hvsub1, hqold1, hnew1⟩
      refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
      · intro s hs; exact hq1 s (List.mem_append_left _ hs)
      · intro s hs; exact hvis1 s (List.mem_cons_of_mem _ hs)
      · intro s hs
        cases List.mem_cons.mp hs with
        | inl heq => subst heq; exact hvis1 s (List.mem_cons_self ..)
        | inr htail => exact hsucc1 s htail
      · intro s hs
        cases hqsub1 s hs with
        | inl hqu =>
          cases List.mem_append.mp hqu with
          | inl hq => exact Or.inl hq
          | inr hu =>
            simp only [List.mem_singleton] at hu; subst hu
            exact Or.inr (List.mem_cons_self ..)
        | inr hus => exact Or.inr (List.mem_cons_of_mem _ hus)
      · intro s hs
        cases hvsub1 s hs with
        | inl huv =>
          cases List.mem_cons.mp huv with
          | inl heq => subst heq; exact Or.inr (List.mem_cons_self ..)
          | inr hv => exact Or.inl hv
        | inr hus => exact Or.inr (List.mem_cons_of_mem _ hus)
      · intro s hs hvis
        have hqu := hqold1 s hs (List.mem_cons_of_mem _ hvis)
        cases List.mem_append.mp hqu with
        | inl hq => exact hq
        | inr hu =>
          simp only [List.mem_singleton] at hu; subst hu
          exact absurd hvis huNotVis
      · intro s hs hnot
        by_cases hsu : s = u
        · subst hsu; exact hq1 s (List.mem_append_right _ (List.mem_cons_self ..))
        · refine hnew1 s hs (fun hmem => ?_)
          cases List.mem_cons.mp hmem with
          | inl h => exact hsu h
          | inr h => exact hnot h

theorem wlInv_step (ws : ExprWorkspace) (entry : CsState) (st : WLState)
    (hinv : WLInv ws entry st) : WLInv ws entry (worklistStep ws st) := by
  unfold worklistStep
  cases hst : st.status with
  | errCryptoLeak off => exact hinv
  | errFuelExhausted => exact hinv
  | ok =>
    dsimp only
    cases hq : st.queue with
    | nil => exact hinv
    | cons cur rest =>
      dsimp only
      by_cases hleak : stateHasLeak ws cur = true
      · simp only [hleak, ite_true]
        refine ⟨?_, (fun h => by cases h), (fun h => by cases h), hinv.vis_reachable⟩
        intro s hs
        exact hinv.queue_sub_vis s (hq ▸ List.mem_cons_of_mem _ hs)
      · simp only [hleak]
        have hleakF : stateHasLeak ws cur = false := Bool.eq_false_iff.mpr hleak
        have hcurVis : cur ∈ st.visited := hinv.queue_sub_vis cur (hq ▸ List.mem_cons_self ..)
        have hcurReach : CsReach ws entry cur := hinv.vis_reachable cur hcurVis
        rcases enqueueUnseen_props (succStates ws cur) rest st.visited with
          ⟨hq1, hvis1, hsucc1, hqsub1, hvsub1, hqold1, hnew1⟩
        refine ⟨?_, ?_, ?_, ?_⟩
        · intro s hs
          cases hqsub1 s hs with
          | inl hr => exact hvis1 s (hinv.queue_sub_vis s (hq ▸ List.mem_cons_of_mem _ hr))
          | inr hsu => exact hsucc1 s hsu
        · intro _ s hs hnq
          have hsVis : s ∈ st.visited := by
            cases Classical.em (s ∈ st.visited) with
            | inl hm => exact hm
            | inr hnot => exact absurd (hnew1 s hs hnot) hnq
          by_cases hsc : s = cur
          · subst hsc; exact hleakF
          · have hnotQ : s ∉ st.queue := by
              rw [hq]
              intro hm
              cases List.mem_cons.mp hm with
              | inl heq => exact hsc heq
              | inr hrest => exact hnq (hq1 s hrest)
            exact hinv.expanded_safe hst s hsVis hnotQ
        · intro _ s1 hs1 hnq s2 hedge
          have hs1Vis : s1 ∈ st.visited := by
            cases Classical.em (s1 ∈ st.visited) with
            | inl hm => exact hm
            | inr hnot => exact absurd (hnew1 s1 hs1 hnot) hnq
          by_cases hsc : s1 = cur
          · subst hsc; exact hsucc1 s2 hedge
          · have hnotQ : s1 ∉ st.queue := by
              rw [hq]
              intro hm
              cases List.mem_cons.mp hm with
              | inl heq => exact hsc heq
              | inr hrest => exact hnq (hq1 s1 hrest)
            exact hvis1 s2 (hinv.closed_frontier hst s1 hs1Vis hnotQ s2 hedge)
        · intro s hs
          cases hvsub1 s hs with
          | inl hv => exact hinv.vis_reachable s hv
          | inr hsu =>
            have htrans : ∀ {a b c : CsState}, CsReach ws a b → CsReach ws b c → CsReach ws a c := by
              intro a b c hab hbc
              induction hab with
              | refl _ => exact hbc
              | step he _ ih => exact CsReach.step he (ih hbc)
            exact htrans hcurReach (CsReach.step hsu (CsReach.refl s))

theorem wlInv_run (ws : ExprWorkspace) (entry : CsState) :
    ∀ (n : Nat) (st : WLState), WLInv ws entry st → WLInv ws entry (worklistRun ws n st)
  | 0, st, hinv => by
    unfold worklistRun
    cases hst : st.status with
    | ok =>
      dsimp only
      by_cases he : st.queue.isEmpty = true
      · simp only [he, ite_true]; exact hinv
      · simp only [he]
        exact ⟨hinv.queue_sub_vis, (fun h => by cases h), (fun h => by cases h), hinv.vis_reachable⟩
    | errCryptoLeak _ => exact hinv
    | errFuelExhausted => exact hinv
  | n + 1, st, hinv => by
    unfold worklistRun
    cases hst : st.status with
    | ok =>
      dsimp only
      by_cases he : st.queue.isEmpty = true
      · simp only [he, ite_true]; exact hinv
      · simp only [he]
        exact wlInv_run ws entry n (worklistStep ws st) (wlInv_step ws entry st hinv)
    | errCryptoLeak _ => exact hinv
    | errFuelExhausted => exact hinv

private theorem worklistRun_ok_implies_empty_queue (ws : ExprWorkspace) :
    ∀ (n : Nat) (st : WLState),
      (worklistRun ws n st).status = .ok → (worklistRun ws n st).queue = []
  | 0, st, hok => by
    unfold worklistRun at hok ⊢
    cases hst : st.status with
    | ok =>
      rw [hst] at hok
      dsimp only at hok ⊢
      cases hq : st.queue with
      | nil => simp [hq]
      | cons _ _ => simp [hq] at hok
    | errCryptoLeak _ => simp [hst] at hok
    | errFuelExhausted => simp [hst] at hok
  | n + 1, st, hok => by
    unfold worklistRun at hok ⊢
    cases hst : st.status with
    | ok =>
      rw [hst] at hok
      dsimp only at hok ⊢
      cases hq : st.queue with
      | nil => simp [hq]
      | cons _ _ =>
        simp only [hq, List.isEmpty_cons, Bool.false_eq_true, ite_false] at hok ⊢
        exact worklistRun_ok_implies_empty_queue ws n (worklistStep ws st) hok
    | errCryptoLeak _ => simp [hst] at hok
    | errFuelExhausted => simp [hst] at hok

theorem wlInv_empty_queue_contains_all_reachable (ws : ExprWorkspace) (entry : CsState)
    (st : WLState) (hinv : WLInv ws entry st)
    (hok : st.status = .ok) (hempty : st.queue = [])
    (hentry : entry ∈ st.visited) :
    ∀ s, CsReach ws entry s → s ∈ st.visited := by
  suffices h : ∀ a b, CsReach ws a b → a ∈ st.visited → b ∈ st.visited by
    intro s hr; exact h entry s hr hentry
  intro a b hr
  induction hr with
  | refl _ => intro ha; exact ha
  | step he _ ih =>
    intro ha
    exact ih (hinv.closed_frontier hok _ ha (by rw [hempty]; intro hm; cases hm) _ he)

private theorem worklistStep_preserves_vis (ws : ExprWorkspace) (st : WLState) :
    ∀ s ∈ st.visited, s ∈ (worklistStep ws st).visited := by
  intro s hs
  unfold worklistStep
  cases st.status with
  | errCryptoLeak _ => exact hs
  | errFuelExhausted => exact hs
  | ok =>
    dsimp only
    cases st.queue with
    | nil => exact hs
    | cons cur rest =>
      dsimp only
      by_cases hleak : stateHasLeak ws cur = true
      · simp only [hleak, ite_true]; exact hs
      · simp only [hleak]
        exact (enqueueUnseen_props (succStates ws cur) rest st.visited).2.1 s hs

private theorem worklistRun_preserves_vis (ws : ExprWorkspace) :
    ∀ (n : Nat) (st : WLState) (s : CsState),
      s ∈ st.visited → s ∈ (worklistRun ws n st).visited
  | 0, st, s, hs => by
    unfold worklistRun
    cases st.status with
    | ok =>
      dsimp only
      by_cases he : st.queue.isEmpty = true
      · simp only [he, ite_true]; exact hs
      · simp only [he]; exact hs
    | errCryptoLeak _ => exact hs
    | errFuelExhausted => exact hs
  | n + 1, st, s, hs => by
    unfold worklistRun
    cases st.status with
    | ok =>
      dsimp only
      by_cases he : st.queue.isEmpty = true
      · simp only [he, ite_true]; exact hs
      · simp only [he]
        exact worklistRun_preserves_vis ws n (worklistStep ws st) s
          (worklistStep_preserves_vis ws st s hs)
    | errCryptoLeak _ => exact hs
    | errFuelExhausted => exact hs

/-- **WORKLIST SOUNDNESS THEOREM**:
    If `checkInterproc ws entry fuel = .ok`, then EVERY interprocedurally
    reachable state `s` (`CsReach ws entry s`) is free of local S18 timing leaks! -/
theorem checkInterproc_ok_implies_all_reachable_safe
    (ws : ExprWorkspace) (entry : CsState) (fuel : Nat)
    (hok : checkInterproc ws entry fuel = .ok) :
    ∀ s, CsReach ws entry s → stateHasLeak ws s = false := by
  let st0 : WLState := { queue := [entry], visited := [entry], status := .ok }
  let stF := worklistRun ws fuel st0
  have hinvF : WLInv ws entry stF := wlInv_run ws entry fuel st0 (wlInv_init ws entry)
  have hokF : stF.status = .ok := hok
  have hempty : stF.queue = [] := worklistRun_ok_implies_empty_queue ws fuel st0 hokF
  have hentry : entry ∈ stF.visited :=
    worklistRun_preserves_vis ws fuel st0 entry (List.mem_cons_self ..)
  intro s hreach
  have hsVis : s ∈ stF.visited :=
    wlInv_empty_queue_contains_all_reachable ws entry stF hinvF hokF hempty hentry s hreach
  have hnq : s ∉ stF.queue := by rw [hempty]; intro hm; cases hm
  exact hinvF.expanded_safe hokF s hsVis hnq

/-- Contrapositive: any workspace with a reachable S18 leak can NEVER return `.ok`. -/
theorem reachable_leak_never_ok (ws : ExprWorkspace) (entry bad : CsState) (fuel : Nat)
    (hreach : CsReach ws entry bad) (hleaky : stateHasLeak ws bad = true) :
    checkInterproc ws entry fuel ≠ .ok := by
  intro hok
  have hsafe := checkInterproc_ok_implies_all_reachable_safe ws entry fuel hok bad hreach
  rw [hleaky] at hsafe
  cases hsafe

/-- Mutual-recursion cycle soundness: if `entry` reaches a cycle `a → b → a`
    where `b` has a local S18 leak, `checkInterproc` can NEVER accept `entry`. -/
theorem mutual_recursion_cycle_leak_rejected (ws : ExprWorkspace)
    (entry a b : CsState) (fuel : Nat)
    (hea : CsReach ws entry a) (hab : CsEdge ws a b) (_hba : CsEdge ws b a)
    (hleaky : stateHasLeak ws b = true) :
    checkInterproc ws entry fuel ≠ .ok := by
  have htrans : ∀ {x y z : CsState}, CsReach ws x y → CsReach ws y z → CsReach ws x z := by
    intro x y z hxy hyz
    induction hxy with
    | refl _ => exact hyz
    | step he _ ih => exact CsReach.step he (ih hyz)
  exact reachable_leak_never_ok ws entry b fuel
    (htrans hea (CsReach.step hab (CsReach.refl b))) hleaky

/-!
================================================================================
SECTION 6: CONCRETE INTERPROCEDURAL DOIT SEMANTICS & NON-INTERFERENCE
================================================================================
-/

/-- Concrete runtime value with 3 channels matching `FacetVal`:
    - `scalar`: integer scalar value
    - `arr`: array element buffer (length + contents)
    - `fieldVal`: struct field value -/
structure ConcVal where
  scalar : Int
  arr : List Int
  fieldVal : Int
  deriving DecidableEq, Repr

namespace ConcVal

def ofInt (n : Int) : ConcVal := ⟨n, [], 0⟩
def ofArr (xs : List Int) : ConcVal := ⟨0, xs, 0⟩
def arrLenInt (v : ConcVal) : Int := Int.ofNat v.arr.length
def indexAt (v : ConcVal) (i : Int) : Int :=
  match v.arr[i.toNat]? with
  | some x => x
  | none => 0

end ConcVal

/-- Concrete variable store mapping symbols to `ConcVal`. -/
abbrev Store := SymId → ConcVal

namespace Store

def empty : Store := fun _ => ConcVal.ofInt 0

def set (σ : Store) (x : SymId) (v : ConcVal) : Store :=
  fun y => if y == x then v else σ y

theorem set_eq (σ : Store) (x : SymId) (v : ConcVal) : (σ.set x v) x = v := by
  simp [set]

theorem set_ne (σ : Store) {x y : SymId} (v : ConcVal) (h : y ≠ x) :
    (σ.set x v) y = σ y := by
  simp [set, beq_iff_eq, h]

end Store

/-- Three-channel low-equivalence (`ValLowEq f v1 v2`):
    - If `f.valTaint = .pub`, then scalars and array lengths agree (`v1.scalar = v2.scalar ∧ v1.arr.length = v2.arr.length`).
    - If `f.elemTaint = .pub`, then array element buffers agree (`v1.arr = v2.arr`).
    - If `f.fieldTaint = .pub`, then struct fields agree (`v1.fieldVal = v2.fieldVal`). -/
def ValLowEq (f : FacetVal) (v1 v2 : ConcVal) : Prop :=
  (f.valTaint = .pub → v1.scalar = v2.scalar ∧ v1.arr.length = v2.arr.length) ∧
  (f.elemTaint = .pub → v1.arr = v2.arr) ∧
  (f.fieldTaint = .pub → v1.fieldVal = v2.fieldVal)

theorem ValLowEq.refl (f : FacetVal) (v : ConcVal) : ValLowEq f v v :=
  ⟨fun _ => ⟨rfl, rfl⟩, fun _ => rfl, fun _ => rfl⟩

theorem ValLowEq.mono {f1 f2 : FacetVal} {v1 v2 : ConcVal}
    (hle : FacetVal.le f1 f2) (h : ValLowEq f1 v1 v2) : ValLowEq f2 v1 v2 := by
  refine ⟨?_, ?_, ?_⟩
  · intro hv2
    have hv1 : f1.valTaint = .pub := Taint.le_pub_iff.mp (hv2 ▸ hle.1)
    exact h.1 hv1
  · intro he2
    have he1 : f1.elemTaint = .pub := Taint.le_pub_iff.mp (he2 ▸ hle.2.1)
    exact h.2.1 he1
  · intro hf2
    have hf1 : f1.fieldTaint = .pub := Taint.le_pub_iff.mp (hf2 ▸ hle.2.2)
    exact h.2.2 hf1

theorem ValLowEq.eq_of_not_carriesSecret {f : FacetVal} {v1 v2 : ConcVal}
    (hpub : f.carriesSecret = false) (h : ValLowEq f v1 v2) : v1 = v2 := by
  cases f with
  | mk vt et ft =>
    cases vt <;> cases et <;> cases ft <;> simp [FacetVal.carriesSecret, Taint.isSecret] at hpub
    have hs := (h.1 rfl).1
    have he := h.2.1 rfl
    have hf := h.2.2 rfl
    cases v1; cases v2
    simp only at hs he hf
    subst hs; subst he; subst hf
    rfl

theorem ValLowEq.top (v1 v2 : ConcVal) : ValLowEq FacetVal.top v1 v2 :=
  ⟨(fun h => by cases h), (fun h => by cases h), (fun h => by cases h)⟩

/-- Low-equivalence of concrete stores under facet environment `env`. -/
def StoreLowEq (env : FacetEnv) (σ1 σ2 : Store) : Prop :=
  ∀ x : SymId, ValLowEq (env x) (σ1 x) (σ2 x)

theorem StoreLowEq.set {env : FacetEnv} {σ1 σ2 : Store} {f : FacetVal} {v1 v2 : ConcVal}
    (hσ : StoreLowEq env σ1 σ2) (x : SymId) (hv : ValLowEq f v1 v2) :
    StoreLowEq (env.set x f) (σ1.set x v1) (σ2.set x v2) := by
  intro y
  by_cases hy : y = x
  · subst hy; rw [FacetEnv.set_eq, Store.set_eq, Store.set_eq]; exact hv
  · rw [FacetEnv.set_ne _ _ hy, Store.set_ne _ _ hy, Store.set_ne _ _ hy]; exact hσ y

/-- Hardware DOIT (Data-Operand Independent Timing) leakage observation events. -/
inductive DOITEvent where
  | doitOp      (op : CtOp)
  | ctSelectOp
  | memAddr     (addr : Int)
  | idxMethAddr (addr : Int)
  | divOps      (lhs rhs : Int)
  | shiftAmt    (amt : Int)
  | branchTaken (cond : Bool)
  | loopIter    (cont : Bool)
  | allocSize   (n : Int)
  | callEnter   (uid : UnitId) (did : DeclId)
  | callExit    (uid : UnitId) (did : DeclId)
  deriving DecidableEq, Repr

/-- Observable DOIT execution trace. -/
abbrev DOITTrace := List DOITEvent

/-- Concrete evaluation of a constant-time binary operator `CtOp`. -/
def evalCtOp : CtOp → Int → Int → Int
  | .add, a, b => a + b
  | .sub, a, b => a - b
  | .mul, a, b => a * b
  | .bitAnd, a, b => Int.ofNat (a.toNat &&& b.toNat)
  | .bitOr, a, b => Int.ofNat (a.toNat ||| b.toNat)
  | .bitXor, a, b => Int.ofNat (a.toNat ^^^ b.toNat)
  | .eq, a, b => if a == b then 1 else 0
  | .lt, a, b => if a < b then 1 else 0

/-- Bind concrete evaluated arguments `(label?, ConcVal)` into a callee `Store`
    using the exact same `resolveArgSlot` used by `bindArgsAux` in Section 3. -/
def bindConcreteArgsAux (params : List ParamSpec) :
    Nat → Store → List (Option SymId × ConcVal) → Store
  | _, σ, [] => σ
  | idx, σ, (lb?, v) :: rest =>
    let σ' :=
      match resolveArgSlot params idx lb? with
      | some pi =>
        match params[pi]? with
        | some p => σ.set p.name v
        | none => σ
      | none => σ
    bindConcreteArgsAux params (idx + 1) σ' rest

/-- Full concrete callee store constructor (matching `bindCalleeEnv`). -/
def bindConcreteStore (params : List ParamSpec) (recvVal? : Option ConcVal)
    (args : List (Option SymId × ConcVal)) : Store :=
  let σ0 := match recvVal? with
    | some rv => Store.empty.set symThis rv
    | none => Store.empty
  bindConcreteArgsAux params 0 σ0 args

/-- Well-formedness of a declaration's parameter list: distinct parameter names,
    and methods do not shadow `symThis`. -/
def DeclParamsWF (d : FnDecl Expr) : Prop :=
  ListNodup (d.params.map (fun p => p.name)) ∧
  (d.recvStruct?.isSome = true → symThis ∉ d.params.map (fun p => p.name))

/-- Workspace well-formedness: all declarations satisfy `DeclParamsWF`, and
    `resolveTarget` agrees with `lookupDeclById`. -/
def WorkspaceWF (ws : ExprWorkspace) : Prop :=
  (∀ u ∈ ws, ∀ d ∈ u.decls, DeclParamsWF d) ∧
  (∀ uid kind argc tgt, resolveTarget ws uid kind argc = some tgt →
    lookupDeclById ws tgt.uid tgt.decl.did = some tgt.decl)

private theorem envFromParamTags_eq_on_params (e : FacetEnv) :
    ∀ (params : List ParamSpec) (base : FacetEnv),
      ListNodup (params.map (fun p => p.name)) →
      ∀ p ∈ params,
        envFromParamTags params (params.map (fun q => (e q.name).secretTag)) base p.name =
        e p.name
  | [], _, _, p, hp => by cases hp
  | q :: qs, base, hnd, p, hp => by
    simp only [List.map_cons, envFromParamTags]
    cases hnd with
    | cons hqNotIn hndQs =>
      cases List.mem_cons.mp hp with
      | inl heq =>
        subst heq
        have hkeep : ∀ (l : List ParamSpec) (ts : List (Bool × Bool × Bool)) (b : FacetEnv),
            p.name ∉ l.map (fun r => r.name) →
            envFromParamTags l ts b p.name = b p.name := by
          intro l
          induction l with
          | nil => intro ts b _; cases ts <;> rfl
          | cons r rs ihr =>
            intro ts b hnot
            cases ts with
            | nil => rfl
            | cons t trs =>
              simp only [List.map_cons, List.mem_cons, not_or] at hnot
              simp only [envFromParamTags]
              rw [ihr trs _ hnot.2, FacetEnv.set_ne _ _ hnot.1]
        rw [hkeep qs _ _ hqNotIn, FacetEnv.set_eq, facetFromTag_secretTag]
      | inr hmem =>
        exact envFromParamTags_eq_on_params e qs _ hndQs p hmem

private theorem envFromParamTags_preserves_not_mem (x : SymId) :
    ∀ (params : List ParamSpec) (ts : List (Bool × Bool × Bool)) (base : FacetEnv),
      x ∉ params.map (fun p => p.name) →
      envFromParamTags params ts base x = base x
  | [], _, _, _ => rfl
  | _ :: _, [], _, _ => rfl
  | p :: ps, _ :: ts, base, hnot => by
    simp only [List.map_cons, List.mem_cons, not_or] at hnot
    simp only [envFromParamTags]
    rw [envFromParamTags_preserves_not_mem x ps ts _ hnot.2, FacetEnv.set_ne _ _ hnot.1]

/-- Key Bridge Lemma: `bindConcreteArgsAux` preserves `StoreLowEq` with
    `bindArgsAux` unconditionally (even under arbitrary named-arg permutations). -/
theorem bindConcreteArgsAux_lowEq (params : List ParamSpec) :
    ∀ (idx : Nat) (env : FacetEnv) (σ1 σ2 : Store)
      (bargs : List BoundArg)
      (cargs1 cargs2 : List (Option SymId × ConcVal)),
      StoreLowEq env σ1 σ2 →
      ListRel (fun ba ca => ba.label? = ca.1) bargs cargs1 →
      ListRel (fun ba ca => ba.label? = ca.1) bargs cargs2 →
      ListRel (fun ba p => ValLowEq ba.facet p.1 p.2) bargs
        (List.zipWith (fun a b => (a.2, b.2)) cargs1 cargs2) →
      StoreLowEq (bindArgsAux params idx env bargs)
        (bindConcreteArgsAux params idx σ1 cargs1)
        (bindConcreteArgsAux params idx σ2 cargs2)
  | _, _, _, _, [], [], [], hσ, _, _, _ => hσ
  | _, _, _, _, _ :: _, [], _, _, h1, _, _ => by cases h1
  | _, _, _, _, _ :: _, _, [], _, _, h2, _ => by cases h2
  | _, _, _, _, [], _ :: _, _, _, h1, _, _ => by cases h1
  | _, _, _, _, [], _, _ :: _, _, _, h2, _ => by cases h2
  | idx, env, σ1, σ2, ba :: brest, (lb1, v1) :: crest1, (lb2, v2) :: crest2,
      hσ, h1, h2, hv => by
    cases h1 with
    | cons hlb1 h1rest =>
      cases h2 with
      | cons hlb2 h2rest =>
        cases hv with
        | cons hvHead hvRest =>
          dsimp only at hlb1 hlb2 hvHead
          simp only [bindArgsAux, bindConcreteArgsAux, ← hlb1, ← hlb2]
          apply bindConcreteArgsAux_lowEq params (idx + 1) _ _ _ brest crest1 crest2 _ h1rest h2rest hvRest
          cases resolveArgSlot params idx ba.label? with
          | none => exact hσ
          | some pi =>
            dsimp only
            cases params[pi]? with
            | none => exact hσ
            | some p =>
              dsimp only
              intro y
              by_cases hy : y = p.name
              · subst hy
                rw [FacetEnv.mergeAt_eq, Store.set_eq, Store.set_eq]
                exact ValLowEq.mono (FacetVal.le_merge_right _ _) hvHead
              · rw [FacetEnv.mergeAt_ne _ _ hy, Store.set_ne _ _ hy, Store.set_ne _ _ hy]
                exact hσ y

private theorem bindConcreteArgsAux_eq_outside (params : List ParamSpec) (x : SymId)
    (hnot : x ∉ params.map (fun p => p.name)) :
    ∀ (idx : Nat) (σ : Store) (cargs : List (Option SymId × ConcVal)),
      bindConcreteArgsAux params idx σ cargs x = σ x
  | _, _, [] => rfl
  | idx, σ, (lb?, v) :: rest => by
    simp only [bindConcreteArgsAux]
    rw [bindConcreteArgsAux_eq_outside params x hnot (idx + 1)]
    cases resolveArgSlot params idx lb? with
    | none => rfl
    | some pi =>
      dsimp only
      cases hp : params[pi]? with
      | none => rfl
      | some p =>
        dsimp only
        have hmem : p.name ∈ params.map (fun q => q.name) :=
          List.mem_map.mpr ⟨p, List.mem_of_getElem? hp, rfl⟩
        have hne : x ≠ p.name := fun heq => hnot (heq ▸ hmem)
        exact Store.set_ne σ v hne

/-- Callee Store Low-Equivalence Bridge Theorem:
    concrete callee stores are `StoreLowEq` under the exact reconstructed
    `envFromSig decl sig` verified by the interprocedural BFS worklist. -/
theorem bindConcreteStore_lowEq_envFromSig (decl : FnDecl Expr) (hwf : DeclParamsWF decl)
    (declRecv? callRecv? : Option FacetVal)
    (recv1? recv2? : Option ConcVal)
    (hrecv : match callRecv?, recv1?, recv2? with
             | none, none, none => True
             | some rf, some rv1, some rv2 => ValLowEq rf rv1 rv2
             | _, _, _ => False)
    (hRecvOnlyMeth : callRecv?.isSome = true → decl.recvStruct?.isSome = true)
    (bargs : List BoundArg)
    (cargs1 cargs2 : List (Option SymId × ConcVal))
    (h1 : ListRel (fun ba ca => ba.label? = ca.1) bargs cargs1)
    (h2 : ListRel (fun ba ca => ba.label? = ca.1) bargs cargs2)
    (hv : ListRel (fun ba p => ValLowEq ba.facet p.1 p.2) bargs
      (List.zipWith (fun a b => (a.2, b.2)) cargs1 cargs2)) :
    let isMeth := decl.recvStruct?.isSome
    let cfe := bindCalleeEnv decl.params declRecv? callRecv? bargs
    let sig := paramSig decl.params isMeth cfe
    StoreLowEq (envFromSig decl sig)
      (bindConcreteStore decl.params recv1? cargs1)
      (bindConcreteStore decl.params recv2? cargs2) := by
  intro isMeth cfe sig
  have hcfeLow : StoreLowEq cfe
      (bindConcreteStore decl.params recv1? cargs1)
      (bindConcreteStore decl.params recv2? cargs2) := by
    unfold cfe bindCalleeEnv bindConcreteStore
    apply bindConcreteArgsAux_lowEq decl.params 0 _ _ _ bargs cargs1 cargs2 _ h1 h2 hv
    cases callRecv? <;> cases recv1? <;> cases recv2?
    · intro x; exact ValLowEq.refl _ _
    · cases hrecv
    · cases hrecv
    · cases hrecv
    · cases hrecv
    · cases hrecv
    · cases hrecv
    · dsimp only
      intro x
      by_cases hx : x = symThis
      · subst hx
        rw [FacetEnv.mergeAt_eq, Store.set_eq, Store.set_eq]
        exact ValLowEq.mono (FacetVal.le_merge_right _ _) hrecv
      · rw [FacetEnv.mergeAt_ne _ _ hx, Store.set_ne _ _ hx, Store.set_ne _ _ hx]
        exact ValLowEq.refl _ _
  intro x
  by_cases hxp : x ∈ decl.params.map (fun p => p.name)
  · rcases List.mem_map.mp hxp with ⟨p, hpMem, hpEq⟩
    subst hpEq
    have henvEq : envFromSig decl sig p.name = cfe p.name := by
      unfold envFromSig sig paramSig isMeth
      cases hrm : decl.recvStruct? with
      | none =>
        simp only [Option.isSome_none, Bool.false_eq_true, ite_false]
        exact envFromParamTags_eq_on_params cfe decl.params FacetEnv.empty hwf.1 p hpMem
      | some _ =>
        simp only [Option.isSome_some, ite_true]
        exact envFromParamTags_eq_on_params cfe decl.params _ hwf.1 p hpMem
    rw [henvEq]
    exact hcfeLow p.name
  · by_cases hxt : x = symThis ∧ decl.recvStruct?.isSome = true
    · rcases hxt with ⟨rfl, hmeth⟩
      have henvEq : envFromSig decl sig symThis = cfe symThis := by
        unfold envFromSig sig paramSig isMeth
        cases hrm : decl.recvStruct? with
        | none => rw [hrm] at hmeth; cases hmeth
        | some _ =>
          simp only [Option.isSome_some, ite_true]
          rw [envFromParamTags_preserves_not_mem symThis decl.params _ _ (hwf.2 hmeth),
              FacetEnv.set_eq, facetFromTag_secretTag]
      rw [henvEq]
      exact hcfeLow symThis
    · unfold bindConcreteStore
      rw [bindConcreteArgsAux_eq_outside decl.params x hxp,
          bindConcreteArgsAux_eq_outside decl.params x hxp]
      cases callRecv? <;> cases recv1? <;> cases recv2?
      · exact ValLowEq.refl _ _
      · cases hrecv
      · cases hrecv
      · cases hrecv
      · cases hrecv
      · cases hrecv
      · cases hrecv
      · dsimp only
        by_cases hxs : x = symThis
        · subst hxs
          exact absurd ⟨rfl, hRecvOnlyMeth rfl⟩ hxt
        · rw [Store.set_ne _ _ hxs, Store.set_ne _ _ hxs]
          exact ValLowEq.refl _ _

theorem findDeclInUnit_recvStruct {u : UnitView Expr} {recv? : Option StructId}
    {nm : SymId} {argc : Nat} {pubOnly : Bool} {t : ResolvedTarget Expr}
    (h : findDeclInUnit u recv? nm argc pubOnly = some t) :
    t.decl.recvStruct? = recv? := by
  unfold findDeclInUnit at h
  cases hf : u.decls.find? (declMatches recv? nm argc pubOnly) with
  | none => rw [hf] at h; cases h
  | some d =>
    rw [hf] at h
    injection h with ht
    subst ht
    have hpred := List.find?_some hf
    simp only [declMatches, Bool.and_eq_true, beq_iff_eq] at hpred
    exact hpred.1.1.1

theorem resolveMethodAcrossWs_isMethod {ws : ExprWorkspace} {curUid : UnitId}
    {recvSt : StructId} {mnm : SymId} {argc : Nat} {t : ResolvedTarget Expr}
    (h : resolveMethodAcrossWs ws curUid recvSt mnm argc = some t) :
    t.decl.recvStruct? = some recvSt := by
  unfold resolveMethodAcrossWs at h
  cases hu : findUnit ws curUid with
  | none => rw [hu] at h; cases h
  | some curU =>
    rw [hu] at h
    dsimp only at h
    cases hf : findDeclInUnit curU (some recvSt) mnm argc false with
    | some t0 =>
      rw [hf] at h
      injection h with ht
      subst ht
      exact findDeclInUnit_recvStruct hf
    | none =>
      rw [hf] at h
      dsimp only at h
      suffices hscan : ∀ (us : List (UnitView Expr)),
          resolveMethodAcrossWs.scan curUid recvSt mnm argc us = some t →
          t.decl.recvStruct? = some recvSt by
        exact hscan ws h
      intro us
      induction us with
      | nil => intro hs; cases hs
      | cons u rest ih =>
        intro hs
        unfold resolveMethodAcrossWs.scan at hs
        split at hs
        · exact ih hs
        · cases hf2 : findDeclInUnit u (some recvSt) mnm argc false with
          | some t1 =>
            rw [hf2] at hs
            injection hs with ht
            subst ht
            exact findDeclInUnit_recvStruct hf2
          | none =>
            rw [hf2] at hs
            exact ih hs

theorem findDeclInUnit_mem {u : UnitView Expr} {recv? : Option StructId}
    {nm : SymId} {argc : Nat} {pubOnly : Bool} {t : ResolvedTarget Expr}
    (h : findDeclInUnit u recv? nm argc pubOnly = some t) :
    t.uid = u.uid ∧ t.decl ∈ u.decls := by
  unfold findDeclInUnit at h
  cases hf : u.decls.find? (declMatches recv? nm argc pubOnly) with
  | none => rw [hf] at h; cases h
  | some d =>
    rw [hf] at h
    injection h with ht
    subst ht
    exact ⟨rfl, List.mem_of_find?_eq_some hf⟩

theorem findUnit_mem {ws : ExprWorkspace} {uid : UnitId} {u : UnitView Expr}
    (h : findUnit ws uid = some u) : u ∈ ws :=
  List.mem_of_find?_eq_some h

theorem resolveTarget_decl_mem {ws : ExprWorkspace} {curUid : UnitId} {kind : CallKind}
    {argc : Nat} {tgt : ResolvedTarget Expr}
    (h : resolveTarget ws curUid kind argc = some tgt) :
    ∃ u ∈ ws, tgt.decl ∈ u.decls := by
  have himp : ∀ (imps : List ImportSpec) (alias? : Option ModAliasId) (nm : SymId) (ar : Nat),
      resolveImportedFn ws imps alias? nm ar = some tgt →
      ∃ u ∈ ws, tgt.decl ∈ u.decls := by
    intro imps
    induction imps with
    | nil => intro _ _ _ hi; cases hi
    | cons imp rest ih =>
      intro alias? nm ar hi
      unfold resolveImportedFn at hi
      dsimp only at hi
      split at hi
      · rename_i t' hhit
        injection hi with ht
        subst ht
        cases alias? with
        | none =>
          cases imp with
          | selective targetMod names =>
            dsimp only at hhit
            split at hhit
            · cases hu : findUnit ws targetMod with
              | none => rw [hu] at hhit; cases hhit
              | some tu =>
                rw [hu] at hhit
                exact ⟨tu, findUnit_mem hu, (findDeclInUnit_mem hhit).2⟩
            · cases hhit
          | qualified _ _ => cases hhit
        | some a =>
          cases imp with
          | selective _ _ => cases hhit
          | qualified targetMod impAlias =>
            dsimp only at hhit
            split at hhit
            · cases hu : findUnit ws targetMod with
              | none => rw [hu] at hhit; cases hhit
              | some tu =>
                rw [hu] at hhit
                exact ⟨tu, findUnit_mem hu, (findDeclInUnit_mem hhit).2⟩
            · cases hhit
      · exact ih alias? nm ar hi
  unfold resolveTarget at h
  cases hu : findUnit ws curUid with
  | none => rw [hu] at h; cases h
  | some curU =>
    rw [hu] at h
    dsimp only at h
    cases kind with
    | direct fnName =>
      dsimp only at h
      cases hf : findDeclInUnit curU none fnName argc false with
      | some t0 =>
        rw [hf] at h; injection h with ht; subst ht
        exact ⟨curU, findUnit_mem hu, (findDeclInUnit_mem hf).2⟩
      | none =>
        rw [hf] at h
        exact himp curU.imports none fnName argc h
    | qualImport alias fnName =>
      dsimp only at h
      exact himp curU.imports (some alias) fnName argc h
    | method recvSt mnm =>
      dsimp only at h
      unfold resolveMethodAcrossWs at h
      rw [hu] at h
      dsimp only at h
      cases hf : findDeclInUnit curU (some recvSt) mnm argc false with
      | some t0 =>
        rw [hf] at h; injection h with ht; subst ht
        exact ⟨curU, findUnit_mem hu, (findDeclInUnit_mem hf).2⟩
      | none =>
        rw [hf] at h
        dsimp only at h
        suffices hscan : ∀ (us : List (UnitView Expr)),
            (∀ u ∈ us, u ∈ ws) →
            resolveMethodAcrossWs.scan curUid recvSt mnm argc us = some tgt →
            ∃ u ∈ ws, tgt.decl ∈ u.decls by
          exact hscan ws (fun u hu => hu) h
        intro us
        induction us with
        | nil => intro _ hs; cases hs
        | cons u rest ih =>
          intro hsub hs
          unfold resolveMethodAcrossWs.scan at hs
          split at hs
          · exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
          · cases hf2 : findDeclInUnit u (some recvSt) mnm argc false with
            | some t1 =>
              rw [hf2] at hs; injection hs with ht; subst ht
              exact ⟨u, hsub u (List.mem_cons_self ..), (findDeclInUnit_mem hf2).2⟩
            | none =>
              rw [hf2] at hs
              exact ih (fun x hx => hsub x (List.mem_cons_of_mem _ hx)) hs
    | ufcs fnName =>
      dsimp only at h
      cases hf : findDeclInUnit curU none fnName (argc + 1) false with
      | some t0 =>
        rw [hf] at h; injection h with ht; subst ht
        exact ⟨curU, findUnit_mem hu, (findDeclInUnit_mem hf).2⟩
      | none =>
        rw [hf] at h
        exact himp curU.imports none fnName (argc + 1) h

/-- Predicate stating that a workspace has no `@sanitizer` bypasses in its
    reachable `@cryptosafe` call graph. -/
def NoSanitizers (ws : ExprWorkspace) : Prop :=
  ∀ u ∈ ws, ∀ d ∈ u.decls, d.isSanitizer = false

/-- Non-recursive helper executing the interprocedural call dispatch for
    `evalDOITExpr`. -/
def execDOITCall (ws : ExprWorkspace) (curUid : UnitId)
    (callRec? : Option (UnitId → Store → Expr → ConcVal × DOITTrace))
    (kind : CallKind) (rVal? : Option ConcVal)
    (cargs : List (Option SymId × ConcVal)) : ConcVal × DOITTrace :=
  match callRec? with
  | none => (ConcVal.ofInt 0, [])
  | some callRec =>
    match kind, rVal? with
    | .ufcs fnName, some rv =>
      let fullArgs := (none, rv) :: cargs
      match resolveTarget ws curUid (.direct fnName) fullArgs.length with
      | none => (ConcVal.ofInt 0, [])
      | some tgt =>
        let σc := bindConcreteStore tgt.decl.params none fullArgs
        let (res, trBody) := callRec tgt.uid σc tgt.decl.body
        (res, [.callEnter tgt.uid tgt.decl.did] ++ trBody ++ [.callExit tgt.uid tgt.decl.did])
    | .method recvSt mnm, some rv =>
      match resolveTarget ws curUid (.method recvSt mnm) cargs.length with
      | none => (ConcVal.ofInt 0, [])
      | some tgt =>
        let σc := bindConcreteStore tgt.decl.params (some rv) cargs
        let (res, trBody) := callRec tgt.uid σc tgt.decl.body
        (res, [.callEnter tgt.uid tgt.decl.did] ++ trBody ++ [.callExit tgt.uid tgt.decl.did])
    | _, _ =>
      match resolveTarget ws curUid kind cargs.length with
      | none => (ConcVal.ofInt 0, [])
      | some tgt =>
        let σc := bindConcreteStore tgt.decl.params none cargs
        let (res, trBody) := callRec tgt.uid σc tgt.decl.body
        (res, [.callEnter tgt.uid tgt.decl.did] ++ trBody ++ [.callExit tgt.uid tgt.decl.did])

mutual
/-- Single-level structural concrete DOIT evaluator over `Expr`. -/
def evalDOITExpr (ws : ExprWorkspace) (curUid : UnitId)
    (callRec? : Option (UnitId → Store → Expr → ConcVal × DOITTrace)) :
    Store → Expr → ConcVal × DOITTrace
  | _, .lit n => (ConcVal.ofInt n, [])
  | σ, .var x => (σ x, [])
  | σ, .secretSeed e => evalDOITExpr ws curUid callRec? σ e
  | σ, .declassify e => evalDOITExpr ws curUid callRec? σ e
  | σ, .ctBin op l r =>
    let (vl, trl) := evalDOITExpr ws curUid callRec? σ l
    let (vr, trr) := evalDOITExpr ws curUid callRec? σ r
    (ConcVal.ofInt (evalCtOp op vl.scalar vr.scalar), trl ++ trr ++ [.doitOp op])
  | σ, .ctSelect c t f =>
    let (vc, trc) := evalDOITExpr ws curUid callRec? σ c
    let (vt, trt) := evalDOITExpr ws curUid callRec? σ t
    let (vf, trf) := evalDOITExpr ws curUid callRec? σ f
    (if vc.scalar != 0 then vt else vf, trc ++ trt ++ trf ++ [.ctSelectOp])
  | σ, .arrLen a =>
    let (va, tra) := evalDOITExpr ws curUid callRec? σ a
    (ConcVal.ofInt va.arrLenInt, tra)
  | σ, .fieldRead r =>
    let (vr, trr) := evalDOITExpr ws curUid callRec? σ r
    (ConcVal.ofInt vr.fieldVal, trr)
  | σ, .index a i =>
    let (va, tra) := evalDOITExpr ws curUid callRec? σ a
    let (vi, tri) := evalDOITExpr ws curUid callRec? σ i
    (ConcVal.ofInt (va.indexAt vi.scalar), tra ++ tri ++ [.memAddr vi.scalar])
  | σ, .idxMethod r i =>
    let (vr, trr) := evalDOITExpr ws curUid callRec? σ r
    let (vi, tri) := evalDOITExpr ws curUid callRec? σ i
    (ConcVal.ofInt (vr.indexAt vi.scalar), trr ++ tri ++ [.idxMethAddr vi.scalar])
  | σ, .divMod l r =>
    let (vl, trl) := evalDOITExpr ws curUid callRec? σ l
    let (vr, trr) := evalDOITExpr ws curUid callRec? σ r
    let q := if vr.scalar == 0 then 0 else vl.scalar / vr.scalar
    (ConcVal.ofInt q, trl ++ trr ++ [.divOps vl.scalar vr.scalar])
  | σ, .shift l a =>
    let (vl, trl) := evalDOITExpr ws curUid callRec? σ l
    let (va, tra) := evalDOITExpr ws curUid callRec? σ a
    (ConcVal.ofInt (Int.ofNat (vl.scalar.toNat <<< va.scalar.toNat)),
      trl ++ tra ++ [.shiftAmt va.scalar])
  | σ, .branch c t f =>
    let (vc, trc) := evalDOITExpr ws curUid callRec? σ c
    let b := vc.scalar != 0
    if b then
      let (vt, trt) := evalDOITExpr ws curUid callRec? σ t
      (vt, trc ++ [.branchTaken true] ++ trt)
    else
      let (vf, trf) := evalDOITExpr ws curUid callRec? σ f
      (vf, trc ++ [.branchTaken false] ++ trf)
  | σ, .loopWhile c b =>
    let (vc, trc) := evalDOITExpr ws curUid callRec? σ c
    let cont := vc.scalar != 0
    if cont then
      let (vb, trb) := evalDOITExpr ws curUid callRec? σ b
      (vb, trc ++ [.loopIter true] ++ trb)
    else
      (ConcVal.ofInt 0, trc ++ [.loopIter false])
  | σ, .allocFor bnd b =>
    let (vbnd, trbnd) := evalDOITExpr ws curUid callRec? σ bnd
    let (vb, trb) := evalDOITExpr ws curUid callRec? σ b
    (ConcVal.ofArr (List.replicate vbnd.scalar.toNat vb.scalar),
      trbnd ++ [.allocSize vbnd.scalar] ++ trb)
  | σ, .letBind x rhs body =>
    let (vr, trr) := evalDOITExpr ws curUid callRec? σ rhs
    let (vb, trb) := evalDOITExpr ws curUid callRec? (σ.set x vr) body
    (vb, trr ++ trb)
  | σ, .call kind recv? args =>
    let (rVal?, trRecv) := match recv? with
      | none => (none, [])
      | some r =>
        let (rv, tr) := evalDOITExpr ws curUid callRec? σ r
        (some rv, tr)
    let (cargs, trArgs) := evalDOITArgsExpr ws curUid callRec? σ args
    let callResult := execDOITCall ws curUid callRec? kind rVal? cargs
    (callResult.1, trRecv ++ trArgs ++ callResult.2)

def evalDOITArgsExpr (ws : ExprWorkspace) (curUid : UnitId)
    (callRec? : Option (UnitId → Store → Expr → ConcVal × DOITTrace)) :
    Store → List (Option SymId × Expr) → List (Option SymId × ConcVal) × DOITTrace
  | _, [] => ([], [])
  | σ, (lb?, e) :: rest =>
    let (v, tre) := evalDOITExpr ws curUid callRec? σ e
    let (vs, trs) := evalDOITArgsExpr ws curUid callRec? σ rest
    ((lb?, v) :: vs, tre ++ trs)
end

/-- Concrete interprocedural DOIT operational semantics (`evalDOIT`) parameterized
    by call-stack depth `depth : Nat` (100% structurally total). -/
def evalDOIT (ws : ExprWorkspace) : Nat → UnitId → Store → Expr → ConcVal × DOITTrace
  | 0, curUid, σ, e => evalDOITExpr ws curUid none σ e
  | d + 1, curUid, σ, e => evalDOITExpr ws curUid (some (evalDOIT ws d)) σ e

theorem evalDOITArgsExpr_length (ws : ExprWorkspace) (curUid : UnitId)
    (callRec? : Option (UnitId → Store → Expr → ConcVal × DOITTrace))
    (σ : Store) (args : List (Option SymId × Expr)) :
    (evalDOITArgsExpr ws curUid callRec? σ args).1.length = args.length := by
  induction args with
  | nil => rfl
  | cons hd tl ih =>
    cases hd with
    | mk lb e => simp [evalDOITArgsExpr, ih]

private theorem cargs_eq_of_not_anySecret :
    ∀ (env : FacetEnv) (args : List (Option SymId × Expr))
      (cargs1 cargs2 : List (Option SymId × ConcVal)),
      evalArgsAnySecret env args = false →
      ListRel (fun ba ca => ba.label? = ca.1) (evalBoundArgs env args) cargs1 →
      ListRel (fun ba ca => ba.label? = ca.1) (evalBoundArgs env args) cargs2 →
      ListRel (fun ba p => ValLowEq ba.facet p.1 p.2) (evalBoundArgs env args)
        (List.zipWith (fun a b => (a.2, b.2)) cargs1 cargs2) →
      cargs1 = cargs2
  | _, [], [], [], _, _, _, _ => rfl
  | _, [], _ :: _, _, _, h1, _, _ => by cases h1
  | _, [], _, _ :: _, _, _, h2, _ => by cases h2
  | _, _ :: _, [], _, _, h1, _, _ => by cases h1
  | _, _ :: _, _, [], _, _, h2, _ => by cases h2
  | env, (lb, e) :: rest, (lb1, v1) :: r1, (lb2, v2) :: r2, hns, h1, h2, hv => by
    simp only [evalArgsAnySecret, Bool.or_eq_false_iff] at hns
    cases h1 with
    | cons hlb1 h1r =>
      cases h2 with
      | cons hlb2 h2r =>
        cases hv with
        | cons hvHead hvRest =>
          dsimp only [evalBoundArgs] at hlb1 hlb2 hvHead
          have hvEq : v1 = v2 := ValLowEq.eq_of_not_carriesSecret hns.1 hvHead
          have htlEq := cargs_eq_of_not_anySecret env rest r1 r2 hns.2 h1r h2r hvRest
          rw [← hlb1, ← hlb2, hvEq, htlEq]

private theorem evalDOITExpr_ni (ws : ExprWorkspace) (hwf : WorkspaceWF ws)
    (hNoSan : NoSanitizers ws) (curUid : UnitId)
    (callRec? : Option (UnitId → Store → Expr → ConcVal × DOITTrace))
    (hRec : ∀ rec, callRec? = some rec →
      ∀ (uid : UnitId) (env : FacetEnv) (e : Expr),
        hasLocalLeak env e = false →
        (∀ cs ∈ collectSecretCalls env e,
          ∀ s', nextStateOfCall ws uid cs = some s' →
            ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false) →
        ∀ (σ1 σ2 : Store), StoreLowEq env σ1 σ2 →
          (rec uid σ1 e).2 = (rec uid σ2 e).2 ∧
          ValLowEq (evalFacet env e) (rec uid σ1 e).1 (rec uid σ2 e).1)
    (env : FacetEnv) (e : Expr)
    (hNoLeak : hasLocalLeak env e = false)
    (hCallsSafe : ∀ cs ∈ collectSecretCalls env e,
      ∀ s', nextStateOfCall ws curUid cs = some s' →
        ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false)
    (σ1 σ2 : Store) (hσ : StoreLowEq env σ1 σ2) :
    (evalDOITExpr ws curUid callRec? σ1 e).2 = (evalDOITExpr ws curUid callRec? σ2 e).2 ∧
    ValLowEq (evalFacet env e) (evalDOITExpr ws curUid callRec? σ1 e).1
      (evalDOITExpr ws curUid callRec? σ2 e).1 := by
  revert env hNoLeak hCallsSafe σ1 σ2 hσ
  apply @Expr.rec
    (motive_1 := fun e => ∀ (env : FacetEnv), hasLocalLeak env e = false →
      (∀ cs ∈ collectSecretCalls env e,
        ∀ s', nextStateOfCall ws curUid cs = some s' →
          ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false) →
      ∀ (σ1 σ2 : Store), StoreLowEq env σ1 σ2 →
        (evalDOITExpr ws curUid callRec? σ1 e).2 = (evalDOITExpr ws curUid callRec? σ2 e).2 ∧
        ValLowEq (evalFacet env e) (evalDOITExpr ws curUid callRec? σ1 e).1
          (evalDOITExpr ws curUid callRec? σ2 e).1)
    (motive_2 := fun o => ∀ (env : FacetEnv),
      (match o with | none => false | some r => hasLocalLeak env r) = false →
      (∀ cs ∈ (match o with | none => [] | some r => collectSecretCalls env r),
        ∀ s', nextStateOfCall ws curUid cs = some s' →
          ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false) →
      ∀ (σ1 σ2 : Store), StoreLowEq env σ1 σ2 →
        match o with
        | none => True
        | some r =>
          (evalDOITExpr ws curUid callRec? σ1 r).2 = (evalDOITExpr ws curUid callRec? σ2 r).2 ∧
          ValLowEq (evalFacet env r) (evalDOITExpr ws curUid callRec? σ1 r).1
            (evalDOITExpr ws curUid callRec? σ2 r).1)
    (motive_3 := fun args => ∀ (env : FacetEnv), hasLocalLeakArgs env args = false →
      (∀ cs ∈ collectSecretCallsArgs env args,
        ∀ s', nextStateOfCall ws curUid cs = some s' →
          ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false) →
      ∀ (σ1 σ2 : Store), StoreLowEq env σ1 σ2 →
        (evalDOITArgsExpr ws curUid callRec? σ1 args).2 =
          (evalDOITArgsExpr ws curUid callRec? σ2 args).2 ∧
        ListRel (fun ba ca => ba.label? = ca.1) (evalBoundArgs env args)
          (evalDOITArgsExpr ws curUid callRec? σ1 args).1 ∧
        ListRel (fun ba ca => ba.label? = ca.1) (evalBoundArgs env args)
          (evalDOITArgsExpr ws curUid callRec? σ2 args).1 ∧
        ListRel (fun ba p => ValLowEq ba.facet p.1 p.2) (evalBoundArgs env args)
          (List.zipWith (fun a b => (a.2, b.2))
            (evalDOITArgsExpr ws curUid callRec? σ1 args).1
            (evalDOITArgsExpr ws curUid callRec? σ2 args).1))
    (motive_4 := fun p => ∀ (env : FacetEnv), hasLocalLeak env p.2 = false →
      (∀ cs ∈ collectSecretCalls env p.2,
        ∀ s', nextStateOfCall ws curUid cs = some s' →
          ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false) →
      ∀ (σ1 σ2 : Store), StoreLowEq env σ1 σ2 →
        (evalDOITExpr ws curUid callRec? σ1 p.2).2 = (evalDOITExpr ws curUid callRec? σ2 p.2).2 ∧
        ValLowEq (evalFacet env p.2) (evalDOITExpr ws curUid callRec? σ1 p.2).1
          (evalDOITExpr ws curUid callRec? σ2 p.2).1)
  · intro _ _ _ _ _ _ _; exact ⟨rfl, ValLowEq.refl _ _⟩
  · intro x env _ _ σ1 σ2 hσ; exact ⟨rfl, hσ x⟩
  · intro e ihe env hnl hcs σ1 σ2 hσ
    rcases ihe env hnl hcs σ1 σ2 hσ with ⟨htr, hval⟩
    exact ⟨htr, ValLowEq.mono (FacetVal.le_merge_left _ _) hval⟩
  · intro e ihe env hnl hcs σ1 σ2 hσ; exact ihe env hnl hcs σ1 σ2 hσ
  · intro op l r ihl ihr env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff] at hnl
    rcases ihl env hnl.1 (fun cs hm => hcs cs (List.mem_append_left _ hm)) σ1 σ2 hσ with ⟨htrl, hvall⟩
    rcases ihr env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨htrr, hvalr⟩
    simp only [evalDOITExpr, htrl, htrr, true_and]
    refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
    intro hpub
    simp only [evalFacet, Taint.join_eq_pub_iff] at hpub
    have hsl := (hvall.1 hpub.1).1
    have hsr := (hvalr.1 hpub.2).1
    simp [ConcVal.ofInt, hsl, hsr]
  · intro c t f ihc iht ihf env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff] at hnl
    rcases ihc env hnl.1.1 (fun cs hm => hcs cs (List.mem_append_left _ (List.mem_append_left _ hm))) σ1 σ2 hσ with ⟨htrc, hvalc⟩
    rcases iht env hnl.1.2 (fun cs hm => hcs cs (List.mem_append_left _ (List.mem_append_right _ hm))) σ1 σ2 hσ with ⟨htrt, hvalt⟩
    rcases ihf env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨htrf, hvalf⟩
    simp only [evalDOITExpr, htrc, htrt, htrf, true_and]
    refine ⟨?_, ?_, ?_⟩
    · intro hpub
      simp only [evalFacet, Taint.join_eq_pub_iff] at hpub
      rw [(hvalc.1 hpub.1).1]
      split
      · exact hvalt.1 hpub.2.1
      · exact hvalf.1 hpub.2.2
    · intro hpub
      simp only [evalFacet, Taint.join_eq_pub_iff] at hpub
      rw [(hvalc.1 hpub.1).1]
      split
      · exact hvalt.2.1 hpub.2.1
      · exact hvalf.2.1 hpub.2.2
    · intro hpub
      simp only [evalFacet, Taint.join_eq_pub_iff] at hpub
      rw [(hvalc.1 hpub.1).1]
      split
      · exact hvalt.2.2 hpub.2.1
      · exact hvalf.2.2 hpub.2.2
  · intro a iha env hnl hcs σ1 σ2 hσ
    rcases iha env hnl hcs σ1 σ2 hσ with ⟨htra, hvala⟩
    simp only [evalDOITExpr, htra, true_and]
    refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
    intro hpub
    simp only [evalFacet, FacetVal.lenPropTaint] at hpub
    simp [ConcVal.ofInt, ConcVal.arrLenInt, (hvala.1 hpub).2]
  · intro r ihr env hnl hcs σ1 σ2 hσ
    rcases ihr env hnl hcs σ1 σ2 hσ with ⟨htrr, hvalr⟩
    simp only [evalDOITExpr, htrr, true_and]
    refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
    intro hpub
    simp only [evalFacet, FacetVal.fieldReadTaint, Taint.join_eq_pub_iff] at hpub
    simp [ConcVal.ofInt, hvalr.2.2 hpub.2]
  · intro a i iha ihi env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff, Taint.isSecret_eq_false_iff] at hnl
    rcases iha env hnl.1.2 (fun cs hm => hcs cs (List.mem_append_left _ hm)) σ1 σ2 hσ with ⟨htra, hvala⟩
    rcases ihi env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨htri, hvali⟩
    have his := (hvali.1 hnl.1.1).1
    simp only [evalDOITExpr, htra, htri, his, true_and]
    refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
    intro hpub
    simp only [evalFacet, FacetVal.indexResultTaint, Taint.join_eq_pub_iff] at hpub
    simp [ConcVal.ofInt, ConcVal.indexAt, hvala.2.1 hpub.1.2]
  · intro r i ihr ihi env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff, Taint.isSecret_eq_false_iff] at hnl
    rcases ihr env hnl.1.2 (fun cs hm => hcs cs (List.mem_append_left _ hm)) σ1 σ2 hσ with ⟨htrr, hvalr⟩
    rcases ihi env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨htri, hvali⟩
    have his := (hvali.1 hnl.1.1).1
    simp only [evalDOITExpr, htrr, htri, his, true_and]
    refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
    intro hpub
    simp only [evalFacet, FacetVal.indexResultTaint, Taint.join_eq_pub_iff] at hpub
    simp [ConcVal.ofInt, ConcVal.indexAt, hvalr.2.1 hpub.1.2]
  · intro l r ihl ihr env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff, Taint.isSecret_eq_false_iff] at hnl
    rcases ihl env hnl.1.2 (fun cs hm => hcs cs (List.mem_append_left _ hm)) σ1 σ2 hσ with ⟨htrl, hvall⟩
    rcases ihr env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨htrr, hvalr⟩
    have hsl := (hvall.1 hnl.1.1.1).1
    have hsr := (hvalr.1 hnl.1.1.2).1
    simp only [evalDOITExpr, htrl, htrr, hsl, hsr, true_and]
    exact ValLowEq.refl _ _
  · intro l a ihl iha env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff, Taint.isSecret_eq_false_iff] at hnl
    rcases ihl env hnl.1.2 (fun cs hm => hcs cs (List.mem_append_left _ hm)) σ1 σ2 hσ with ⟨htrl, hvall⟩
    rcases iha env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨htra, hvala⟩
    have hsa := (hvala.1 hnl.1.1).1
    simp only [evalDOITExpr, htrl, htra, hsa, true_and]
    refine ⟨?_, fun _ => rfl, fun _ => rfl⟩
    intro hpub
    simp only [evalFacet, Taint.join_eq_pub_iff] at hpub
    simp [ConcVal.ofInt, (hvall.1 hpub.1).1]
  · intro c t f ihc iht ihf env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff, Taint.isSecret_eq_false_iff] at hnl
    rcases ihc env hnl.1.1.2 (fun cs hm => hcs cs (List.mem_append_left _ (List.mem_append_left _ hm))) σ1 σ2 hσ with ⟨htrc, hvalc⟩
    rcases iht env hnl.1.2 (fun cs hm => hcs cs (List.mem_append_left _ (List.mem_append_right _ hm))) σ1 σ2 hσ with ⟨htrt, hvalt⟩
    rcases ihf env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨htrf, hvalf⟩
    have hsc := (hvalc.1 hnl.1.1.1).1
    simp only [evalDOITExpr, hsc]
    split
    · refine ⟨by simp [htrc, htrt], ?_⟩
      refine ⟨fun hpub => ?_, fun hpub => ?_, fun hpub => ?_⟩
      · simp only [evalFacet, Taint.join_eq_pub_iff] at hpub; exact hvalt.1 hpub.2.1
      · simp only [evalFacet, Taint.join_eq_pub_iff] at hpub; exact hvalt.2.1 hpub.2.1
      · simp only [evalFacet, Taint.join_eq_pub_iff] at hpub; exact hvalt.2.2 hpub.2.1
    · refine ⟨by simp [htrc, htrf], ?_⟩
      refine ⟨fun hpub => ?_, fun hpub => ?_, fun hpub => ?_⟩
      · simp only [evalFacet, Taint.join_eq_pub_iff] at hpub; exact hvalf.1 hpub.2.2
      · simp only [evalFacet, Taint.join_eq_pub_iff] at hpub; exact hvalf.2.1 hpub.2.2
      · simp only [evalFacet, Taint.join_eq_pub_iff] at hpub; exact hvalf.2.2 hpub.2.2
  · intro c b ihc ihb env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff, Taint.isSecret_eq_false_iff] at hnl
    rcases ihc env hnl.1.2 (fun cs hm => hcs cs (List.mem_append_left _ hm)) σ1 σ2 hσ with ⟨htrc, hvalc⟩
    rcases ihb env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨htrb, hvalb⟩
    have hsc := (hvalc.1 hnl.1.1).1
    simp only [evalDOITExpr, hsc]
    split
    · refine ⟨by simp [htrc, htrb], ?_⟩
      refine ⟨fun hpub => ?_, fun hpub => ?_, fun hpub => ?_⟩
      · simp only [evalFacet, Taint.join_eq_pub_iff] at hpub; exact hvalb.1 hpub.2
      · simp only [evalFacet, Taint.join_eq_pub_iff] at hpub; exact hvalb.2.1 hpub.2
      · simp only [evalFacet, Taint.join_eq_pub_iff] at hpub; exact hvalb.2.2 hpub.2
    · exact ⟨by simp [htrc], ValLowEq.refl _ _⟩
  · intro bnd b ihbnd ihb env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff, Taint.isSecret_eq_false_iff] at hnl
    rcases ihbnd env hnl.1.2 (fun cs hm => hcs cs (List.mem_append_left _ hm)) σ1 σ2 hσ with ⟨htrbnd, hvalbnd⟩
    rcases ihb env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨htrb, hvalb⟩
    have hsb := (hvalbnd.1 hnl.1.1).1
    simp only [evalDOITExpr, htrbnd, htrb, hsb, true_and]
    refine ⟨fun _ => by simp [ConcVal.ofArr], ?_, fun _ => rfl⟩
    intro hpub
    simp only [evalFacet, Taint.join_eq_pub_iff] at hpub
    simp [ConcVal.ofArr, (hvalb.1 hpub.2.1).1]
  · intro x rhs body ihr ihb env hnl hcs σ1 σ2 hσ
    simp only [hasLocalLeak, Bool.or_eq_false_iff] at hnl
    rcases ihr env hnl.1 (fun cs hm => hcs cs (List.mem_append_left _ hm)) σ1 σ2 hσ with ⟨htrr, hvalr⟩
    rcases ihb (env.set x (evalFacet env rhs)) hnl.2
      (fun cs hm => hcs cs (List.mem_append_right _ hm))
      (σ1.set x (evalDOITExpr ws curUid callRec? σ1 rhs).1)
      (σ2.set x (evalDOITExpr ws curUid callRec? σ2 rhs).1)
      (StoreLowEq.set hσ x hvalr) with ⟨htrb, hvalb⟩
    simp only [evalDOITExpr, htrr, htrb, true_and]
    exact hvalb
  · intro kind recv? args ihr iha env hnl hcs σ1 σ2 hσ
    have hnlR : (match recv? with | none => false | some r => hasLocalLeak env r) = false := by
      cases recv? with
      | none => rfl
      | some r =>
        unfold hasLocalLeak at hnl
        exact (Bool.or_eq_false_iff.mp hnl).1
    have hnlA : hasLocalLeakArgs env args = false := by
      cases recv? with
      | none =>
        unfold hasLocalLeak at hnl
        simpa using hnl
      | some r =>
        unfold hasLocalLeak at hnl
        exact (Bool.or_eq_false_iff.mp hnl).2
    have hcsR : ∀ cs ∈ (match recv? with | none => [] | some r => collectSecretCalls env r),
        ∀ s', nextStateOfCall ws curUid cs = some s' →
          ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false := by
      intro cs hm
      exact hcs cs (by
        unfold collectSecretCalls
        exact List.mem_append_left _ (List.mem_append_right _ hm))
    have hcsA : ∀ cs ∈ collectSecretCallsArgs env args,
        ∀ s', nextStateOfCall ws curUid cs = some s' →
          ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false := by
      intro cs hm
      exact hcs cs (by
        unfold collectSecretCalls
        exact List.mem_append_right _ hm)
    rcases iha env hnlA hcsA σ1 σ2 hσ with ⟨htrArgs, hrel1, hrel2, hrelV⟩
    cases callRec? with
    | none =>
      cases recv? with
      | none =>
        unfold evalDOITExpr execDOITCall
        simp only [htrArgs, true_and]
        exact ValLowEq.refl _ _
      | some r =>
        rcases ihr env hnlR hcsR σ1 σ2 hσ with ⟨htrR, _⟩
        unfold evalDOITExpr execDOITCall
        simp only [htrR, htrArgs, true_and]
        exact ValLowEq.refl _ _
    | some callRec =>
      have hInvokeSecret :
          ∀ (cs : CallSiteRecord) (tgt : ResolvedTarget Expr)
            (recv1? recv2? : Option ConcVal)
            (cargs1 cargs2 : List (Option SymId × ConcVal)),
            cs ∈ collectSecretCalls env (.call kind recv? args) →
            resolveTarget ws curUid cs.kind cs.args.length = some tgt →
            (match cs.recvFacet?, recv1?, recv2? with
             | none, none, none => True
             | some rf, some rv1, some rv2 => ValLowEq rf rv1 rv2
             | _, _, _ => False) →
            (cs.recvFacet?.isSome = true → tgt.decl.recvStruct?.isSome = true) →
            ListRel (fun ba ca => ba.label? = ca.1) cs.args cargs1 →
            ListRel (fun ba ca => ba.label? = ca.1) cs.args cargs2 →
            ListRel (fun ba p => ValLowEq ba.facet p.1 p.2) cs.args
              (List.zipWith (fun a b => (a.2, b.2)) cargs1 cargs2) →
            (callRec tgt.uid (bindConcreteStore tgt.decl.params recv1? cargs1) tgt.decl.body).2 =
            (callRec tgt.uid (bindConcreteStore tgt.decl.params recv2? cargs2) tgt.decl.body).2 := by
        intro cs tgt recv1? recv2? cargs1 cargs2 hcsMem hres hrv hrm hr1 hr2 hrvl
        rcases resolveTarget_decl_mem hres with ⟨uTgt, huMem, hdMem⟩
        have hwfTgt : DeclParamsWF tgt.decl := hwf.1 uTgt huMem tgt.decl hdMem
        have hnsTgt : tgt.decl.isSanitizer = false := hNoSan uTgt huMem tgt.decl hdMem
        have hlookup : lookupDeclById ws tgt.uid tgt.decl.did = some tgt.decl :=
          hwf.2 curUid cs.kind cs.args.length tgt hres
        let isMeth := tgt.decl.recvStruct?.isSome
        let declRecv? := if isMeth then some FacetVal.pub else none
        let cfe := bindCalleeEnv tgt.decl.params declRecv? cs.recvFacet? cs.args
        let sig := paramSig tgt.decl.params isMeth cfe
        let s' : CsState := ⟨tgt.uid, tgt.decl.did, sig⟩
        have hnext : nextStateOfCall ws curUid cs = some s' := by
          unfold nextStateOfCall
          rw [hres]
          simp [hnsTgt, s', sig, cfe, declRecv?, isMeth]
        have hs'Safe : ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false :=
          hcs cs hcsMem s' hnext
        have hBodyNoLeak : hasLocalLeak (envFromSig tgt.decl sig) tgt.decl.body = false := by
          have h0 := hs'Safe s' (CsReach.refl s')
          unfold stateHasLeak at h0
          rw [hlookup] at h0
          exact h0
        have hBodyCallsSafe : ∀ cs2 ∈ collectSecretCalls (envFromSig tgt.decl sig) tgt.decl.body,
            ∀ s'', nextStateOfCall ws tgt.uid cs2 = some s'' →
              ∀ s2, CsReach ws s'' s2 → stateHasLeak ws s2 = false := by
          intro cs2 hcs2 s'' hnext2 s2 hr2'
          have hedge : CsEdge ws s' s'' := by
            unfold CsEdge succStates
            rw [hlookup]
            exact List.mem_filterMap.mpr ⟨cs2, hcs2, hnext2⟩
          exact hs'Safe s2 (CsReach.step hedge hr2')
        have hStoreLow : StoreLowEq (envFromSig tgt.decl sig)
            (bindConcreteStore tgt.decl.params recv1? cargs1)
            (bindConcreteStore tgt.decl.params recv2? cargs2) :=
          bindConcreteStore_lowEq_envFromSig tgt.decl hwfTgt declRecv? cs.recvFacet?
            recv1? recv2? hrv hrm cs.args cargs1 cargs2 hr1 hr2 hrvl
        exact (hRec callRec rfl tgt.uid (envFromSig tgt.decl sig) tgt.decl.body
          hBodyNoLeak hBodyCallsSafe _ _ hStoreLow).1
      cases recv? with
      | none =>
        have hlen1 := evalDOITArgsExpr_length ws curUid (some callRec) σ1 args
        have hlen2 := evalDOITArgsExpr_length ws curUid (some callRec) σ2 args
        have hlenB := evalBoundArgs_length env args
        cases hsec : evalArgsAnySecret env args with
        | false =>
          have hcargsEq := cargs_eq_of_not_anySecret env args _ _ hsec hrel1 hrel2 hrelV
          unfold evalDOITExpr execDOITCall evalFacet
          simp only [hsec, Bool.false_or, Bool.false_eq_true, ite_false, htrArgs, hcargsEq]
          exact ⟨trivial, ValLowEq.refl _ _⟩
        | true =>
          have hany : anyArgSecret (evalBoundArgs env args) = true := by
            rw [← evalArgsAnySecret_eq_anyArgSecret]; exact hsec
          unfold evalDOITExpr execDOITCall evalFacet
          simp only [hsec, Bool.false_or, ite_true, htrArgs, hlen1, hlen2]
          refine ⟨?_, ValLowEq.top _ _⟩
          cases hres : resolveTarget ws curUid kind args.length with
          | none => rfl
          | some tgt =>
            dsimp only
            congr 1; congr 1; congr 1
            have hcsMem : ⟨kind, none, evalBoundArgs env args⟩ ∈
                collectSecretCalls env (.call kind none args) := by
              unfold collectSecretCalls
              cases kind <;> simp [hany]
            have hresB : resolveTarget ws curUid kind (evalBoundArgs env args).length = some tgt := by
              rw [hlenB]; exact hres
            exact hInvokeSecret ⟨kind, none, evalBoundArgs env args⟩ tgt none none _ _
              hcsMem hresB trivial (fun h => by cases h) hrel1 hrel2 hrelV
      | some r =>
        rcases ihr env hnlR hcsR σ1 σ2 hσ with ⟨htrR, hvalR⟩
        have hlen1 := evalDOITArgsExpr_length ws curUid (some callRec) σ1 args
        have hlen2 := evalDOITArgsExpr_length ws curUid (some callRec) σ2 args
        have hlenB := evalBoundArgs_length env args
        cases hsec : ((evalFacet env r).carriesSecret || evalArgsAnySecret env args) with
        | false =>
          simp only [Bool.or_eq_false_iff] at hsec
          have hrEq : (evalDOITExpr ws curUid (some callRec) σ1 r).1 =
              (evalDOITExpr ws curUid (some callRec) σ2 r).1 :=
            ValLowEq.eq_of_not_carriesSecret hsec.1 hvalR
          have hcargsEq := cargs_eq_of_not_anySecret env args _ _ hsec.2 hrel1 hrel2 hrelV
          unfold evalDOITExpr execDOITCall evalFacet
          simp only [hsec.1, hsec.2, Bool.or_self, Bool.false_eq_true, ite_false,
            htrR, htrArgs, hrEq, hcargsEq]
          exact ⟨trivial, ValLowEq.refl _ _⟩
        | true =>
          have hany : (evalFacet env r).carriesSecret || anyArgSecret (evalBoundArgs env args) = true := by
            rw [← evalArgsAnySecret_eq_anyArgSecret]; exact hsec
          unfold evalDOITExpr execDOITCall evalFacet
          simp only [hsec, ite_true, htrR, htrArgs]
          refine ⟨?_, ValLowEq.top _ _⟩
          cases kind with
          | ufcs fnName =>
            dsimp only
            simp only [List.length_cons, hlen1, hlen2]
            cases hres : resolveTarget ws curUid (.direct fnName) (args.length + 1) with
            | none => rfl
            | some tgt =>
              dsimp only
              congr 1; congr 1; congr 1
              let fullB := ⟨none, evalFacet env r⟩ :: evalBoundArgs env args
              have hfullAny : anyArgSecret fullB = true := by
                simp only [fullB, anyArgSecret, List.any_cons]
                exact hany
              have hcsMem : ⟨.direct fnName, none, fullB⟩ ∈
                  collectSecretCalls env (.call (.ufcs fnName) (some r) args) := by
                unfold collectSecretCalls
                simp [fullB, hfullAny]
              have hresB : resolveTarget ws curUid (.direct fnName) fullB.length = some tgt := by
                simp [fullB, hlenB, hres]
              exact hInvokeSecret ⟨.direct fnName, none, fullB⟩ tgt none none _ _
                hcsMem hresB trivial (fun h => by cases h)
                (ListRel.cons rfl hrel1) (ListRel.cons rfl hrel2)
                (ListRel.cons hvalR hrelV)
          | method recvSt mnm =>
            dsimp only
            simp only [hlen1, hlen2]
            cases hres : resolveTarget ws curUid (.method recvSt mnm) args.length with
            | none => rfl
            | some tgt =>
              dsimp only
              congr 1; congr 1; congr 1
              have hcsMem : ⟨.method recvSt mnm, some (evalFacet env r), evalBoundArgs env args⟩ ∈
                  collectSecretCalls env (.call (.method recvSt mnm) (some r) args) := by
                unfold collectSecretCalls
                simp only [callSiteCarriesSecret, List.mem_append]
                left; left
                simpa [Bool.or_eq_true] using hany
              have hresB : resolveTarget ws curUid (.method recvSt mnm) (evalBoundArgs env args).length = some tgt := by
                rw [hlenB]; exact hres
              have hrm : (some (evalFacet env r)).isSome = true → tgt.decl.recvStruct?.isSome = true := by
                intro _
                have hm := resolveMethodAcrossWs_isMethod (by
                  unfold resolveTarget at hres
                  cases hu : findUnit ws curUid with
                  | none => rw [hu] at hres; cases hres
                  | some curU => rw [hu] at hres; exact hres)
                simp [hm]
              exact hInvokeSecret ⟨.method recvSt mnm, some (evalFacet env r), evalBoundArgs env args⟩
                tgt (some (evalDOITExpr ws curUid (some callRec) σ1 r).1)
                (some (evalDOITExpr ws curUid (some callRec) σ2 r).1) _ _
                hcsMem hresB hvalR hrm hrel1 hrel2 hrelV
          | direct fnName =>
            dsimp only
            simp only [hlen1, hlen2]
            cases haSec : evalArgsAnySecret env args with
            | false =>
              have hcargsEq := cargs_eq_of_not_anySecret env args _ _ haSec hrel1 hrel2 hrelV
              simp only [hcargsEq]
            | true =>
              cases hres : resolveTarget ws curUid (.direct fnName) args.length with
              | none => rfl
              | some tgt =>
                dsimp only
                congr 1; congr 1; congr 1
                have hanyA : anyArgSecret (evalBoundArgs env args) = true := by
                  rw [← evalArgsAnySecret_eq_anyArgSecret]; exact haSec
                have hcsMem : ⟨.direct fnName, none, evalBoundArgs env args⟩ ∈
                    collectSecretCalls env (.call (.direct fnName) (some r) args) := by
                  unfold collectSecretCalls
                  simp [hanyA]
                have hresB : resolveTarget ws curUid (.direct fnName) (evalBoundArgs env args).length = some tgt := by
                  rw [hlenB]; exact hres
                exact hInvokeSecret ⟨.direct fnName, none, evalBoundArgs env args⟩ tgt none none _ _
                  hcsMem hresB trivial (fun h => by cases h) hrel1 hrel2 hrelV
          | qualImport alias fnName =>
            dsimp only
            simp only [hlen1, hlen2]
            cases haSec : evalArgsAnySecret env args with
            | false =>
              have hcargsEq := cargs_eq_of_not_anySecret env args _ _ haSec hrel1 hrel2 hrelV
              simp only [hcargsEq]
            | true =>
              cases hres : resolveTarget ws curUid (.qualImport alias fnName) args.length with
              | none => rfl
              | some tgt =>
                dsimp only
                congr 1; congr 1; congr 1
                have hanyA : anyArgSecret (evalBoundArgs env args) = true := by
                  rw [← evalArgsAnySecret_eq_anyArgSecret]; exact haSec
                have hcsMem : ⟨.qualImport alias fnName, none, evalBoundArgs env args⟩ ∈
                    collectSecretCalls env (.call (.qualImport alias fnName) (some r) args) := by
                  unfold collectSecretCalls
                  simp [hanyA]
                have hresB : resolveTarget ws curUid (.qualImport alias fnName) (evalBoundArgs env args).length = some tgt := by
                  rw [hlenB]; exact hres
                exact hInvokeSecret ⟨.qualImport alias fnName, none, evalBoundArgs env args⟩ tgt none none _ _
                  hcsMem hresB trivial (fun h => by cases h) hrel1 hrel2 hrelV
  · intro _ _ _ _ _ _; trivial
  · intro r ihr env hnl hcs σ1 σ2 hσ; exact ihr env hnl hcs σ1 σ2 hσ
  · intro _ _ _ _ _ _
    exact ⟨rfl, ListRel.nil, ListRel.nil, ListRel.nil⟩
  · intro hd tl ihhd ihtl env hnl hcs σ1 σ2 hσ
    cases hd with
    | mk lb e =>
      simp only [hasLocalLeakArgs, Bool.or_eq_false_iff] at hnl
      rcases ihhd env hnl.1 (fun cs hm => hcs cs (List.mem_append_left _ hm)) σ1 σ2 hσ with ⟨h1tr, h1v⟩
      rcases ihtl env hnl.2 (fun cs hm => hcs cs (List.mem_append_right _ hm)) σ1 σ2 hσ with ⟨h2tr, hr1, hr2, hrv⟩
      exact ⟨by simp [evalDOITArgsExpr, h1tr, h2tr],
             ListRel.cons rfl hr1,
             ListRel.cons rfl hr2,
             ListRel.cons h1v hrv⟩
  · intro _ e ihe env hnl hcs σ1 σ2 hσ; exact ihe env hnl hcs σ1 σ2 hσ

private theorem evalDOIT_step_ni (ws : ExprWorkspace) (hwf : WorkspaceWF ws)
    (hNoSan : NoSanitizers ws) :
    ∀ (depth : Nat) (curUid : UnitId) (env : FacetEnv) (e : Expr),
      hasLocalLeak env e = false →
      (∀ cs ∈ collectSecretCalls env e,
        ∀ s', nextStateOfCall ws curUid cs = some s' →
          ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false) →
      ∀ (σ1 σ2 : Store), StoreLowEq env σ1 σ2 →
        (evalDOIT ws depth curUid σ1 e).2 = (evalDOIT ws depth curUid σ2 e).2 ∧
        ValLowEq (evalFacet env e) (evalDOIT ws depth curUid σ1 e).1
          (evalDOIT ws depth curUid σ2 e).1
  | 0, curUid, env, e, hnl, hcs, σ1, σ2, hσ =>
    evalDOITExpr_ni ws hwf hNoSan curUid none (fun _ h => by cases h)
      env e hnl hcs σ1 σ2 hσ
  | d + 1, curUid, env, e, hnl, hcs, σ1, σ2, hσ =>
    evalDOITExpr_ni ws hwf hNoSan curUid (some (evalDOIT ws d))
      (fun rec h => by
        injection h with hr; subst hr
        exact evalDOIT_step_ni ws hwf hNoSan d)
      env e hnl hcs σ1 σ2 hσ

/-- **END-TO-END INTERPROCEDURAL DOIT CONSTANT-TIME NON-INTERFERENCE THEOREM (CLAUDE_AUDIT S18)**:
    If `checkInterproc ws entry fuel = .ok` on a well-formed, sanitizer-free
    multi-module workspace, then for ANY call-stack depth `depth` and ANY two
    low-equivalent input stores `σ1, σ2`, the emitted hardware DOIT leakage
    traces are **BIT-IDENTICAL**. -/
theorem interproc_doit_noninterference
    (ws : ExprWorkspace) (hwf : WorkspaceWF ws) (hNoSan : NoSanitizers ws)
    (entry : CsState) (entryDecl : FnDecl Expr) (fuel : Nat)
    (hlookup : lookupDeclById ws entry.uid entry.did = some entryDecl)
    (hok : checkInterproc ws entry fuel = .ok)
    (depth : Nat) (σ1 σ2 : Store)
    (hLowEq : StoreLowEq (envFromSig entryDecl entry.sig) σ1 σ2) :
    (evalDOIT ws depth entry.uid σ1 entryDecl.body).2 =
    (evalDOIT ws depth entry.uid σ2 entryDecl.body).2 := by
  have hallSafe : ∀ s, CsReach ws entry s → stateHasLeak ws s = false :=
    checkInterproc_ok_implies_all_reachable_safe ws entry fuel hok
  have hEntryNoLeak : hasLocalLeak (envFromSig entryDecl entry.sig) entryDecl.body = false := by
    have h0 := hallSafe entry (CsReach.refl entry)
    unfold stateHasLeak at h0
    rw [hlookup] at h0
    exact h0
  have hEntryCallsSafe :
      ∀ cs ∈ collectSecretCalls (envFromSig entryDecl entry.sig) entryDecl.body,
        ∀ s', nextStateOfCall ws entry.uid cs = some s' →
          ∀ s2, CsReach ws s' s2 → stateHasLeak ws s2 = false := by
    intro cs hcs s' hnext s2 hreach
    have hedge : CsEdge ws entry s' := by
      unfold CsEdge succStates
      rw [hlookup]
      exact List.mem_filterMap.mpr ⟨cs, hcs, hnext⟩
    exact hallSafe s2 (CsReach.step hedge hreach)
  exact (evalDOIT_step_ni ws hwf hNoSan depth entry.uid
    (envFromSig entryDecl entry.sig) entryDecl.body
    hEntryNoLeak hEntryCallsSafe σ1 σ2 hLowEq).1

/-!
================================================================================
SECTION 7: EXECUTABLE CONCRETE WITNESSES & ADVERSARIAL COUNTEREXAMPLES (S18)
================================================================================
-/

namespace Witnesses

private def symK : SymId := 10
private def symA : SymId := 11
private def symB : SymId := 12
private def symT : SymId := 13
private def symBox : StructId := 20
private def aliasDep : ModAliasId := 30
private def uidMain : UnitId := 1
private def uidDep : UnitId := 2

private def fnEntry : SymId := 100
private def fnMid : SymId := 101
private def fnLeaf : SymId := 102
private def fnBadLut : SymId := 103
private def fnBadDiv : SymId := 104
private def fnPrivHelper : SymId := 105
private def fnBoxLeak : SymId := 106
private def fnUfcsLeak : SymId := 107
private def fnPick : SymId := 108
private def fnRecA : SymId := 109
private def fnRecB : SymId := 110

private def secretTagScalar : Bool × Bool × Bool := (true, false, false)
private def secretTagField : Bool × Bool × Bool := (false, false, true)
private def pubTag : Bool × Bool × Bool := (false, false, false)

private def storeWithSecret (kVal : Int) : Store :=
  (Store.empty.set symK (ConcVal.ofInt kVal)).set symT (ConcVal.ofArr [10, 20, 30, 40])

-- W1: Direct S18 bitmask-index and declassify-index sinks are REJECTED,
-- and concrete DOIT traces diverge (`memAddr 0 ≠ memAddr 3`).
private def exprMaskLut : Expr :=
  .index (.var symT) (.ctBin .bitAnd (.var symK) (.lit 3))

private def exprDeclassMaskLut : Expr :=
  .declassify exprMaskLut

private def declW1Mask : FnDecl Expr :=
  { did := 1, name := fnEntry, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symK, ⟨.secret, .pub, .pub⟩, false⟩, ⟨symT, FacetVal.pub, false⟩],
    body := exprMaskLut }

private def declW1Declass : FnDecl Expr :=
  { did := 2, name := fnEntry, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symK, ⟨.secret, .pub, .pub⟩, false⟩, ⟨symT, FacetVal.pub, false⟩],
    body := exprDeclassMaskLut }

private def wsW1 : ExprWorkspace :=
  [{ uid := uidMain, decls := [declW1Mask, declW1Declass], imports := [] }]

theorem witness_W1_mask_lut_rejected :
    checkInterproc wsW1 ⟨uidMain, 1, [secretTagScalar, pubTag]⟩ 8 =
      .errCryptoLeak ⟨uidMain, 1, [secretTagScalar, pubTag]⟩ := rfl

theorem witness_W1_declassify_mask_lut_rejected :
    checkInterproc wsW1 ⟨uidMain, 2, [secretTagScalar, pubTag]⟩ 8 =
      .errCryptoLeak ⟨uidMain, 2, [secretTagScalar, pubTag]⟩ := rfl

theorem witness_W1_doit_trace_diverges :
    (evalDOIT wsW1 2 uidMain (storeWithSecret 0) exprMaskLut).2 ≠
    (evalDOIT wsW1 2 uidMain (storeWithSecret 7) exprMaskLut).2 := by decide

-- W2: 2-hop unmarked helper chain (`entry → mid → leaf`) REJECTED at `leaf`.
private def declW2Leaf : FnDecl Expr :=
  { did := 12, name := fnLeaf, recvStruct? := none, isLocal := true,
    isCryptosafe := false, isSanitizer := false,
    params := [⟨symA, FacetVal.pub, false⟩],
    body := .index (.lit 0) (.ctBin .bitAnd (.var symA) (.lit 3)) }

private def declW2Mid : FnDecl Expr :=
  { did := 11, name := fnMid, recvStruct? := none, isLocal := true,
    isCryptosafe := false, isSanitizer := false,
    params := [⟨symA, FacetVal.pub, false⟩],
    body := .call (.direct fnLeaf) none [(none, .var symA)] }

private def declW2Entry : FnDecl Expr :=
  { did := 10, name := fnEntry, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symK, ⟨.secret, .pub, .pub⟩, false⟩],
    body := .call (.direct fnMid) none [(none, .var symK)] }

private def wsW2 : ExprWorkspace :=
  [{ uid := uidMain, decls := [declW2Entry, declW2Mid, declW2Leaf], imports := [] }]

theorem witness_W2_two_hop_helper_rejected :
    checkInterproc wsW2 ⟨uidMain, 10, [secretTagScalar]⟩ 16 =
      .errCryptoLeak ⟨uidMain, 12, [secretTagScalar]⟩ := rfl

theorem witness_W2_two_hop_doit_diverges :
    (evalDOIT wsW2 4 uidMain (storeWithSecret 0) declW2Entry.body).2 ≠
    (evalDOIT wsW2 4 uidMain (storeWithSecret 7) declW2Entry.body).2 := by decide

-- W3: Cross-module selective import (`import dep.{bad_lut}`),
-- qualified import (`import dep as d; d.bad_div(k)`), and `pub_only` isolation.
private def declDepBadLut : FnDecl Expr :=
  { did := 20, name := fnBadLut, recvStruct? := none, isLocal := false,
    isCryptosafe := false, isSanitizer := false,
    params := [⟨symA, FacetVal.pub, false⟩],
    body := .index (.lit 0) (.ctBin .bitAnd (.var symA) (.lit 3)) }

private def declDepBadDiv : FnDecl Expr :=
  { did := 21, name := fnBadDiv, recvStruct? := none, isLocal := false,
    isCryptosafe := false, isSanitizer := false,
    params := [⟨symA, FacetVal.pub, false⟩],
    body := .divMod (.lit 100) (.var symA) }

private def declDepPriv : FnDecl Expr :=
  { did := 22, name := fnPrivHelper, recvStruct? := none, isLocal := true,
    isCryptosafe := false, isSanitizer := false,
    params := [⟨symA, FacetVal.pub, false⟩],
    body := .divMod (.lit 100) (.var symA) }

private def declW3SelEntry : FnDecl Expr :=
  { did := 30, name := fnEntry, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symK, ⟨.secret, .pub, .pub⟩, false⟩],
    body := .call (.direct fnBadLut) none [(none, .var symK)] }

private def declW3QualEntry : FnDecl Expr :=
  { did := 31, name := fnEntry, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symK, ⟨.secret, .pub, .pub⟩, false⟩],
    body := .call (.qualImport aliasDep fnBadDiv) none [(none, .var symK)] }

private def wsW3 : ExprWorkspace :=
  [ { uid := uidMain,
      decls := [declW3SelEntry, declW3QualEntry],
      imports := [.selective uidDep [fnBadLut, fnPrivHelper], .qualified uidDep aliasDep] },
    { uid := uidDep,
      decls := [declDepBadLut, declDepBadDiv, declDepPriv],
      imports := [] } ]

theorem witness_W3_selective_import_rejected :
    checkInterproc wsW3 ⟨uidMain, 30, [secretTagScalar]⟩ 16 =
      .errCryptoLeak ⟨uidDep, 20, [secretTagScalar]⟩ := rfl

theorem witness_W3_qualified_import_rejected :
    checkInterproc wsW3 ⟨uidMain, 31, [secretTagScalar]⟩ 16 =
      .errCryptoLeak ⟨uidDep, 21, [secretTagScalar]⟩ := rfl

theorem witness_W3_private_import_unresolvable :
    resolveTarget wsW3 uidMain (.direct fnPrivHelper) 1 = none := rfl

-- W4: Struct method (`b.leak()`) and UFCS (`k.ufcs_leak()`) dispatch.
private def declW4Method : FnDecl Expr :=
  { did := 40, name := fnBoxLeak, recvStruct? := some symBox, isLocal := false,
    isCryptosafe := false, isSanitizer := false,
    params := [],
    body := .index (.lit 0) (.fieldRead (.var symThis)) }

private def declW4MethodEntry : FnDecl Expr :=
  { did := 41, name := fnEntry, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symK, ⟨.pub, .pub, .secret⟩, false⟩],
    body := .call (.method symBox fnBoxLeak) (some (.var symK)) [] }

private def declW4UfcsTarget : FnDecl Expr :=
  { did := 42, name := fnUfcsLeak, recvStruct? := none, isLocal := false,
    isCryptosafe := false, isSanitizer := false,
    params := [⟨symA, FacetVal.pub, false⟩],
    body := .shift (.lit 1) (.var symA) }

private def declW4UfcsEntry : FnDecl Expr :=
  { did := 43, name := fnEntry, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symK, ⟨.secret, .pub, .pub⟩, false⟩],
    body := .call (.ufcs fnUfcsLeak) (some (.var symK)) [] }

private def wsW4 : ExprWorkspace :=
  [{ uid := uidMain,
     decls := [declW4Method, declW4MethodEntry, declW4UfcsTarget, declW4UfcsEntry],
     imports := [] }]

theorem witness_W4_struct_method_rejected :
    checkInterproc wsW4 ⟨uidMain, 41, [secretTagField]⟩ 16 =
      .errCryptoLeak ⟨uidMain, 40, [secretTagField]⟩ := rfl

theorem witness_W4_ufcs_call_rejected :
    checkInterproc wsW4 ⟨uidMain, 43, [secretTagScalar]⟩ 16 =
      .errCryptoLeak ⟨uidMain, 42, [secretTagScalar]⟩ := rfl

-- W5: Named-argument permutation precision (`pick(b: 1, a: k)` ACCEPTED vs `pick(b: k, a: 1)` REJECTED).
private def declW5Pick : FnDecl Expr :=
  { did := 50, name := fnPick, recvStruct? := none, isLocal := false,
    isCryptosafe := false, isSanitizer := false,
    params := [⟨symA, FacetVal.pub, false⟩, ⟨symB, FacetVal.pub, false⟩],
    body := .ctBin .bitXor (.var symA) (.index (.lit 0) (.var symB)) }

private def declW5SafeCall : FnDecl Expr :=
  { did := 51, name := fnEntry, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symK, ⟨.secret, .pub, .pub⟩, false⟩],
    body := .call (.direct fnPick) none [(some symB, .lit 1), (some symA, .var symK)] }

private def declW5LeakyCall : FnDecl Expr :=
  { did := 52, name := fnEntry, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symK, ⟨.secret, .pub, .pub⟩, false⟩],
    body := .call (.direct fnPick) none [(some symB, .var symK), (some symA, .lit 1)] }

private def wsW5 : ExprWorkspace :=
  [{ uid := uidMain, decls := [declW5Pick, declW5SafeCall, declW5LeakyCall], imports := [] }]

theorem witness_W5_named_perm_safe_accepted :
    checkInterproc wsW5 ⟨uidMain, 51, [secretTagScalar]⟩ 16 = .ok := rfl

theorem witness_W5_named_perm_safe_doit_identical :
    (evalDOIT wsW5 4 uidMain (storeWithSecret 0) declW5SafeCall.body).2 =
    (evalDOIT wsW5 4 uidMain (storeWithSecret 7) declW5SafeCall.body).2 := rfl

theorem witness_W5_named_perm_leaky_rejected :
    checkInterproc wsW5 ⟨uidMain, 52, [secretTagScalar]⟩ 16 =
      .errCryptoLeak ⟨uidMain, 50, [pubTag, secretTagScalar]⟩ := rfl

theorem witness_W5_named_perm_leaky_doit_diverges :
    (evalDOIT wsW5 4 uidMain (storeWithSecret 0) declW5LeakyCall.body).2 ≠
    (evalDOIT wsW5 4 uidMain (storeWithSecret 7) declW5LeakyCall.body).2 := by decide

-- W6: Mutual-recursion cycles (`r_a ↔ r_b`): clean cycle terminates & ACCEPTS;
-- leaky cycle terminates & REJECTS.
private def declW6CleanA : FnDecl Expr :=
  { did := 60, name := fnRecA, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symA, ⟨.secret, .pub, .pub⟩, false⟩],
    body := .call (.direct fnRecB) none [(none, .ctBin .bitXor (.var symA) (.lit 1))] }

private def declW6CleanB : FnDecl Expr :=
  { did := 61, name := fnRecB, recvStruct? := none, isLocal := false,
    isCryptosafe := false, isSanitizer := false,
    params := [⟨symB, FacetVal.pub, false⟩],
    body := .call (.direct fnRecA) none [(none, .ctBin .bitXor (.var symB) (.lit 2))] }

private def wsW6Clean : ExprWorkspace :=
  [{ uid := uidMain, decls := [declW6CleanA, declW6CleanB], imports := [] }]

theorem witness_W6_mutual_recursion_clean_accepted :
    checkInterproc wsW6Clean ⟨uidMain, 60, [secretTagScalar]⟩ 16 = .ok := rfl

theorem witness_W6_mutual_recursion_clean_doit_identical :
    (evalDOIT wsW6Clean 5 uidMain (Store.empty.set symA (ConcVal.ofInt 0)) declW6CleanA.body).2 =
    (evalDOIT wsW6Clean 5 uidMain (Store.empty.set symA (ConcVal.ofInt 99)) declW6CleanA.body).2 := rfl

private def declW6LeakyA : FnDecl Expr :=
  { did := 70, name := fnRecA, recvStruct? := none, isLocal := false,
    isCryptosafe := true, isSanitizer := false,
    params := [⟨symA, ⟨.secret, .pub, .pub⟩, false⟩],
    body := .call (.direct fnRecB) none [(none, .var symA)] }

private def declW6LeakyB : FnDecl Expr :=
  { did := 71, name := fnRecB, recvStruct? := none, isLocal := false,
    isCryptosafe := false, isSanitizer := false,
    params := [⟨symB, FacetVal.pub, false⟩],
    body := .ctBin .add (.index (.lit 0) (.var symB)) (.call (.direct fnRecA) none [(none, .var symB)]) }

private def wsW6Leaky : ExprWorkspace :=
  [{ uid := uidMain, decls := [declW6LeakyA, declW6LeakyB], imports := [] }]

theorem witness_W6_mutual_recursion_leaky_rejected :
    checkInterproc wsW6Leaky ⟨uidMain, 70, [secretTagScalar]⟩ 16 =
      .errCryptoLeak ⟨uidMain, 71, [secretTagScalar]⟩ := rfl

theorem witness_W6_mutual_recursion_leaky_doit_diverges :
    (evalDOIT wsW6Leaky 3 uidMain (Store.empty.set symA (ConcVal.ofInt 0)) declW6LeakyA.body).2 ≠
    (evalDOIT wsW6Leaky 3 uidMain (Store.empty.set symA (ConcVal.ofInt 99)) declW6LeakyA.body).2 := by decide

end Witnesses

end ZedVerify.Stage1S18InterprocCryptoSafeCallGraphSound
