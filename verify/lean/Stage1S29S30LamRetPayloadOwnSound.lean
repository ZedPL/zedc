/-
  Wave 61 — Stage 1 `CLAUDE_AUDIT S29 & S30`: Lambda `#tag(payload)` / Tuple Return
  Ownership & Builtin/UFCS Inference Soundness
  (`verify/lean/Stage1S29S30LamRetPayloadOwnSound.lean`).

  NOTE ON SCOPE (per `CLAUDE_AUDIT L1`):
  This file is a mechanized Lean 4.36 model proof of the Zed Stage 1 compiler
  passes and invariants for `CLAUDE_AUDIT S29` and `CLAUDE_AUDIT S30`. It models
  the actual self-hosted Zed compiler implementation across:
  - `zed/selfhost/stage1_driver/lam_ret_ctx.zed`
    (`find_tagged_any_atom`, `has_tagged_any_payload`, `check_no_tagged_any_payload`,
    `check_closure_types_safe`)
  - `zed/selfhost/stage1_driver/lam_ret_plan.zed`
    (`infer_lambda_body_ret_ty`, `plan_lambda_sig`)
  - `zed/selfhost/stage1_driver/lam_ret_ops.zed`
    (`lam_split_failures`, `lam_attach_atoms`, `lam_binary_res_ty`,
    `lam_build_atom_ctor_ty`, `lam_builtin_call_ty` (former lam_math_builtin_ty removed/refactored),
    `score_overload_tys`, `lam_resolve_user_ufcs_ty`, `lam_resolve_local_ufcs_ty`,
    `lam_resolve_fn_call_ty`)
  - `zed/selfhost/stage1_driver/lam_ret_guards.zed` (`lam_is_div_rhs_safe`)
  - `zed/selfhost/stage1_driver/lam_ret_methods.zed`
    (`resolve_one_field_ty`, `lam_resolve_field_ty_env`)
  - `zed/selfhost/stage1_driver/lower_closure.zed`
    (`emit_closure_return_em`, `finish_ind_call`)
  - `zed/selfhost/stage1_driver/lower_box.zed`
    (`box_val_to_word_env`, `unbox_word_to_val`)
  - `zed/selfhost/stage1_driver/rc_lower.zed`
    (`emit_box_pair_for_ty`, `emit_load_tagged_pair`, `emit_alloc_words_rc`)
  - `zed/selfhost/stage1_driver/rc_meta.zed`
    (`s1_type_word_is_rc`, `s1_types_rc_flags`, `s1_tagged_rc_info`)

  Pure Lean 4 `Init` only: ZERO external imports, ZERO `sorry`, ZERO `admit`,
  ZERO `axiom`, ZERO `unsafe`, ZERO `implemented_by`, ZERO `extern`, ZERO `partial`,
  ZERO `native_decide`, ZERO `Lean.ofReduceBool`.

  Formalized components:
  1. Stage 1 `S1Type` algebra, Perceus RC word classification (`s1TypeWordIsRc`,
     `s1TypesRcFlags`), and deep `#atomVal(_, #any)` / `#union([..., #any, ...])`
     rejection (`hasTaggedAnyPayload`, `checkNoTaggedAnyPayload`).
  2. S29 `#atomVal(tag, pty)` constructor inference (`lamBuildAtomCtorTy`),
     tuple return inference `(rest, #found(s))`, and closure signature planning
     (`planLambdaSig`) proving invalid `#atomVal(tag, #any)` can never be produced
     or accepted at closure boundaries.
  3. Perceus RC heap operational semantics (`HeapState`, `rcInc`, `rcDrop`,
     `readObj`) tracking live refcounts, premature-drop Use-After-Free (`uaf`),
     and double-free (`doubleFree`) across:
     - single `#atomVal(tag, pty)` RC payload return + caller unbox & drop;
     - tuple `(rest, #found(s))` RC array + RC tagged pair + RC string return +
       caller destructure, unbox, consume, and clean zero-leak teardown.
     Proves that under sound S29 types no RC payload is dropped before caller
     consumption and no UAF or double-free occurs; constructs explicit negative
     counterexamples proving UAF and double-free occur under legacy `#atomVal(tag, #any)`
     or missing tuple-slot RC flags.
  4. S30a `div`/`mod` `#divByZero` failure-union preservation (`lamIsDivRhsSafe`,
     `lamDivModResTy`), concrete Euclidean `div`/`mod` operational semantics
     (including negative modulus `x mod -2`), and intra-lambda parameter shadowing
     isolation (proving outer `y != 0` guards never leak into shadowed `(x, y) -> x div y`).
  5. S30b/S30c math builtin return-type inference (`lamBuiltinCallTy`) and user UFCS
     property/method resolution (`lamResolveUserUfcsTy`, `lamResolveLocalUfcsTy`,
     `resolveOneFieldTy`, `lamResolveFieldTyEnv`), proving exact resolution on structs
     (`P.len -> Utf8String`, `Q.len -> int`), fail-closed `#any` on unrelated struct
     `R.len` (never falling back to builtin `len -> int`), preservation of builtin
     container `.len`, and propagation of receiver failure atoms.
  6. End-to-end S29 & S30 master composition theorem.
-/

namespace ZedVerify.Stage1S29S30LamRetPayloadOwnSound

/-! ============================================================================
    PART 1: STAGE 1 `S1Type` ALGEBRA, RC WORD FLAGS, & `#atomVal(_, #any)` GUARD
    ============================================================================ -/

/-- Interned atom identifier (mirrors `atom_tag_id` in `s1_types.zed`). -/
abbrev AtomId := Nat

/-- Interned struct / field / function / variable identifier. -/
abbrev SymId := Nat

/-- Distinguished compiler failure and sentinel atoms. -/
def ATOM_OUT_OF_BOUNDS : AtomId := 1
def ATOM_NOT_FOUND     : AtomId := 2
def ATOM_DIV_BY_ZERO   : AtomId := 3
def ATOM_EMPTY         : AtomId := 4
def ATOM_INVALID       : AtomId := 5
def ATOM_NONE          : AtomId := 6

/-- Representative user-defined payload/sentinel atoms (mirroring `audit_s29_s30_*`). -/
def ATOM_FOUND         : AtomId := 10
def ATOM_RUNNING       : AtomId := 11
def ATOM_MISMATCH      : AtomId := 12
def ATOM_SOME          : AtomId := 13
def ATOM_LESS          : AtomId := 14
def ATOM_GREATER       : AtomId := 15
def ATOM_UNORDERED_NAN : AtomId := 16
def ATOM_CONT          : AtomId := 17

/-- Runtime tag word `0` reserved for non-atom values in mixed tagged unions. -/
def TAG_NON_ATOM : Nat := 0

/-- Runtime tag word for atom `a`, strictly positive and disjoint from `TAG_NON_ATOM`. -/
def atomTagWord (a : AtomId) : Nat := a + 1

theorem atomTagWord_ne_non_atom (a : AtomId) : atomTagWord a ≠ TAG_NON_ATOM := by
  simp [atomTagWord, TAG_NON_ATOM]

theorem atomTagWord_injective {a b : AtomId} (h : atomTagWord a = atomTagWord b) : a = b := by
  simp [atomTagWord] at h
  exact h

/-- Stage 1 static type representation (mirrors `S1Type` in `s1_types.zed`). -/
inductive S1Type where
  | any
  | int
  | f64
  | rat
  | bool
  | str
  | bytes
  | unit
  | iset
  | structTy (name : SymId)
  | array (elem : S1Type)
  | setTy (elem : S1Type)
  | mapTy (k v : S1Type)
  | tuple (elems : List S1Type)
  | atom (a : AtomId)
  | atomVal (a : AtomId) (pty : S1Type)
  | union (ms : List S1Type)
  | fnTy (params : List S1Type) (ret : S1Type)

/- Structural boolean equality on `S1Type` (total, zero partial recursion). -/
mutual
  def s1TypeBeq : S1Type → S1Type → Bool
    | .any, .any => true
    | .int, .int => true
    | .f64, .f64 => true
    | .rat, .rat => true
    | .bool, .bool => true
    | .str, .str => true
    | .bytes, .bytes => true
    | .unit, .unit => true
    | .iset, .iset => true
    | .structTy n1, .structTy n2 => n1 == n2
    | .array e1, .array e2 => s1TypeBeq e1 e2
    | .setTy e1, .setTy e2 => s1TypeBeq e1 e2
    | .mapTy k1 v1, .mapTy k2 v2 => s1TypeBeq k1 k2 && s1TypeBeq v1 v2
    | .tuple ts1, .tuple ts2 => s1TypeListBeq ts1 ts2
    | .atom a1, .atom a2 => a1 == a2
    | .atomVal a1 p1, .atomVal a2 p2 => a1 == a2 && s1TypeBeq p1 p2
    | .union ms1, .union ms2 => s1TypeListBeq ms1 ms2
    | .fnTy ps1 r1, .fnTy ps2 r2 => s1TypeListBeq ps1 ps2 && s1TypeBeq r1 r2
    | _, _ => false

  def s1TypeListBeq : List S1Type → List S1Type → Bool
    | [], [] => true
    | x :: xs, y :: ys => s1TypeBeq x y && s1TypeListBeq xs ys
    | _, _ => false
end

instance : BEq S1Type where
  beq := s1TypeBeq

/- Reflexivity of structural `s1TypeBeq`. -/
mutual
  theorem s1TypeBeq_refl : ∀ t : S1Type, s1TypeBeq t t = true
    | .any => rfl
    | .int => rfl
    | .f64 => rfl
    | .rat => rfl
    | .bool => rfl
    | .str => rfl
    | .bytes => rfl
    | .unit => rfl
    | .iset => rfl
    | .structTy n => Nat.beq_refl n
    | .array e => s1TypeBeq_refl e
    | .setTy e => s1TypeBeq_refl e
    | .mapTy k v => by simp [s1TypeBeq, s1TypeBeq_refl k, s1TypeBeq_refl v]
    | .tuple ts => s1TypeListBeq_refl ts
    | .atom a => Nat.beq_refl a
    | .atomVal a p => by simp [s1TypeBeq, s1TypeBeq_refl p]
    | .union ms => s1TypeListBeq_refl ms
    | .fnTy ps r => by simp [s1TypeBeq, s1TypeListBeq_refl ps, s1TypeBeq_refl r]

  theorem s1TypeListBeq_refl : ∀ ts : List S1Type, s1TypeListBeq ts ts = true
    | [] => rfl
    | x :: xs => by simp [s1TypeListBeq, s1TypeBeq_refl x, s1TypeListBeq_refl xs]
end

/- `s1TypeBeq` soundness (equality reflection). -/
mutual
  theorem eq_of_s1TypeBeq : ∀ {a b : S1Type}, s1TypeBeq a b = true → a = b
    | .any, .any, _ => rfl
    | .int, .int, _ => rfl
    | .f64, .f64, _ => rfl
    | .rat, .rat, _ => rfl
    | .bool, .bool, _ => rfl
    | .str, .str, _ => rfl
    | .bytes, .bytes, _ => rfl
    | .unit, .unit, _ => rfl
    | .iset, .iset, _ => rfl
    | .structTy n1, .structTy n2, h => by
      simp [s1TypeBeq] at h
      exact congrArg S1Type.structTy h
    | .array e1, .array e2, h =>
      congrArg S1Type.array (eq_of_s1TypeBeq h)
    | .setTy e1, .setTy e2, h =>
      congrArg S1Type.setTy (eq_of_s1TypeBeq h)
    | .mapTy k1 v1, .mapTy k2 v2, h => by
      simp [s1TypeBeq] at h
      rw [eq_of_s1TypeBeq h.1, eq_of_s1TypeBeq h.2]
    | .tuple ts1, .tuple ts2, h =>
      congrArg S1Type.tuple (eq_of_s1TypeListBeq h)
    | .atom a1, .atom a2, h => by
      simp [s1TypeBeq] at h
      exact congrArg S1Type.atom h
    | .atomVal a1 p1, .atomVal a2 p2, h => by
      simp [s1TypeBeq] at h
      rw [h.1, eq_of_s1TypeBeq h.2]
    | .union ms1, .union ms2, h =>
      congrArg S1Type.union (eq_of_s1TypeListBeq h)
    | .fnTy ps1 r1, .fnTy ps2 r2, h => by
      simp [s1TypeBeq] at h
      rw [eq_of_s1TypeListBeq h.1, eq_of_s1TypeBeq h.2]
    | .any, .int, h | .any, .f64, h | .any, .rat, h | .any, .bool, h
    | .any, .str, h | .any, .bytes, h | .any, .unit, h | .any, .iset, h
    | .any, .structTy _, h | .any, .array _, h | .any, .setTy _, h
    | .any, .mapTy _ _, h | .any, .tuple _, h | .any, .atom _, h
    | .any, .atomVal _ _, h | .any, .union _, h | .any, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .int, .any, h | .int, .f64, h | .int, .rat, h | .int, .bool, h
    | .int, .str, h | .int, .bytes, h | .int, .unit, h | .int, .iset, h
    | .int, .structTy _, h | .int, .array _, h | .int, .setTy _, h
    | .int, .mapTy _ _, h | .int, .tuple _, h | .int, .atom _, h
    | .int, .atomVal _ _, h | .int, .union _, h | .int, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .f64, .any, h | .f64, .int, h | .f64, .rat, h | .f64, .bool, h
    | .f64, .str, h | .f64, .bytes, h | .f64, .unit, h | .f64, .iset, h
    | .f64, .structTy _, h | .f64, .array _, h | .f64, .setTy _, h
    | .f64, .mapTy _ _, h | .f64, .tuple _, h | .f64, .atom _, h
    | .f64, .atomVal _ _, h | .f64, .union _, h | .f64, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .rat, .any, h | .rat, .int, h | .rat, .f64, h | .rat, .bool, h
    | .rat, .str, h | .rat, .bytes, h | .rat, .unit, h | .rat, .iset, h
    | .rat, .structTy _, h | .rat, .array _, h | .rat, .setTy _, h
    | .rat, .mapTy _ _, h | .rat, .tuple _, h | .rat, .atom _, h
    | .rat, .atomVal _ _, h | .rat, .union _, h | .rat, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .bool, .any, h | .bool, .int, h | .bool, .f64, h | .bool, .rat, h
    | .bool, .str, h | .bool, .bytes, h | .bool, .unit, h | .bool, .iset, h
    | .bool, .structTy _, h | .bool, .array _, h | .bool, .setTy _, h
    | .bool, .mapTy _ _, h | .bool, .tuple _, h | .bool, .atom _, h
    | .bool, .atomVal _ _, h | .bool, .union _, h | .bool, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .str, .any, h | .str, .int, h | .str, .f64, h | .str, .rat, h
    | .str, .bool, h | .str, .bytes, h | .str, .unit, h | .str, .iset, h
    | .str, .structTy _, h | .str, .array _, h | .str, .setTy _, h
    | .str, .mapTy _ _, h | .str, .tuple _, h | .str, .atom _, h
    | .str, .atomVal _ _, h | .str, .union _, h | .str, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .bytes, .any, h | .bytes, .int, h | .bytes, .f64, h | .bytes, .rat, h
    | .bytes, .bool, h | .bytes, .str, h | .bytes, .unit, h | .bytes, .iset, h
    | .bytes, .structTy _, h | .bytes, .array _, h | .bytes, .setTy _, h
    | .bytes, .mapTy _ _, h | .bytes, .tuple _, h | .bytes, .atom _, h
    | .bytes, .atomVal _ _, h | .bytes, .union _, h | .bytes, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .unit, .any, h | .unit, .int, h | .unit, .f64, h | .unit, .rat, h
    | .unit, .bool, h | .unit, .str, h | .unit, .bytes, h | .unit, .iset, h
    | .unit, .structTy _, h | .unit, .array _, h | .unit, .setTy _, h
    | .unit, .mapTy _ _, h | .unit, .tuple _, h | .unit, .atom _, h
    | .unit, .atomVal _ _, h | .unit, .union _, h | .unit, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .iset, .any, h | .iset, .int, h | .iset, .f64, h | .iset, .rat, h
    | .iset, .bool, h | .iset, .str, h | .iset, .bytes, h | .iset, .unit, h
    | .iset, .structTy _, h | .iset, .array _, h | .iset, .setTy _, h
    | .iset, .mapTy _ _, h | .iset, .tuple _, h | .iset, .atom _, h
    | .iset, .atomVal _ _, h | .iset, .union _, h | .iset, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .structTy _, .any, h | .structTy _, .int, h | .structTy _, .f64, h
    | .structTy _, .rat, h | .structTy _, .bool, h | .structTy _, .str, h
    | .structTy _, .bytes, h | .structTy _, .unit, h | .structTy _, .iset, h
    | .structTy _, .array _, h | .structTy _, .setTy _, h | .structTy _, .mapTy _ _, h
    | .structTy _, .tuple _, h | .structTy _, .atom _, h | .structTy _, .atomVal _ _, h
    | .structTy _, .union _, h | .structTy _, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .array _, .any, h | .array _, .int, h | .array _, .f64, h
    | .array _, .rat, h | .array _, .bool, h | .array _, .str, h
    | .array _, .bytes, h | .array _, .unit, h | .array _, .iset, h
    | .array _, .structTy _, h | .array _, .setTy _, h | .array _, .mapTy _ _, h
    | .array _, .tuple _, h | .array _, .atom _, h | .array _, .atomVal _ _, h
    | .array _, .union _, h | .array _, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .setTy _, .any, h | .setTy _, .int, h | .setTy _, .f64, h
    | .setTy _, .rat, h | .setTy _, .bool, h | .setTy _, .str, h
    | .setTy _, .bytes, h | .setTy _, .unit, h | .setTy _, .iset, h
    | .setTy _, .structTy _, h | .setTy _, .array _, h | .setTy _, .mapTy _ _, h
    | .setTy _, .tuple _, h | .setTy _, .atom _, h | .setTy _, .atomVal _ _, h
    | .setTy _, .union _, h | .setTy _, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .mapTy _ _, .any, h | .mapTy _ _, .int, h | .mapTy _ _, .f64, h
    | .mapTy _ _, .rat, h | .mapTy _ _, .bool, h | .mapTy _ _, .str, h
    | .mapTy _ _, .bytes, h | .mapTy _ _, .unit, h | .mapTy _ _, .iset, h
    | .mapTy _ _, .structTy _, h | .mapTy _ _, .array _, h | .mapTy _ _, .setTy _, h
    | .mapTy _ _, .tuple _, h | .mapTy _ _, .atom _, h | .mapTy _ _, .atomVal _ _, h
    | .mapTy _ _, .union _, h | .mapTy _ _, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .tuple _, .any, h | .tuple _, .int, h | .tuple _, .f64, h
    | .tuple _, .rat, h | .tuple _, .bool, h | .tuple _, .str, h
    | .tuple _, .bytes, h | .tuple _, .unit, h | .tuple _, .iset, h
    | .tuple _, .structTy _, h | .tuple _, .array _, h | .tuple _, .setTy _, h
    | .tuple _, .mapTy _ _, h | .tuple _, .atom _, h | .tuple _, .atomVal _ _, h
    | .tuple _, .union _, h | .tuple _, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .atom _, .any, h | .atom _, .int, h | .atom _, .f64, h
    | .atom _, .rat, h | .atom _, .bool, h | .atom _, .str, h
    | .atom _, .bytes, h | .atom _, .unit, h | .atom _, .iset, h
    | .atom _, .structTy _, h | .atom _, .array _, h | .atom _, .setTy _, h
    | .atom _, .mapTy _ _, h | .atom _, .tuple _, h | .atom _, .atomVal _ _, h
    | .atom _, .union _, h | .atom _, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .atomVal _ _, .any, h | .atomVal _ _, .int, h | .atomVal _ _, .f64, h
    | .atomVal _ _, .rat, h | .atomVal _ _, .bool, h | .atomVal _ _, .str, h
    | .atomVal _ _, .bytes, h | .atomVal _ _, .unit, h | .atomVal _ _, .iset, h
    | .atomVal _ _, .structTy _, h | .atomVal _ _, .array _, h | .atomVal _ _, .setTy _, h
    | .atomVal _ _, .mapTy _ _, h | .atomVal _ _, .tuple _, h | .atomVal _ _, .atom _, h
    | .atomVal _ _, .union _, h | .atomVal _ _, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .union _, .any, h | .union _, .int, h | .union _, .f64, h
    | .union _, .rat, h | .union _, .bool, h | .union _, .str, h
    | .union _, .bytes, h | .union _, .unit, h | .union _, .iset, h
    | .union _, .structTy _, h | .union _, .array _, h | .union _, .setTy _, h
    | .union _, .mapTy _ _, h | .union _, .tuple _, h | .union _, .atom _, h
    | .union _, .atomVal _ _, h | .union _, .fnTy _ _, h => by
      simp [s1TypeBeq] at h
    | .fnTy _ _, .any, h | .fnTy _ _, .int, h | .fnTy _ _, .f64, h
    | .fnTy _ _, .rat, h | .fnTy _ _, .bool, h | .fnTy _ _, .str, h
    | .fnTy _ _, .bytes, h | .fnTy _ _, .unit, h | .fnTy _ _, .iset, h
    | .fnTy _ _, .structTy _, h | .fnTy _ _, .array _, h | .fnTy _ _, .setTy _, h
    | .fnTy _ _, .mapTy _ _, h | .fnTy _ _, .tuple _, h | .fnTy _ _, .atom _, h
    | .fnTy _ _, .atomVal _ _, h | .fnTy _ _, .union _, h => by
      simp [s1TypeBeq] at h

  theorem eq_of_s1TypeListBeq : ∀ {xs ys : List S1Type}, s1TypeListBeq xs ys = true → xs = ys
    | [], [], _ => rfl
    | [], _ :: _, h => by simp [s1TypeListBeq] at h
    | _ :: _, [], h => by simp [s1TypeListBeq] at h
    | x :: xs, y :: ys, h => by
      simp [s1TypeListBeq] at h
      rw [eq_of_s1TypeBeq h.1, eq_of_s1TypeListBeq h.2]
end

/-- `s1_type_is_tagged`: tagged 2-word `(tag, payload)` runtime representation. -/
def s1TypeIsTagged : S1Type → Bool
  | .atom _ => true
  | .atomVal _ _ => true
  | .union _ => true
  | _ => false

/-- `s1_type_word_is_rc` (mirrors `rc_meta.zed:159`): `true` iff a single 64-bit
    boxed word of static type `ty` holds a Perceus RC heap pointer.
    Crucially, `.any`, `.int`, `.f64`, `.bool`, `.unit`, and `.tuple []` are NOT
    RC words; `.str`, `.array`, `.atomVal`, `.union`, and non-empty `.tuple` ARE. -/
def s1TypeWordIsRc : S1Type → Bool
  | .str => true
  | .rat => true
  | .bytes => true
  | .array _ => true
  | .mapTy _ _ => true
  | .setTy _ => true
  | .iset => true
  | .fnTy _ _ => true
  | .tuple ts => !ts.isEmpty
  | .atom _ => true
  | .atomVal _ _ => true
  | .union _ => true
  | .structTy _ => true
  | .any => false
  | .int => false
  | .f64 => false
  | .bool => false
  | .unit => false

/-- Per-slot RC flags for `emit_alloc_words_rc` (mirrors `rc_meta.zed::s1_types_rc_flags`). -/
def s1TypesRcFlags (ts : List S1Type) : List Bool :=
  ts.map s1TypeWordIsRc

theorem s1TypeWordIsRc_any_false : s1TypeWordIsRc .any = false := rfl

theorem s1TypeWordIsRc_str_true : s1TypeWordIsRc .str = true := rfl

theorem s1TypeWordIsRc_array_true (e : S1Type) : s1TypeWordIsRc (.array e) = true := rfl

theorem s1TypeWordIsRc_atomVal_true (a : AtomId) (p : S1Type) :
    s1TypeWordIsRc (.atomVal a p) = true := rfl

theorem s1TypeWordIsRc_nonempty_tuple (t : S1Type) (ts : List S1Type) :
    s1TypeWordIsRc (.tuple (t :: ts)) = true := rfl

theorem s1TypeWordIsRc_empty_tuple : s1TypeWordIsRc (.tuple []) = false := rfl

/- Deep check for any `#atomVal(_, #any)` or `#union([..., #any, ...])` anywhere inside `ty`
   (mirrors `lam_ret_ctx.zed::find_tagged_any_atom` / `has_tagged_any_payload`). -/
mutual
  def hasTaggedAnyPayload : S1Type → Bool
    | .atomVal _ pty => s1TypeBeq pty .any || hasTaggedAnyPayload pty
    | .union ms => hasAnyOrTaggedAnyList ms
    | .tuple ts => hasTaggedAnyList ts
    | .array et => hasTaggedAnyPayload et
    | .setTy et => hasTaggedAnyPayload et
    | .mapTy kt vt => hasTaggedAnyPayload kt || hasTaggedAnyPayload vt
    | .fnTy ps rt => hasTaggedAnyPayload rt || hasTaggedAnyList ps
    | _ => false

  def hasTaggedAnyList : List S1Type → Bool
    | [] => false
    | t :: ts => hasTaggedAnyPayload t || hasTaggedAnyList ts

  def hasAnyOrTaggedAnyList : List S1Type → Bool
    | [] => false
    | m :: ms => s1TypeBeq m .any || hasTaggedAnyPayload m || hasAnyOrTaggedAnyList ms
end

/-- Fail-closed S29/S30 boundary guard (mirrors `lam_ret_ctx.zed::check_no_tagged_any_payload`). -/
def checkNoTaggedAnyPayload (ty : S1Type) : Except String Unit :=
  if hasTaggedAnyPayload ty then
    .error "E_TAGGED_ANY_PAYLOAD"
  else
    .ok ()

/-- Batch closure type guard (mirrors `lam_ret_ctx.zed::check_closure_types_safe`). -/
def checkClosureTypesSafe : List S1Type → Except String Unit
  | [] => .ok ()
  | t :: ts =>
    match checkNoTaggedAnyPayload t with
    | .error e => .error e
    | .ok () => checkClosureTypesSafe ts

theorem hasTaggedAnyPayload_atomVal_any (tag : AtomId) :
    hasTaggedAnyPayload (.atomVal tag .any) = true := rfl

theorem checkNoTaggedAnyPayload_rejects_atomVal_any (tag : AtomId) :
    checkNoTaggedAnyPayload (.atomVal tag .any) = .error "E_TAGGED_ANY_PAYLOAD" := rfl

theorem checkNoTaggedAnyPayload_ok_iff (ty : S1Type) :
    checkNoTaggedAnyPayload ty = .ok () ↔ hasTaggedAnyPayload ty = false := by
  unfold checkNoTaggedAnyPayload
  cases h : hasTaggedAnyPayload ty <;> simp

theorem hasTaggedAnyList_of_mem {t : S1Type} {ts : List S1Type}
    (hmem : t ∈ ts) (hbad : hasTaggedAnyPayload t = true) :
    hasTaggedAnyList ts = true := by
  induction ts with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [hasTaggedAnyList]
    cases hmem with
    | head => simp [hbad]
    | tail _ hm => simp [ih hm]

theorem hasTaggedAnyPayload_tuple_of_mem {t : S1Type} {ts : List S1Type}
    (hmem : t ∈ ts) (hbad : hasTaggedAnyPayload t = true) :
    hasTaggedAnyPayload (.tuple ts) = true :=
  hasTaggedAnyList_of_mem hmem hbad

theorem hasAnyOrTaggedAnyList_of_any_mem {ms : List S1Type}
    (hmem : .any ∈ ms) : hasAnyOrTaggedAnyList ms = true := by
  induction ms with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [hasAnyOrTaggedAnyList]
    cases hmem with
    | head => simp [s1TypeBeq]
    | tail _ hm => simp [ih hm]

theorem hasTaggedAnyPayload_union_of_any_mem {ms : List S1Type}
    (hmem : .any ∈ ms) : hasTaggedAnyPayload (.union ms) = true :=
  hasAnyOrTaggedAnyList_of_any_mem hmem

theorem hasAnyOrTaggedAnyList_of_bad_mem {m : S1Type} {ms : List S1Type}
    (hmem : m ∈ ms) (hbad : hasTaggedAnyPayload m = true) :
    hasAnyOrTaggedAnyList ms = true := by
  induction ms with
  | nil => cases hmem
  | cons x xs ih =>
    simp only [hasAnyOrTaggedAnyList]
    cases hmem with
    | head => simp [hbad]
    | tail _ hm => simp [ih hm]

theorem hasTaggedAnyList_false_forall {ts : List S1Type}
    (h : hasTaggedAnyList ts = false) :
    ∀ t ∈ ts, hasTaggedAnyPayload t = false := by
  induction ts with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    simp only [hasTaggedAnyList, Bool.or_eq_false_iff] at h
    intro t hm
    cases hm with
    | head => exact h.1
    | tail _ hm' => exact ih h.2 t hm'

theorem hasTaggedAnyList_append (xs ys : List S1Type) :
    hasTaggedAnyList (xs ++ ys) = (hasTaggedAnyList xs || hasTaggedAnyList ys) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp [hasTaggedAnyList, ih, Bool.or_assoc]

theorem checkClosureTypesSafe_ok_forall {ts : List S1Type}
    (h : checkClosureTypesSafe ts = .ok ()) :
    ∀ t ∈ ts, hasTaggedAnyPayload t = false := by
  induction ts with
  | nil => intro _ hm; cases hm
  | cons x xs ih =>
    unfold checkClosureTypesSafe at h
    cases hx : checkNoTaggedAnyPayload x with
    | error e => simp [hx] at h
    | ok u =>
      simp [hx] at h
      have hxf : hasTaggedAnyPayload x = false := (checkNoTaggedAnyPayload_ok_iff x).mp hx
      intro t hm
      cases hm with
      | head => exact hxf
      | tail _ hm' => exact ih h t hm'

/-- Canonical union member extraction (flattens one level of `.union`). -/
def unionMembers : S1Type → List S1Type
  | .union ms => ms
  | t => [t]

/-- Membership test using structural `s1TypeBeq`. -/
def s1MemList (x : S1Type) : List S1Type → Bool
  | [] => false
  | y :: ys => s1TypeBeq x y || s1MemList x ys

/-- Deduplicating union merge (mirrors `s1_union_merge` in `s1_types.zed`). -/
def unionMergeList (acc : List S1Type) : List S1Type → List S1Type
  | [] => acc
  | m :: ms =>
    if s1MemList m acc then unionMergeList acc ms
    else unionMergeList (acc ++ [m]) ms

def unionMerge (a b : S1Type) : S1Type :=
  if s1TypeBeq a b then a
  else
    let merged := unionMergeList (unionMembers a) (unionMembers b)
    match merged with
    | [x] => x
    | xs => .union xs

/-- True iff `m` is an atom or payload-carrying atom (`#atom(_)` or `#atomVal(_, _)`). -/
def isAtomType : S1Type → Bool
  | .atom _ => true
  | .atomVal _ _ => true
  | _ => false

/-- Splits a mixed union into `(non_atom_inner, atom_members)`
    (mirrors `lam_ret_ops.zed::lam_split_failures`). -/
def lamSplitFailures (ty : S1Type) : S1Type × List S1Type :=
  let ms := unionMembers ty
  if ms.length ≤ 1 then (ty, [])
  else
    let vals := ms.filter (fun m => !isAtomType m)
    let atoms := ms.filter isAtomType
    if vals.isEmpty then (ty, [])
    else
      let inner := match vals with
        | [v] => v
        | vs => .union vs
      (inner, atoms)

/-- Re-attaches propagated failure atoms onto `base`
    (mirrors `lam_ret_ops.zed::lam_attach_atoms`). -/
def lamAttachAtoms (base : S1Type) : List S1Type → S1Type
  | [] => base
  | a :: rest => lamAttachAtoms (unionMerge base a) rest

theorem s1MemList_append_right (x : S1Type) (xs ys : List S1Type)
    (h : s1MemList x ys = true) : s1MemList x (xs ++ ys) = true := by
  induction xs with
  | nil => exact h
  | cons z zs ih => simp [s1MemList, ih]

theorem s1MemList_append_left (x : S1Type) (xs ys : List S1Type)
    (h : s1MemList x xs = true) : s1MemList x (xs ++ ys) = true := by
  induction xs with
  | nil => simp [s1MemList] at h
  | cons z zs ih =>
    simp only [List.cons_append, s1MemList, Bool.or_eq_true] at h ⊢
    cases h with
    | inl h1 => exact Or.inl h1
    | inr h2 => exact Or.inr (ih h2)

theorem s1MemList_unionMergeList_acc (x : S1Type) (acc rest : List S1Type)
    (h : s1MemList x acc = true) : s1MemList x (unionMergeList acc rest) = true := by
  induction rest generalizing acc with
  | nil => exact h
  | cons m ms ih =>
    simp only [unionMergeList]
    split
    · exact ih acc h
    · exact ih (acc ++ [m]) (s1MemList_append_left x acc [m] h)

theorem s1MemList_unionMergeList_mem (x : S1Type) (acc rest : List S1Type)
    (h : s1MemList x rest = true) : s1MemList x (unionMergeList acc rest) = true := by
  induction rest generalizing acc with
  | nil => simp [s1MemList] at h
  | cons m ms ih =>
    simp only [s1MemList, Bool.or_eq_true] at h
    simp only [unionMergeList]
    cases h with
    | inl hxm =>
      have heq : x = m := eq_of_s1TypeBeq hxm
      subst heq
      split
      · rename_i hmem
        exact s1MemList_unionMergeList_acc x acc ms hmem
      · exact s1MemList_unionMergeList_acc x (acc ++ [x]) ms
          (s1MemList_append_right x acc [x] (by simp [s1MemList, s1TypeBeq_refl]))
    | inr hms =>
      split
      · exact ih acc hms
      · exact ih (acc ++ [m]) hms

/-- `unionMerge` preserves any `.atom aid` present in `a`. -/
theorem unionMerge_preserves_atom_left (aid : AtomId) (a b : S1Type)
    (h : s1MemList (.atom aid) (unionMembers a) = true) :
    s1MemList (.atom aid) (unionMembers (unionMerge a b)) = true := by
  unfold unionMerge
  split
  · exact h
  · generalize hm : unionMergeList (unionMembers a) (unionMembers b) = merged
    have hmem : s1MemList (.atom aid) merged = true := by
      rw [← hm]
      exact s1MemList_unionMergeList_acc (.atom aid) (unionMembers a) (unionMembers b) h
    cases merged with
    | nil => simp [s1MemList] at hmem
    | cons u us =>
      cases us with
      | nil =>
        simp only [s1MemList, Bool.or_false] at hmem
        have hxu : S1Type.atom aid = u := eq_of_s1TypeBeq hmem
        subst hxu
        simp [unionMembers, s1MemList, s1TypeBeq_refl]
      | cons v vs =>
        simp only [unionMembers]
        exact hmem

/-- `unionMerge` preserves any `.atom aid` present in `b`. -/
theorem unionMerge_preserves_atom_right (aid : AtomId) (a b : S1Type)
    (h : s1MemList (.atom aid) (unionMembers b) = true) :
    s1MemList (.atom aid) (unionMembers (unionMerge a b)) = true := by
  unfold unionMerge
  split
  · rename_i hab
    have heq : a = b := eq_of_s1TypeBeq hab
    subst heq
    exact h
  · generalize hm : unionMergeList (unionMembers a) (unionMembers b) = merged
    have hmem : s1MemList (.atom aid) merged = true := by
      rw [← hm]
      exact s1MemList_unionMergeList_mem (.atom aid) (unionMembers a) (unionMembers b) h
    cases merged with
    | nil => simp [s1MemList] at hmem
    | cons u us =>
      cases us with
      | nil =>
        simp only [s1MemList, Bool.or_false] at hmem
        have hxu : S1Type.atom aid = u := eq_of_s1TypeBeq hmem
        subst hxu
        simp [unionMembers, s1MemList, s1TypeBeq_refl]
      | cons v vs =>
        simp only [unionMembers]
        exact hmem

/-- `lamAttachAtoms` preserves every atom in `base`. -/
theorem lamAttachAtoms_preserves_base_atom (aid : AtomId) (base : S1Type) (atoms : List S1Type)
    (h : s1MemList (.atom aid) (unionMembers base) = true) :
    s1MemList (.atom aid) (unionMembers (lamAttachAtoms base atoms)) = true := by
  induction atoms generalizing base with
  | nil => exact h
  | cons a rest ih =>
    exact ih (unionMerge base a) (unionMerge_preserves_atom_left aid base a h)

/-- `lamAttachAtoms` preserves every atom in `atoms`. -/
theorem lamAttachAtoms_preserves_attached_atom (aid : AtomId) (base : S1Type) (atoms : List S1Type)
    (h : S1Type.atom aid ∈ atoms) :
    s1MemList (.atom aid) (unionMembers (lamAttachAtoms base atoms)) = true := by
  induction atoms generalizing base with
  | nil => cases h
  | cons a rest ih =>
    simp only [lamAttachAtoms]
    cases h with
    | head =>
      apply lamAttachAtoms_preserves_base_atom
      apply unionMerge_preserves_atom_right
      simp [unionMembers, s1MemList, s1TypeBeq_refl]
    | tail _ h' =>
      exact ih (unionMerge base a) h'

/-! ============================================================================
    PART 2: S29 `#atomVal(tag, pty)` & TUPLE `(rest, #found(s))` INFERENCE
    ============================================================================ -/

/-- Exact `#atom` / `#atomVal` constructor type builder
    (mirrors `lam_ret_ops.zed::lam_build_atom_ctor_ty`).
    NEVER fabricates `#atomVal(tag, #any)` or `#atomVal(tag, T)` with nested `#any`! -/
def lamBuildAtomCtorTy (anm : AtomId) (argTys : List S1Type) : S1Type :=
  match argTys with
  | [] => .atom anm
  | [pt] =>
    if s1TypeBeq pt .any || hasTaggedAnyPayload pt then .any
    else .atomVal anm pt
  | ts =>
    if hasTaggedAnyList ts then .any
    else .atomVal anm (.tuple ts)

/-- S29 Core Invariant: `lamBuildAtomCtorTy` NEVER produces a type with `#atomVal(_, #any)`
    or `#union([..., #any, ...])`. -/
theorem lamBuildAtomCtorTy_never_tagged_any (anm : AtomId) (argTys : List S1Type) :
    hasTaggedAnyPayload (lamBuildAtomCtorTy anm argTys) = false := by
  cases argTys with
  | nil => rfl
  | cons p0 rest =>
    cases rest with
    | nil =>
      simp only [lamBuildAtomCtorTy]
      cases h : (s1TypeBeq p0 .any || hasTaggedAnyPayload p0)
      · simp [hasTaggedAnyPayload, h]
      · rfl
    | cons p1 rest2 =>
      simp only [lamBuildAtomCtorTy]
      cases h : hasTaggedAnyList (p0 :: p1 :: rest2)
      · simp [hasTaggedAnyPayload, s1TypeBeq, h]
      · rfl

/-- When the single payload `pt` is concrete (`pt ≠ .any`) and free of tagged-`#any`,
    `lamBuildAtomCtorTy anm [pt]` returns exact `.atomVal anm pt`. -/
theorem lamBuildAtomCtorTy_single_exact (anm : AtomId) (pt : S1Type)
    (hne : s1TypeBeq pt .any = false)
    (hclean : hasTaggedAnyPayload pt = false) :
    lamBuildAtomCtorTy anm [pt] = .atomVal anm pt := by
  simp [lamBuildAtomCtorTy, hne, hclean]

/-- When the single payload is `#any`, `lamBuildAtomCtorTy` fails closed to `.any`
    instead of fabricating invalid `#atomVal(anm, #any)`. -/
theorem lamBuildAtomCtorTy_single_any_refused (anm : AtomId) :
    lamBuildAtomCtorTy anm [.any] = .any := rfl

/-- When any multi-arg payload contains a tagged `#any`, `lamBuildAtomCtorTy` fails closed to `.any`. -/
theorem lamBuildAtomCtorTy_multi_nested_any_refused (anm : AtomId) (t0 t1 : S1Type) (rest : List S1Type)
    (hbad : hasTaggedAnyList (t0 :: t1 :: rest) = true) :
    lamBuildAtomCtorTy anm (t0 :: t1 :: rest) = .any := by
  simp [lamBuildAtomCtorTy, hbad]

/-- Lambda signature planner (mirrors `lam_ret_plan.zed::plan_lambda_sig`). -/
def planLambdaSig (rawRt ctxRt : S1Type) (ctxCompat : Bool) : Except String S1Type :=
  let finalRt :=
    if !(s1TypeBeq ctxRt .any) then
      if s1TypeBeq rawRt .any || ctxCompat then ctxRt else rawRt
    else
      rawRt
  match checkNoTaggedAnyPayload finalRt with
  | .error e => .error e
  | .ok () => .ok finalRt

/-- Any return type accepted by `planLambdaSig` is guaranteed free of `#atomVal(_, #any)`. -/
theorem planLambdaSig_ok_no_tagged_any {rawRt ctxRt finalRt : S1Type} {compat : Bool}
    (h : planLambdaSig rawRt ctxRt compat = .ok finalRt) :
    hasTaggedAnyPayload finalRt = false := by
  unfold planLambdaSig at h
  generalize ht : (if !s1TypeBeq ctxRt .any then
      if s1TypeBeq rawRt .any || compat then ctxRt else rawRt
    else rawRt) = cand at h
  cases hc : checkNoTaggedAnyPayload cand with
  | error e => simp [hc] at h
  | ok u =>
    simp [hc] at h
    rw [← h]
    exact (checkNoTaggedAnyPayload_ok_iff cand).mp hc

/-- `planLambdaSig` rejects a context-supplied `#atomVal(tag, #any)` fail-closed. -/
theorem planLambdaSig_rejects_ctx_tagged_any (rawRt : S1Type) (tag : AtomId) :
    planLambdaSig rawRt (.atomVal tag .any) true = .error "E_TAGGED_ANY_PAYLOAD" := by
  unfold planLambdaSig
  simp [s1TypeBeq, checkNoTaggedAnyPayload, hasTaggedAnyPayload]

/-- S29c Concrete Example 1 (`audit_s29_s30_lambda_body_infer_rtg_tests.zed:195`):
    `mk = (x: Utf8String) -> (rest, #found(x ++ "!"))` with `rest: [int]`. -/
def tyTupleRestFoundStr : S1Type :=
  .tuple [.array .int, lamBuildAtomCtorTy ATOM_FOUND [.str]]

theorem s29c_tuple_rest_found_str_exact :
    tyTupleRestFoundStr = .tuple [.array .int, .atomVal ATOM_FOUND .str] := rfl

theorem s29c_tuple_rest_found_str_safe :
    hasTaggedAnyPayload tyTupleRestFoundStr = false := rfl

theorem s29c_tuple_rest_found_str_rc_flags :
    s1TypesRcFlags [.array .int, .atomVal ATOM_FOUND .str] = [true, true] := rfl

/-- S29c Concrete Example 2 (`step_surface_cmp`, lines 215-245):
    `type SurfOrd = #less | #greater | #unorderedNan(bool, bool)`
    `apply_ord = (x: CmpOrd) -> match ord_to_surf(x) { #cont -> (rest, #running), s -> (rest, #found(s)) }` -/
def tySurfOrd : S1Type :=
  .union [.atom ATOM_LESS, .atom ATOM_GREATER, .atomVal ATOM_UNORDERED_NAN (.tuple [.bool, .bool])]

def tyStepSurfaceCmpRet : S1Type :=
  .tuple [.array .int, unionMerge (.atom ATOM_RUNNING) (lamBuildAtomCtorTy ATOM_FOUND [tySurfOrd])]

theorem s29c_step_surface_cmp_no_tagged_any :
    hasTaggedAnyPayload tyStepSurfaceCmpRet = false := rfl

theorem s29c_step_surface_cmp_surfOrd_is_rc :
    s1TypeWordIsRc tySurfOrd = true := rfl

theorem s29c_step_surface_cmp_rc_flags :
    s1TypesRcFlags [.array .int, unionMerge (.atom ATOM_RUNNING) (lamBuildAtomCtorTy ATOM_FOUND [tySurfOrd])]
      = [true, true] := rfl

/-! ============================================================================
    PART 3: PERCEUS RC OWNERSHIP MODEL FOR `#atomVal` & TUPLE `(rest, #found(s))`
    ============================================================================ -/

/-- Heap object identifier. -/
abbrev ObjId := Nat

/-- Perceus RC heap state with explicit safety-violation latches (`uaf`, `doubleFree`). -/
structure HeapState where
  rc         : ObjId → Nat
  allocated  : ObjId → Bool
  children   : ObjId → List ObjId
  uaf        : Bool
  doubleFree : Bool

/-- Initial empty heap. -/
def HeapState.empty : HeapState :=
  { rc := fun _ => 0
    allocated := fun _ => false
    children := fun _ => []
    uaf := false
    doubleFree := false }

/-- Allocates a fresh heap object `id` with initial refcount `initRc` and owned RC children `kids`. -/
def heapAlloc (h : HeapState) (id : ObjId) (initRc : Nat) (kids : List ObjId) : HeapState :=
  { h with
    rc := fun o => if o == id then initRc else h.rc o
    allocated := fun o => if o == id then true else h.allocated o
    children := fun o => if o == id then kids else h.children o }

/-- Perceus `s1_rc_dup` (`rcInc`): increments `rc(id)`.
    If `id` is already freed (`rc(id) = 0`), latches `uaf = true`. -/
def rcInc (h : HeapState) (id : ObjId) : HeapState :=
  if h.rc id == 0 then
    { h with uaf := true }
  else
    { h with rc := fun o => if o == id then h.rc id + 1 else h.rc o }

/-- Caller consumption (read/use) of heap object `id`.
    If `rc(id) = 0`, latches `uaf = true`. -/
def readObj (h : HeapState) (id : ObjId) : HeapState :=
  if h.rc id == 0 then { h with uaf := true } else h

/-- Decrements `rc(id)` by 1 (without recursing); latches `doubleFree` if `rc(id) = 0`. -/
def rcDecOne (h : HeapState) (id : ObjId) : HeapState × Bool :=
  if h.rc id == 0 then
    ({ h with doubleFree := true }, false)
  else
    let newRc := h.rc id - 1
    ({ h with rc := fun o => if o == id then newRc else h.rc o }, newRc == 0)

/-- Fuel-bounded Perceus `s1_rc_drop` (total, zero `partial`):
    decrements `rc(id)`, and if `rc(id)` hits `0`, recursively drops every owned child in `children(id)`. -/
def rcDropList (fuel : Nat) (h : HeapState) (ids : List ObjId) : HeapState :=
  match fuel with
  | 0 => h
  | fuel' + 1 =>
    ids.foldl (fun st cid =>
      let (st1, freed) := rcDecOne st cid
      if freed then rcDropList fuel' st1 (st1.children cid) else st1
    ) h

def rcDrop (fuel : Nat) (h : HeapState) (id : ObjId) : HeapState :=
  rcDropList (fuel + 1) h [id]

/-- Conditional `rcInc` controlled by a static type's `s1TypeWordIsRc` classification
    (mirrors `emit_load_typed_word` / `emit_load_tagged_pair` in `rc_lower.zed`). -/
def rcIncIfTypeRc (ty : S1Type) (h : HeapState) (id : ObjId) : HeapState :=
  if s1TypeWordIsRc ty then rcInc h id else h

/-- Conditional `rcDrop` controlled by a static type's `s1TypeWordIsRc` classification. -/
def rcDropIfTypeRc (fuel : Nat) (ty : S1Type) (h : HeapState) (id : ObjId) : HeapState :=
  if s1TypeWordIsRc ty then rcDrop fuel h id else h

/-! ### 3A. Single `#atomVal(tag, pty)` RC Payload Return Lifecycle -/

/-- Full callee-box → caller-unbox → drop-transport-pair → caller-consume
    lifecycle for a lambda returning `#atomVal(tag, pty)` carrying an RC payload `payId`
    inside a transport pair `pairId` (with `payId ≠ pairId`), where:
    - `calleePayTy` is the concrete runtime payload type (`s1TypeWordIsRc calleePayTy = true`),
    - `callerPayTy` is the caller-visible payload type (e.g., `.str` under S29,
      or `.any` under legacy buggy `#atomVal(tag, #any)` inference). -/
def runAtomValReturnLifecycle
    (payId pairId : ObjId)
    (calleePayTy callerPayTy : S1Type) : HeapState :=
  -- 1. Callee allocates RC payload `payId` (rc = 1)
  let h1 := heapAlloc HeapState.empty payId 1 []
  -- 2. Callee boxes `#tagged(tag, payId, calleePayTy)` via `emit_box_pair_for_ty`
  --    into `S1_KIND_PAIR` `pairId` (rc = 1, owns `[payId]` since `calleePayTy` is RC)
  let kids := if s1TypeWordIsRc calleePayTy then [payId] else []
  let h2 := heapAlloc h1 pairId 1 kids
  -- 3. Caller unboxes `pairId` via `emit_load_tagged_pair` using `callerPayTy`:
  --    emits `rcInc(payId)` iff `s1TypeWordIsRc callerPayTy = true`
  let h3 := rcIncIfTypeRc callerPayTy h2 payId
  -- 4. Perceus drops temporary transport pair `pairId`
  let h4 := rcDrop 2 h3 pairId
  -- 5. Caller consumes `payId` (must still be live: `rc(payId) ≥ 1`, `uaf = false`)
  readObj h4 payId

/-- Full lifecycle including final caller teardown (`rcDrop` of `payId` after consumption). -/
def runAtomValReturnWithTeardown
    (payId pairId : ObjId)
    (calleePayTy callerPayTy : S1Type) : HeapState :=
  let h5 := runAtomValReturnLifecycle payId pairId calleePayTy callerPayTy
  rcDropIfTypeRc 2 callerPayTy h5 payId

/-- **S29 Positive Soundness Theorem (Single `#atomVal(tag, pty)` RC Payload)**:
    Whenever `calleePayTy` and `callerPayTy` are both concrete RC types (as guaranteed
    by body-first S29 inference + `checkNoTaggedAnyPayload`), then after unboxing and
    dropping the transport `S1_KIND_PAIR`:
    1. `payId` is NOT prematurely dropped (`rc(payId) = 1 > 0`);
    2. the transport `pairId` is cleanly freed (`rc(pairId) = 0`);
    3. zero UAF (`uaf = false`) and zero double-free (`doubleFree = false`). -/
theorem s29_atomVal_return_payload_live_at_consume
    (payId pairId : ObjId) (hne : payId ≠ pairId)
    (calleePayTy callerPayTy : S1Type)
    (hCalleeRc : s1TypeWordIsRc calleePayTy = true)
    (hCallerRc : s1TypeWordIsRc callerPayTy = true) :
    let st := runAtomValReturnLifecycle payId pairId calleePayTy callerPayTy
    st.rc payId = 1 ∧ st.rc pairId = 0 ∧ st.uaf = false ∧ st.doubleFree = false := by
  simp [runAtomValReturnLifecycle, hCalleeRc, hCallerRc,
    rcIncIfTypeRc, rcInc, rcDrop, rcDropList, rcDecOne, readObj, heapAlloc, HeapState.empty,
    hne, Ne.symm hne]

/-- **S29 Positive Teardown Theorem (Exact Zero-Leak & Zero Double-Free)**:
    After the caller finishes consuming `payId` and drops it, both `payId` and `pairId`
    reach `rc = 0` with `uaf = false` and `doubleFree = false`. -/
theorem s29_atomVal_return_clean_teardown
    (payId pairId : ObjId) (hne : payId ≠ pairId)
    (calleePayTy callerPayTy : S1Type)
    (hCalleeRc : s1TypeWordIsRc calleePayTy = true)
    (hCallerRc : s1TypeWordIsRc callerPayTy = true) :
    let st := runAtomValReturnWithTeardown payId pairId calleePayTy callerPayTy
    st.rc payId = 0 ∧ st.rc pairId = 0 ∧ st.uaf = false ∧ st.doubleFree = false := by
  simp [runAtomValReturnWithTeardown, runAtomValReturnLifecycle, hCalleeRc, hCallerRc,
    rcIncIfTypeRc, rcDropIfTypeRc, rcInc, rcDrop, rcDropList, rcDecOne, readObj,
    heapAlloc, HeapState.empty, hne, Ne.symm hne]

/-- **S29 Negative Counterexample 1 (Legacy `#atomVal(tag, #any)` Causes Payload UAF)**:
    If the caller sees `#atomVal(found, #any)` instead of `#atomVal(found, #str)`,
    `s1TypeWordIsRc .any = false` omits `rcInc(payId)`, so `rcDrop(pairId)` prematurely
    frees `payId` (`rc(payId) = 0`) BEFORE caller consumption, latching `uaf = true`! -/
theorem s29_buggy_atomVal_any_causes_uaf :
    let st := runAtomValReturnLifecycle 1 2 .str .any
    st.rc 1 = 0 ∧ st.uaf = true := by
  decide

/-- **S29 Negative Counterexample 2 (Double-Free on Dropped `#atomVal(tag, #any)` Payload)**:
    If a downstream consumer subsequently drops the prematurely freed payload `payId`,
    `doubleFree = true` is latched! -/
theorem s29_buggy_atomVal_any_subsequent_drop_causes_double_free :
    let st0 := runAtomValReturnLifecycle 1 2 .str .any
    let st1 := rcDrop 2 st0 1
    st1.uaf = true ∧ st1.doubleFree = true := by
  decide

/-! ### 3B. Tuple `(rest, #found(s))` RC Ownership Lifecycle -/

/-- Full callee-box → caller-destructure → drop-tuple → unbox-`#found(s)` → drop-pair →
    caller-consume `(rest, s)` lifecycle for a lambda returning `(rest, #found(s))`
    (mirroring `audit_s29_s30_lambda_body_infer_rtg_tests.zed:195`):
    - `restId` (`rc₀ ≥ 1`): captured `[int]` array; callee retains it into tuple slot 0.
    - `strId` (`rc = 1`): newly constructed `Utf8String` `x ++ "!"`.
    - `pairId` (`rc = 1`): `S1_KIND_PAIR` boxing `#found(strId)` with `payIsRc = true`.
    - `tupId` (`rc = 1`): 2-word tuple box allocated via `emit_alloc_words_rc` with
      `rcFlags = s1TypesRcFlags [slot0Ty, slot1Ty]`. -/
def runTupleFoundReturnLifecycle
    (restId strId pairId tupId : ObjId)
    (initRestRc : Nat)
    (callerSlot0Ty callerSlot1Ty callerFoundPayTy : S1Type) : HeapState :=
  -- 1. Outer scope owns `restId` (rc = initRestRc); callee retains `restId` for tuple slot 0
  let h0 := heapAlloc HeapState.empty restId initRestRc []
  let h1 := rcInc h0 restId
  -- 2. Callee allocates RC string `strId` (rc = 1)
  let h2 := heapAlloc h1 strId 1 []
  -- 3. Callee boxes `#found(strId)` into `pairId` (rc = 1, owns `[strId]`)
  let h3 := heapAlloc h2 pairId 1 [strId]
  -- 4. Callee boxes tuple `(restId, pairId)` into `tupId` (rc = 1, owns `[restId, pairId]`)
  let h4 := heapAlloc h3 tupId 1 [restId, pairId]
  -- 5. Caller destructures `(rs, st) = mk(s)`:
  --    loads slot 0 (`restId`) and slot 1 (`pairId`) via `emit_load_typed_word`
  let h5 := rcIncIfTypeRc callerSlot0Ty h4 restId
  let h6 := rcIncIfTypeRc callerSlot1Ty h5 pairId
  -- 6. Perceus drops temporary tuple box `tupId`
  let h7 := rcDrop 3 h6 tupId
  -- 7. Caller matches `match st { #found(t) -> rs.len + t.byte_len }`:
  --    loads payload `strId` from `pairId` via `emit_load_tagged_pair`
  let h8 := rcIncIfTypeRc callerFoundPayTy h7 strId
  -- 8. Perceus drops temporary `pairId`
  let h9 := rcDrop 3 h8 pairId
  -- 9. Caller consumes BOTH `restId` and `strId`
  let h10 := readObj h9 restId
  readObj h10 strId

/-- Full tuple `(rest, #found(s))` lifecycle including final caller teardown of `rs` and `t`. -/
def runTupleFoundReturnWithTeardown
    (restId strId pairId tupId : ObjId)
    (initRestRc : Nat)
    (callerSlot0Ty callerSlot1Ty callerFoundPayTy : S1Type) : HeapState :=
  let h11 := runTupleFoundReturnLifecycle restId strId pairId tupId initRestRc
               callerSlot0Ty callerSlot1Ty callerFoundPayTy
  let h12 := rcDropIfTypeRc 3 callerSlot0Ty h11 restId
  rcDropIfTypeRc 3 callerFoundPayTy h12 strId

/-- **S29c Positive Soundness Theorem (Tuple `(rest, #found(s))` Live at Consumption)**:
    For ANY initial outer refcount `k + 1 ≥ 1` on `rest`, under body-first inferred
    types `([int], #found(Utf8String))` (slot 0 = `.array .int`, slot 1 = `.atomVal ATOM_FOUND .str`,
    payload = `.str`):
    1. `rest` has `rc = k + 2` (outer ref + caller's `rs` ref, never prematurely dropped);
    2. `s` has `rc = 1` (caller's `t` ref, never prematurely dropped);
    3. temporary `tup` and `pair` are both cleanly freed (`rc = 0`);
    4. zero UAF (`uaf = false`) and zero double-free (`doubleFree = false`). -/
theorem s29c_tuple_found_return_live_at_consume (k : Nat) :
    let st := runTupleFoundReturnLifecycle 1 2 3 4 (k + 1)
                (.array .int) (.atomVal ATOM_FOUND .str) .str
    st.rc 1 = k + 2 ∧ st.rc 2 = 1 ∧ st.rc 3 = 0 ∧ st.rc 4 = 0 ∧
    st.uaf = false ∧ st.doubleFree = false := by
  simp only [runTupleFoundReturnLifecycle, rcIncIfTypeRc, s1TypeWordIsRc,
    rcInc, rcDrop, rcDropList, rcDecOne, readObj, heapAlloc, HeapState.empty,
    List.foldl]
  have hk1 : (k + 1 == 0) = false := by simp
  have hk2 : (k + 1 + 1 == 0) = false := by simp
  simp [hk1, hk2]

/-- **S29c Positive Teardown Theorem (Tuple `(rest, #found(s))` Zero-Leak & Zero Double-Free)**:
    After caller drops `rs` and `t`, `rest` returns to its exact original outer refcount `k + 1`,
    while `s`, `pair`, and `tup` all reach `rc = 0` with `uaf = false` and `doubleFree = false`. -/
theorem s29c_tuple_found_return_clean_teardown (k : Nat) :
    let st := runTupleFoundReturnWithTeardown 1 2 3 4 (k + 1)
                (.array .int) (.atomVal ATOM_FOUND .str) .str
    st.rc 1 = k + 1 ∧ st.rc 2 = 0 ∧ st.rc 3 = 0 ∧ st.rc 4 = 0 ∧
    st.uaf = false ∧ st.doubleFree = false := by
  simp only [runTupleFoundReturnWithTeardown, runTupleFoundReturnLifecycle,
    rcIncIfTypeRc, rcDropIfTypeRc, s1TypeWordIsRc,
    rcInc, rcDrop, rcDropList, rcDecOne, readObj, heapAlloc, HeapState.empty,
    List.foldl]
  have hk1 : (k + 1 == 0) = false := by simp
  have hk2 : (k + 1 + 1 == 0) = false := by simp
  simp [hk1, hk2]

/-- **S29c Negative Counterexample 3 (Tuple Slot 1 Inferred as `#any` Triggers Cascading UAF + Double-Free)**:
    If tuple slot 1 (`#found(s)`) were inferred as `#any`, `rcInc(pairId)` is omitted before
    `rcDrop(tupId)`. Dropping `tupId` transitively frees BOTH `pairId` AND `strId` before
    the caller even unboxes `st`, causing BOTH `uaf = true` AND `doubleFree = true`! -/
theorem s29c_buggy_tuple_slot1_any_cascading_uaf_double_free :
    let st := runTupleFoundReturnLifecycle 1 2 3 4 1 (.array .int) .any .str
    st.rc 2 = 0 ∧ st.rc 3 = 0 ∧ st.uaf = true ∧ st.doubleFree = true := by
  decide

/-- **S29c Negative Counterexample 4 (Tuple Slot 1 as `#atomVal(found, #any)` Triggers Payload UAF)**:
    Even if slot 1 is recognized as an RC pair, if its inner payload is `#any`
    (`#atomVal(found, #any)`), `rcInc(strId)` is omitted before `rcDrop(pairId)`, freeing
    `strId` before caller consumption (`uaf = true`). -/
theorem s29c_buggy_tuple_found_any_payload_uaf :
    let st := runTupleFoundReturnLifecycle 1 2 3 4 1
                (.array .int) (.atomVal ATOM_FOUND .any) .any
    st.rc 2 = 0 ∧ st.uaf = true := by
  decide

/-! ============================================================================
    PART 4: S30a `div` / `mod` FAILURE UNIONS & SHADOWING ISOLATION
    ============================================================================ -/

/-- Division/modulo binary operators in `lam_ret_ops.zed::lam_binary_res_ty`. -/
inductive DivOp where
  | intDiv
  | modOp
  | realDiv
  deriving DecidableEq, Repr

/-- Divisor expression form inspected by `lam_ret_guards.zed::lam_is_div_rhs_safe`. -/
inductive DivRhs where
  | lit (v : Int)
  | ident (nm : SymId)
  | complex
  deriving DecidableEq, Repr

/-- Intra-lambda guard environment for divisor safety (mirrors `LamEnv` in `lam_ret_guards.zed`). -/
structure LamDivEnv where
  ne0 : SymId → Bool
  gt0 : SymId → Bool

/-- Empty intra-lambda guard environment (created on entry to every lambda body,
    clearing all outer facts for shadowed parameters — mirrors `lam_env_init`). -/
def LamDivEnv.empty : LamDivEnv :=
  { ne0 := fun _ => false, gt0 := fun _ => false }

/-- Adds an intra-lambda `nm != 0` guard fact. -/
def LamDivEnv.withNe0 (env : LamDivEnv) (nm : SymId) : LamDivEnv :=
  { env with ne0 := fun x => if x == nm then true else env.ne0 x }

/-- Adds an intra-lambda `nm > 0` guard fact. -/
def LamDivEnv.withGt0 (env : LamDivEnv) (nm : SymId) : LamDivEnv :=
  { env with gt0 := fun x => if x == nm then true else env.gt0 x }

/-- Shadows parameter `nm` when entering a nested lambda: strips any outer `ne0`/`gt0` fact
    on `nm` so outer guards NEVER leak into shadowed lambda parameters. -/
def LamDivEnv.shadowParam (env : LamDivEnv) (nm : SymId) : LamDivEnv :=
  { ne0 := fun x => if x == nm then false else env.ne0 x
    gt0 := fun x => if x == nm then false else env.gt0 x }

/-- `lam_is_div_rhs_safe` (mirrors `lam_ret_guards.zed:450` and `lam_ret_infer.zed:34`):
    - `div`: requires divisor `!= 0` (via constant literal or intra-lambda `ne0`/`gt0` fact).
    - `mod`: requires modulus `> 0` (via positive constant literal or intra-lambda `gt0` fact). -/
def lamIsDivRhsSafe (env : LamDivEnv) (rhs : DivRhs) (isMod : Bool) : Bool :=
  match rhs with
  | .lit v => if isMod then decide (v > 0) else decide (v ≠ 0)
  | .ident nm => if isMod then env.gt0 nm else (env.ne0 nm || env.gt0 nm)
  | .complex => false

/-- `lam_binary_res_ty` for `div`/`mod`/`/` (mirrors `lam_ret_ops.zed:76-115`):
    splits operand failures `(li, lf)` and `(ri, rf)`, preserves `#divByZero` whenever
    `rf` is non-empty OR divisor is not statically safe, and re-attaches `lf ++ rf`. -/
def lamDivModResTy (env : LamDivEnv) (op : DivOp) (rhs : DivRhs)
    (lt rt : S1Type) : S1Type :=
  let (li, lf) := lamSplitFailures lt
  let (ri, rf) := lamSplitFailures rt
  let core : S1Type :=
    match op with
    | .intDiv =>
      if rf.isEmpty && lamIsDivRhsSafe env rhs false then .int
      else .union [.int, .atom ATOM_DIV_BY_ZERO]
    | .modOp =>
      if rf.isEmpty && lamIsDivRhsSafe env rhs true then .int
      else .union [.int, .atom ATOM_DIV_BY_ZERO]
    | .realDiv =>
      if s1TypeBeq li .f64 || s1TypeBeq ri .f64 then .f64
      else if s1TypeBeq li .rat || s1TypeBeq ri .rat then
        .union [.rat, .atom ATOM_DIV_BY_ZERO]
      else if s1TypeBeq li .int && s1TypeBeq ri .int then
        if rf.isEmpty && lamIsDivRhsSafe env rhs false then .int
        else .union [.int, .atom ATOM_DIV_BY_ZERO]
      else .any
  lamAttachAtoms core (lf ++ rf)

/-- Concrete runtime valuation for `DivRhs`. -/
def evalDivRhs (valEnv : SymId → Int) : DivRhs → Option Int
  | .lit v => some v
  | .ident nm => some (valEnv nm)
  | .complex => none

/-- Concrete Zed `div`/`mod` runtime semantics:
    - `intDiv` fails with `#divByZero` iff `b = 0`;
    - `modOp` fails with `#divByZero` iff `b ≤ 0` (negative/zero modulus yields `#divByZero`). -/
def evalIntDivMod (op : DivOp) (a b : Int) : Except AtomId Int :=
  match op with
  | .intDiv => if b = 0 then .error ATOM_DIV_BY_ZERO else .ok (a / b)
  | .modOp  => if b ≤ 0 then .error ATOM_DIV_BY_ZERO else .ok (a % b)
  | .realDiv => if b = 0 then .error ATOM_DIV_BY_ZERO else .ok (a / b)

/-- Soundness predicate: `LamDivEnv` accurately reflects the runtime integer store `valEnv`. -/
def divEnvValid (env : LamDivEnv) (valEnv : SymId → Int) : Prop :=
  (∀ x, env.ne0 x = true → valEnv x ≠ 0) ∧
  (∀ x, env.gt0 x = true → valEnv x > 0)

theorem divEnvValid_empty (valEnv : SymId → Int) : divEnvValid LamDivEnv.empty valEnv := by
  constructor <;> intro x hx <;> simp [LamDivEnv.empty] at hx

theorem divEnvValid_withNe0 {env : LamDivEnv} {valEnv : SymId → Int} {nm : SymId}
    (hv : divEnvValid env valEnv) (hne : valEnv nm ≠ 0) :
    divEnvValid (env.withNe0 nm) valEnv := by
  constructor
  · intro x hx
    simp only [LamDivEnv.withNe0] at hx
    by_cases hxm : x = nm
    · subst hxm; exact hne
    · have hb : (x == nm) = false := beq_false_of_ne hxm
      simp [hb] at hx
      exact hv.1 x hx
  · exact hv.2

theorem divEnvValid_withGt0 {env : LamDivEnv} {valEnv : SymId → Int} {nm : SymId}
    (hv : divEnvValid env valEnv) (hgt : valEnv nm > 0) :
    divEnvValid (env.withGt0 nm) valEnv := by
  constructor
  · exact hv.1
  · intro x hx
    simp only [LamDivEnv.withGt0] at hx
    by_cases hxm : x = nm
    · subst hxm; exact hgt
    · have hb : (x == nm) = false := beq_false_of_ne hxm
      simp [hb] at hx
      exact hv.2 x hx

/-- **S30a Totality Soundness Theorem**:
    Whenever `lamIsDivRhsSafe env rhs isMod = true` under a valid intra-lambda guard
    environment `env`, evaluating `div`/`mod` NEVER produces `#divByZero`. -/
theorem s30a_safe_div_rhs_never_divByZero
    {env : LamDivEnv} {valEnv : SymId → Int} {rhs : DivRhs} {a b : Int} {isMod : Bool}
    (hv : divEnvValid env valEnv)
    (hsafe : lamIsDivRhsSafe env rhs isMod = true)
    (heval : evalDivRhs valEnv rhs = some b) :
    (if isMod then evalIntDivMod .modOp a b else evalIntDivMod .intDiv a b)
      ≠ .error ATOM_DIV_BY_ZERO := by
  cases rhs with
  | complex => simp [lamIsDivRhsSafe] at hsafe
  | lit v =>
    simp only [evalDivRhs, Option.some.injEq] at heval
    subst heval
    cases isMod with
    | false =>
      simp only [lamIsDivRhsSafe, Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at hsafe
      simp [evalIntDivMod, hsafe]
    | true =>
      simp only [lamIsDivRhsSafe, ↓reduceIte, decide_eq_true_eq] at hsafe
      have hnotle : ¬ (v ≤ 0) := by omega
      simp [evalIntDivMod, hnotle]
  | ident nm =>
    simp only [evalDivRhs, Option.some.injEq] at heval
    subst heval
    cases isMod with
    | false =>
      simp only [lamIsDivRhsSafe, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_true] at hsafe
      have hne : valEnv nm ≠ 0 := by
        cases hsafe with
        | inl h1 => exact hv.1 nm h1
        | inr h2 => have := hv.2 nm h2; omega
      simp [evalIntDivMod, hne]
    | true =>
      simp only [lamIsDivRhsSafe, ↓reduceIte] at hsafe
      have hgt := hv.2 nm hsafe
      have hnotle : ¬ (valEnv nm ≤ 0) := by omega
      simp [evalIntDivMod, hnotle]

/-- **S30a Failure-Union Preservation Theorem**:
    Whenever `lamIsDivRhsSafe` is `false` (or the rhs itself carries failures),
    `lamDivModResTy` for `intDiv` or `modOp` MUST include `#divByZero` in the inferred union! -/
theorem s30a_unsafe_div_mod_preserves_divByZero
    (env : LamDivEnv) (rhs : DivRhs) (lt rt : S1Type) (isMod : Bool)
    (hunsafe : lamIsDivRhsSafe env rhs isMod = false) :
    s1MemList (.atom ATOM_DIV_BY_ZERO)
      (unionMembers (lamDivModResTy env (if isMod then .modOp else .intDiv) rhs lt rt)) = true := by
  cases isMod <;>
  · simp only [lamDivModResTy, hunsafe, Bool.and_false, ↓reduceIte]
    apply lamAttachAtoms_preserves_base_atom
    simp [unionMembers, s1MemList, s1TypeBeq_refl]

/-- **S30a Negative Modulus Soundness (`x mod -2`)**:
    A negative literal modulus `v ≤ 0` is NEVER considered safe for `mod`, so
    `x mod -2` MUST include `#divByZero` in its inferred lambda return type. -/
theorem s30a_mod_nonpositive_lit_requires_divByZero (env : LamDivEnv) (v : Int) (hv : v ≤ 0) :
    lamIsDivRhsSafe env (.lit v) true = false ∧
    lamDivModResTy env .modOp (.lit v) .int .int = .union [.int, .atom ATOM_DIV_BY_ZERO] := by
  have hnotgt : ¬ (v > 0) := by omega
  have hsafe : lamIsDivRhsSafe env (.lit v) true = false := by
    simp [lamIsDivRhsSafe, hnotgt]
  exact ⟨hsafe, by simp [lamDivModResTy, lamSplitFailures, unionMembers, hsafe, lamAttachAtoms]⟩

/-- **S30a Positive Safe Cases (`x div 2`, `x div -3`, `x mod 7`, guarded `y != 0` / `y > 0`)**:
    All five safe patterns from `audit_claude_s48_s30_iset_lam_ret_rtg_tests.zed:233-242`
    infer exact `#int` with zero spurious `#divByZero`. -/
theorem s30a_safe_div_mod_patterns_infer_int (y : SymId) :
    lamDivModResTy LamDivEnv.empty .intDiv (.lit 2) .int .int = .int ∧
    lamDivModResTy LamDivEnv.empty .intDiv (.lit (-3)) .int .int = .int ∧
    lamDivModResTy LamDivEnv.empty .modOp (.lit 7) .int .int = .int ∧
    lamDivModResTy (LamDivEnv.empty.withNe0 y) .intDiv (.ident y) .int .int = .int ∧
    lamDivModResTy (LamDivEnv.empty.withGt0 y) .modOp (.ident y) .int .int = .int := by
  refine ⟨rfl, rfl, rfl, ?_, ?_⟩
  · simp [lamDivModResTy, lamSplitFailures, unionMembers, lamIsDivRhsSafe,
      LamDivEnv.withNe0, lamAttachAtoms]
  · simp [lamDivModResTy, lamSplitFailures, unionMembers, lamIsDivRhsSafe,
      LamDivEnv.withGt0, lamAttachAtoms]

/-- **S30a Shadowing Isolation Theorem (`audit_claude_s48_s30_iset_lam_ret_rtg_tests.zed:248-257`)**:
    Inside `if y != 0 { g = (x: int, y: int) -> x div y; g(a, 0) }`, shadowing parameter `y`
    clears the outer `y != 0` guard, so `lamDivModResTy` MUST include `#divByZero`! -/
theorem s30a_shadowed_param_clears_outer_div_guard (outerEnv : LamDivEnv) (y : SymId) :
    let innerEnv := (outerEnv.withNe0 y).shadowParam y
    lamIsDivRhsSafe innerEnv (.ident y) false = false ∧
    s1MemList (.atom ATOM_DIV_BY_ZERO)
      (unionMembers (lamDivModResTy innerEnv .intDiv (.ident y) .int .int)) = true := by
  have hs : lamIsDivRhsSafe ((outerEnv.withNe0 y).shadowParam y) (.ident y) false = false := by
    simp [lamIsDivRhsSafe, LamDivEnv.shadowParam]
  exact ⟨hs, s30a_unsafe_div_mod_preserves_divByZero _ (.ident y) .int .int false hs⟩

/-- **S30a Negative Counterexample (Outer Guard Leakage on Shadowed Parameter)**:
    If a buggy compiler failed to shadow `y` (reusing `outerEnv.withNe0 y` inside
    `(x, y) -> x div y`), it would falsely infer `.int` while `g(1, 0)` evaluates to
    `.error ATOM_DIV_BY_ZERO` at runtime — an unhandled failure! -/
theorem s30a_buggy_unshadowed_div_guard_unsound (y : SymId) :
    let buggyEnv := LamDivEnv.empty.withNe0 y
    lamDivModResTy buggyEnv .intDiv (.ident y) .int .int = .int ∧
    evalIntDivMod .intDiv 1 0 = .error ATOM_DIV_BY_ZERO := by
  refine ⟨?_, rfl⟩
  simp [lamDivModResTy, lamSplitFailures, unionMembers, lamIsDivRhsSafe,
    LamDivEnv.withNe0, lamAttachAtoms]

/-- **S30a Operand Failure Propagation Theorem**:
    If the left operand carries `#outOfBounds` (e.g., `xs[k] div 2`), `lamDivModResTy`
    preserves `#outOfBounds` even when the divisor `2` is statically safe! -/
theorem s30a_div_preserves_lhs_failure_atom :
    let lt := S1Type.union [.int, .atom ATOM_OUT_OF_BOUNDS]
    s1MemList (.atom ATOM_OUT_OF_BOUNDS)
      (unionMembers (lamDivModResTy LamDivEnv.empty .intDiv (.lit 2) lt .int)) = true := by
  decide

/-- **S30a Failure-Carrying Divisor Theorem**:
    If the right operand carries `#outOfBounds` (e.g., `x div xs[k]`), `rf` is non-empty,
    so `lamDivModResTy` preserves BOTH `#divByZero` AND `#outOfBounds`. -/
theorem s30a_div_preserves_rhs_failure_and_divByZero :
    let rt := S1Type.union [.int, .atom ATOM_OUT_OF_BOUNDS]
    let res := lamDivModResTy LamDivEnv.empty .intDiv .complex .int rt
    s1MemList (.atom ATOM_DIV_BY_ZERO) (unionMembers res) = true ∧
    s1MemList (.atom ATOM_OUT_OF_BOUNDS) (unionMembers res) = true := by
  decide

/-! ============================================================================
    PART 5: S30b/S30c MATH BUILTINS & USER UFCS RESOLUTION SOUNDNESS
    ============================================================================ -/

/-- Builtin math & conversion function catalog (mirrors `lam_ret_ops.zed:166-269`). -/
inductive MathBuiltin where
  -- Integer-returning math builtins
  | floor | ceil | trunc | round | isqrt | ilog2 | gcd | clamp | sign
  -- Float-returning math builtins
  | sqrt | hypot | cbrt | log2 | exp2 | sin | cos | tan | exp | log
  | expm1 | log1p | floor_f64 | ceil_f64 | trunc_f64 | round_even | pow | fma
  -- Polymorphic numeric builtins (`min`/`max`/`abs`)
  | min | max | abs
  -- Bool-returning math builtins
  | is_even | is_odd
  -- String conversion builtin
  | utf8String
  -- Builtin length function (MUST NOT be used by `lam_resolve_user_ufcs_ty`!)
  | builtinLen
  deriving DecidableEq, Repr

/-- Exact builtin return-type resolver (mirrors `lam_math_builtin_ty` & `lam_builtin_call_ty`). -/
def lamBuiltinCallTy (b : MathBuiltin) (a0 a1 : S1Type) : S1Type :=
  match b with
  | .min | .max | .abs =>
    if s1TypeBeq a0 .f64 || s1TypeBeq a1 .f64 then .f64
    else if s1TypeBeq a0 .rat || s1TypeBeq a1 .rat then .rat
    else .int
  | .floor | .ceil | .trunc | .round | .isqrt | .ilog2 | .gcd | .clamp | .sign => .int
  | .is_even | .is_odd => .bool
  | .sqrt | .hypot | .cbrt | .log2 | .exp2 | .sin | .cos | .tan | .exp | .log
  | .expm1 | .log1p | .floor_f64 | .ceil_f64 | .trunc_f64 | .round_even | .pow | .fma => .f64
  | .utf8String => .str
  | .builtinLen => .int

/-- **S30b Positive Soundness Theorem (Exact Math Builtin Return Types)**:
    Every integer math builtin returns `.int`, every float math builtin returns `.f64`,
    and every builtin return type is concrete (never `.any`) and free of `#atomVal(_, #any)`. -/
theorem s30b_math_builtins_never_any_or_tagged_any (b : MathBuiltin) (a0 a1 : S1Type) :
    lamBuiltinCallTy b a0 a1 ≠ .any ∧
    hasTaggedAnyPayload (lamBuiltinCallTy b a0 a1) = false := by
  cases b <;> simp only [lamBuiltinCallTy] <;>
    (try split) <;> (try split) <;> simp [hasTaggedAnyPayload]

theorem s30b_int_math_builtins_exact (a0 a1 : S1Type) :
    lamBuiltinCallTy .floor a0 a1 = .int ∧
    lamBuiltinCallTy .ceil a0 a1 = .int ∧
    lamBuiltinCallTy .trunc a0 a1 = .int ∧
    lamBuiltinCallTy .round a0 a1 = .int ∧
    lamBuiltinCallTy .isqrt a0 a1 = .int ∧
    lamBuiltinCallTy .ilog2 a0 a1 = .int ∧
    lamBuiltinCallTy .gcd a0 a1 = .int ∧
    lamBuiltinCallTy .clamp a0 a1 = .int ∧
    lamBuiltinCallTy .sign a0 a1 = .int := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem s30b_f64_math_builtins_exact (a0 a1 : S1Type) :
    lamBuiltinCallTy .sqrt a0 a1 = .f64 ∧
    lamBuiltinCallTy .hypot a0 a1 = .f64 ∧
    lamBuiltinCallTy .cbrt a0 a1 = .f64 ∧
    lamBuiltinCallTy .log2 a0 a1 = .f64 ∧
    lamBuiltinCallTy .exp2 a0 a1 = .f64 ∧
    lamBuiltinCallTy .expm1 a0 a1 = .f64 ∧
    lamBuiltinCallTy .log1p a0 a1 = .f64 ∧
    lamBuiltinCallTy .floor_f64 a0 a1 = .f64 ∧
    lamBuiltinCallTy .fma a0 a1 = .f64 := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-! ### 5B. Overload Scoring & User UFCS Resolution (`lam_ret_ops.zed` & `lam_ret_methods.zed`) -/

/-- Overload compatibility score (mirrors `lam_ret_ops.zed::score_overload_tys`).
    Returns `none` on arity or parameter mismatch, `some sc` (non-negative) on match,
    giving exact matches `+3` and `#any` wildcards `+1`. -/
def scoreOverloadTys : List S1Type → List S1Type → Option Nat
  | [], [] => some 0
  | w :: ws, g :: gs =>
    match scoreOverloadTys ws gs with
    | none => none
    | some rest =>
      if s1TypeBeq g .any || s1TypeBeq w .any then some (rest + 1)
      else if s1TypeBeq g w then some (rest + 3)
      else none
  | _, _ => none

/-- User function signature entry in `ModuleEnv`. -/
structure UserFnSig where
  name      : SymId
  paramTys  : List S1Type
  retTy     : S1Type

/-- Struct field and inherent method descriptors in `ModuleEnv`. -/
structure StructFieldEntry where
  structName : SymId
  fieldName  : SymId
  fieldTy    : S1Type

structure StructMethodEntry where
  structName : SymId
  methodName : SymId
  retTy      : S1Type

/-- Module environment for field/method/UFCS resolution (mirrors `ModuleEnv`). -/
structure ModEnv where
  fields  : List StructFieldEntry
  methods : List StructMethodEntry
  userFns : List UserFnSig

/-- Lexical local function bindings for `lam_resolve_local_ufcs_ty`. -/
abbrev LocalFnEnv := List UserFnSig

/-- Picks the highest-scoring matching user function in `fns` for `(cnm, argTys)`
    (mirrors `lam_ret_ops.zed::lam_resolve_user_ufcs_ty` — STRICTLY excludes builtins!). -/
def pickBestUserFn (cnm : SymId) (argTys : List S1Type) (fns : List UserFnSig) : S1Type :=
  let step (best : Option (Nat × S1Type)) (f : UserFnSig) : Option (Nat × S1Type) :=
    if f.name != cnm then best
    else
      match scoreOverloadTys f.paramTys argTys with
      | none => best
      | some sc =>
        match best with
        | none => some (sc, f.retTy)
        | some (bsc, _) => if sc > bsc then some (sc, f.retTy) else best
  match fns.foldl step none with
  | none => .any
  | some (_, rt) => rt

/-- `lam_resolve_user_ufcs_ty`: resolves ONLY user-defined module functions (never builtins). -/
def lamResolveUserUfcsTy (me : ModEnv) (cnm : SymId) (argTys : List S1Type) : S1Type :=
  pickBestUserFn cnm argTys me.userFns

/-- `lam_resolve_local_ufcs_ty`: resolves ONLY local functions in lexical scope. -/
def lamResolveLocalUfcsTy (loc : LocalFnEnv) (cnm : SymId) (argTys : List S1Type) : S1Type :=
  pickBestUserFn cnm argTys loc

/-- Well-known property/field symbol IDs. -/
def SYM_LEN             : SymId := 100
def SYM_IS_EMPTY        : SymId := 101
def SYM_SERIALIZE_TEXT  : SymId := 102
def SYM_SERIALIZE_BYTES : SymId := 103

/-- Single-receiver field/property resolver (mirrors `lam_ret_methods.zed::resolve_one_field_ty`):
    For `#struct(sn)`:
      1. struct field `sn.fnm`
      2. inherent method `sn.fnm()`
      3. module user UFCS `fnm(sn)` (NO builtin fallback!)
      4. local user UFCS `fnm(sn)`
      5. `serializeText` / `serializeBytes`
      6. fail-closed `.any`
    For builtin containers (`#array`, `#str`, `#bytes`, `#map`, `#set`, `#iset`):
      `.len` ALWAYS resolves to `.int`, completely insulated from user UFCS `len`. -/
def resolveOneFieldTy (me : ModEnv) (loc : LocalFnEnv) (rty : S1Type) (fnm : SymId) : S1Type :=
  match rty with
  | .structTy sn =>
    match me.fields.find? (fun e => e.structName == sn && e.fieldName == fnm) with
    | some fe => fe.fieldTy
    | none =>
      match me.methods.find? (fun e => e.structName == sn && e.methodName == fnm) with
      | some mt => mt.retTy
      | none =>
        let uf := lamResolveUserUfcsTy me fnm [.structTy sn]
        if !(s1TypeBeq uf .any) then uf
        else
          let lf := lamResolveLocalUfcsTy loc fnm [.structTy sn]
          if !(s1TypeBeq lf .any) then lf
          else if fnm == SYM_SERIALIZE_TEXT then .str
          else if fnm == SYM_SERIALIZE_BYTES then .bytes
          else .any
  | .array _ =>
    if fnm == SYM_LEN then .int
    else if fnm == SYM_IS_EMPTY then .bool
    else .any
  | .str =>
    if fnm == SYM_LEN then .int
    else if fnm == SYM_IS_EMPTY then .bool
    else .any
  | .bytes =>
    if fnm == SYM_LEN then .int
    else if fnm == SYM_IS_EMPTY then .bool
    else .any
  | .mapTy _ _ =>
    if fnm == SYM_LEN then .int else .any
  | .setTy _ =>
    if fnm == SYM_LEN then .int else .any
  | .iset =>
    if fnm == SYM_LEN then .int
    else if fnm == SYM_IS_EMPTY then .bool
    else .any
  | _ => .any

/-- `lam_resolve_field_ty_env` (mirrors `lam_ret_methods.zed:118`):
    splits receiver failure atoms, resolves field/UFCS on inner type, and re-attaches failures. -/
def lamResolveFieldTyEnv (me : ModEnv) (loc : LocalFnEnv) (rty0 : S1Type) (fnm : SymId) : S1Type :=
  let (inner, fails) := lamSplitFailures rty0
  let core := resolveOneFieldTy me loc inner fnm
  lamAttachAtoms core fails

/-- **S30c Positive Soundness Theorem (Builtin Container `.len` Insulation)**:
    Regardless of what user UFCS `len` functions exist in `me` or `loc`, `.len` on
    `[T]`, `Utf8String`, `Bytes`, `Map(K, V)`, `Set(T)`, and `IntervalSet` ALWAYS resolves to `.int`. -/
theorem s30c_builtin_container_len_insulated (me : ModEnv) (loc : LocalFnEnv)
    (e k v : S1Type) :
    resolveOneFieldTy me loc (.array e) SYM_LEN = .int ∧
    resolveOneFieldTy me loc .str SYM_LEN = .int ∧
    resolveOneFieldTy me loc .bytes SYM_LEN = .int ∧
    resolveOneFieldTy me loc (.mapTy k v) SYM_LEN = .int ∧
    resolveOneFieldTy me loc (.setTy e) SYM_LEN = .int ∧
    resolveOneFieldTy me loc .iset SYM_LEN = .int := by
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- **S30c Positive Soundness Theorem (Struct Field & Inherent Method Precedence)**:
    An explicit struct field takes priority over inherent methods and UFCS functions;
    an inherent method takes priority over module/local UFCS functions. -/
theorem s30c_struct_field_shadows_method_and_ufcs
    (me : ModEnv) (loc : LocalFnEnv) (sn fnm : SymId) (fty : S1Type) :
    let me' := { me with fields := ⟨sn, fnm, fty⟩ :: me.fields }
    resolveOneFieldTy me' loc (.structTy sn) fnm = fty := by
  simp [resolveOneFieldTy, List.find?]

theorem s30c_struct_method_shadows_ufcs
    (me : ModEnv) (loc : LocalFnEnv) (sn fnm : SymId) (mty : S1Type)
    (hNoField : me.fields.find? (fun e => e.structName == sn && e.fieldName == fnm) = none) :
    let me' := { me with methods := ⟨sn, fnm, mty⟩ :: me.methods }
    resolveOneFieldTy me' loc (.structTy sn) fnm = mty := by
  simp [resolveOneFieldTy, hNoField, List.find?]

/-- Concrete S30c Scenario (`audit_claude_s48_s30_iset_lam_ret_rtg_tests.zed:362-384`):
    `struct P { x: int }`, `struct Q { y: int }`, `struct R { z: int }`,
    `len(p: P) -> Utf8String`, `len(q: Q) -> int`, NO `len` for `R`. -/
def STRUCT_P : SymId := 1
def STRUCT_Q : SymId := 2
def STRUCT_R : SymId := 3

def s30cSampleEnv : ModEnv :=
  { fields := []
    methods := []
    userFns :=
      [ ⟨SYM_LEN, [.structTy STRUCT_P], .str⟩
      , ⟨SYM_LEN, [.structTy STRUCT_Q], .int⟩ ] }

/-- **S30c Positive Soundness Theorem (Overloaded User UFCS Resolution & Fail-Closed `R.len`)**:
    - `P.len` resolves via user UFCS `len(p: P) -> Utf8String` to `.str`;
    - `Q.len` resolves via user UFCS `len(q: Q) -> int` to `.int`;
    - `R.len` resolves fail-closed to `.any` (NEVER fabricating `.int` from builtin `len`!). -/
theorem s30c_ufcs_struct_len_exact_and_fail_closed :
    resolveOneFieldTy s30cSampleEnv [] (.structTy STRUCT_P) SYM_LEN = .str ∧
    resolveOneFieldTy s30cSampleEnv [] (.structTy STRUCT_Q) SYM_LEN = .int ∧
    resolveOneFieldTy s30cSampleEnv [] (.structTy STRUCT_R) SYM_LEN = .any :=
  ⟨rfl, rfl, rfl⟩

/-- **S30c Negative Counterexample (Buggy Builtin Fallback Fabricates `R.len : int`)**:
    If `resolveOneFieldTy` erroneously fell back to `lamBuiltinCallTy .builtinLen`
    when `lamResolveUserUfcsTy` returned `.any`, it would fabricate `.int` for `R.len`
    even though `R` has no `len` field, method, or UFCS overload! -/
def buggyResolveStructLenWithBuiltinFallback (me : ModEnv) (sn : SymId) : S1Type :=
  let uf := lamResolveUserUfcsTy me SYM_LEN [.structTy sn]
  if !(s1TypeBeq uf .any) then uf
  else lamBuiltinCallTy .builtinLen (.structTy sn) .any

theorem s30c_buggy_builtin_fallback_fabricates_R_len :
    buggyResolveStructLenWithBuiltinFallback s30cSampleEnv STRUCT_R = .int ∧
    resolveOneFieldTy s30cSampleEnv [] (.structTy STRUCT_R) SYM_LEN = .any :=
  ⟨rfl, rfl⟩

/-- **S30c Receiver Failure-Atom Propagation Theorem**:
    Resolving `.len` on a fallible receiver `P | #notFound` preserves `#notFound`
    while resolving `P.len` to `.str` (`#str | #notFound`). -/
theorem s30c_ufcs_preserves_receiver_failure_atoms :
    let rty := S1Type.union [.structTy STRUCT_P, .atom ATOM_NOT_FOUND]
    let out := lamResolveFieldTyEnv s30cSampleEnv [] rty SYM_LEN
    s1MemList .str (unionMembers out) = true ∧
    s1MemList (.atom ATOM_NOT_FOUND) (unionMembers out) = true := by
  decide

/-! ============================================================================
    PART 6: END-TO-END S29 & S30 MASTER COMPOSITION THEOREM
    ============================================================================ -/

/-- **Master Soundness Theorem (`CLAUDE_AUDIT S29 & S30`)**:
    Combines all six Stage 1 invariants:
    1. `lamBuildAtomCtorTy` never fabricates `#atomVal(_, #any)`;
    2. Single `#atomVal(found, #str)` RC returns keep payload live at caller consumption
       with zero UAF and zero double-free on teardown;
    3. Tuple `(rest, #found(s))` RC returns keep both `rest` and `s` live at caller
       consumption with zero UAF and exact zero-leak teardown;
    4. `div`/`mod` under shadowed lambda parameters preserve `#divByZero` fail-closed;
    5. Math builtins resolve to exact non-`#any` types free of tagged `#any`;
    6. User UFCS resolves exact struct overloads while failing closed to `#any` on
       unrelated structs. -/
theorem stage1_s29_s30_end_to_end_soundness
    (anm : AtomId) (argTys : List S1Type)
    (k : Nat)
    (outerDivEnv : LamDivEnv) (y : SymId)
    (b : MathBuiltin) (a0 a1 : S1Type) :
    -- (1) No `#atomVal(_, #any)` fabricated
    hasTaggedAnyPayload (lamBuildAtomCtorTy anm argTys) = false ∧
    -- (2) Single `#atomVal(found, #str)` RC payload live at consumption & clean teardown
    (let stC := runAtomValReturnLifecycle 1 2 .str .str
     let stT := runAtomValReturnWithTeardown 1 2 .str .str
     stC.rc 1 = 1 ∧ stC.uaf = false ∧ stT.rc 1 = 0 ∧ stT.doubleFree = false) ∧
    -- (3) Tuple `(rest, #found(s))` RC ownership live at consumption & clean teardown
    (let stC := runTupleFoundReturnLifecycle 1 2 3 4 (k + 1)
                  (.array .int) (.atomVal ATOM_FOUND .str) .str
     let stT := runTupleFoundReturnWithTeardown 1 2 3 4 (k + 1)
                  (.array .int) (.atomVal ATOM_FOUND .str) .str
     stC.rc 1 = k + 2 ∧ stC.rc 2 = 1 ∧ stC.uaf = false ∧
     stT.rc 1 = k + 1 ∧ stT.rc 2 = 0 ∧ stT.doubleFree = false) ∧
    -- (4) Shadowed lambda `div` preserves `#divByZero`
    s1MemList (.atom ATOM_DIV_BY_ZERO)
      (unionMembers (lamDivModResTy ((outerDivEnv.withNe0 y).shadowParam y)
        .intDiv (.ident y) .int .int)) = true ∧
    -- (5) Math builtins never return `#any` or tagged `#any`
    (lamBuiltinCallTy b a0 a1 ≠ .any ∧ hasTaggedAnyPayload (lamBuiltinCallTy b a0 a1) = false) ∧
    -- (6) User UFCS resolves `P.len -> #str`, `Q.len -> #int`, `R.len -> #any`
    (resolveOneFieldTy s30cSampleEnv [] (.structTy STRUCT_P) SYM_LEN = .str ∧
     resolveOneFieldTy s30cSampleEnv [] (.structTy STRUCT_Q) SYM_LEN = .int ∧
     resolveOneFieldTy s30cSampleEnv [] (.structTy STRUCT_R) SYM_LEN = .any) := by
  refine ⟨lamBuildAtomCtorTy_never_tagged_any anm argTys, ?_, ?_, ?_, ?_, ?_⟩
  · have hC := s29_atomVal_return_payload_live_at_consume 1 2 (by decide) .str .str rfl rfl
    have hT := s29_atomVal_return_clean_teardown 1 2 (by decide) .str .str rfl rfl
    exact ⟨hC.1, hC.2.2.1, hT.1, hT.2.2.2⟩
  · have hC := s29c_tuple_found_return_live_at_consume k
    have hT := s29c_tuple_found_return_clean_teardown k
    exact ⟨hC.1, hC.2.1, hC.2.2.2.2.1, hT.1, hT.2.1, hT.2.2.2.2.2⟩
  · exact (s30a_shadowed_param_clears_outer_div_guard outerDivEnv y).2
  · exact s30b_math_builtins_never_any_or_tagged_any b a0 a1
  · exact s30c_ufcs_struct_len_exact_and_fail_closed

end ZedVerify.Stage1S29S30LamRetPayloadOwnSound
