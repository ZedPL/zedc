/-
  Wave 88 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/SecretTaintCompoundNoninterferenceSound.lean

  Information-Flow Noninterference for `#secret` Taint Across Compound Types,
  Equality/Comparisons, Control-Flow Branches, Loops, and Interprocedural Calls
  (CLAUDE_AUDIT S80):

    Section 1 — Security Lattice (`Label`: `pub ⊑ sec`) and Semilattice Laws
    Section 2 — Compound Taint Shapes (`TShape`): Scalars, Tuples, Named Structs,
                Length-Tracked Arrays, Domain/Key/Value-Tracked Maps, `anySecret`,
                `taintWithPc`, `SubShape`, and `joinShape`
    Section 3 — Concrete Values (`Val`), Structural Well-Shapedness (`HasShape`),
                Per-Slot Low-Equivalence (`LowEq`), Structural Equality (`==`/`!=`),
                and Ordering Comparisons (`<`/`<=`)
    Section 4 — Operational Semantics (`Expr`, `Stmt`, `FnDef`, `evalExpr`, `evalStmt`)
                covering Structs, Tuples, Arrays, Maps, `==`/`!=`, `<`/`<=`,
                `if`/`else`, `matchTuple`, `while`, `forArray`, and Interprocedural Calls
    Section 5 — Static `#secret` Taint Type System (`HasExprType`, `HasStmtType`,
                `WellTypedFn`, `WellTypedProgram`)
    Section 6 — Soundness & End-to-End Noninterference Theorems:
                - Structural Shape Preservation (`evalExpr_hasShape`, `evalStmt_hasShape`)
                - Expression Noninterference (`expr_noninterference`)
                - High-PC Confinement (`stmt_high_pc_confinement`)
                - Statement & Loop Noninterference (`stmt_noninterference`)
                - Interprocedural Program Noninterference (`program_noninterference`)
                - Per-Field / Per-Slot Precision Witness (`struct_pub_field_precision`)
    Section 7 — Six Concrete Negative-Control Leak Refutation Theorems (`¬ ...`)
                proving buggy variants fail noninterference:
                1. Shallow struct `==` ignoring nested `#secret` field
                2. Tuple `<` comparison ignoring `#secret` second slot
                3. Array `len` omitting length taint after secret-branch push
                4. Map lookup with `#secret` key omitting key taint
                5. Implicit flow via `if` on `#secret` condition omitting PC taint
                6. Interprocedural call with covariant parameter subtyping bug
    Section 8 — Executable `rfl` / `decide` Witnesses & Zero-Trust Axiom Audit

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/SecretTaintCompoundNoninterferenceSound.lean
-/

namespace ZedVerify.SecretTaintCompoundNoninterferenceSound

/-! ## Section 1: Security Lattice (`Label`) and Semilattice Laws -/

/-- Two-point confidentiality lattice: `.pub` (low / public) ⊑ `.sec` (high / `#secret`). -/
inductive Label where
  | pub
  | sec
  deriving DecidableEq, Repr

/-- Lattice partial order: `pub ≤ pub`, `pub ≤ sec`, `sec ≤ sec`. -/
def Label.le : Label → Label → Prop
  | .pub, _    => True
  | .sec, .sec => True
  | .sec, .pub => False

instance : LE Label := ⟨Label.le⟩

/-- Decidable boolean version of `Label.le`. -/
def Label.leB : Label → Label → Bool
  | .pub, _    => true
  | .sec, .sec => true
  | .sec, .pub => false

/-- Lattice join (least upper bound): `.sec` iff either operand is `.sec`. -/
def Label.join : Label → Label → Label
  | .pub, l => l
  | .sec, _ => .sec

theorem label_le_refl (l : Label) : l ≤ l := by
  cases l <;> trivial

theorem label_le_trans {a b c : Label} (h1 : a ≤ b) (h2 : b ≤ c) : a ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all [LE.le, Label.le]

theorem label_le_antisymm {a b : Label} (h1 : a ≤ b) (h2 : b ≤ a) : a = b := by
  cases a <;> cases b <;> simp_all [LE.le, Label.le]

theorem label_le_join_left (a b : Label) : a ≤ a.join b := by
  cases a <;> cases b <;> trivial

theorem label_le_join_right (a b : Label) : b ≤ a.join b := by
  cases a <;> cases b <;> trivial

theorem label_join_lub {a b c : Label} (ha : a ≤ c) (hb : b ≤ c) : a.join b ≤ c := by
  cases a <;> cases b <;> cases c <;> simp_all [LE.le, Label.le, Label.join]

theorem label_join_comm (a b : Label) : a.join b = b.join a := by
  cases a <;> cases b <;> rfl

theorem label_join_assoc (a b c : Label) : (a.join b).join c = a.join (b.join c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem label_join_idem (a : Label) : a.join a = a := by
  cases a <;> rfl

theorem label_join_pub_left (a : Label) : Label.pub.join a = a := rfl

theorem label_join_pub_right (a : Label) : a.join .pub = a := by
  cases a <;> rfl

theorem label_join_sec_left (a : Label) : Label.sec.join a = .sec := rfl

theorem label_join_sec_right (a : Label) : a.join .sec = .sec := by
  cases a <;> rfl

theorem label_join_eq_pub {a b : Label} (h : a.join b = .pub) : a = .pub ∧ b = .pub := by
  cases a <;> cases b <;> simp_all [Label.join]

theorem label_join_mono {a1 a2 b1 b2 : Label} (ha : a1 ≤ a2) (hb : b1 ≤ b2) :
    a1.join b1 ≤ a2.join b2 := by
  cases a1 <;> cases a2 <;> cases b1 <;> cases b2 <;> simp_all [LE.le, Label.le, Label.join]

theorem label_leB_iff (a b : Label) : a.leB b = true ↔ a ≤ b := by
  cases a <;> cases b <;> simp [Label.leB, LE.le, Label.le]

/-! ## Section 2: Compound Taint Shapes (`TShape`) -/

/-- Compound per-field / per-slot taint shapes for ZedPL S80:
    - `scalar l`: integer or boolean with taint label `l`.
    - `tuple s0 s1`: 2-tuple with independent per-slot shapes.
    - `struct fs`: named-field struct (association list of `(fieldId, TShape)`).
    - `array lenLbl elem`: array with independent length taint `lenLbl` and element shape `elem`.
    - `map domLbl keyLbl val`: map with domain/presence taint `domLbl`, key taint `keyLbl`,
      and value shape `val`. -/
inductive TShape where
  | scalar (l : Label)
  | tuple  (s0 s1 : TShape)
  | struct (fields : List (Nat × TShape))
  | array  (lenLbl : Label) (elem : TShape)
  | map    (domLbl : Label) (keyLbl : Label) (val : TShape)
  deriving Repr

mutual
  /-- Recursive S80 taint closure: `.sec` iff any nested field, slot, length, key, or value
      carries `#secret`. -/
  def anySecret : TShape → Label
    | .scalar l          => l
    | .tuple a b         => (anySecret a).join (anySecret b)
    | .struct fs         => anySecretFields fs
    | .array lenLbl elem => lenLbl.join (anySecret elem)
    | .map d k v         => d.join (k.join (anySecret v))

  def anySecretFields : List (Nat × TShape) → Label
    | []             => .pub
    | (_, s) :: rest => (anySecret s).join (anySecretFields rest)
end

mutual
  /-- Lift every label inside a taint shape by control-flow / index / key taint `pc`. -/
  def taintWithPc (pc : Label) : TShape → TShape
    | .scalar l          => .scalar (pc.join l)
    | .tuple a b         => .tuple (taintWithPc pc a) (taintWithPc pc b)
    | .struct fs         => .struct (taintWithPcFields pc fs)
    | .array lenLbl elem => .array (pc.join lenLbl) (taintWithPc pc elem)
    | .map d k v         => .map (pc.join d) (pc.join k) (taintWithPc pc v)

  def taintWithPcFields (pc : Label) : List (Nat × TShape) → List (Nat × TShape)
    | []              => []
    | (fid, s) :: rest => (fid, taintWithPc pc s) :: taintWithPcFields pc rest
end

mutual
  /-- Structural covariant subtyping on compound taint shapes. -/
  inductive SubShape : TShape → TShape → Prop where
    | scalar {l1 l2 : Label} (h : l1 ≤ l2) : SubShape (.scalar l1) (.scalar l2)
    | tuple {a1 b1 a2 b2 : TShape} (ha : SubShape a1 a2) (hb : SubShape b1 b2) :
        SubShape (.tuple a1 b1) (.tuple a2 b2)
    | struct {fs1 fs2 : List (Nat × TShape)} (h : SubShapeFields fs1 fs2) :
        SubShape (.struct fs1) (.struct fs2)
    | array {l1 l2 : Label} {e1 e2 : TShape} (hl : l1 ≤ l2) (he : SubShape e1 e2) :
        SubShape (.array l1 e1) (.array l2 e2)
    | map {d1 k1 d2 k2 : Label} {v1 v2 : TShape}
        (hd : d1 ≤ d2) (hk : k1 ≤ k2) (hv : SubShape v1 v2) :
        SubShape (.map d1 k1 v1) (.map d2 k2 v2)

  inductive SubShapeFields : List (Nat × TShape) → List (Nat × TShape) → Prop where
    | nil : SubShapeFields [] []
    | cons {k : Nat} {s1 s2 : TShape} {r1 r2 : List (Nat × TShape)}
        (hs : SubShape s1 s2) (hr : SubShapeFields r1 r2) :
        SubShapeFields ((k, s1) :: r1) ((k, s2) :: r2)
end

mutual
  /-- Executable structural join (least upper bound) of two compatible taint shapes. -/
  def joinShape : TShape → TShape → Option TShape
    | .scalar l1, .scalar l2 => some (.scalar (l1.join l2))
    | .tuple a1 b1, .tuple a2 b2 =>
        match joinShape a1 a2, joinShape b1 b2 with
        | some a, some b => some (.tuple a b)
        | _, _           => none
    | .struct fs1, .struct fs2 =>
        match joinShapeFields fs1 fs2 with
        | some fs => some (.struct fs)
        | none    => none
    | .array l1 e1, .array l2 e2 =>
        match joinShape e1 e2 with
        | some e => some (.array (l1.join l2) e)
        | none   => none
    | .map d1 k1 v1, .map d2 k2 v2 =>
        match joinShape v1 v2 with
        | some v => some (.map (d1.join d2) (k1.join k2) v)
        | none   => none
    | _, _ => none

  def joinShapeFields :
      List (Nat × TShape) → List (Nat × TShape) → Option (List (Nat × TShape))
    | [], [] => some []
    | (k1, s1) :: r1, (k2, s2) :: r2 =>
        if k1 == k2 then
          match joinShape s1 s2, joinShapeFields r1 r2 with
          | some s, some r => some ((k1, s) :: r)
          | _, _           => none
        else none
    | _, _ => none
end

/-- Lookup a field's taint shape by field ID in a struct shape list. -/
def lookupShape (fid : Nat) : List (Nat × TShape) → Option TShape
  | []              => none
  | (k, s) :: rest  => if k == fid then some s else lookupShape fid rest

mutual
  theorem taintWithPc_pub : ∀ (s : TShape), taintWithPc .pub s = s
    | .scalar _      => rfl
    | .tuple a b     => by simp [taintWithPc, taintWithPc_pub a, taintWithPc_pub b]
    | .struct fs     => by simp [taintWithPc, taintWithPcFields_pub fs]
    | .array l e     => by simp [taintWithPc, Label.join, taintWithPc_pub e]
    | .map d k v     => by simp [taintWithPc, Label.join, taintWithPc_pub v]

  theorem taintWithPcFields_pub :
      ∀ (fs : List (Nat × TShape)), taintWithPcFields .pub fs = fs
    | []             => rfl
    | (fid, s) :: r  => by
        simp [taintWithPcFields, taintWithPc_pub s, taintWithPcFields_pub r]
end

mutual
  theorem taintWithPc_compose (p1 p2 : Label) :
      ∀ (s : TShape), taintWithPc p1 (taintWithPc p2 s) = taintWithPc (p1.join p2) s
    | .scalar l  => by simp [taintWithPc, label_join_assoc]
    | .tuple a b => by
        simp [taintWithPc, taintWithPc_compose p1 p2 a, taintWithPc_compose p1 p2 b]
    | .struct fs => by simp [taintWithPc, taintWithPcFields_compose p1 p2 fs]
    | .array l e => by simp [taintWithPc, label_join_assoc, taintWithPc_compose p1 p2 e]
    | .map d k v => by simp [taintWithPc, label_join_assoc, taintWithPc_compose p1 p2 v]

  theorem taintWithPcFields_compose (p1 p2 : Label) :
      ∀ (fs : List (Nat × TShape)),
        taintWithPcFields p1 (taintWithPcFields p2 fs) = taintWithPcFields (p1.join p2) fs
    | []            => rfl
    | (fid, s) :: r => by
        simp [taintWithPcFields, taintWithPc_compose p1 p2 s, taintWithPcFields_compose p1 p2 r]
end

theorem taintWithPc_idem (pc : Label) (s : TShape) :
    taintWithPc pc (taintWithPc pc s) = taintWithPc pc s := by
  rw [taintWithPc_compose, label_join_idem]

mutual
  /-- If `taintWithPc .sec s ⊑ t`, then every label in `t` is already `.sec`. -/
  theorem taintWithPc_sec_eq_of_subShape :
      ∀ {s t : TShape}, SubShape (taintWithPc .sec s) t → taintWithPc .sec t = t
    | .scalar _, .scalar l, .scalar h => by
        cases l
        · exact False.elim h
        · rfl
    | .tuple _ _, .tuple _ _, .tuple ha hb => by
        simp [taintWithPc, taintWithPc_sec_eq_of_subShape ha, taintWithPc_sec_eq_of_subShape hb]
    | .struct _, .struct _, .struct h => by
        simp [taintWithPc, taintWithPcFields_sec_eq_of_subShapeFields h]
    | .array _ _, .array l _, .array hl he => by
        cases l
        · exact False.elim hl
        · simp [taintWithPc, Label.join, taintWithPc_sec_eq_of_subShape he]
    | .map _ _ _, .map d k _, .map hd hk hv => by
        cases d
        · exact False.elim hd
        · cases k
          · exact False.elim hk
          · simp [taintWithPc, Label.join, taintWithPc_sec_eq_of_subShape hv]

  theorem taintWithPcFields_sec_eq_of_subShapeFields :
      ∀ {fs ts : List (Nat × TShape)},
        SubShapeFields (taintWithPcFields .sec fs) ts → taintWithPcFields .sec ts = ts
    | [], [], .nil => rfl
    | (_, _) :: _, (_, _) :: _, .cons hs hr => by
        simp [taintWithPcFields, taintWithPc_sec_eq_of_subShape hs,
          taintWithPcFields_sec_eq_of_subShapeFields hr]
end

mutual
  theorem subShape_refl : ∀ (s : TShape), SubShape s s
    | .scalar l  => .scalar (label_le_refl l)
    | .tuple a b => .tuple (subShape_refl a) (subShape_refl b)
    | .struct fs => .struct (subShapeFields_refl fs)
    | .array l e => .array (label_le_refl l) (subShape_refl e)
    | .map d k v => .map (label_le_refl d) (label_le_refl k) (subShape_refl v)

  theorem subShapeFields_refl : ∀ (fs : List (Nat × TShape)), SubShapeFields fs fs
    | []            => .nil
    | (_, s) :: r   => .cons (subShape_refl s) (subShapeFields_refl r)
end

mutual
  theorem subShape_trans : ∀ {s1 s2 s3 : TShape},
      SubShape s1 s2 → SubShape s2 s3 → SubShape s1 s3
    | _, _, _, .scalar h1, .scalar h2 => .scalar (label_le_trans h1 h2)
    | _, _, _, .tuple ha1 hb1, .tuple ha2 hb2 =>
        .tuple (subShape_trans ha1 ha2) (subShape_trans hb1 hb2)
    | _, _, _, .struct h1, .struct h2 => .struct (subShapeFields_trans h1 h2)
    | _, _, _, .array hl1 he1, .array hl2 he2 =>
        .array (label_le_trans hl1 hl2) (subShape_trans he1 he2)
    | _, _, _, .map hd1 hk1 hv1, .map hd2 hk2 hv2 =>
        .map (label_le_trans hd1 hd2) (label_le_trans hk1 hk2) (subShape_trans hv1 hv2)

  theorem subShapeFields_trans : ∀ {f1 f2 f3 : List (Nat × TShape)},
      SubShapeFields f1 f2 → SubShapeFields f2 f3 → SubShapeFields f1 f3
    | _, _, _, .nil, .nil => .nil
    | _, _, _, .cons hs1 hr1, .cons hs2 hr2 =>
        .cons (subShape_trans hs1 hs2) (subShapeFields_trans hr1 hr2)
end

mutual
  theorem subShape_taintWithPc_right (pc : Label) :
      ∀ (s : TShape), SubShape s (taintWithPc pc s)
    | .scalar l  => .scalar (label_le_join_right pc l)
    | .tuple a b => .tuple (subShape_taintWithPc_right pc a) (subShape_taintWithPc_right pc b)
    | .struct fs => .struct (subShapeFields_taintWithPc_right pc fs)
    | .array l e => .array (label_le_join_right pc l) (subShape_taintWithPc_right pc e)
    | .map d k v =>
        .map (label_le_join_right pc d) (label_le_join_right pc k)
             (subShape_taintWithPc_right pc v)

  theorem subShapeFields_taintWithPc_right (pc : Label) :
      ∀ (fs : List (Nat × TShape)), SubShapeFields fs (taintWithPcFields pc fs)
    | []          => .nil
    | (_, s) :: r => .cons (subShape_taintWithPc_right pc s) (subShapeFields_taintWithPc_right pc r)
end

mutual
  theorem subShape_taintWithPc_mono {pc1 pc2 : Label} (hpc : pc1 ≤ pc2) :
      ∀ {s1 s2 : TShape}, SubShape s1 s2 → SubShape (taintWithPc pc1 s1) (taintWithPc pc2 s2)
    | _, _, .scalar h => .scalar (label_join_mono hpc h)
    | _, _, .tuple ha hb =>
        .tuple (subShape_taintWithPc_mono hpc ha) (subShape_taintWithPc_mono hpc hb)
    | _, _, .struct h => .struct (subShapeFields_taintWithPc_mono hpc h)
    | _, _, .array hl he =>
        .array (label_join_mono hpc hl) (subShape_taintWithPc_mono hpc he)
    | _, _, .map hd hk hv =>
        .map (label_join_mono hpc hd) (label_join_mono hpc hk) (subShape_taintWithPc_mono hpc hv)

  theorem subShapeFields_taintWithPc_mono {pc1 pc2 : Label} (hpc : pc1 ≤ pc2) :
      ∀ {f1 f2 : List (Nat × TShape)},
        SubShapeFields f1 f2 →
        SubShapeFields (taintWithPcFields pc1 f1) (taintWithPcFields pc2 f2)
    | _, _, .nil => .nil
    | _, _, .cons hs hr =>
        .cons (subShape_taintWithPc_mono hpc hs) (subShapeFields_taintWithPc_mono hpc hr)
end

mutual
  theorem anySecret_mono_of_subShape :
      ∀ {s1 s2 : TShape}, SubShape s1 s2 → anySecret s1 ≤ anySecret s2
    | _, _, .scalar h => h
    | _, _, .tuple ha hb =>
        label_join_mono (anySecret_mono_of_subShape ha) (anySecret_mono_of_subShape hb)
    | _, _, .struct h => anySecretFields_mono_of_subShapeFields h
    | _, _, .array hl he => label_join_mono hl (anySecret_mono_of_subShape he)
    | _, _, .map hd hk hv =>
        label_join_mono hd (label_join_mono hk (anySecret_mono_of_subShape hv))

  theorem anySecretFields_mono_of_subShapeFields :
      ∀ {f1 f2 : List (Nat × TShape)},
        SubShapeFields f1 f2 → anySecretFields f1 ≤ anySecretFields f2
    | _, _, .nil => trivial
    | _, _, .cons hs hr =>
        label_join_mono (anySecret_mono_of_subShape hs)
          (anySecretFields_mono_of_subShapeFields hr)
end

mutual
  theorem joinShape_sub_left :
      ∀ {s1 s2 s : TShape}, joinShape s1 s2 = some s → SubShape s1 s
    | s1, s2, s, h => by
        cases s1 <;> cases s2 <;> simp only [joinShape] at h <;> try cases h
        · exact .scalar (label_le_join_left _ _)
        · rename_i a1 b1 a2 b2
          cases ha : joinShape a1 a2 with
          | none => simp [ha] at h
          | some a =>
            cases hb : joinShape b1 b2 with
            | none => simp [ha, hb] at h
            | some b =>
              simp [ha, hb] at h; subst h
              exact .tuple (joinShape_sub_left ha) (joinShape_sub_left hb)
        · rename_i fs1 fs2
          cases hf : joinShapeFields fs1 fs2 with
          | none => simp [hf] at h
          | some fs =>
            simp [hf] at h; subst h
            exact .struct (joinShapeFields_sub_left hf)
        · rename_i l1 e1 l2 e2
          cases he : joinShape e1 e2 with
          | none => simp [he] at h
          | some e =>
            simp [he] at h; subst h
            exact .array (label_le_join_left l1 l2) (joinShape_sub_left he)
        · rename_i d1 k1 v1 d2 k2 v2
          cases hv : joinShape v1 v2 with
          | none => simp [hv] at h
          | some v =>
            simp [hv] at h; subst h
            exact .map (label_le_join_left d1 d2) (label_le_join_left k1 k2)
                       (joinShape_sub_left hv)

  theorem joinShapeFields_sub_left :
      ∀ {f1 f2 fs : List (Nat × TShape)},
        joinShapeFields f1 f2 = some fs → SubShapeFields f1 fs
    | [], [], _, h => by cases h; exact .nil
    | (k1, s1) :: r1, (k2, s2) :: r2, fs, h => by
        simp only [joinShapeFields] at h
        cases hkeq : (k1 == k2) with
        | false => simp [hkeq] at h
        | true =>
          simp only [hkeq, ↓reduceIte] at h
          cases hs : joinShape s1 s2 with
          | none => simp [hs] at h
          | some s =>
            cases hr : joinShapeFields r1 r2 with
            | none => simp [hs, hr] at h
            | some r =>
              simp [hs, hr] at h; subst h
              exact .cons (joinShape_sub_left hs) (joinShapeFields_sub_left hr)
    | [], _ :: _, _, h => by cases h
    | _ :: _, [], _, h => by cases h
end

mutual
  theorem joinShape_sub_right :
      ∀ {s1 s2 s : TShape}, joinShape s1 s2 = some s → SubShape s2 s
    | s1, s2, s, h => by
        cases s1 <;> cases s2 <;> simp only [joinShape] at h <;> try cases h
        · exact .scalar (label_le_join_right _ _)
        · rename_i a1 b1 a2 b2
          cases ha : joinShape a1 a2 with
          | none => simp [ha] at h
          | some a =>
            cases hb : joinShape b1 b2 with
            | none => simp [ha, hb] at h
            | some b =>
              simp [ha, hb] at h; subst h
              exact .tuple (joinShape_sub_right ha) (joinShape_sub_right hb)
        · rename_i fs1 fs2
          cases hf : joinShapeFields fs1 fs2 with
          | none => simp [hf] at h
          | some fs =>
            simp [hf] at h; subst h
            exact .struct (joinShapeFields_sub_right hf)
        · rename_i l1 e1 l2 e2
          cases he : joinShape e1 e2 with
          | none => simp [he] at h
          | some e =>
            simp [he] at h; subst h
            exact .array (label_le_join_right l1 l2) (joinShape_sub_right he)
        · rename_i d1 k1 v1 d2 k2 v2
          cases hv : joinShape v1 v2 with
          | none => simp [hv] at h
          | some v =>
            simp [hv] at h; subst h
            exact .map (label_le_join_right d1 d2) (label_le_join_right k1 k2)
                       (joinShape_sub_right hv)

  theorem joinShapeFields_sub_right :
      ∀ {f1 f2 fs : List (Nat × TShape)},
        joinShapeFields f1 f2 = some fs → SubShapeFields f2 fs
    | [], [], _, h => by cases h; exact .nil
    | (k1, s1) :: r1, (k2, s2) :: r2, fs, h => by
        simp only [joinShapeFields] at h
        cases hkeq : (k1 == k2) with
        | false => simp [hkeq] at h
        | true =>
          simp only [hkeq, ↓reduceIte] at h
          have hk : k2 = k1 := (beq_iff_eq.mp hkeq).symm
          subst hk
          cases hs : joinShape s1 s2 with
          | none => simp [hs] at h
          | some s =>
            cases hr : joinShapeFields r1 r2 with
            | none => simp [hs, hr] at h
            | some r =>
              simp [hs, hr] at h; subst h
              exact .cons (joinShape_sub_right hs) (joinShapeFields_sub_right hr)
    | [], _ :: _, _, h => by cases h
    | _ :: _, [], _, h => by cases h
end

/-! ## Section 3: Concrete Values, Structural Well-Shapedness & Per-Slot `LowEq` -/

/-- Concrete runtime values for scalars, tuples, structs, arrays, and maps. -/
inductive Val where
  | vInt    (n : Int)
  | vBool   (b : Bool)
  | vTuple  (a b : Val)
  | vStruct (fields : List (Nat × Val))
  | vArray  (elems : List Val)
  | vMap    (entries : List (Int × Val))
  deriving Repr

/-- Truthiness coercion for conditionals and loops. -/
def valTruthy : Val → Bool
  | .vBool b => b
  | .vInt n  => n != 0
  | _        => false

/-- Integer extraction for array indices and map keys. -/
def valAsInt : Val → Int
  | .vInt n  => n
  | .vBool b => if b then 1 else 0
  | _        => 0

/-- Safe list indexing returning `Option Val`. -/
def listGet? : List Val → Nat → Option Val
  | [], _          => none
  | x :: _, 0      => some x
  | _ :: xs, n + 1 => listGet? xs n

/-- Lookup a field value in a struct's field list. -/
def lookupField (fid : Nat) : List (Nat × Val) → Option Val
  | []             => none
  | (k, v) :: rest => if k == fid then some v else lookupField fid rest

/-- Functional update of a struct field by field ID. -/
def updateField (fid : Nat) (nv : Val) : List (Nat × Val) → List (Nat × Val)
  | []             => []
  | (k, v) :: rest =>
      if k == fid then (k, nv) :: rest
      else (k, v) :: updateField fid nv rest

/-- Lookup an entry by integer key in a map's association list. -/
def mapLookupEntry (k : Int) : List (Int × Val) → Option Val
  | []              => none
  | (k', v) :: rest => if k == k' then some v else mapLookupEntry k rest

/-- Functional insert/update of a map entry by integer key. -/
def mapInsertEntry (k : Int) (v : Val) : List (Int × Val) → List (Int × Val)
  | []               => [(k, v)]
  | (k', v') :: rest =>
      if k == k' then (k, v) :: rest
      else (k', v') :: mapInsertEntry k v rest

mutual
  /-- Deep structural boolean equality (`==`) across scalars, tuples, structs, arrays, and maps. -/
  def valBeq : Val → Val → Bool
    | .vInt a, .vInt b             => a == b
    | .vBool a, .vBool b           => a == b
    | .vTuple a1 b1, .vTuple a2 b2 => valBeq a1 a2 && valBeq b1 b2
    | .vStruct f1, .vStruct f2     => valBeqFields f1 f2
    | .vArray xs, .vArray ys       => valBeqList xs ys
    | .vMap m1, .vMap m2           => valBeqMap m1 m2
    | _, _                         => false

  def valBeqFields : List (Nat × Val) → List (Nat × Val) → Bool
    | [], [] => true
    | (k1, v1) :: r1, (k2, v2) :: r2 => k1 == k2 && valBeq v1 v2 && valBeqFields r1 r2
    | _, _ => false

  def valBeqList : List Val → List Val → Bool
    | [], []           => true
    | x :: xs, y :: ys => valBeq x y && valBeqList xs ys
    | _, _             => false

  def valBeqMap : List (Int × Val) → List (Int × Val) → Bool
    | [], [] => true
    | (k1, v1) :: r1, (k2, v2) :: r2 => k1 == k2 && valBeq v1 v2 && valBeqMap r1 r2
    | _, _ => false
end

mutual
  /-- Structural lexicographic `<` comparison across scalars, tuples, structs, arrays, and maps. -/
  def valLt : Val → Val → Bool
    | .vInt a, .vInt b             => decide (a < b)
    | .vBool a, .vBool b           => !a && b
    | .vTuple a1 b1, .vTuple a2 b2 => valLt a1 a2 || (valBeq a1 a2 && valLt b1 b2)
    | .vStruct f1, .vStruct f2     => valLtFields f1 f2
    | .vArray xs, .vArray ys       => valLtList xs ys
    | .vMap m1, .vMap m2           => valLtMap m1 m2
    | _, _                         => false

  def valLtFields : List (Nat × Val) → List (Nat × Val) → Bool
    | [], _ :: _ => true
    | (k1, v1) :: r1, (k2, v2) :: r2 =>
        decide (k1 < k2) ||
        (k1 == k2 && (valLt v1 v2 || (valBeq v1 v2 && valLtFields r1 r2)))
    | _, _ => false

  def valLtList : List Val → List Val → Bool
    | [], _ :: _       => true
    | x :: xs, y :: ys => valLt x y || (valBeq x y && valLtList xs ys)
    | _, _             => false

  def valLtMap : List (Int × Val) → List (Int × Val) → Bool
    | [], _ :: _ => true
    | (k1, v1) :: r1, (k2, v2) :: r2 =>
        decide (k1 < k2) ||
        (k1 == k2 && (valLt v1 v2 || (valBeq v1 v2 && valLtMap r1 r2)))
    | _, _ => false
end

/-- Structural `<=` comparison. -/
def valLe (v1 v2 : Val) : Bool := valLt v1 v2 || valBeq v1 v2

mutual
  /-- Structural well-shapedness: `v` has the runtime container structure described by `s`
      (independent of `.pub`/`.sec` taint labels). -/
  inductive HasShape : TShape → Val → Prop where
    | vInt (l : Label) (n : Int) : HasShape (.scalar l) (.vInt n)
    | vBool (l : Label) (b : Bool) : HasShape (.scalar l) (.vBool b)
    | tuple {a b : TShape} {va vb : Val} (ha : HasShape a va) (hb : HasShape b vb) :
        HasShape (.tuple a b) (.vTuple va vb)
    | struct {fs : List (Nat × TShape)} {vs : List (Nat × Val)} (h : HasShapeFields fs vs) :
        HasShape (.struct fs) (.vStruct vs)
    | array (l : Label) {elem : TShape} {xs : List Val} (h : HasShapeList elem xs) :
        HasShape (.array l elem) (.vArray xs)
    | map (d k : Label) {valS : TShape} {ms : List (Int × Val)} (h : HasShapeMap valS ms) :
        HasShape (.map d k valS) (.vMap ms)

  inductive HasShapeFields : List (Nat × TShape) → List (Nat × Val) → Prop where
    | nil : HasShapeFields [] []
    | cons {k : Nat} {s : TShape} {v : Val} {fs : List (Nat × TShape)} {vs : List (Nat × Val)}
        (hv : HasShape s v) (hr : HasShapeFields fs vs) :
        HasShapeFields ((k, s) :: fs) ((k, v) :: vs)

  inductive HasShapeList : TShape → List Val → Prop where
    | nil {elem : TShape} : HasShapeList elem []
    | cons {elem : TShape} {x : Val} {xs : List Val}
        (hx : HasShape elem x) (hr : HasShapeList elem xs) :
        HasShapeList elem (x :: xs)

  inductive HasShapeMap : TShape → List (Int × Val) → Prop where
    | nil {valS : TShape} : HasShapeMap valS []
    | cons {valS : TShape} (k : Int) {v : Val} {ms : List (Int × Val)}
        (hv : HasShape valS v) (hr : HasShapeMap valS ms) :
        HasShapeMap valS ((k, v) :: ms)
end

mutual
  /-- Canonical default value inhabiting any `TShape`. -/
  def defaultVal : TShape → Val
    | .scalar _   => .vInt 0
    | .tuple a b  => .vTuple (defaultVal a) (defaultVal b)
    | .struct fs  => .vStruct (defaultValFields fs)
    | .array _ _  => .vArray []
    | .map _ _ _  => .vMap []

  def defaultValFields : List (Nat × TShape) → List (Nat × Val)
    | []             => []
    | (fid, s) :: fs => (fid, defaultVal s) :: defaultValFields fs
end

mutual
  theorem defaultVal_hasShape : ∀ (s : TShape), HasShape s (defaultVal s)
    | .scalar l  => .vInt l 0
    | .tuple a b => .tuple (defaultVal_hasShape a) (defaultVal_hasShape b)
    | .struct fs => .struct (defaultValFields_hasShape fs)
    | .array l _ => .array l .nil
    | .map d k _ => .map d k .nil

  theorem defaultValFields_hasShape :
      ∀ (fs : List (Nat × TShape)), HasShapeFields fs (defaultValFields fs)
    | []          => .nil
    | (_, s) :: r => .cons (defaultVal_hasShape s) (defaultValFields_hasShape r)
end

mutual
  theorem hasShape_of_subShape :
      ∀ {s1 s2 : TShape} {v : Val}, SubShape s1 s2 → HasShape s1 v → HasShape s2 v
    | _, _, _, .scalar _, .vInt _ n => .vInt _ n
    | _, _, _, .scalar _, .vBool _ b => .vBool _ b
    | _, _, _, .tuple ha hb, .tuple hva hvb =>
        .tuple (hasShape_of_subShape ha hva) (hasShape_of_subShape hb hvb)
    | _, _, _, .struct hf, .struct hv => .struct (hasShapeFields_of_subShapeFields hf hv)
    | _, _, _, .array _ he, .array _ hv => .array _ (hasShapeList_of_subShape he hv)
    | _, _, _, .map _ _ hvs, .map _ _ hv => .map _ _ (hasShapeMap_of_subShape hvs hv)

  theorem hasShapeFields_of_subShapeFields :
      ∀ {f1 f2 : List (Nat × TShape)} {vs : List (Nat × Val)},
        SubShapeFields f1 f2 → HasShapeFields f1 vs → HasShapeFields f2 vs
    | _, _, _, .nil, .nil => .nil
    | _, _, _, .cons hs12 hr12, .cons hv1 hrv =>
        .cons (hasShape_of_subShape hs12 hv1) (hasShapeFields_of_subShapeFields hr12 hrv)

  theorem hasShapeList_of_subShape {e1 e2 : TShape} (he : SubShape e1 e2) :
      ∀ {xs : List Val}, HasShapeList e1 xs → HasShapeList e2 xs
    | _, .nil         => .nil
    | _, .cons hx hr  => .cons (hasShape_of_subShape he hx) (hasShapeList_of_subShape he hr)

  theorem hasShapeMap_of_subShape {v1 v2 : TShape} (hv : SubShape v1 v2) :
      ∀ {ms : List (Int × Val)}, HasShapeMap v1 ms → HasShapeMap v2 ms
    | _, .nil           => .nil
    | _, .cons k hx hr  => .cons k (hasShape_of_subShape hv hx) (hasShapeMap_of_subShape hv hr)
end

theorem hasShape_taintWithPc (pc : Label) {s : TShape} {v : Val} (hv : HasShape s v) :
    HasShape (taintWithPc pc s) v :=
  hasShape_of_subShape (subShape_taintWithPc_right pc s) hv

mutual
  /-- Per-field / per-slot observational low-equivalence (`LowEq s v1 v2`):
      two values agree on every `.pub` slot, field, array length/element, and map domain/key/value,
      while `.sec` slots are permitted to vary arbitrarily. -/
  inductive LowEq : TShape → Val → Val → Prop where
    | scalarPub (v : Val) : LowEq (.scalar .pub) v v
    | scalarSec (v1 v2 : Val) : LowEq (.scalar .sec) v1 v2
    | tuple {a b : TShape} {a1 b1 a2 b2 : Val}
        (ha : LowEq a a1 a2) (hb : LowEq b b1 b2) :
        LowEq (.tuple a b) (.vTuple a1 b1) (.vTuple a2 b2)
    | struct {fs : List (Nat × TShape)} {f1 f2 : List (Nat × Val)}
        (h : LowEqFields fs f1 f2) :
        LowEq (.struct fs) (.vStruct f1) (.vStruct f2)
    | arrayPub {elem : TShape} {xs ys : List Val} (h : LowEqList elem xs ys) :
        LowEq (.array .pub elem) (.vArray xs) (.vArray ys)
    | arraySec (elem : TShape) (xs ys : List Val) :
        LowEq (.array .sec elem) (.vArray xs) (.vArray ys)
    | mapPubPub {valS : TShape} {m1 m2 : List (Int × Val)} (h : LowEqMap valS m1 m2) :
        LowEq (.map .pub .pub valS) (.vMap m1) (.vMap m2)
    | mapPubSec (valS : TShape) (m1 m2 : List (Int × Val)) :
        LowEq (.map .pub .sec valS) (.vMap m1) (.vMap m2)
    | mapSec (k : Label) (valS : TShape) (m1 m2 : List (Int × Val)) :
        LowEq (.map .sec k valS) (.vMap m1) (.vMap m2)

  inductive LowEqFields : List (Nat × TShape) → List (Nat × Val) → List (Nat × Val) → Prop where
    | nil : LowEqFields [] [] []
    | cons {k : Nat} {s : TShape} {v1 v2 : Val}
        {fs : List (Nat × TShape)} {r1 r2 : List (Nat × Val)}
        (hv : LowEq s v1 v2) (hr : LowEqFields fs r1 r2) :
        LowEqFields ((k, s) :: fs) ((k, v1) :: r1) ((k, v2) :: r2)

  inductive LowEqList : TShape → List Val → List Val → Prop where
    | nil {elem : TShape} : LowEqList elem [] []
    | cons {elem : TShape} {x y : Val} {xs ys : List Val}
        (hxy : LowEq elem x y) (hr : LowEqList elem xs ys) :
        LowEqList elem (x :: xs) (y :: ys)

  inductive LowEqMap : TShape → List (Int × Val) → List (Int × Val) → Prop where
    | nil {valS : TShape} : LowEqMap valS [] []
    | cons {valS : TShape} (k : Int) {v1 v2 : Val} {r1 r2 : List (Int × Val)}
        (hv : LowEq valS v1 v2) (hr : LowEqMap valS r1 r2) :
        LowEqMap valS ((k, v1) :: r1) ((k, v2) :: r2)
end

mutual
  /-- Reflexivity of `LowEq` on well-shaped values. -/
  theorem lowEq_refl : ∀ {s : TShape} {v : Val}, HasShape s v → LowEq s v v
    | _, _, .vInt .pub n  => .scalarPub (.vInt n)
    | _, _, .vInt .sec n  => .scalarSec (.vInt n) (.vInt n)
    | _, _, .vBool .pub b => .scalarPub (.vBool b)
    | _, _, .vBool .sec b => .scalarSec (.vBool b) (.vBool b)
    | _, _, .tuple ha hb  => .tuple (lowEq_refl ha) (lowEq_refl hb)
    | _, _, .struct h     => .struct (lowEqFields_refl h)
    | _, _, .array .pub h => .arrayPub (lowEqList_refl h)
    | _, _, .array .sec _ => .arraySec _ _ _
    | _, _, .map .pub .pub h => .mapPubPub (lowEqMap_refl h)
    | _, _, .map .pub .sec _ => .mapPubSec _ _ _
    | _, _, .map .sec _ _    => .mapSec _ _ _ _

  theorem lowEqFields_refl :
      ∀ {fs : List (Nat × TShape)} {vs : List (Nat × Val)},
        HasShapeFields fs vs → LowEqFields fs vs vs
    | _, _, .nil        => .nil
    | _, _, .cons hv hr => .cons (lowEq_refl hv) (lowEqFields_refl hr)

  theorem lowEqList_refl {elem : TShape} :
      ∀ {xs : List Val}, HasShapeList elem xs → LowEqList elem xs xs
    | _, .nil        => .nil
    | _, .cons hx hr => .cons (lowEq_refl hx) (lowEqList_refl hr)

  theorem lowEqMap_refl {valS : TShape} :
      ∀ {ms : List (Int × Val)}, HasShapeMap valS ms → LowEqMap valS ms ms
    | _, .nil          => .nil
    | _, .cons k hv hr => .cons k (lowEq_refl hv) (lowEqMap_refl hr)
end

mutual
  /-- Monotonicity of `LowEq` under structural subtyping `SubShape`. -/
  theorem lowEq_mono : ∀ {s1 s2 : TShape} {v1 v2 : Val},
      SubShape s1 s2 → LowEq s1 v1 v2 → LowEq s2 v1 v2
    | _, _, _, _, .scalar (l2 := .pub) _, .scalarPub v  => .scalarPub v
    | _, _, _, _, .scalar (l2 := .sec) _, .scalarPub v  => .scalarSec v v
    | _, _, _, _, .scalar (l2 := .pub) h, .scalarSec _ _ => False.elim h
    | _, _, _, _, .scalar (l2 := .sec) _, .scalarSec v1 v2 => .scalarSec v1 v2
    | _, _, _, _, .tuple ha hb, .tuple hla hlb =>
        .tuple (lowEq_mono ha hla) (lowEq_mono hb hlb)
    | _, _, _, _, .struct hf, .struct hl => .struct (lowEqFields_mono hf hl)
    | _, _, _, _, .array (l2 := .pub) _ he, .arrayPub hl => .arrayPub (lowEqList_mono he hl)
    | _, _, _, _, .array (l2 := .sec) _ _, .arrayPub _ => .arraySec _ _ _
    | _, _, _, _, .array (l2 := .pub) hl _, .arraySec _ _ _ => False.elim hl
    | _, _, _, _, .array (l2 := .sec) _ _, .arraySec _ _ _ => .arraySec _ _ _
    | _, _, _, _, .map (d2 := .pub) (k2 := .pub) _ _ hv, .mapPubPub hl =>
        .mapPubPub (lowEqMap_mono hv hl)
    | _, _, _, _, .map (d2 := .pub) (k2 := .sec) _ _ _, .mapPubPub _ => .mapPubSec _ _ _
    | _, _, _, _, .map (d2 := .sec) _ _ _, .mapPubPub _ => .mapSec _ _ _ _
    | _, _, _, _, .map (d2 := .pub) (k2 := .pub) _ hk _, .mapPubSec _ _ _ => False.elim hk
    | _, _, _, _, .map (d2 := .pub) (k2 := .sec) _ _ _, .mapPubSec _ _ _ => .mapPubSec _ _ _
    | _, _, _, _, .map (d2 := .sec) _ _ _, .mapPubSec _ _ _ => .mapSec _ _ _ _
    | _, _, _, _, .map (d2 := .pub) hd _ _, .mapSec _ _ _ _ => False.elim hd
    | _, _, _, _, .map (d2 := .sec) _ _ _, .mapSec _ _ _ _ => .mapSec _ _ _ _

  theorem lowEqFields_mono :
      ∀ {f1 f2 : List (Nat × TShape)} {vs1 vs2 : List (Nat × Val)},
        SubShapeFields f1 f2 → LowEqFields f1 vs1 vs2 → LowEqFields f2 vs1 vs2
    | _, _, _, _, .nil, .nil => .nil
    | _, _, _, _, .cons hs12 hr12, .cons hlv hlr =>
        .cons (lowEq_mono hs12 hlv) (lowEqFields_mono hr12 hlr)

  theorem lowEqList_mono {e1 e2 : TShape} (he : SubShape e1 e2) :
      ∀ {xs ys : List Val}, LowEqList e1 xs ys → LowEqList e2 xs ys
    | _, _, .nil        => .nil
    | _, _, .cons h r   => .cons (lowEq_mono he h) (lowEqList_mono he r)

  theorem lowEqMap_mono {v1 v2 : TShape} (hv : SubShape v1 v2) :
      ∀ {m1 m2 : List (Int × Val)}, LowEqMap v1 m1 m2 → LowEqMap v2 m1 m2
    | _, _, .nil          => .nil
    | _, _, .cons k hl hr => .cons k (lowEq_mono hv hl) (lowEqMap_mono hv hr)
end

mutual
  /-- Any two values inhabiting `s` are automatically `LowEq` under `taintWithPc .sec s`. -/
  theorem lowEq_taintWithPc_sec :
      ∀ {s : TShape} {v1 v2 : Val},
        HasShape s v1 → HasShape s v2 → LowEq (taintWithPc .sec s) v1 v2
    | _, _, _, .vInt _ _, .vInt _ _   => .scalarSec _ _
    | _, _, _, .vInt _ _, .vBool _ _  => .scalarSec _ _
    | _, _, _, .vBool _ _, .vInt _ _  => .scalarSec _ _
    | _, _, _, .vBool _ _, .vBool _ _ => .scalarSec _ _
    | _, _, _, .tuple ha1 hb1, .tuple ha2 hb2 =>
        .tuple (lowEq_taintWithPc_sec ha1 ha2) (lowEq_taintWithPc_sec hb1 hb2)
    | _, _, _, .struct h1, .struct h2 => .struct (lowEqFields_taintWithPc_sec h1 h2)
    | _, _, _, .array _ _, .array _ _ => .arraySec _ _ _
    | _, _, _, .map _ _ _, .map _ _ _ => .mapSec _ _ _ _

  theorem lowEqFields_taintWithPc_sec :
      ∀ {fs : List (Nat × TShape)} {vs1 vs2 : List (Nat × Val)},
        HasShapeFields fs vs1 → HasShapeFields fs vs2 →
        LowEqFields (taintWithPcFields .sec fs) vs1 vs2
    | _, _, _, .nil, .nil => .nil
    | _, _, _, .cons hv1 hr1, .cons hv2 hr2 =>
        .cons (lowEq_taintWithPc_sec hv1 hv2) (lowEqFields_taintWithPc_sec hr1 hr2)
end

theorem lowEq_of_subShape_taintWithPc_sec {s t : TShape} {a b : Val}
    (hsub : SubShape (taintWithPc .sec s) t) (ha : HasShape t a) (hb : HasShape t b) :
    LowEq t a b := by
  rw [← taintWithPc_sec_eq_of_subShape hsub]
  exact lowEq_taintWithPc_sec ha hb

mutual
  /-- Exact concrete equality theorem: if `anySecret s = .pub`, then `LowEq s v1 v2` implies
      `v1 = v2` across arbitrarily nested tuples, structs, arrays, and maps. -/
  theorem lowEq_eq_of_anySecret_pub :
      ∀ {s : TShape} {v1 v2 : Val},
        anySecret s = .pub → LowEq s v1 v2 → v1 = v2
    | _, _, _, _, .scalarPub _ => rfl
    | _, _, _, hsec, .scalarSec _ _ => by cases hsec
    | _, _, _, hsec, .tuple ha hb => by
        simp only [anySecret] at hsec
        obtain ⟨hsa, hsb⟩ := label_join_eq_pub hsec
        rw [lowEq_eq_of_anySecret_pub hsa ha, lowEq_eq_of_anySecret_pub hsb hb]
    | _, _, _, hsec, .struct hl => by
        simp only [anySecret] at hsec
        rw [lowEqFields_eq_of_anySecret_pub hsec hl]
    | _, _, _, hsec, .arrayPub hl => by
        simp only [anySecret, Label.join] at hsec
        rw [lowEqList_eq_of_anySecret_pub hsec hl]
    | _, _, _, hsec, .arraySec _ _ _ => by simp [anySecret, Label.join] at hsec
    | _, _, _, hsec, .mapPubPub hl => by
        simp only [anySecret, Label.join] at hsec
        rw [lowEqMap_eq_of_anySecret_pub hsec hl]
    | _, _, _, hsec, .mapPubSec _ _ _ => by simp [anySecret, Label.join] at hsec
    | _, _, _, hsec, .mapSec _ _ _ _  => by simp [anySecret, Label.join] at hsec

  theorem lowEqFields_eq_of_anySecret_pub :
      ∀ {fs : List (Nat × TShape)} {f1 f2 : List (Nat × Val)},
        anySecretFields fs = .pub → LowEqFields fs f1 f2 → f1 = f2
    | _, _, _, _, .nil => rfl
    | _, _, _, hsec, .cons hlv hlr => by
        simp only [anySecretFields] at hsec
        obtain ⟨hs, hr⟩ := label_join_eq_pub hsec
        rw [lowEq_eq_of_anySecret_pub hs hlv, lowEqFields_eq_of_anySecret_pub hr hlr]

  theorem lowEqList_eq_of_anySecret_pub {elem : TShape} (hsec : anySecret elem = .pub) :
      ∀ {xs ys : List Val}, LowEqList elem xs ys → xs = ys
    | _, _, .nil => rfl
    | _, _, .cons hx hr => by
        rw [lowEq_eq_of_anySecret_pub hsec hx, lowEqList_eq_of_anySecret_pub hsec hr]

  theorem lowEqMap_eq_of_anySecret_pub {valS : TShape} (hsec : anySecret valS = .pub) :
      ∀ {m1 m2 : List (Int × Val)}, LowEqMap valS m1 m2 → m1 = m2
    | _, _, .nil => rfl
    | _, _, .cons _ hv hr => by
        rw [lowEq_eq_of_anySecret_pub hsec hv, lowEqMap_eq_of_anySecret_pub hsec hr]
end

mutual
  /-- Transitivity of `LowEq`. -/
  theorem lowEq_trans : ∀ {s : TShape} {v1 v2 v3 : Val},
      LowEq s v1 v2 → LowEq s v2 v3 → LowEq s v1 v3
    | _, _, _, _, .scalarPub _, .scalarPub v => .scalarPub v
    | _, _, _, _, .scalarSec v1 _, .scalarSec _ v3 => .scalarSec v1 v3
    | _, _, _, _, .tuple ha1 hb1, .tuple ha2 hb2 =>
        .tuple (lowEq_trans ha1 ha2) (lowEq_trans hb1 hb2)
    | _, _, _, _, .struct h1, .struct h2 => .struct (lowEqFields_trans h1 h2)
    | _, _, _, _, .arrayPub h1, .arrayPub h2 => .arrayPub (lowEqList_trans h1 h2)
    | _, _, _, _, .arraySec _ _ _, .arraySec _ _ _ => .arraySec _ _ _
    | _, _, _, _, .mapPubPub h1, .mapPubPub h2 => .mapPubPub (lowEqMap_trans h1 h2)
    | _, _, _, _, .mapPubSec _ _ _, .mapPubSec _ _ _ => .mapPubSec _ _ _
    | _, _, _, _, .mapSec _ _ _ _, .mapSec _ _ _ _ => .mapSec _ _ _ _

  theorem lowEqFields_trans :
      ∀ {fs : List (Nat × TShape)} {f1 f2 f3 : List (Nat × Val)},
        LowEqFields fs f1 f2 → LowEqFields fs f2 f3 → LowEqFields fs f1 f3
    | _, _, _, _, .nil, .nil => .nil
    | _, _, _, _, .cons hv1 hr1, .cons hv2 hr2 =>
        .cons (lowEq_trans hv1 hv2) (lowEqFields_trans hr1 hr2)

  theorem lowEqList_trans {elem : TShape} :
      ∀ {xs ys zs : List Val},
        LowEqList elem xs ys → LowEqList elem ys zs → LowEqList elem xs zs
    | _, _, _, .nil, .nil => .nil
    | _, _, _, .cons h1 r1, .cons h2 r2 => .cons (lowEq_trans h1 h2) (lowEqList_trans r1 r2)

  theorem lowEqMap_trans {valS : TShape} :
      ∀ {m1 m2 m3 : List (Int × Val)},
        LowEqMap valS m1 m2 → LowEqMap valS m2 m3 → LowEqMap valS m1 m3
    | _, _, _, .nil, .nil => .nil
    | _, _, _, .cons k hv1 hr1, .cons _ hv2 hr2 =>
        .cons k (lowEq_trans hv1 hv2) (lowEqMap_trans hr1 hr2)
end

mutual
  /-- Symmetry of `LowEq`. -/
  theorem lowEq_symm : ∀ {s : TShape} {v1 v2 : Val}, LowEq s v1 v2 → LowEq s v2 v1
    | _, _, _, .scalarPub v => .scalarPub v
    | _, _, _, .scalarSec v1 v2 => .scalarSec v2 v1
    | _, _, _, .tuple ha hb => .tuple (lowEq_symm ha) (lowEq_symm hb)
    | _, _, _, .struct h => .struct (lowEqFields_symm h)
    | _, _, _, .arrayPub h => .arrayPub (lowEqList_symm h)
    | _, _, _, .arraySec _ _ _ => .arraySec _ _ _
    | _, _, _, .mapPubPub h => .mapPubPub (lowEqMap_symm h)
    | _, _, _, .mapPubSec _ _ _ => .mapPubSec _ _ _
    | _, _, _, .mapSec _ _ _ _ => .mapSec _ _ _ _

  theorem lowEqFields_symm :
      ∀ {fs : List (Nat × TShape)} {f1 f2 : List (Nat × Val)},
        LowEqFields fs f1 f2 → LowEqFields fs f2 f1
    | _, _, _, .nil => .nil
    | _, _, _, .cons hv hr => .cons (lowEq_symm hv) (lowEqFields_symm hr)

  theorem lowEqList_symm {elem : TShape} :
      ∀ {xs ys : List Val}, LowEqList elem xs ys → LowEqList elem ys xs
    | _, _, .nil       => .nil
    | _, _, .cons h r  => .cons (lowEq_symm h) (lowEqList_symm r)

  theorem lowEqMap_symm {valS : TShape} :
      ∀ {m1 m2 : List (Int × Val)}, LowEqMap valS m1 m2 → LowEqMap valS m2 m1
    | _, _, .nil         => .nil
    | _, _, .cons k hv hr => .cons k (lowEq_symm hv) (lowEqMap_symm hr)
end

/-! ### Container Operation Lemmas (Struct, Array, Map) -/

theorem lookupField_hasShape {fid : Nat} {fShape : TShape} :
    ∀ {fs : List (Nat × TShape)} {vs : List (Nat × Val)},
      HasShapeFields fs vs → lookupShape fid fs = some fShape →
      ∃ v, lookupField fid vs = some v ∧ HasShape fShape v
  | _, _, .nil, h => by cases h
  | (k, _) :: _, (_, v) :: _, .cons hv hr, hlu => by
      simp only [lookupShape] at hlu
      simp only [lookupField]
      cases heq : (k == fid) with
      | true =>
        simp [heq] at hlu; subst hlu
        exact ⟨v, rfl, hv⟩
      | false =>
        simp [heq] at hlu
        exact lookupField_hasShape hr hlu

theorem lookupField_lowEq {fid : Nat} {fShape : TShape} :
    ∀ {fs : List (Nat × TShape)} {vs1 vs2 : List (Nat × Val)},
      LowEqFields fs vs1 vs2 → lookupShape fid fs = some fShape →
      ∃ v1 v2, lookupField fid vs1 = some v1 ∧ lookupField fid vs2 = some v2 ∧
               LowEq fShape v1 v2
  | _, _, _, .nil, h => by cases h
  | (k, _) :: _, (_, v1) :: _, (_, v2) :: _, .cons hlv hlr, hlu => by
      simp only [lookupShape] at hlu
      simp only [lookupField]
      cases heq : (k == fid) with
      | true =>
        simp [heq] at hlu; subst hlu
        exact ⟨v1, v2, rfl, rfl, hlv⟩
      | false =>
        simp [heq] at hlu
        exact lookupField_lowEq hlr hlu

theorem updateField_hasShape {fid : Nat} {fShape : TShape} {nv : Val} (hnv : HasShape fShape nv) :
    ∀ {fs : List (Nat × TShape)} {vs : List (Nat × Val)},
      HasShapeFields fs vs → lookupShape fid fs = some fShape →
      HasShapeFields fs (updateField fid nv vs)
  | _, _, .nil, h => by cases h
  | (k, _) :: _, (_, _) :: _, .cons hv hr, hlu => by
      simp only [lookupShape] at hlu
      simp only [updateField]
      cases heq : (k == fid) with
      | true =>
        simp [heq] at hlu; subst hlu
        exact .cons hnv hr
      | false =>
        simp [heq] at hlu
        exact .cons hv (updateField_hasShape hnv hr hlu)

theorem updateField_lowEq {fid : Nat} {fShape : TShape} {nv1 nv2 : Val}
    (hnv : LowEq fShape nv1 nv2) :
    ∀ {fs : List (Nat × TShape)} {vs1 vs2 : List (Nat × Val)},
      LowEqFields fs vs1 vs2 → lookupShape fid fs = some fShape →
      LowEqFields fs (updateField fid nv1 vs1) (updateField fid nv2 vs2)
  | _, _, _, .nil, h => by cases h
  | (k, _) :: _, (_, _) :: _, (_, _) :: _, .cons hlv hlr, hlu => by
      simp only [lookupShape] at hlu
      simp only [updateField]
      cases heq : (k == fid) with
      | true =>
        simp [heq] at hlu; subst hlu
        exact .cons hnv hlr
      | false =>
        simp [heq] at hlu
        exact .cons hlv (updateField_lowEq hnv hlr hlu)

theorem hasShapeList_append {elem : TShape} :
    ∀ {xs ys : List Val},
      HasShapeList elem xs → HasShapeList elem ys → HasShapeList elem (xs ++ ys)
  | _, _, .nil, hys        => hys
  | _, _, .cons hx hr, hys => .cons hx (hasShapeList_append hr hys)

theorem lowEqList_append {elem : TShape} :
    ∀ {xs1 ys1 xs2 ys2 : List Val},
      LowEqList elem xs1 ys1 → LowEqList elem xs2 ys2 →
      LowEqList elem (xs1 ++ xs2) (ys1 ++ ys2)
  | _, _, _, _, .nil, h2        => h2
  | _, _, _, _, .cons hx hr, h2 => .cons hx (lowEqList_append hr h2)

theorem lowEqList_length {elem : TShape} :
    ∀ {xs ys : List Val}, LowEqList elem xs ys → xs.length = ys.length
  | _, _, .nil       => rfl
  | _, _, .cons _ r  => congrArg Nat.succ (lowEqList_length r)

theorem listGet?_hasShape {elem : TShape} :
    ∀ {xs : List Val} {i : Nat} {v : Val},
      HasShapeList elem xs → listGet? xs i = some v → HasShape elem v
  | _, _, _, .nil, h => by cases h
  | _, 0, _, .cons hx _, h => by cases h; exact hx
  | _, _ + 1, _, .cons _ hr, h => listGet?_hasShape hr h

theorem listGet?_lowEq {elem : TShape} :
    ∀ {xs ys : List Val} (i : Nat),
      LowEqList elem xs ys →
      (listGet? xs i = none ∧ listGet? ys i = none) ∨
      (∃ v1 v2, listGet? xs i = some v1 ∧ listGet? ys i = some v2 ∧ LowEq elem v1 v2)
  | _, _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, 0, .cons hxy _ => Or.inr ⟨_, _, rfl, rfl, hxy⟩
  | _, _, n + 1, .cons _ hr => listGet?_lowEq n hr

theorem mapInsertEntry_hasShape {valS : TShape} {k : Int} {v : Val} (hv : HasShape valS v) :
    ∀ {ms : List (Int × Val)}, HasShapeMap valS ms → HasShapeMap valS (mapInsertEntry k v ms)
  | _, .nil => .cons k hv .nil
  | _, .cons k' hv' hr => by
      simp only [mapInsertEntry]
      cases (k == k') with
      | true  => exact .cons k hv hr
      | false => exact .cons k' hv' (mapInsertEntry_hasShape hv hr)

theorem mapInsertEntry_lowEq {valS : TShape} {k : Int} {v1 v2 : Val} (hv : LowEq valS v1 v2) :
    ∀ {m1 m2 : List (Int × Val)},
      LowEqMap valS m1 m2 → LowEqMap valS (mapInsertEntry k v1 m1) (mapInsertEntry k v2 m2)
  | _, _, .nil => .cons k hv .nil
  | _, _, .cons k1 hu hr => by
      simp only [mapInsertEntry]
      cases (k == k1) with
      | true  => exact .cons k hv hr
      | false => exact .cons k1 hu (mapInsertEntry_lowEq hv hr)

theorem mapLookupEntry_hasShape {valS : TShape} {k : Int} :
    ∀ {ms : List (Int × Val)} {v : Val},
      HasShapeMap valS ms → mapLookupEntry k ms = some v → HasShape valS v
  | _, _, .nil, h => by cases h
  | _, _, .cons k' hv' hr, hlu => by
      simp only [mapLookupEntry] at hlu
      cases heq : (k == k') with
      | true  => simp [heq] at hlu; subst hlu; exact hv'
      | false => simp [heq] at hlu; exact mapLookupEntry_hasShape hr hlu

theorem mapLookupEntry_lowEq {valS : TShape} (k : Int) :
    ∀ {m1 m2 : List (Int × Val)},
      LowEqMap valS m1 m2 →
      (mapLookupEntry k m1 = none ∧ mapLookupEntry k m2 = none) ∨
      (∃ v1 v2, mapLookupEntry k m1 = some v1 ∧ mapLookupEntry k m2 = some v2 ∧ LowEq valS v1 v2)
  | _, _, .nil => Or.inl ⟨rfl, rfl⟩
  | _, _, .cons k1 hv hr => by
      simp only [mapLookupEntry]
      cases (k == k1) with
      | true  => exact Or.inr ⟨_, _, rfl, rfl, hv⟩
      | false => exact mapLookupEntry_lowEq k hr

theorem lowEqMap_length {valS : TShape} :
    ∀ {m1 m2 : List (Int × Val)}, LowEqMap valS m1 m2 → m1.length = m2.length
  | _, _, .nil           => rfl
  | _, _, .cons _ _ hr   => congrArg Nat.succ (lowEqMap_length hr)

/-! ## Section 4: Expressions, Statements, Interprocedural Functions & Semantics -/

abbrev VarId := Nat
abbrev FnId  := Nat
abbrev Env   := VarId → Val
abbrev ShapeEnv := VarId → TShape
abbrev ObsTrace := List Val

/-- Update a single variable binding in a runtime environment. -/
def updateEnv (ρ : Env) (x : VarId) (v : Val) : Env :=
  fun y => if y = x then v else ρ y

/-- All variables in `ρ` inhabit their declared shapes in `Γ`. -/
def EnvHasShape (Γ : ShapeEnv) (ρ : Env) : Prop :=
  ∀ x, HasShape (Γ x) (ρ x)

/-- Two runtime environments agree on every `.pub` slot declared in `Γ`. -/
def EnvLowEq (Γ : ShapeEnv) (ρ1 ρ2 : Env) : Prop :=
  ∀ x, LowEq (Γ x) (ρ1 x) (ρ2 x)

/-- Compound language expressions covering scalars, tuples, structs, arrays, maps,
    structural `==`/`!=`, ordering `<`/`<=`, and conditional expressions. -/
inductive Expr where
  | litInt    (n : Int)
  | litBool   (b : Bool)
  | var       (x : VarId)
  | add       (e1 e2 : Expr)
  | mkTuple   (e0 e1 : Expr)
  | fst       (e : Expr)
  | snd       (e : Expr)
  | mkStruct  (fields : List (Nat × Expr))
  | structGet (e : Expr) (fid : Nat)
  | structSet (e : Expr) (fid : Nat) (val : Expr)
  | mkArray   (elems : List Expr)
  | arrayGet  (arr idx default : Expr)
  | arrayPush (arr val : Expr)
  | arrayLen  (arr : Expr)
  | mapEmpty
  | mapInsert (m key val : Expr)
  | mapLookup (m key default : Expr)
  | mapHasKey (m key : Expr)
  | mapLen    (m : Expr)
  | eq        (e1 e2 : Expr)
  | neq       (e1 e2 : Expr)
  | lt        (e1 e2 : Expr)
  | le        (e1 e2 : Expr)
  | ifExpr    (cond eThen eElse : Expr)
  deriving Repr

/-- Imperative statements with control-flow branches, pattern matching, loops,
    public output emission, and interprocedural calls. -/
inductive Stmt where
  | skip
  | seq        (s1 s2 : Stmt)
  | assign     (x : VarId) (e : Expr)
  | ifStmt     (cond : Expr) (sThen sElse : Stmt)
  | matchTuple (scrut : Expr) (x0 x1 : VarId) (body : Stmt)
  | whileStmt  (fuel : Nat) (cond : Expr) (body : Stmt)
  | forArray   (x : VarId) (arr : Expr) (body : Stmt)
  | emitPublic (e : Expr)
  | callStmt   (dst : VarId) (fn : FnId) (arg : Expr)
  deriving Repr

/-- Concrete function definition for interprocedural calls. -/
structure FnDef where
  paramVar : VarId
  body     : Stmt
  retExpr  : Expr
  deriving Repr

/-- Function table mapping function IDs to concrete definitions. -/
abbrev FnTable := FnId → FnDef

/-- Function signature in the static taint environment `Φ`:
    parameter shape, minimum caller PC taint `pcIn`, return shape, and local variable shapes. -/
structure FnSig where
  paramShape : TShape
  pcIn       : Label
  retShape   : TShape
  localEnv   : ShapeEnv

abbrev FnSigTable := FnId → FnSig

mutual
  /-- Total executable evaluator for expressions. -/
  def evalExpr (ρ : Env) : Expr → Val
    | .litInt n  => .vInt n
    | .litBool b => .vBool b
    | .var x     => ρ x
    | .add e1 e2 => .vInt (valAsInt (evalExpr ρ e1) + valAsInt (evalExpr ρ e2))
    | .mkTuple e0 e1 => .vTuple (evalExpr ρ e0) (evalExpr ρ e1)
    | .fst e =>
        match evalExpr ρ e with
        | .vTuple a _ => a
        | _           => .vInt 0
    | .snd e =>
        match evalExpr ρ e with
        | .vTuple _ b => b
        | _           => .vInt 0
    | .mkStruct fs => .vStruct (evalStructFields ρ fs)
    | .structGet e fid =>
        match evalExpr ρ e with
        | .vStruct vs => (lookupField fid vs).getD (.vInt 0)
        | _           => .vInt 0
    | .structSet e fid v =>
        match evalExpr ρ e with
        | .vStruct vs => .vStruct (updateField fid (evalExpr ρ v) vs)
        | other       => other
    | .mkArray es => .vArray (evalExprList ρ es)
    | .arrayGet arr idx dflt =>
        let d := evalExpr ρ dflt
        match evalExpr ρ arr with
        | .vArray xs =>
            let i := valAsInt (evalExpr ρ idx)
            if i < 0 then d else (listGet? xs i.toNat).getD d
        | _ => d
    | .arrayPush arr val =>
        match evalExpr ρ arr with
        | .vArray xs => .vArray (xs ++ [evalExpr ρ val])
        | other      => other
    | .arrayLen arr =>
        match evalExpr ρ arr with
        | .vArray xs => .vInt (Int.ofNat xs.length)
        | _          => .vInt 0
    | .mapEmpty => .vMap []
    | .mapInsert m k v =>
        match evalExpr ρ m with
        | .vMap ms => .vMap (mapInsertEntry (valAsInt (evalExpr ρ k)) (evalExpr ρ v) ms)
        | other    => other
    | .mapLookup m k dflt =>
        let d := evalExpr ρ dflt
        match evalExpr ρ m with
        | .vMap ms => (mapLookupEntry (valAsInt (evalExpr ρ k)) ms).getD d
        | _        => d
    | .mapHasKey m k =>
        match evalExpr ρ m with
        | .vMap ms => .vBool ((mapLookupEntry (valAsInt (evalExpr ρ k)) ms).isSome)
        | _        => .vBool false
    | .mapLen m =>
        match evalExpr ρ m with
        | .vMap ms => .vInt (Int.ofNat ms.length)
        | _        => .vInt 0
    | .eq e1 e2  => .vBool (valBeq (evalExpr ρ e1) (evalExpr ρ e2))
    | .neq e1 e2 => .vBool (!(valBeq (evalExpr ρ e1) (evalExpr ρ e2)))
    | .lt e1 e2  => .vBool (valLt (evalExpr ρ e1) (evalExpr ρ e2))
    | .le e1 e2  => .vBool (valLe (evalExpr ρ e1) (evalExpr ρ e2))
    | .ifExpr c t f =>
        if valTruthy (evalExpr ρ c) then evalExpr ρ t else evalExpr ρ f

  def evalStructFields (ρ : Env) : List (Nat × Expr) → List (Nat × Val)
    | []             => []
    | (fid, e) :: rs => (fid, evalExpr ρ e) :: evalStructFields ρ rs

  def evalExprList (ρ : Env) : List Expr → List Val
    | []      => []
    | e :: es => evalExpr ρ e :: evalExprList ρ es
end

/-- Initialize a callee's local environment with canonical defaults for locals and `argVal`
    at `paramVar`. -/
def initCalleeEnv (sig : FnSig) (paramVar : VarId) (argVal : Val) : Env :=
  updateEnv (fun x => defaultVal (sig.localEnv x)) paramVar argVal

/-- Total executable evaluator for statements with call-depth fuel `depth`.
    Returns `(postEnv, publicOutputTrace)`. -/
def evalStmt (Φ : FnSigTable) (ft : FnTable) : Nat → Env → Stmt → Env × ObsTrace
  | _, ρ, .skip => (ρ, [])
  | depth, ρ, .seq s1 s2 =>
      let (ρ1, o1) := evalStmt Φ ft depth ρ s1
      let (ρ2, o2) := evalStmt Φ ft depth ρ1 s2
      (ρ2, o1 ++ o2)
  | _, ρ, .assign x e => (updateEnv ρ x (evalExpr ρ e), [])
  | depth, ρ, .ifStmt cond sThen sElse =>
      if valTruthy (evalExpr ρ cond) then evalStmt Φ ft depth ρ sThen
      else evalStmt Φ ft depth ρ sElse
  | depth, ρ, .matchTuple scrut x0 x1 body =>
      match evalExpr ρ scrut with
      | .vTuple v0 v1 =>
          let ρ' := updateEnv (updateEnv ρ x0 v0) x1 v1
          evalStmt Φ ft depth ρ' body
      | _ => (ρ, [])
  | _, ρ, .whileStmt 0 _ _ => (ρ, [])
  | depth, ρ, .whileStmt (fuel + 1) cond body =>
      if valTruthy (evalExpr ρ cond) then
        let (ρ1, o1) := evalStmt Φ ft depth ρ body
        let (ρ2, o2) := evalStmt Φ ft depth ρ1 (.whileStmt fuel cond body)
        (ρ2, o1 ++ o2)
      else (ρ, [])
  | depth, ρ, .forArray x arr body =>
      match evalExpr ρ arr with
      | .vArray xs => evalForElems Φ ft depth x body ρ xs
      | _          => (ρ, [])
  | _, ρ, .emitPublic e => (ρ, [evalExpr ρ e])
  | 0, ρ, .callStmt _ _ _ => (ρ, [])
  | depth + 1, ρ, .callStmt dst fnId arg =>
      let fdef := ft fnId
      let sig  := Φ fnId
      let argV := evalExpr ρ arg
      let calleeEnv0 := initCalleeEnv sig fdef.paramVar argV
      let (calleeEnv1, oCallee) := evalStmt Φ ft depth calleeEnv0 fdef.body
      let retV := evalExpr calleeEnv1 fdef.retExpr
      (updateEnv ρ dst retV, oCallee)
where
  evalForElems (Φ : FnSigTable) (ft : FnTable) (depth : Nat) (x : VarId) (body : Stmt) :
      Env → List Val → Env × ObsTrace
    | ρ, [] => (ρ, [])
    | ρ, v :: vs =>
        let ρ0 := updateEnv ρ x v
        let (ρ1, o1) := evalStmt Φ ft depth ρ0 body
        let (ρ2, o2) := evalForElems Φ ft depth x body ρ1 vs
        (ρ2, o1 ++ o2)

/-! ## Section 5: Static `#secret` Taint Type System (S80) -/

mutual
  /-- Static expression typing judgment `HasExprType Γ e s` enforcing S80 taint closure across
      scalars, tuples, structs, arrays, maps, `==`/`!=`, `<`/`<=`, and `ifExpr`. -/
  inductive HasExprType (Γ : ShapeEnv) : Expr → TShape → Prop where
    | litInt (n : Int) : HasExprType Γ (.litInt n) (.scalar .pub)
    | litBool (b : Bool) : HasExprType Γ (.litBool b) (.scalar .pub)
    | var (x : VarId) : HasExprType Γ (.var x) (Γ x)
    | add {e1 e2 : Expr} {l1 l2 : Label}
        (h1 : HasExprType Γ e1 (.scalar l1))
        (h2 : HasExprType Γ e2 (.scalar l2)) :
        HasExprType Γ (.add e1 e2) (.scalar (l1.join l2))
    | mkTuple {e0 e1 : Expr} {s0 s1 : TShape}
        (h0 : HasExprType Γ e0 s0)
        (h1 : HasExprType Γ e1 s1) :
        HasExprType Γ (.mkTuple e0 e1) (.tuple s0 s1)
    | fst {e : Expr} {s0 s1 : TShape}
        (h : HasExprType Γ e (.tuple s0 s1)) :
        HasExprType Γ (.fst e) s0
    | snd {e : Expr} {s0 s1 : TShape}
        (h : HasExprType Γ e (.tuple s0 s1)) :
        HasExprType Γ (.snd e) s1
    | mkStruct {es : List (Nat × Expr)} {fs : List (Nat × TShape)}
        (h : HasStructFieldTypes Γ es fs) :
        HasExprType Γ (.mkStruct es) (.struct fs)
    | structGet {e : Expr} {fs : List (Nat × TShape)} {fid : Nat} {fShape : TShape}
        (he : HasExprType Γ e (.struct fs))
        (hlu : lookupShape fid fs = some fShape) :
        HasExprType Γ (.structGet e fid) fShape
    | structSet {e v : Expr} {fs : List (Nat × TShape)} {fid : Nat} {fShape vShape : TShape}
        (he : HasExprType Γ e (.struct fs))
        (hlu : lookupShape fid fs = some fShape)
        (hv : HasExprType Γ v vShape)
        (hsub : SubShape vShape fShape) :
        HasExprType Γ (.structSet e fid v) (.struct fs)
    | mkArray {es : List Expr} {elem : TShape}
        (h : HasArrayElemTypes Γ es elem) :
        HasExprType Γ (.mkArray es) (.array .pub elem)
    | arrayGet {arr idx dflt : Expr} {lenLbl idxLbl : Label} {elem dShape : TShape}
        (ha : HasExprType Γ arr (.array lenLbl elem))
        (hi : HasExprType Γ idx (.scalar idxLbl))
        (hd : HasExprType Γ dflt dShape)
        (hsub : SubShape dShape elem) :
        HasExprType Γ (.arrayGet arr idx dflt) (taintWithPc (lenLbl.join idxLbl) elem)
    | arrayPush {arr val : Expr} {lenLbl : Label} {elem vShape : TShape}
        (ha : HasExprType Γ arr (.array lenLbl elem))
        (hv : HasExprType Γ val vShape)
        (hsub : SubShape vShape elem) :
        HasExprType Γ (.arrayPush arr val) (.array lenLbl elem)
    | arrayLen {arr : Expr} {lenLbl : Label} {elem : TShape}
        (ha : HasExprType Γ arr (.array lenLbl elem)) :
        HasExprType Γ (.arrayLen arr) (.scalar lenLbl)
    | mapEmpty (valS : TShape) :
        HasExprType Γ .mapEmpty (.map .pub .pub valS)
    | mapInsert {m k v : Expr} {d kL kl : Label} {valS vS : TShape}
        (hm : HasExprType Γ m (.map d kL valS))
        (hk : HasExprType Γ k (.scalar kl))
        (hv : HasExprType Γ v vS)
        (hsub : SubShape vS valS) :
        HasExprType Γ (.mapInsert m k v) (.map (d.join kl) (kL.join kl) (taintWithPc kl valS))
    | mapLookup {m k dflt : Expr} {d kL kl : Label} {valS dS : TShape}
        (hm : HasExprType Γ m (.map d kL valS))
        (hk : HasExprType Γ k (.scalar kl))
        (hd : HasExprType Γ dflt dS)
        (hsub : SubShape dS valS) :
        HasExprType Γ (.mapLookup m k dflt) (taintWithPc (d.join (kL.join kl)) valS)
    | mapHasKey {m k : Expr} {d kL kl : Label} {valS : TShape}
        (hm : HasExprType Γ m (.map d kL valS))
        (hk : HasExprType Γ k (.scalar kl)) :
        HasExprType Γ (.mapHasKey m k) (.scalar (d.join (kL.join kl)))
    | mapLen {m : Expr} {d kL : Label} {valS : TShape}
        (hm : HasExprType Γ m (.map d kL valS)) :
        HasExprType Γ (.mapLen m) (.scalar (d.join kL))
    | eq {e1 e2 : Expr} {s1 s2 : TShape}
        (h1 : HasExprType Γ e1 s1)
        (h2 : HasExprType Γ e2 s2) :
        HasExprType Γ (.eq e1 e2) (.scalar ((anySecret s1).join (anySecret s2)))
    | neq {e1 e2 : Expr} {s1 s2 : TShape}
        (h1 : HasExprType Γ e1 s1)
        (h2 : HasExprType Γ e2 s2) :
        HasExprType Γ (.neq e1 e2) (.scalar ((anySecret s1).join (anySecret s2)))
    | lt {e1 e2 : Expr} {s1 s2 : TShape}
        (h1 : HasExprType Γ e1 s1)
        (h2 : HasExprType Γ e2 s2) :
        HasExprType Γ (.lt e1 e2) (.scalar ((anySecret s1).join (anySecret s2)))
    | le {e1 e2 : Expr} {s1 s2 : TShape}
        (h1 : HasExprType Γ e1 s1)
        (h2 : HasExprType Γ e2 s2) :
        HasExprType Γ (.le e1 e2) (.scalar ((anySecret s1).join (anySecret s2)))
    | ifExpr {c t f : Expr} {cLbl : Label} {sT sF sJ : TShape}
        (hc : HasExprType Γ c (.scalar cLbl))
        (ht : HasExprType Γ t sT)
        (hf : HasExprType Γ f sF)
        (hj : joinShape sT sF = some sJ) :
        HasExprType Γ (.ifExpr c t f) (taintWithPc cLbl sJ)

  inductive HasStructFieldTypes (Γ : ShapeEnv) :
      List (Nat × Expr) → List (Nat × TShape) → Prop where
    | nil : HasStructFieldTypes Γ [] []
    | cons {fid : Nat} {e : Expr} {s : TShape}
        {es : List (Nat × Expr)} {fs : List (Nat × TShape)}
        (he : HasExprType Γ e s)
        (hr : HasStructFieldTypes Γ es fs) :
        HasStructFieldTypes Γ ((fid, e) :: es) ((fid, s) :: fs)

  inductive HasArrayElemTypes (Γ : ShapeEnv) : List Expr → TShape → Prop where
    | nil (elem : TShape) : HasArrayElemTypes Γ [] elem
    | cons {e : Expr} {es : List Expr} {s elem : TShape}
        (he : HasExprType Γ e s)
        (hsub : SubShape s elem)
        (hr : HasArrayElemTypes Γ es elem) :
        HasArrayElemTypes Γ (e :: es) elem
end

/-- Static statement typing judgment `HasStmtType Φ Γ pc s` enforcing PC taint propagation,
    no implicit leaks, and contravariant/covariant interprocedural call subtyping. -/
inductive HasStmtType (Φ : FnSigTable) (Γ : ShapeEnv) : Label → Stmt → Prop where
  | skip (pc : Label) : HasStmtType Φ Γ pc .skip
  | seq {pc : Label} {s1 s2 : Stmt}
      (h1 : HasStmtType Φ Γ pc s1)
      (h2 : HasStmtType Φ Γ pc s2) :
      HasStmtType Φ Γ pc (.seq s1 s2)
  | assign {pc : Label} {x : VarId} {e : Expr} {s : TShape}
      (he : HasExprType Γ e s)
      (hsub : SubShape (taintWithPc pc s) (Γ x)) :
      HasStmtType Φ Γ pc (.assign x e)
  | ifStmt {pc cLbl : Label} {cond : Expr} {sThen sElse : Stmt}
      (hc : HasExprType Γ cond (.scalar cLbl))
      (ht : HasStmtType Φ Γ (pc.join cLbl) sThen)
      (hf : HasStmtType Φ Γ (pc.join cLbl) sElse) :
      HasStmtType Φ Γ pc (.ifStmt cond sThen sElse)
  | matchTuple {pc : Label} {scrut : Expr} {s0 s1 : TShape} {x0 x1 : VarId} {body : Stmt}
      (hs : HasExprType Γ scrut (.tuple s0 s1))
      (hsub0 : SubShape (taintWithPc pc s0) (Γ x0))
      (hsub1 : SubShape (taintWithPc pc s1) (Γ x1))
      (hb : HasStmtType Φ Γ pc body) :
      HasStmtType Φ Γ pc (.matchTuple scrut x0 x1 body)
  | whileStmt {pc cLbl : Label} {fuel : Nat} {cond : Expr} {body : Stmt}
      (hc : HasExprType Γ cond (.scalar cLbl))
      (hb : HasStmtType Φ Γ (pc.join cLbl) body) :
      HasStmtType Φ Γ pc (.whileStmt fuel cond body)
  | forArray {pc lenLbl : Label} {x : VarId} {arr : Expr} {elem : TShape} {body : Stmt}
      (ha : HasExprType Γ arr (.array lenLbl elem))
      (hsub : SubShape (taintWithPc (pc.join lenLbl) elem) (Γ x))
      (hb : HasStmtType Φ Γ (pc.join lenLbl) body) :
      HasStmtType Φ Γ pc (.forArray x arr body)
  | emitPublic {e : Expr} {s : TShape}
      (he : HasExprType Γ e s)
      (hpub : anySecret s = .pub) :
      HasStmtType Φ Γ .pub (.emitPublic e)
  | callStmt {pc : Label} {dst : VarId} {fnId : FnId} {arg : Expr} {argShape : TShape}
      (harg : HasExprType Γ arg argShape)
      (hparam : SubShape argShape (Φ fnId).paramShape)
      (hpc : pc ≤ (Φ fnId).pcIn)
      (hret : SubShape (taintWithPc pc (Φ fnId).retShape) (Γ dst)) :
      HasStmtType Φ Γ pc (.callStmt dst fnId arg)

/-- A concrete function definition satisfies its signature in `Φ`. -/
structure WellTypedFn (Φ : FnSigTable) (fdef : FnDef) (sig : FnSig) : Prop where
  paramMatch : sig.localEnv fdef.paramVar = sig.paramShape
  bodyTyped  : HasStmtType Φ sig.localEnv sig.pcIn fdef.body
  retTyped   : HasExprType sig.localEnv fdef.retExpr sig.retShape

/-- Every function in `ft` satisfies its declared signature in `Φ`. -/
def WellTypedProgram (Φ : FnSigTable) (ft : FnTable) : Prop :=
  ∀ fnId, WellTypedFn Φ (ft fnId) (Φ fnId)

/-! ## Section 6: Soundness & End-to-End Noninterference Theorems -/

theorem updateEnv_hasShape {Γ : ShapeEnv} {ρ : Env} {x : VarId} {v : Val}
    (hρ : EnvHasShape Γ ρ) (hv : HasShape (Γ x) v) :
    EnvHasShape Γ (updateEnv ρ x v) := by
  intro y
  unfold updateEnv
  split
  · rename_i hy; subst hy; exact hv
  · exact hρ y

theorem updateEnv_lowEq {Γ : ShapeEnv} {ρ1 ρ2 : Env} {x : VarId} {v1 v2 : Val}
    (hρ : EnvLowEq Γ ρ1 ρ2) (hv : LowEq (Γ x) v1 v2) :
    EnvLowEq Γ (updateEnv ρ1 x v1) (updateEnv ρ2 x v2) := by
  intro y
  unfold updateEnv
  split
  · rename_i hy; subst hy; exact hv
  · exact hρ y

theorem envLowEq_refl {Γ : ShapeEnv} {ρ : Env} (hρ : EnvHasShape Γ ρ) :
    EnvLowEq Γ ρ ρ := fun x => lowEq_refl (hρ x)

theorem envLowEq_symm {Γ : ShapeEnv} {ρ1 ρ2 : Env} (h : EnvLowEq Γ ρ1 ρ2) :
    EnvLowEq Γ ρ2 ρ1 := fun x => lowEq_symm (h x)

theorem envLowEq_trans {Γ : ShapeEnv} {ρ1 ρ2 ρ3 : Env}
    (h1 : EnvLowEq Γ ρ1 ρ2) (h2 : EnvLowEq Γ ρ2 ρ3) :
    EnvLowEq Γ ρ1 ρ3 := fun x => lowEq_trans (h1 x) (h2 x)

mutual
  /-- Structural shape preservation for expressions. -/
  theorem evalExpr_hasShape {Γ : ShapeEnv} {ρ : Env} (hρ : EnvHasShape Γ ρ) :
      ∀ {e : Expr} {s : TShape}, HasExprType Γ e s → HasShape s (evalExpr ρ e)
    | _, _, .litInt n  => .vInt .pub n
    | _, _, .litBool b => .vBool .pub b
    | _, _, .var x     => hρ x
    | _, _, .add _ _   => .vInt _ _
    | _, _, .mkTuple h0 h1 =>
        .tuple (evalExpr_hasShape hρ h0) (evalExpr_hasShape hρ h1)
    | _, _, .fst h => by
        have hv := evalExpr_hasShape hρ h
        simp only [evalExpr]
        generalize evalExpr ρ _ = v at hv ⊢
        cases hv with
        | tuple ha _ => exact ha
    | _, _, .snd h => by
        have hv := evalExpr_hasShape hρ h
        simp only [evalExpr]
        generalize evalExpr ρ _ = v at hv ⊢
        cases hv with
        | tuple _ hb => exact hb
    | _, _, .mkStruct h => .struct (evalStructFields_hasShape hρ h)
    | _, _, .structGet he hlu => by
        have hv := evalExpr_hasShape hρ he
        simp only [evalExpr]
        generalize evalExpr ρ _ = v at hv ⊢
        cases hv with
        | struct hfs =>
            obtain ⟨fv, hfv, hsh⟩ := lookupField_hasShape hfs hlu
            simp [hfv, hsh]
    | _, _, .structSet he hlu hv hsub => by
        have hve := evalExpr_hasShape hρ he
        have hvv := hasShape_of_subShape hsub (evalExpr_hasShape hρ hv)
        simp only [evalExpr]
        generalize evalExpr ρ _ = v at hve ⊢
        cases hve with
        | struct hfs => exact .struct (updateField_hasShape hvv hfs hlu)
    | _, _, .mkArray h => .array .pub (evalExprList_hasShape hρ h)
    | _, _, .arrayGet ha _ hd hsub => by
        have hva := evalExpr_hasShape hρ ha
        have hvd := hasShape_of_subShape hsub (evalExpr_hasShape hρ hd)
        apply hasShape_taintWithPc
        simp only [evalExpr]
        generalize evalExpr ρ _ = va at hva ⊢
        cases hva with
        | array _ hxs =>
            dsimp only
            split
            · exact hvd
            · cases hget : listGet? _ _ with
              | none => exact hvd
              | some v => exact listGet?_hasShape hxs hget
    | _, _, .arrayPush ha hv hsub => by
        have hva := evalExpr_hasShape hρ ha
        have hvv := hasShape_of_subShape hsub (evalExpr_hasShape hρ hv)
        simp only [evalExpr]
        generalize evalExpr ρ _ = va at hva ⊢
        cases hva with
        | array _ hxs => exact .array _ (hasShapeList_append hxs (.cons hvv .nil))
    | _, _, .arrayLen _ => by simp only [evalExpr]; split <;> exact .vInt _ _
    | _, _, .mapEmpty _ => .map .pub .pub .nil
    | _, _, .mapInsert hm _ hv hsub => by
        have hvm := evalExpr_hasShape hρ hm
        have hvv := hasShape_of_subShape hsub (evalExpr_hasShape hρ hv)
        simp only [evalExpr]
        generalize evalExpr ρ _ = vm at hvm ⊢
        cases hvm with
        | map _ _ hms =>
            exact .map _ _ (hasShapeMap_of_subShape (subShape_taintWithPc_right _ _)
              (mapInsertEntry_hasShape hvv hms))
    | _, _, .mapLookup hm _ hd hsub => by
        have hvm := evalExpr_hasShape hρ hm
        have hvd := hasShape_of_subShape hsub (evalExpr_hasShape hρ hd)
        apply hasShape_taintWithPc
        simp only [evalExpr]
        generalize evalExpr ρ _ = vm at hvm ⊢
        cases hvm with
        | map _ _ hms =>
            dsimp only
            cases hlu : mapLookupEntry _ _ with
            | none => exact hvd
            | some v => exact mapLookupEntry_hasShape hms hlu
    | _, _, .mapHasKey _ _ => by simp only [evalExpr]; split <;> exact .vBool _ _
    | _, _, .mapLen _ => by simp only [evalExpr]; split <;> exact .vInt _ _
    | _, _, .eq _ _ => .vBool _ _
    | _, _, .neq _ _ => .vBool _ _
    | _, _, .lt _ _ => .vBool _ _
    | _, _, .le _ _ => .vBool _ _
    | _, _, .ifExpr _ ht hf hj => by
        apply hasShape_taintWithPc
        simp only [evalExpr]
        split
        · exact hasShape_of_subShape (joinShape_sub_left hj) (evalExpr_hasShape hρ ht)
        · exact hasShape_of_subShape (joinShape_sub_right hj) (evalExpr_hasShape hρ hf)

  theorem evalStructFields_hasShape {Γ : ShapeEnv} {ρ : Env} (hρ : EnvHasShape Γ ρ) :
      ∀ {es : List (Nat × Expr)} {fs : List (Nat × TShape)},
        HasStructFieldTypes Γ es fs → HasShapeFields fs (evalStructFields ρ es)
    | _, _, .nil => .nil
    | _, _, .cons he hr =>
        .cons (evalExpr_hasShape hρ he) (evalStructFields_hasShape hρ hr)

  theorem evalExprList_hasShape {Γ : ShapeEnv} {ρ : Env} (hρ : EnvHasShape Γ ρ) :
      ∀ {es : List Expr} {elem : TShape},
        HasArrayElemTypes Γ es elem → HasShapeList elem (evalExprList ρ es)
    | _, _, .nil _ => .nil
    | _, _, .cons he hsub hr =>
        .cons (hasShape_of_subShape hsub (evalExpr_hasShape hρ he))
              (evalExprList_hasShape hρ hr)
end

theorem initCalleeEnv_hasShape {sig : FnSig} {paramVar : VarId} {argVal : Val}
    (hpm : sig.localEnv paramVar = sig.paramShape)
    (harg : HasShape sig.paramShape argVal) :
    EnvHasShape sig.localEnv (initCalleeEnv sig paramVar argVal) := by
  apply updateEnv_hasShape
  · intro x; exact defaultVal_hasShape (sig.localEnv x)
  · rw [hpm]; exact harg

theorem initCalleeEnv_lowEq {sig : FnSig} {paramVar : VarId} {a1 a2 : Val}
    (hpm : sig.localEnv paramVar = sig.paramShape)
    (harg : LowEq sig.paramShape a1 a2) :
    EnvLowEq sig.localEnv (initCalleeEnv sig paramVar a1) (initCalleeEnv sig paramVar a2) := by
  apply updateEnv_lowEq
  · intro x; exact lowEq_refl (defaultVal_hasShape (sig.localEnv x))
  · rw [hpm]; exact harg

/-- Helper: `evalForElems` preserves `EnvHasShape`. -/
theorem evalForElems_hasShape {Φ : FnSigTable} {ft : FnTable} {Γ : ShapeEnv}
    {depth : Nat} {x : VarId} {elem : TShape} {body : Stmt}
    (hsub : SubShape elem (Γ x))
    (hbody : ∀ ρ, EnvHasShape Γ ρ → EnvHasShape Γ (evalStmt Φ ft depth ρ body).1) :
    ∀ {ρ : Env} {xs : List Val},
      EnvHasShape Γ ρ → HasShapeList elem xs →
      EnvHasShape Γ (evalStmt.evalForElems Φ ft depth x body ρ xs).1
  | _, _, hρ, .nil => by simp only [evalStmt.evalForElems]; exact hρ
  | ρ, _, hρ, .cons hv hvs => by
      simp only [evalStmt.evalForElems]
      have hρ0 := updateEnv_hasShape hρ (hasShape_of_subShape hsub hv)
      have hρ1 := hbody _ hρ0
      exact evalForElems_hasShape hsub hbody hρ1 hvs

/-- Step helper for `evalStmt_hasShape` parameterized by call-depth behavior. -/
theorem evalStmt_hasShape_step {Φ : FnSigTable} {ft : FnTable} (depth : Nat)
    (hcall : ∀ {Γ : ShapeEnv} {pc : Label} {dst : VarId} {fnId : FnId}
        {arg : Expr} {argShape : TShape} {ρ : Env},
        HasExprType Γ arg argShape →
        SubShape argShape (Φ fnId).paramShape →
        pc ≤ (Φ fnId).pcIn →
        SubShape (taintWithPc pc (Φ fnId).retShape) (Γ dst) →
        EnvHasShape Γ ρ →
        EnvHasShape Γ (evalStmt Φ ft depth ρ (.callStmt dst fnId arg)).1) :
    ∀ {Γ : ShapeEnv} {pc : Label} {s : Stmt} {ρ : Env},
      HasStmtType Φ Γ pc s → EnvHasShape Γ ρ →
      EnvHasShape Γ (evalStmt Φ ft depth ρ s).1 := by
  intro Γ pc s ρ hs hρ
  induction hs generalizing ρ with
  | skip _ => simp only [evalStmt]; exact hρ
  | seq _ _ ih1 ih2 => simp only [evalStmt]; exact ih2 (ih1 hρ)
  | assign he hsub =>
      simp only [evalStmt]
      exact updateEnv_hasShape hρ
        (hasShape_of_subShape hsub (hasShape_taintWithPc _ (evalExpr_hasShape hρ he)))
  | ifStmt _ _ _ iht ihf =>
      simp only [evalStmt]; split
      · exact iht hρ
      · exact ihf hρ
  | matchTuple hs hsub0 hsub1 _ ihb =>
      have hvs := evalExpr_hasShape hρ hs
      simp only [evalStmt]
      generalize evalExpr ρ _ = vs at hvs ⊢
      cases hvs with
      | tuple ha hb =>
          apply ihb
          apply updateEnv_hasShape
          · exact updateEnv_hasShape hρ (hasShape_of_subShape hsub0 (hasShape_taintWithPc _ ha))
          · exact hasShape_of_subShape hsub1 (hasShape_taintWithPc _ hb)
  | @whileStmt _ _ fuel _ _ _ _ ihb =>
      induction fuel generalizing ρ with
      | zero => simp only [evalStmt]; exact hρ
      | succ _ ihf =>
          simp only [evalStmt]; split
          · exact ihf (ihb hρ)
          · exact hρ
  | forArray ha hsub _ ihb =>
      have hva := evalExpr_hasShape hρ ha
      simp only [evalStmt]
      generalize evalExpr ρ _ = va at hva ⊢
      cases hva with
      | array _ hxs =>
          exact evalForElems_hasShape
            (subShape_trans (subShape_taintWithPc_right _ _) hsub)
            (fun ρ' hρ' => ihb hρ') hρ hxs
  | emitPublic _ _ => simp only [evalStmt]; exact hρ
  | callStmt harg hparam hpc hret => exact hcall harg hparam hpc hret hρ

/-- Structural shape preservation for statements (including loops and interprocedural calls). -/
theorem evalStmt_hasShape {Φ : FnSigTable} {ft : FnTable} (hprog : WellTypedProgram Φ ft) :
    ∀ (depth : Nat) {Γ : ShapeEnv} {pc : Label} {s : Stmt} {ρ : Env},
      HasStmtType Φ Γ pc s → EnvHasShape Γ ρ →
      EnvHasShape Γ (evalStmt Φ ft depth ρ s).1 := by
  intro depth
  induction depth with
  | zero =>
      exact evalStmt_hasShape_step 0 (fun _ _ _ _ hρ => by simp only [evalStmt]; exact hρ)
  | succ d ihd =>
      refine evalStmt_hasShape_step (d + 1) ?_
      intro Γ pc dst fnId arg argShape ρ harg hparam _ hret hρ
      simp only [evalStmt]
      have hfn := hprog fnId
      have hargSh := hasShape_of_subShape hparam (evalExpr_hasShape hρ harg)
      have hc0 := initCalleeEnv_hasShape hfn.paramMatch hargSh
      have hc1 := ihd hfn.bodyTyped hc0
      have hretSh := evalExpr_hasShape hc1 hfn.retTyped
      exact updateEnv_hasShape hρ (hasShape_of_subShape hret (hasShape_taintWithPc pc hretSh))

mutual
  /-- **Core Expression Noninterference Theorem**:
      For any well-typed expression `e : s` and any two low-equivalent, well-shaped environments
      `ρ1, ρ2`, the evaluated results satisfy `LowEq s (evalExpr ρ1 e) (evalExpr ρ2 e)`. -/
  theorem expr_noninterference {Γ : ShapeEnv} {ρ1 ρ2 : Env}
      (h1 : EnvHasShape Γ ρ1) (h2 : EnvHasShape Γ ρ2) (hlow : EnvLowEq Γ ρ1 ρ2) :
      ∀ {e : Expr} {s : TShape}, HasExprType Γ e s → LowEq s (evalExpr ρ1 e) (evalExpr ρ2 e)
    | _, _, .litInt n  => .scalarPub (.vInt n)
    | _, _, .litBool b => .scalarPub (.vBool b)
    | _, _, .var x     => hlow x
    | _, _, .add (l1 := l1) (l2 := l2) he1 he2 => by
        cases l1 <;> cases l2
        · have hv1 := expr_noninterference h1 h2 hlow he1
          have hv2 := expr_noninterference h1 h2 hlow he2
          simp only [evalExpr]
          generalize evalExpr ρ1 _ = v1 at hv1 ⊢
          generalize evalExpr ρ2 _ = v2 at hv1 ⊢
          generalize evalExpr ρ1 _ = w1 at hv2 ⊢
          generalize evalExpr ρ2 _ = w2 at hv2 ⊢
          cases hv1; cases hv2
          exact .scalarPub _
        · exact .scalarSec _ _
        · exact .scalarSec _ _
        · exact .scalarSec _ _
    | _, _, .mkTuple he0 he1 =>
        .tuple (expr_noninterference h1 h2 hlow he0) (expr_noninterference h1 h2 hlow he1)
    | _, _, .fst he => by
        have hle := expr_noninterference h1 h2 hlow he
        simp only [evalExpr]
        generalize evalExpr ρ1 _ = v1 at hle ⊢
        generalize evalExpr ρ2 _ = v2 at hle ⊢
        cases hle with
        | tuple ha _ => exact ha
    | _, _, .snd he => by
        have hle := expr_noninterference h1 h2 hlow he
        simp only [evalExpr]
        generalize evalExpr ρ1 _ = v1 at hle ⊢
        generalize evalExpr ρ2 _ = v2 at hle ⊢
        cases hle with
        | tuple _ hb => exact hb
    | _, _, .mkStruct hf => .struct (expr_structFields_noninterference h1 h2 hlow hf)
    | _, _, .structGet he hlu => by
        have hle := expr_noninterference h1 h2 hlow he
        simp only [evalExpr]
        generalize evalExpr ρ1 _ = v1 at hle ⊢
        generalize evalExpr ρ2 _ = v2 at hle ⊢
        cases hle with
        | struct hfs =>
            obtain ⟨f1, f2, hf1, hf2, hlf⟩ := lookupField_lowEq hfs hlu
            simp [hf1, hf2, hlf]
    | _, _, .structSet he hlu hv hsub => by
        have hle := expr_noninterference h1 h2 hlow he
        have hlv := lowEq_mono hsub (expr_noninterference h1 h2 hlow hv)
        simp only [evalExpr]
        generalize evalExpr ρ1 _ = v1 at hle ⊢
        generalize evalExpr ρ2 _ = v2 at hle ⊢
        cases hle with
        | struct hfs => exact .struct (updateField_lowEq hlv hfs hlu)
    | _, _, .mkArray ha => .arrayPub (expr_arrayElems_noninterference h1 h2 hlow ha)
    | _, _, .arrayGet (lenLbl := lenLbl) (idxLbl := idxLbl) ha hi hd hsub => by
        cases hjoin : lenLbl.join idxLbl with
        | sec =>
            have hsh1 := evalExpr_hasShape h1 (.arrayGet ha hi hd hsub)
            have hsh2 := evalExpr_hasShape h2 (.arrayGet ha hi hd hsub)
            rw [hjoin] at hsh1 hsh2
            have hlow' := lowEq_taintWithPc_sec hsh1 hsh2
            rw [taintWithPc_idem] at hlow'
            exact hlow'
        | pub =>
            obtain ⟨hlen, hidx⟩ := label_join_eq_pub hjoin
            subst hlen; subst hidx
            rw [taintWithPc_pub]
            have hla := expr_noninterference h1 h2 hlow ha
            have hli := expr_noninterference h1 h2 hlow hi
            have hld := lowEq_mono hsub (expr_noninterference h1 h2 hlow hd)
            simp only [evalExpr]
            generalize evalExpr ρ1 _ = a1 at hla ⊢
            generalize evalExpr ρ2 _ = a2 at hla ⊢
            generalize evalExpr ρ1 _ = i1 at hli ⊢
            generalize evalExpr ρ2 _ = i2 at hli ⊢
            cases hli with
            | scalarPub =>
                cases hla with
                | arrayPub hxs =>
                    dsimp only
                    split
                    · exact hld
                    · rcases listGet?_lowEq (valAsInt i1).toNat hxs with
                        ⟨hn1, hn2⟩ | ⟨v1, v2, hs1, hs2, hlv⟩
                      · simp [hn1, hn2, hld]
                      · simp [hs1, hs2, hlv]
    | _, _, .arrayPush ha hv hsub => by
        have hla := expr_noninterference h1 h2 hlow ha
        have hlv := lowEq_mono hsub (expr_noninterference h1 h2 hlow hv)
        simp only [evalExpr]
        generalize evalExpr ρ1 _ = a1 at hla ⊢
        generalize evalExpr ρ2 _ = a2 at hla ⊢
        cases hla with
        | arrayPub hxs => exact .arrayPub (lowEqList_append hxs (.cons hlv .nil))
        | arraySec _ _ _ => exact .arraySec _ _ _
    | _, _, .arrayLen (lenLbl := lenLbl) ha => by
        cases lenLbl with
        | sec => exact .scalarSec _ _
        | pub =>
            have hla := expr_noninterference h1 h2 hlow ha
            simp only [evalExpr]
            generalize evalExpr ρ1 _ = a1 at hla ⊢
            generalize evalExpr ρ2 _ = a2 at hla ⊢
            cases hla with
            | arrayPub hxs =>
                dsimp only
                rw [lowEqList_length hxs]
                exact .scalarPub _
    | _, _, .mapEmpty _ => .mapPubPub .nil
    | _, _, .mapInsert (d := d) (kL := kL) (kl := kl) hm hk hv hsub => by
        have hlm := expr_noninterference h1 h2 hlow hm
        have hlk := expr_noninterference h1 h2 hlow hk
        have hlv := lowEq_mono hsub (expr_noninterference h1 h2 hlow hv)
        simp only [evalExpr]
        generalize evalExpr ρ1 _ = m1 at hlm ⊢
        generalize evalExpr ρ2 _ = m2 at hlm ⊢
        generalize evalExpr ρ1 _ = k1 at hlk ⊢
        generalize evalExpr ρ2 _ = k2 at hlk ⊢
        cases hlm with
        | mapPubPub hms =>
            cases kl with
            | pub =>
                simp only [Label.join, taintWithPc_pub]
                cases hlk with
                | scalarPub kv => exact .mapPubPub (mapInsertEntry_lowEq hlv hms)
            | sec => exact .mapSec _ _ _ _
        | mapPubSec _ _ _ =>
            cases kl
            · exact .mapPubSec _ _ _
            · exact .mapSec _ _ _ _
        | mapSec _ _ _ _ => exact .mapSec _ _ _ _
    | _, _, .mapLookup (d := d) (kL := kL) (kl := kl) hm hk hd hsub => by
        cases hjoin : d.join (kL.join kl) with
        | sec =>
            have hsh1 := evalExpr_hasShape h1 (.mapLookup hm hk hd hsub)
            have hsh2 := evalExpr_hasShape h2 (.mapLookup hm hk hd hsub)
            rw [hjoin] at hsh1 hsh2
            have hlow' := lowEq_taintWithPc_sec hsh1 hsh2
            rw [taintWithPc_idem] at hlow'
            exact hlow'
        | pub =>
            obtain ⟨hd0, hk0⟩ := label_join_eq_pub hjoin
            obtain ⟨hkL0, hkl0⟩ := label_join_eq_pub hk0
            subst hd0; subst hkL0; subst hkl0
            rw [taintWithPc_pub]
            have hlm := expr_noninterference h1 h2 hlow hm
            have hlk := expr_noninterference h1 h2 hlow hk
            have hld := lowEq_mono hsub (expr_noninterference h1 h2 hlow hd)
            simp only [evalExpr]
            generalize evalExpr ρ1 _ = m1 at hlm ⊢
            generalize evalExpr ρ2 _ = m2 at hlm ⊢
            generalize evalExpr ρ1 _ = k1 at hlk ⊢
            generalize evalExpr ρ2 _ = k2 at hlk ⊢
            cases hlk with
            | scalarPub =>
                cases hlm with
                | mapPubPub hms =>
                    dsimp only
                    rcases mapLookupEntry_lowEq (valAsInt k1) hms with
                      ⟨hn1, hn2⟩ | ⟨v1, v2, hs1, hs2, hlv⟩
                    · simp [hn1, hn2, hld]
                    · simp [hs1, hs2, hlv]
    | _, _, .mapHasKey (d := d) (kL := kL) (kl := kl) hm hk => by
        cases hjoin : d.join (kL.join kl) with
        | sec => exact .scalarSec _ _
        | pub =>
            obtain ⟨hd0, hk0⟩ := label_join_eq_pub hjoin
            obtain ⟨hkL0, hkl0⟩ := label_join_eq_pub hk0
            subst hd0; subst hkL0; subst hkl0
            have hlm := expr_noninterference h1 h2 hlow hm
            have hlk := expr_noninterference h1 h2 hlow hk
            simp only [evalExpr]
            generalize evalExpr ρ1 _ = m1 at hlm ⊢
            generalize evalExpr ρ2 _ = m2 at hlm ⊢
            generalize evalExpr ρ1 _ = k1 at hlk ⊢
            generalize evalExpr ρ2 _ = k2 at hlk ⊢
            cases hlk with
            | scalarPub =>
                cases hlm with
                | mapPubPub hms =>
                    dsimp only
                    rcases mapLookupEntry_lowEq (valAsInt k1) hms with
                      ⟨hn1, hn2⟩ | ⟨v1, v2, hs1, hs2, _⟩
                    · simp [hn1, hn2]; exact .scalarPub _
                    · simp [hs1, hs2]; exact .scalarPub _
    | _, _, .mapLen (d := d) (kL := kL) hm => by
        cases hjoin : d.join kL with
        | sec => exact .scalarSec _ _
        | pub =>
            obtain ⟨hd0, hkL0⟩ := label_join_eq_pub hjoin
            subst hd0; subst hkL0
            have hlm := expr_noninterference h1 h2 hlow hm
            simp only [evalExpr]
            generalize evalExpr ρ1 _ = m1 at hlm ⊢
            generalize evalExpr ρ2 _ = m2 at hlm ⊢
            cases hlm with
            | mapPubPub hms =>
                dsimp only
                rw [lowEqMap_length hms]
                exact .scalarPub _
    | _, _, .eq (s1 := s1) (s2 := s2) he1 he2 => by
        cases hjoin : (anySecret s1).join (anySecret s2) with
        | sec => exact .scalarSec _ _
        | pub =>
            obtain ⟨hs1, hs2⟩ := label_join_eq_pub hjoin
            have eq1 := lowEq_eq_of_anySecret_pub hs1 (expr_noninterference h1 h2 hlow he1)
            have eq2 := lowEq_eq_of_anySecret_pub hs2 (expr_noninterference h1 h2 hlow he2)
            simp only [evalExpr, eq1, eq2]
            exact .scalarPub _
    | _, _, .neq (s1 := s1) (s2 := s2) he1 he2 => by
        cases hjoin : (anySecret s1).join (anySecret s2) with
        | sec => exact .scalarSec _ _
        | pub =>
            obtain ⟨hs1, hs2⟩ := label_join_eq_pub hjoin
            have eq1 := lowEq_eq_of_anySecret_pub hs1 (expr_noninterference h1 h2 hlow he1)
            have eq2 := lowEq_eq_of_anySecret_pub hs2 (expr_noninterference h1 h2 hlow he2)
            simp only [evalExpr, eq1, eq2]
            exact .scalarPub _
    | _, _, .lt (s1 := s1) (s2 := s2) he1 he2 => by
        cases hjoin : (anySecret s1).join (anySecret s2) with
        | sec => exact .scalarSec _ _
        | pub =>
            obtain ⟨hs1, hs2⟩ := label_join_eq_pub hjoin
            have eq1 := lowEq_eq_of_anySecret_pub hs1 (expr_noninterference h1 h2 hlow he1)
            have eq2 := lowEq_eq_of_anySecret_pub hs2 (expr_noninterference h1 h2 hlow he2)
            simp only [evalExpr, eq1, eq2]
            exact .scalarPub _
    | _, _, .le (s1 := s1) (s2 := s2) he1 he2 => by
        cases hjoin : (anySecret s1).join (anySecret s2) with
        | sec => exact .scalarSec _ _
        | pub =>
            obtain ⟨hs1, hs2⟩ := label_join_eq_pub hjoin
            have eq1 := lowEq_eq_of_anySecret_pub hs1 (expr_noninterference h1 h2 hlow he1)
            have eq2 := lowEq_eq_of_anySecret_pub hs2 (expr_noninterference h1 h2 hlow he2)
            simp only [evalExpr, eq1, eq2]
            exact .scalarPub _
    | _, _, .ifExpr (cLbl := cLbl) hc ht hf hj => by
        cases cLbl with
        | sec =>
            have hsh1 := evalExpr_hasShape h1 (.ifExpr hc ht hf hj)
            have hsh2 := evalExpr_hasShape h2 (.ifExpr hc ht hf hj)
            have hlow' := lowEq_taintWithPc_sec hsh1 hsh2
            rw [taintWithPc_idem] at hlow'
            exact hlow'
        | pub =>
            rw [taintWithPc_pub]
            have hlc := expr_noninterference h1 h2 hlow hc
            simp only [evalExpr]
            generalize evalExpr ρ1 _ = c1 at hlc ⊢
            generalize evalExpr ρ2 _ = c2 at hlc ⊢
            cases hlc with
            | scalarPub _ =>
                split
                · exact lowEq_mono (joinShape_sub_left hj) (expr_noninterference h1 h2 hlow ht)
                · exact lowEq_mono (joinShape_sub_right hj) (expr_noninterference h1 h2 hlow hf)

  theorem expr_structFields_noninterference {Γ : ShapeEnv} {ρ1 ρ2 : Env}
      (h1 : EnvHasShape Γ ρ1) (h2 : EnvHasShape Γ ρ2) (hlow : EnvLowEq Γ ρ1 ρ2) :
      ∀ {es : List (Nat × Expr)} {fs : List (Nat × TShape)},
        HasStructFieldTypes Γ es fs →
        LowEqFields fs (evalStructFields ρ1 es) (evalStructFields ρ2 es)
    | _, _, .nil => .nil
    | _, _, .cons he hr =>
        .cons (expr_noninterference h1 h2 hlow he)
              (expr_structFields_noninterference h1 h2 hlow hr)

  theorem expr_arrayElems_noninterference {Γ : ShapeEnv} {ρ1 ρ2 : Env}
      (h1 : EnvHasShape Γ ρ1) (h2 : EnvHasShape Γ ρ2) (hlow : EnvLowEq Γ ρ1 ρ2) :
      ∀ {es : List Expr} {elem : TShape},
        HasArrayElemTypes Γ es elem →
        LowEqList elem (evalExprList ρ1 es) (evalExprList ρ2 es)
    | _, _, .nil _ => .nil
    | _, _, .cons he hsub hr =>
        .cons (lowEq_mono hsub (expr_noninterference h1 h2 hlow he))
              (expr_arrayElems_noninterference h1 h2 hlow hr)
end

/-- Assigning a value under `pc = .sec` preserves `EnvLowEq` against the pre-state. -/
theorem updateEnv_high_pc_confinement {Γ : ShapeEnv} {ρ : Env} {x : VarId} {s : TShape} {v : Val}
    (hρ : EnvHasShape Γ ρ) (hv : HasShape s v) (hsub : SubShape (taintWithPc .sec s) (Γ x)) :
    EnvLowEq Γ ρ (updateEnv ρ x v) := by
  intro y
  unfold updateEnv
  split
  · rename_i hy; subst hy
    exact lowEq_of_subShape_taintWithPc_sec hsub (hρ y)
      (hasShape_of_subShape hsub (hasShape_taintWithPc .sec hv))
  · exact lowEq_refl (hρ y)

/-- Helper: `evalForElems` under `pc = .sec` emits no public outputs and preserves `EnvLowEq`. -/
theorem evalForElems_high_pc_confinement {Φ : FnSigTable} {ft : FnTable} {Γ : ShapeEnv}
    {depth : Nat} {x : VarId} {elem : TShape} {body : Stmt}
    (hsub : SubShape (taintWithPc .sec elem) (Γ x))
    (hbodySh : ∀ ρ, EnvHasShape Γ ρ → EnvHasShape Γ (evalStmt Φ ft depth ρ body).1)
    (hbodyConf : ∀ ρ, EnvHasShape Γ ρ →
        EnvLowEq Γ ρ (evalStmt Φ ft depth ρ body).1 ∧ (evalStmt Φ ft depth ρ body).2 = []) :
    ∀ {ρ : Env} {xs : List Val},
      EnvHasShape Γ ρ → HasShapeList elem xs →
      EnvLowEq Γ ρ (evalStmt.evalForElems Φ ft depth x body ρ xs).1 ∧
      (evalStmt.evalForElems Φ ft depth x body ρ xs).2 = []
  | ρ, _, hρ, .nil => by simp only [evalStmt.evalForElems]; exact ⟨envLowEq_refl hρ, trivial⟩
  | ρ, _, hρ, .cons hv hvs => by
      simp only [evalStmt.evalForElems]
      have hρ0_sh := updateEnv_hasShape hρ (hasShape_of_subShape hsub (hasShape_taintWithPc .sec hv))
      have hρ0_low := updateEnv_high_pc_confinement hρ hv hsub
      have ⟨hρ1_low, ho1⟩ := hbodyConf _ hρ0_sh
      have hρ1_sh := hbodySh _ hρ0_sh
      have ⟨hρ2_low, ho2⟩ := evalForElems_high_pc_confinement hsub hbodySh hbodyConf hρ1_sh hvs
      exact ⟨envLowEq_trans hρ0_low (envLowEq_trans hρ1_low hρ2_low), by simp [ho1, ho2]⟩

/-- Step helper for `stmt_high_pc_confinement` parameterized by call-depth behavior. -/
theorem stmt_high_pc_confinement_step {Φ : FnSigTable} {ft : FnTable}
    (hprog : WellTypedProgram Φ ft) (depth : Nat)
    (hcall : ∀ {Γ : ShapeEnv} {dst : VarId} {fnId : FnId} {arg : Expr} {argShape : TShape}
        {ρ : Env},
        HasExprType Γ arg argShape →
        SubShape argShape (Φ fnId).paramShape →
        Label.sec ≤ (Φ fnId).pcIn →
        SubShape (taintWithPc .sec (Φ fnId).retShape) (Γ dst) →
        EnvHasShape Γ ρ →
        EnvLowEq Γ ρ (evalStmt Φ ft depth ρ (.callStmt dst fnId arg)).1 ∧
        (evalStmt Φ ft depth ρ (.callStmt dst fnId arg)).2 = []) :
    ∀ {Γ : ShapeEnv} {pc : Label} {s : Stmt} {ρ : Env},
      HasStmtType Φ Γ pc s → pc = .sec → EnvHasShape Γ ρ →
      EnvLowEq Γ ρ (evalStmt Φ ft depth ρ s).1 ∧ (evalStmt Φ ft depth ρ s).2 = [] := by
  intro Γ pc s ρ hs hpc hρ
  induction hs generalizing ρ with
  | skip _ => simp only [evalStmt]; exact ⟨envLowEq_refl hρ, trivial⟩
  | seq h1 _ ih1 ih2 =>
      have ⟨hlow1, ho1⟩ := ih1 hpc hρ
      have hsh1 := evalStmt_hasShape hprog depth h1 hρ
      have ⟨hlow2, ho2⟩ := ih2 hpc hsh1
      simp only [evalStmt]
      exact ⟨envLowEq_trans hlow1 hlow2, by simp [ho1, ho2]⟩
  | assign he hsub =>
      subst hpc
      simp only [evalStmt]
      exact ⟨updateEnv_high_pc_confinement hρ (evalExpr_hasShape hρ he) hsub, trivial⟩
  | ifStmt _ _ _ iht ihf =>
      subst hpc
      simp only [evalStmt]; split
      · exact iht rfl hρ
      · exact ihf rfl hρ
  | matchTuple hs hsub0 hsub1 _ ihb =>
      subst hpc
      have hvs := evalExpr_hasShape hρ hs
      simp only [evalStmt]
      generalize evalExpr ρ _ = vs at hvs ⊢
      cases hvs with
      | tuple ha hb =>
          have hρ0_sh := updateEnv_hasShape hρ
            (hasShape_of_subShape hsub0 (hasShape_taintWithPc .sec ha))
          have hρ0_low := updateEnv_high_pc_confinement hρ ha hsub0
          have hρ1_sh := updateEnv_hasShape hρ0_sh
            (hasShape_of_subShape hsub1 (hasShape_taintWithPc .sec hb))
          have hρ1_low := updateEnv_high_pc_confinement hρ0_sh hb hsub1
          have ⟨hb_low, hb_out⟩ := ihb rfl hρ1_sh
          exact ⟨envLowEq_trans hρ0_low (envLowEq_trans hρ1_low hb_low), hb_out⟩
  | @whileStmt _ _ fuel _ _ _ hb ihb =>
      subst hpc
      induction fuel generalizing ρ with
      | zero => simp only [evalStmt]; exact ⟨envLowEq_refl hρ, trivial⟩
      | succ _ ihf =>
          simp only [evalStmt]; split
          · have ⟨hb_low, hb_out⟩ := ihb rfl hρ
            have hsh1 := evalStmt_hasShape hprog depth hb hρ
            have ⟨hf_low, hf_out⟩ := ihf hsh1
            exact ⟨envLowEq_trans hb_low hf_low, by simp [hb_out, hf_out]⟩
          · exact ⟨envLowEq_refl hρ, rfl⟩
  | forArray ha hsub hb ihb =>
      subst hpc
      have hva := evalExpr_hasShape hρ ha
      simp only [evalStmt]
      generalize evalExpr ρ _ = va at hva ⊢
      cases hva with
      | array _ hxs =>
          exact evalForElems_high_pc_confinement hsub
            (fun ρ' hρ' => evalStmt_hasShape hprog depth hb hρ')
            (fun ρ' hρ' => ihb rfl hρ') hρ hxs
  | emitPublic _ _ => cases hpc
  | callStmt harg hparam hpcIn hret =>
      subst hpc
      exact hcall harg hparam hpcIn hret hρ

/-- **High-PC Confinement Theorem**:
    Any statement typed under `pc = .sec` emits ZERO public outputs (`out = []`) and
    leaves every `.pub` slot of the environment unchanged (`EnvLowEq Γ ρ ρ'`). -/
theorem stmt_high_pc_confinement {Φ : FnSigTable} {ft : FnTable} (hprog : WellTypedProgram Φ ft) :
    ∀ (depth : Nat) {Γ : ShapeEnv} {pc : Label} {s : Stmt} {ρ : Env},
      HasStmtType Φ Γ pc s → pc = .sec → EnvHasShape Γ ρ →
      EnvLowEq Γ ρ (evalStmt Φ ft depth ρ s).1 ∧ (evalStmt Φ ft depth ρ s).2 = [] := by
  intro depth
  induction depth with
  | zero =>
      exact stmt_high_pc_confinement_step hprog 0
        (fun _ _ _ _ hρ => by simp only [evalStmt]; exact ⟨envLowEq_refl hρ, trivial⟩)
  | succ d ihd =>
      refine stmt_high_pc_confinement_step hprog (d + 1) ?_
      intro Γ dst fnId arg argShape ρ harg hparam hpcIn hret hρ
      have hcalleeSec : (Φ fnId).pcIn = .sec := by
        cases hpi : (Φ fnId).pcIn with
        | sec => rfl
        | pub => rw [hpi] at hpcIn; exact False.elim hpcIn
      have hfn := hprog fnId
      have hargSh := hasShape_of_subShape hparam (evalExpr_hasShape hρ harg)
      have hc0 := initCalleeEnv_hasShape hfn.paramMatch hargSh
      have ⟨_, hoCallee⟩ := ihd hfn.bodyTyped hcalleeSec hc0
      have hc1 := evalStmt_hasShape hprog d hfn.bodyTyped hc0
      have hretSh := evalExpr_hasShape hc1 hfn.retTyped
      simp only [evalStmt]
      exact ⟨updateEnv_high_pc_confinement hρ hretSh hret, hoCallee⟩

/-- Helper: `evalForElems` on low-equivalent arrays of equal length preserves `EnvLowEq`
    and emits identical public outputs. -/
theorem evalForElems_noninterference {Φ : FnSigTable} {ft : FnTable} {Γ : ShapeEnv}
    {depth : Nat} {x : VarId} {elem : TShape} {body : Stmt}
    (hsub : SubShape elem (Γ x))
    (hbodySh : ∀ ρ, EnvHasShape Γ ρ → EnvHasShape Γ (evalStmt Φ ft depth ρ body).1)
    (hbodyNI : ∀ ρ1 ρ2, EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
        EnvLowEq Γ (evalStmt Φ ft depth ρ1 body).1 (evalStmt Φ ft depth ρ2 body).1 ∧
        (evalStmt Φ ft depth ρ1 body).2 = (evalStmt Φ ft depth ρ2 body).2) :
    ∀ {ρ1 ρ2 : Env} {xs ys : List Val},
      EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
      HasShapeList elem xs → HasShapeList elem ys → LowEqList elem xs ys →
      EnvLowEq Γ (evalStmt.evalForElems Φ ft depth x body ρ1 xs).1
                 (evalStmt.evalForElems Φ ft depth x body ρ2 ys).1 ∧
      (evalStmt.evalForElems Φ ft depth x body ρ1 xs).2 =
      (evalStmt.evalForElems Φ ft depth x body ρ2 ys).2
  | _, _, _, _, _, _, hlow, .nil, .nil, .nil => by
      simp only [evalStmt.evalForElems]; exact ⟨hlow, trivial⟩
  | ρ1, ρ2, _, _, h1, h2, hlow, .cons hv1 hvs1, .cons hv2 hvs2, .cons hlv hlvs => by
      simp only [evalStmt.evalForElems]
      have h1' := updateEnv_hasShape h1 (hasShape_of_subShape hsub hv1)
      have h2' := updateEnv_hasShape h2 (hasShape_of_subShape hsub hv2)
      have hlow' := updateEnv_lowEq hlow (lowEq_mono hsub hlv)
      have ⟨hlow1, ho1⟩ := hbodyNI _ _ h1' h2' hlow'
      have h1'' := hbodySh _ h1'
      have h2'' := hbodySh _ h2'
      have ⟨hlow2, ho2⟩ := evalForElems_noninterference hsub hbodySh hbodyNI
        h1'' h2'' hlow1 hvs1 hvs2 hlvs
      exact ⟨hlow2, by simp [ho1, ho2]⟩

/-- Step helper for `stmt_noninterference` parameterized by call-depth behavior. -/
theorem stmt_noninterference_step {Φ : FnSigTable} {ft : FnTable}
    (hprog : WellTypedProgram Φ ft) (depth : Nat)
    (hcall : ∀ {Γ : ShapeEnv} {pc : Label} {dst : VarId} {fnId : FnId}
        {arg : Expr} {argShape : TShape} {ρ1 ρ2 : Env},
        HasExprType Γ arg argShape →
        SubShape argShape (Φ fnId).paramShape →
        pc ≤ (Φ fnId).pcIn →
        SubShape (taintWithPc pc (Φ fnId).retShape) (Γ dst) →
        EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
        EnvLowEq Γ (evalStmt Φ ft depth ρ1 (.callStmt dst fnId arg)).1
                   (evalStmt Φ ft depth ρ2 (.callStmt dst fnId arg)).1 ∧
        (evalStmt Φ ft depth ρ1 (.callStmt dst fnId arg)).2 =
        (evalStmt Φ ft depth ρ2 (.callStmt dst fnId arg)).2) :
    ∀ {Γ : ShapeEnv} {pc : Label} {s : Stmt} {ρ1 ρ2 : Env},
      HasStmtType Φ Γ pc s →
      EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
      EnvLowEq Γ (evalStmt Φ ft depth ρ1 s).1 (evalStmt Φ ft depth ρ2 s).1 ∧
      (evalStmt Φ ft depth ρ1 s).2 = (evalStmt Φ ft depth ρ2 s).2 := by
  intro Γ pc s ρ1 ρ2 hs h1 h2 hlow
  induction hs generalizing ρ1 ρ2 with
  | skip _ => simp only [evalStmt]; exact ⟨hlow, trivial⟩
  | seq hs1 _ ih1 ih2 =>
      have ⟨hlow1, ho1⟩ := ih1 h1 h2 hlow
      have h1' := evalStmt_hasShape hprog depth hs1 h1
      have h2' := evalStmt_hasShape hprog depth hs1 h2
      have ⟨hlow2, ho2⟩ := ih2 h1' h2' hlow1
      simp only [evalStmt]
      exact ⟨hlow2, by simp [ho1, ho2]⟩
  | @assign pc _ _ _ he hsub =>
      simp only [evalStmt]
      cases pc with
      | pub =>
          rw [taintWithPc_pub] at hsub
          exact ⟨updateEnv_lowEq hlow (lowEq_mono hsub (expr_noninterference h1 h2 hlow he)), trivial⟩
      | sec =>
          have hc1 := updateEnv_high_pc_confinement h1 (evalExpr_hasShape h1 he) hsub
          have hc2 := updateEnv_high_pc_confinement h2 (evalExpr_hasShape h2 he) hsub
          exact ⟨envLowEq_trans (envLowEq_symm hc1) (envLowEq_trans hlow hc2), trivial⟩
  | @ifStmt pc cLbl cond sThen sElse hc ht hf iht ihf =>
      cases hpc : pc.join cLbl with
      | sec =>
          have hconf1 : EnvLowEq Γ ρ1 (evalStmt Φ ft depth ρ1 (.ifStmt cond sThen sElse)).1 ∧
              (evalStmt Φ ft depth ρ1 (.ifStmt cond sThen sElse)).2 = [] := by
            simp only [evalStmt]; split
            · exact stmt_high_pc_confinement hprog depth ht hpc h1
            · exact stmt_high_pc_confinement hprog depth hf hpc h1
          have hconf2 : EnvLowEq Γ ρ2 (evalStmt Φ ft depth ρ2 (.ifStmt cond sThen sElse)).1 ∧
              (evalStmt Φ ft depth ρ2 (.ifStmt cond sThen sElse)).2 = [] := by
            simp only [evalStmt]; split
            · exact stmt_high_pc_confinement hprog depth ht hpc h2
            · exact stmt_high_pc_confinement hprog depth hf hpc h2
          exact ⟨envLowEq_trans (envLowEq_symm hconf1.1) (envLowEq_trans hlow hconf2.1),
                 by rw [hconf1.2, hconf2.2]⟩
      | pub =>
          obtain ⟨_, hc0⟩ := label_join_eq_pub hpc
          subst hc0
          have hlc := expr_noninterference h1 h2 hlow hc
          simp only [evalStmt]
          generalize evalExpr ρ1 cond = c1 at hlc ⊢
          generalize evalExpr ρ2 cond = c2 at hlc ⊢
          cases hlc with
          | scalarPub _ =>
              split
              · exact iht h1 h2 hlow
              · exact ihf h1 h2 hlow
  | @matchTuple pc scrut s0 s1 x0 x1 _ hs hsub0 hsub1 _ ihb =>
      have hls := expr_noninterference h1 h2 hlow hs
      have hvs1 := evalExpr_hasShape h1 hs
      have hvs2 := evalExpr_hasShape h2 hs
      simp only [evalStmt]
      generalize evalExpr ρ1 scrut = v1 at hls hvs1 ⊢
      generalize evalExpr ρ2 scrut = v2 at hls hvs2 ⊢
      cases hls with
      | tuple hls0 hls1 =>
          cases hvs1 with
          | tuple ha1 hb1 =>
              cases hvs2 with
              | tuple ha2 hb2 =>
                  have h1' := updateEnv_hasShape
                    (updateEnv_hasShape h1
                      (hasShape_of_subShape hsub0 (hasShape_taintWithPc pc ha1)))
                    (hasShape_of_subShape hsub1 (hasShape_taintWithPc pc hb1))
                  have h2' := updateEnv_hasShape
                    (updateEnv_hasShape h2
                      (hasShape_of_subShape hsub0 (hasShape_taintWithPc pc ha2)))
                    (hasShape_of_subShape hsub1 (hasShape_taintWithPc pc hb2))
                  have hlow0 : LowEq (Γ x0) _ _ :=
                    lowEq_mono hsub0 (lowEq_mono (subShape_taintWithPc_right pc s0) hls0)
                  have hlow1 : LowEq (Γ x1) _ _ :=
                    lowEq_mono hsub1 (lowEq_mono (subShape_taintWithPc_right pc s1) hls1)
                  exact ihb h1' h2' (updateEnv_lowEq (updateEnv_lowEq hlow hlow0) hlow1)
  | @whileStmt pc cLbl fuel cond body hc hb ihb =>
      cases hpc : pc.join cLbl with
      | sec =>
          have hbConf : ∀ ρ, EnvHasShape Γ ρ →
              EnvLowEq Γ ρ (evalStmt Φ ft depth ρ body).1 ∧
              (evalStmt Φ ft depth ρ body).2 = [] :=
            fun ρ hρ => stmt_high_pc_confinement hprog depth hb hpc hρ
          have hwhileConf : ∀ (f : Nat) (ρ : Env), EnvHasShape Γ ρ →
              EnvLowEq Γ ρ (evalStmt Φ ft depth ρ (.whileStmt f cond body)).1 ∧
              (evalStmt Φ ft depth ρ (.whileStmt f cond body)).2 = [] := by
            intro f
            induction f with
            | zero => intro ρ hρ; simp only [evalStmt]; exact ⟨envLowEq_refl hρ, trivial⟩
            | succ _ ihf =>
                intro ρ hρ
                simp only [evalStmt]; split
                · have ⟨hl1, ho1⟩ := hbConf ρ hρ
                  have hsh1 := evalStmt_hasShape hprog depth hb hρ
                  have ⟨hl2, ho2⟩ := ihf _ hsh1
                  exact ⟨envLowEq_trans hl1 hl2, by simp [ho1, ho2]⟩
                · exact ⟨envLowEq_refl hρ, rfl⟩
          have ⟨hc1, ho1⟩ := hwhileConf fuel ρ1 h1
          have ⟨hc2, ho2⟩ := hwhileConf fuel ρ2 h2
          exact ⟨envLowEq_trans (envLowEq_symm hc1) (envLowEq_trans hlow hc2), by rw [ho1, ho2]⟩
      | pub =>
          obtain ⟨_, hc0⟩ := label_join_eq_pub hpc
          subst hc0
          induction fuel generalizing ρ1 ρ2 with
          | zero => simp only [evalStmt]; exact ⟨hlow, trivial⟩
          | succ _ ihf =>
              have hlc := expr_noninterference h1 h2 hlow hc
              simp only [evalStmt]
              generalize evalExpr ρ1 cond = c1 at hlc ⊢
              generalize evalExpr ρ2 cond = c2 at hlc ⊢
              cases hlc with
              | scalarPub _ =>
                  split
                  · have ⟨hlow1, ho1⟩ := ihb h1 h2 hlow
                    have h1' := evalStmt_hasShape hprog depth hb h1
                    have h2' := evalStmt_hasShape hprog depth hb h2
                    have ⟨hlow2, ho2⟩ := ihf h1' h2' hlow1
                    exact ⟨hlow2, by simp [ho1, ho2]⟩
                  · exact ⟨hlow, rfl⟩
  | @forArray pc lenLbl x arr _ body ha hsub hb ihb =>
      have hva1 := evalExpr_hasShape h1 ha
      have hva2 := evalExpr_hasShape h2 ha
      cases hpc : pc.join lenLbl with
      | sec =>
          rw [hpc] at hsub
          have hconf1 : EnvLowEq Γ ρ1 (evalStmt Φ ft depth ρ1 (.forArray x arr body)).1 ∧
              (evalStmt Φ ft depth ρ1 (.forArray x arr body)).2 = [] := by
            simp only [evalStmt]
            generalize evalExpr ρ1 arr = a1 at hva1 ⊢
            cases hva1 with
            | array _ hxs1 =>
                exact evalForElems_high_pc_confinement hsub
                  (fun ρ' hρ' => evalStmt_hasShape hprog depth hb hρ')
                  (fun ρ' hρ' => stmt_high_pc_confinement hprog depth hb hpc hρ') h1 hxs1
          have hconf2 : EnvLowEq Γ ρ2 (evalStmt Φ ft depth ρ2 (.forArray x arr body)).1 ∧
              (evalStmt Φ ft depth ρ2 (.forArray x arr body)).2 = [] := by
            simp only [evalStmt]
            generalize evalExpr ρ2 arr = a2 at hva2 ⊢
            cases hva2 with
            | array _ hxs2 =>
                exact evalForElems_high_pc_confinement hsub
                  (fun ρ' hρ' => evalStmt_hasShape hprog depth hb hρ')
                  (fun ρ' hρ' => stmt_high_pc_confinement hprog depth hb hpc hρ') h2 hxs2
          exact ⟨envLowEq_trans (envLowEq_symm hconf1.1) (envLowEq_trans hlow hconf2.1),
                 by rw [hconf1.2, hconf2.2]⟩
      | pub =>
          obtain ⟨_, hlen0⟩ := label_join_eq_pub hpc
          subst hlen0
          rw [hpc, taintWithPc_pub] at hsub
          have hla := expr_noninterference h1 h2 hlow ha
          simp only [evalStmt]
          generalize evalExpr ρ1 arr = a1 at hva1 hla ⊢
          generalize evalExpr ρ2 arr = a2 at hva2 hla ⊢
          cases hla with
          | arrayPub hxs =>
              cases hva1 with
              | array _ hxs1 =>
                  cases hva2 with
                  | array _ hxs2 =>
                      exact evalForElems_noninterference hsub
                        (fun ρ' hρ' => evalStmt_hasShape hprog depth hb hρ')
                        (fun r1 r2 hr1 hr2 hlr => ihb hr1 hr2 hlr) h1 h2 hlow hxs1 hxs2 hxs
  | emitPublic he hpub =>
      have hle := expr_noninterference h1 h2 hlow he
      have heq := lowEq_eq_of_anySecret_pub hpub hle
      simp only [evalStmt, heq]; exact ⟨hlow, trivial⟩
  | callStmt harg hparam hpcIn hret =>
      exact hcall harg hparam hpcIn hret h1 h2 hlow

/-- **Main Statement & Interprocedural Noninterference Theorem**:
    For any well-typed program `(Φ, ft)`, any call depth `depth`, any well-typed statement `s`,
    and any two well-shaped environments `ρ1, ρ2` agreeing on all `.pub` slots (`EnvLowEq Γ ρ1 ρ2`),
    executing `s` produces low-equivalent post-environments AND strictly identical public output
    traces (`o1 = o2`). -/
theorem stmt_noninterference {Φ : FnSigTable} {ft : FnTable} (hprog : WellTypedProgram Φ ft) :
    ∀ (depth : Nat) {Γ : ShapeEnv} {pc : Label} {s : Stmt} {ρ1 ρ2 : Env},
      HasStmtType Φ Γ pc s →
      EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
      EnvLowEq Γ (evalStmt Φ ft depth ρ1 s).1 (evalStmt Φ ft depth ρ2 s).1 ∧
      (evalStmt Φ ft depth ρ1 s).2 = (evalStmt Φ ft depth ρ2 s).2 := by
  intro depth
  induction depth with
  | zero =>
      exact stmt_noninterference_step hprog 0
        (fun _ _ _ _ _ _ hlow => by simp only [evalStmt]; exact ⟨hlow, trivial⟩)
  | succ d ihd =>
      refine stmt_noninterference_step hprog (d + 1) ?_
      intro Γ pc dst fnId arg argShape ρ1 ρ2 harg hparam _ hret h1 h2 hlow
      have hfn := hprog fnId
      have hargSh1 := hasShape_of_subShape hparam (evalExpr_hasShape h1 harg)
      have hargSh2 := hasShape_of_subShape hparam (evalExpr_hasShape h2 harg)
      have hargLow := lowEq_mono hparam (expr_noninterference h1 h2 hlow harg)
      have hc0_1 := initCalleeEnv_hasShape hfn.paramMatch hargSh1
      have hc0_2 := initCalleeEnv_hasShape hfn.paramMatch hargSh2
      have hc0_low := initCalleeEnv_lowEq hfn.paramMatch hargLow
      have ⟨hc1_low, hoCallee⟩ := ihd hfn.bodyTyped hc0_1 hc0_2 hc0_low
      have hc1_1 := evalStmt_hasShape hprog d hfn.bodyTyped hc0_1
      have hc1_2 := evalStmt_hasShape hprog d hfn.bodyTyped hc0_2
      have hretLow := expr_noninterference hc1_1 hc1_2 hc1_low hfn.retTyped
      simp only [evalStmt]
      exact ⟨updateEnv_lowEq hlow
               (lowEq_mono hret (lowEq_mono (subShape_taintWithPc_right pc _) hretLow)),
             hoCallee⟩

/-- **End-to-End Interprocedural Compound Noninterference Theorem (CLAUDE_AUDIT S80)**:
    For any well-typed multi-function program `(Φ, ft)` and well-typed entrypoint `main`,
    varying ANY `#secret` scalar, struct field, tuple slot, array length/element, or
    map domain/key/value cannot alter the observable public output trace. -/
theorem program_noninterference {Φ : FnSigTable} {ft : FnTable} {Γ : ShapeEnv}
    {main : Stmt} {depth : Nat} {ρ1 ρ2 : Env}
    (hprog : WellTypedProgram Φ ft)
    (hmain : HasStmtType Φ Γ .pub main)
    (h1 : EnvHasShape Γ ρ1)
    (h2 : EnvHasShape Γ ρ2)
    (hlow : EnvLowEq Γ ρ1 ρ2) :
    (evalStmt Φ ft depth ρ1 main).2 = (evalStmt Φ ft depth ρ2 main).2 :=
  (stmt_noninterference hprog depth hmain h1 h2 hlow).2

/-- **Positive Control (Per-Field Struct Precision)**:
    Projecting a `.pub` field (field `0`) from a mixed struct `{ 0: pub, 1: sec }` is accepted
    by `HasStmtType` at `pc = .pub` and emits identical public output across secret variations. -/
theorem struct_pub_field_precision :
    let mixedStruct : TShape := .struct [(0, .scalar .pub), (1, .scalar .sec)]
    let Γ : ShapeEnv := fun _ => mixedStruct
    let Φ : FnSigTable := fun _ =>
      { paramShape := .scalar .pub, pcIn := .pub, retShape := .scalar .pub,
        localEnv := fun _ => .scalar .pub }
    let ft : FnTable := fun _ => { paramVar := 0, body := .skip, retExpr := .var 0 }
    let prog : Stmt := .emitPublic (.structGet (.var 0) 0)
    HasStmtType Φ Γ .pub prog ∧
    ∀ ρ1 ρ2, EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
      (evalStmt Φ ft 1 ρ1 prog).2 = (evalStmt Φ ft 1 ρ2 prog).2 := by
  intro mixedStruct Γ Φ ft prog
  have htyped : HasStmtType Φ Γ .pub prog :=
    .emitPublic (.structGet (.var 0) (fShape := .scalar .pub) rfl) rfl
  refine ⟨htyped, ?_⟩
  intro ρ1 ρ2 h1 h2 hlow
  have hprog : WellTypedProgram Φ ft := fun _ =>
    { paramMatch := rfl, bodyTyped := .skip .pub, retTyped := .var 0 }
  exact program_noninterference hprog htyped h1 h2 hlow

/-! ## Section 7: Six Concrete Negative-Control Leak Refutation Theorems (`¬ ...`) -/

/-- Default empty signature and function tables for single-procedure negative controls. -/
def emptySigTable : FnSigTable := fun _ =>
  { paramShape := .scalar .pub, pcIn := .pub, retShape := .scalar .pub,
    localEnv := fun _ => .scalar .pub }

def emptyFnTable : FnTable := fun _ =>
  { paramVar := 0, body := .skip, retExpr := .var 0 }

/-- **Negative Control 1 (Shallow Struct `==` Bug Refutation)**:
    If a buggy type checker assigns `.pub` to `s1 == s2` on structs `{ 0: pub, 1: sec }`
    (ignoring nested `#secret` field `1`), then noninterference is FALSE:
    two low-equivalent inputs produce distinct public outputs `[.vBool true] ≠ [.vBool false]`. -/
theorem neg_ctrl_struct_shallow_eq_leaks :
    let structS : TShape := .struct [(0, .scalar .pub), (1, .scalar .sec)]
    let Γ : ShapeEnv := fun _ => structS
    let target : Expr := .mkStruct [(0, .litInt 7), (1, .litInt 42)]
    let prog : Stmt := .emitPublic (.eq (.var 0) target)
    ¬ (∀ ρ1 ρ2, EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
        (evalStmt emptySigTable emptyFnTable 1 ρ1 prog).2 =
        (evalStmt emptySigTable emptyFnTable 1 ρ2 prog).2) := by
  intro structS Γ target prog hni
  let ρ1 : Env := fun _ => .vStruct [(0, .vInt 7), (1, .vInt 42)]
  let ρ2 : Env := fun _ => .vStruct [(0, .vInt 7), (1, .vInt 99)]
  have h1 : EnvHasShape Γ ρ1 := fun _ => .struct (.cons (.vInt .pub 7) (.cons (.vInt .sec 42) .nil))
  have h2 : EnvHasShape Γ ρ2 := fun _ => .struct (.cons (.vInt .pub 7) (.cons (.vInt .sec 99) .nil))
  have hlow : EnvLowEq Γ ρ1 ρ2 :=
    fun _ => .struct (.cons (.scalarPub (.vInt 7)) (.cons (.scalarSec (.vInt 42) (.vInt 99)) .nil))
  have heq := hni ρ1 ρ2 h1 h2 hlow
  simp [prog, target, ρ1, ρ2, evalStmt, evalExpr, evalStructFields, valBeq, valBeqFields] at heq

/-- **Negative Control 2 (Tuple `<` Comparison Ignoring `#secret` Slot Refutation)**:
    If a buggy checker ignores `#secret` in slot 1 of a tuple `(pub, sec)` during `<`
    comparison and emits the boolean publicly, noninterference is FALSE. -/
theorem neg_ctrl_tuple_cmp_leaks :
    let tupS : TShape := .tuple (.scalar .pub) (.scalar .sec)
    let Γ : ShapeEnv := fun _ => tupS
    let bound : Expr := .mkTuple (.litInt 10) (.litInt 50)
    let prog : Stmt := .emitPublic (.lt (.var 0) bound)
    ¬ (∀ ρ1 ρ2, EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
        (evalStmt emptySigTable emptyFnTable 1 ρ1 prog).2 =
        (evalStmt emptySigTable emptyFnTable 1 ρ2 prog).2) := by
  intro tupS Γ bound prog hni
  let ρ1 : Env := fun _ => .vTuple (.vInt 10) (.vInt 1)
  let ρ2 : Env := fun _ => .vTuple (.vInt 10) (.vInt 100)
  have h1 : EnvHasShape Γ ρ1 := fun _ => .tuple (.vInt .pub 10) (.vInt .sec 1)
  have h2 : EnvHasShape Γ ρ2 := fun _ => .tuple (.vInt .pub 10) (.vInt .sec 100)
  have hlow : EnvLowEq Γ ρ1 ρ2 :=
    fun _ => .tuple (.scalarPub (.vInt 10)) (.scalarSec (.vInt 1) (.vInt 100))
  have heq := hni ρ1 ρ2 h1 h2 hlow
  simp [prog, bound, ρ1, ρ2, evalStmt, evalExpr, valLt, valBeq] at heq

/-- **Negative Control 3 (Array Length Taint Omitted After Secret-Branch Push Refutation)**:
    If a buggy checker treats `arr.len` as `.pub` even after pushing inside an `if secret_cond`
    branch, then noninterference is FALSE: `len` leaks the secret boolean (`1 ≠ 0`). -/
theorem neg_ctrl_array_len_taint_omitted_leaks :
    let Γ : ShapeEnv := fun x =>
      if x = 0 then .scalar .sec else .array .pub (.scalar .pub)
    let prog : Stmt :=
      .seq (.ifStmt (.var 0) (.assign 1 (.arrayPush (.var 1) (.litInt 1))) .skip)
           (.emitPublic (.arrayLen (.var 1)))
    ¬ (∀ ρ1 ρ2, EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
        (evalStmt emptySigTable emptyFnTable 1 ρ1 prog).2 =
        (evalStmt emptySigTable emptyFnTable 1 ρ2 prog).2) := by
  intro Γ prog hni
  let ρ1 : Env := fun x => if x = 0 then .vBool true else .vArray []
  let ρ2 : Env := fun x => if x = 0 then .vBool false else .vArray []
  have h1 : EnvHasShape Γ ρ1 := fun x => by
    by_cases hx : x = 0
    · simp only [Γ, ρ1, hx, ↓reduceIte]; exact .vBool .sec true
    · simp only [Γ, ρ1, hx, ↓reduceIte]; exact .array .pub .nil
  have h2 : EnvHasShape Γ ρ2 := fun x => by
    by_cases hx : x = 0
    · simp only [Γ, ρ2, hx, ↓reduceIte]; exact .vBool .sec false
    · simp only [Γ, ρ2, hx, ↓reduceIte]; exact .array .pub .nil
  have hlow : EnvLowEq Γ ρ1 ρ2 := fun x => by
    by_cases hx : x = 0
    · simp only [Γ, ρ1, ρ2, hx, ↓reduceIte]; exact .scalarSec _ _
    · simp only [Γ, ρ1, ρ2, hx, ↓reduceIte]; exact .arrayPub .nil
  have heq := hni ρ1 ρ2 h1 h2 hlow
  simp [prog, ρ1, ρ2, evalStmt, evalExpr, valTruthy, updateEnv] at heq

/-- **Negative Control 4 (Map Lookup With `#secret` Key Omitting Key Taint Refutation)**:
    If a buggy checker assigns `.pub` to `mapLookup m secKey default` on an all-public map
    `{ 1 ↦ 100, 2 ↦ 200 }`, then noninterference is FALSE (`100 ≠ 200`). -/
theorem neg_ctrl_map_secret_key_lookup_leaks :
    let Γ : ShapeEnv := fun _ => .scalar .sec
    let pubMap : Expr :=
      .mapInsert (.mapInsert .mapEmpty (.litInt 1) (.litInt 100)) (.litInt 2) (.litInt 200)
    let prog : Stmt := .emitPublic (.mapLookup pubMap (.var 0) (.litInt 0))
    ¬ (∀ ρ1 ρ2, EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
        (evalStmt emptySigTable emptyFnTable 1 ρ1 prog).2 =
        (evalStmt emptySigTable emptyFnTable 1 ρ2 prog).2) := by
  intro Γ pubMap prog hni
  let ρ1 : Env := fun _ => .vInt 1
  let ρ2 : Env := fun _ => .vInt 2
  have h1 : EnvHasShape Γ ρ1 := fun _ => .vInt .sec 1
  have h2 : EnvHasShape Γ ρ2 := fun _ => .vInt .sec 2
  have hlow : EnvLowEq Γ ρ1 ρ2 := fun _ => .scalarSec _ _
  have heq := hni ρ1 ρ2 h1 h2 hlow
  simp [prog, pubMap, ρ1, ρ2, evalStmt, evalExpr, valAsInt, mapInsertEntry, mapLookupEntry] at heq

/-- **Negative Control 5 (Implicit Flow via `if` on `#secret` Condition Refutation)**:
    If a buggy checker omits PC taint propagation in `ifStmt` (`pc.join cLbl`), allowing
    assignment of public constants `1`/`0` to a `.pub` variable inside a `#secret` branch,
    then emitting that `.pub` variable violates noninterference (`1 ≠ 0`). -/
theorem neg_ctrl_secret_branch_implicit_flow_leaks :
    let Γ : ShapeEnv := fun x => if x = 0 then .scalar .sec else .scalar .pub
    let prog : Stmt :=
      .seq (.ifStmt (.var 0) (.assign 1 (.litInt 1)) (.assign 1 (.litInt 0)))
           (.emitPublic (.var 1))
    ¬ (∀ ρ1 ρ2, EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
        (evalStmt emptySigTable emptyFnTable 1 ρ1 prog).2 =
        (evalStmt emptySigTable emptyFnTable 1 ρ2 prog).2) := by
  intro Γ prog hni
  let ρ1 : Env := fun x => if x = 0 then .vBool true else .vInt 0
  let ρ2 : Env := fun x => if x = 0 then .vBool false else .vInt 0
  have h1 : EnvHasShape Γ ρ1 := fun x => by
    by_cases hx : x = 0
    · simp only [Γ, ρ1, hx, ↓reduceIte]; exact .vBool .sec true
    · simp only [Γ, ρ1, hx, ↓reduceIte]; exact .vInt .pub 0
  have h2 : EnvHasShape Γ ρ2 := fun x => by
    by_cases hx : x = 0
    · simp only [Γ, ρ2, hx, ↓reduceIte]; exact .vBool .sec false
    · simp only [Γ, ρ2, hx, ↓reduceIte]; exact .vInt .pub 0
  have hlow : EnvLowEq Γ ρ1 ρ2 := fun x => by
    by_cases hx : x = 0
    · simp only [Γ, ρ1, ρ2, hx, ↓reduceIte]; exact .scalarSec _ _
    · simp only [Γ, ρ1, ρ2, hx, ↓reduceIte]; exact .scalarPub _
  have heq := hni ρ1 ρ2 h1 h2 hlow
  simp [prog, ρ1, ρ2, evalStmt, evalExpr, valTruthy, updateEnv] at heq

/-- **Negative Control 6 (Interprocedural Call Parameter Subtyping Bug Refutation)**:
    If a buggy interprocedural checker omits contravariant parameter checking
    (`SubShape argShape (Φ fnId).paramShape`), passing a `#secret` argument to a callee
    whose signature expects `.pub` and emits its parameter violates noninterference (`42 ≠ 99`). -/
theorem neg_ctrl_interproc_param_subtyping_bug_leaks :
    let Φ : FnSigTable := fun _ =>
      { paramShape := .scalar .pub, pcIn := .pub, retShape := .scalar .pub,
        localEnv := fun _ => .scalar .pub }
    let ft : FnTable := fun _ =>
      { paramVar := 0, body := .emitPublic (.var 0), retExpr := .var 0 }
    let Γ : ShapeEnv := fun _ => .scalar .sec
    let prog : Stmt := .callStmt 1 0 (.var 0)
    ¬ (∀ ρ1 ρ2, EnvHasShape Γ ρ1 → EnvHasShape Γ ρ2 → EnvLowEq Γ ρ1 ρ2 →
        (evalStmt Φ ft 2 ρ1 prog).2 =
        (evalStmt Φ ft 2 ρ2 prog).2) := by
  intro Φ ft Γ prog hni
  let ρ1 : Env := fun _ => .vInt 42
  let ρ2 : Env := fun _ => .vInt 99
  have h1 : EnvHasShape Γ ρ1 := fun _ => .vInt .sec 42
  have h2 : EnvHasShape Γ ρ2 := fun _ => .vInt .sec 99
  have hlow : EnvLowEq Γ ρ1 ρ2 := fun _ => .scalarSec _ _
  have heq := hni ρ1 ρ2 h1 h2 hlow
  simp [prog, Φ, ft, ρ1, ρ2, evalStmt, evalExpr, initCalleeEnv, updateEnv] at heq

/-! ## Section 8: Executable `rfl` / `decide` Witnesses & Zero-Trust Axiom Audit -/

/-- Witness 1 (`rfl`): Recursive S80 `anySecret` detects `#secret` nested inside a struct
    inside a tuple inside an array inside a map. -/
theorem witness_anySecret_deep_compound :
    anySecret (.map .pub .pub (.array .pub (.tuple (.scalar .pub)
      (.struct [(0, .scalar .pub), (1, .scalar .sec)])))) = .sec := rfl

/-- Witness 2 (`rfl`): `anySecret` of an all-public nested compound shape is `.pub`. -/
theorem witness_anySecret_all_pub_compound :
    anySecret (.map .pub .pub (.array .pub (.tuple (.scalar .pub)
      (.struct [(0, .scalar .pub), (1, .scalar .pub)])))) = .pub := rfl

/-- Witness 3 (`rfl`): `joinShape` performs exact per-field join on compatible structs. -/
theorem witness_joinShape_struct_per_field :
    joinShape (.struct [(0, .scalar .pub), (1, .scalar .sec)])
              (.struct [(0, .scalar .pub), (1, .scalar .pub)]) =
    some (.struct [(0, .scalar .pub), (1, .scalar .sec)]) := rfl

/-- Witness 4 (`rfl`): `taintWithPc .sec` lifts array length and map domain/key/value labels. -/
theorem witness_taintWithPc_array_and_map :
    taintWithPc .sec (.tuple (.array .pub (.scalar .pub)) (.map .pub .pub (.scalar .pub))) =
    .tuple (.array .sec (.scalar .sec)) (.map .sec .sec (.scalar .sec)) := rfl

/-- Witness 5 (`decide`): Lattice order forbids flowing `.sec` into `.pub`. -/
theorem witness_label_sec_not_le_pub :
    Label.sec.leB .pub = false ∧ Label.pub.leB .sec = true := by decide

/-- Witness 6 (`decide`): `anySecret` distinguishes mixed vs. public struct shapes. -/
theorem witness_anySecret_struct_differs :
    anySecret (.struct [(0, .scalar .pub), (1, .scalar .sec)]) ≠
    anySecret (.struct [(0, .scalar .pub), (1, .scalar .pub)]) := by decide

/-- Witness 7 (`decide`): `lookupShape` preserves per-field `.pub` precision on mixed structs. -/
theorem witness_lookupShape_pub_field :
    lookupShape 0 [(0, .scalar .pub), (1, .scalar .sec)] = some (.scalar .pub) ∧
    lookupShape 1 [(0, .scalar .pub), (1, .scalar .sec)] = some (.scalar .sec) := ⟨rfl, rfl⟩

/-- Witness 8 (`simp`): Concrete struct `==` diverges across secret field values. -/
theorem witness_struct_beq_diverges :
    valBeq (.vStruct [(0, .vInt 7), (1, .vInt 42)])
           (.vStruct [(0, .vInt 7), (1, .vInt 42)]) ≠
    valBeq (.vStruct [(0, .vInt 7), (1, .vInt 99)])
           (.vStruct [(0, .vInt 7), (1, .vInt 42)]) := by
  simp [valBeq, valBeqFields]

/-- Witness 9 (`simp`): Concrete tuple `<` diverges across secret second slot. -/
theorem witness_tuple_lt_diverges :
    valLt (.vTuple (.vInt 10) (.vInt 1)) (.vTuple (.vInt 10) (.vInt 50)) ≠
    valLt (.vTuple (.vInt 10) (.vInt 100)) (.vTuple (.vInt 10) (.vInt 50)) := by
  simp [valLt, valBeq]

/-- Witness 10 (`simp`): Concrete map lookup with distinct secret keys returns distinct values. -/
theorem witness_map_lookup_diverges :
    let m := mapInsertEntry 2 (.vInt 200) (mapInsertEntry 1 (.vInt 100) [])
    valBeq ((mapLookupEntry 1 m).getD (.vInt 0))
           ((mapLookupEntry 2 m).getD (.vInt 0)) = false := by
  simp [mapInsertEntry, mapLookupEntry, valBeq]

/-- Witness 11 (`simp`): Concrete interprocedural call projecting public field 0 of a mixed struct
    returns identical public output `[.vInt 7]` for secret field `42` and secret field `99`. -/
theorem witness_interproc_pub_field_equal :
    let mixedS : TShape := .struct [(0, .scalar .pub), (1, .scalar .sec)]
    let Φ : FnSigTable := fun _ =>
      { paramShape := mixedS, pcIn := .pub, retShape := .scalar .pub,
        localEnv := fun _ => mixedS }
    let ft : FnTable := fun _ =>
      { paramVar := 0, body := .emitPublic (.structGet (.var 0) 0),
        retExpr := .structGet (.var 0) 0 }
    let prog : Stmt := .callStmt 1 0 (.var 0)
    let ρ1 : Env := fun _ => .vStruct [(0, .vInt 7), (1, .vInt 42)]
    let ρ2 : Env := fun _ => .vStruct [(0, .vInt 7), (1, .vInt 99)]
    (evalStmt Φ ft 2 ρ1 prog).2 = [.vInt 7] ∧
    (evalStmt Φ ft 2 ρ2 prog).2 = [.vInt 7] := by
  simp [evalStmt, evalExpr, initCalleeEnv, updateEnv, lookupField]

/-! ### Zero-Trust Axiom Audit (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.expr_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms expr_noninterference

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.stmt_high_pc_confinement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stmt_high_pc_confinement

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.stmt_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms stmt_noninterference

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.program_noninterference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms program_noninterference

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.struct_pub_field_precision' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms struct_pub_field_precision

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.neg_ctrl_struct_shallow_eq_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_struct_shallow_eq_leaks

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.neg_ctrl_tuple_cmp_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_tuple_cmp_leaks

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.neg_ctrl_array_len_taint_omitted_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_array_len_taint_omitted_leaks

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.neg_ctrl_map_secret_key_lookup_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_map_secret_key_lookup_leaks

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.neg_ctrl_secret_branch_implicit_flow_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_secret_branch_implicit_flow_leaks

/-- info: 'ZedVerify.SecretTaintCompoundNoninterferenceSound.neg_ctrl_interproc_param_subtyping_bug_leaks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms neg_ctrl_interproc_param_subtyping_bug_leaks

end ZedVerify.SecretTaintCompoundNoninterferenceSound
