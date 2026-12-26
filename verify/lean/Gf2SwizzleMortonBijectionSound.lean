/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  GF(2) Invertible Bit-Matrix Tensor Swizzle Bijection &
  Morton Z-Order Bank-Conflict-Free Layout Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/Gf2SwizzleMortonBijectionSound.lean

  Standalone zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `opaque`,
  zero `partial`) establishing:

    Section 1 — GF(2) Field Algebra & Bit-Vector Space F_2^n
      - Complete F_2 field laws on `Bool` (`gf2Add`, `gf2Mul`)
      - F_2-linear folding (`foldXor`) with additivity, scaling, and Fubini double-sum swap
      - Bit-vector space (`BitVecF2 n`), `vecAdd` (abelian group of exponent 2),
        and bilinear inner product `vecDot`

    Section 2 — General n x n GF(2) Bit-Matrices & GL_n(F_2) Group Structure
      - `BitMat n`, `matId`, `matMulVec`, `matMul`
      - Linearity (`matMulVec_add`, `matMulVec_zero`), identity, and associativity
        (`matMulVec_assoc`, `matMul_assoc`)
      - Witnessed invertible matrices `InvertibleBitMat n` with exact left/right inverse,
        bijectivity (`InvertibleBitMat.bijective`), group composition (`comp`), and inverse (`symm`)
      - Constructive families:
          (a) `permInvertibleBitMat`: any bit permutation in S_n lifts to GL_n(F_2)
          (b) `involutiveShearMat`: any I xor E with E^2 = 0 is self-inverse in GL_n(F_2)
          (c) `tileXorSwizzleMat`: 2D tensor tile row-to-col XOR shear in GL_{r+c}(F_2)

    Section 3 — Bit-Vector <-> Fin (2^n) Address Encoding & Lifted Bijections
      - `toBits` / `fromBits` round-trip bijection between `Fin (2^n)` and `BitVecF2 n`
      - `InvertibleBitMat.applyAddr` lifting GL_n(F_2) to exact address bijections on `Fin (2^n)`

    Section 4 — 2D Morton Z-Order Interleaving, GL_{2k}(F_2) Equivalence & Quadtree Locality
      - `mortonInterleave` / `mortonDeinterleaveX` / `mortonDeinterleaveY` for arbitrary bit-width k
      - Exact bit-level characterization (`testBit` on even/odd/out-of-range positions),
        round-trip inverse, and full bijection on `Fin (2^k) x Fin (2^k) -> Fin (2^(2*k))`
      - `mortonPermMat k : InvertibleBitMat (2 * k)` and `mortonPermMat_eq_mortonInterleave`:
        proving Morton Z-order is literally a GL_{2k}(F_2) permutation matrix
      - `mortonInterleave_quadtree_prefix`: exact 2^d x 2^d quadtree spatial locality preservation

    Section 5 — Tensor Layout IR, Shared-Memory Store Semantics & Bank-Conflict-Free Soundness
      - `SwizzleLayoutIR`, `SmemState`, `loadElem`, `storeElem`
      - `smem_read_after_write_sound`: zero aliasing & exact read-after-write integrity
      - Master GF(2) Bank-Conflict-Free Criterion (`gf2_affine_slice_bank_conflict_free`):
        any affine bit-slice whose b x b bank projection is in GL_b(F_2) has ZERO bank conflicts
      - Instantiations:
          (a) Row- and column-bank-conflict-free soundness for `tileXorSwizzleMat` (all 2^b x 2^b
              tiles, specialized to 32x32 32-bank GPU shared memory)
          (b) 2D quadtree sub-tile bank-conflict-free soundness for Morton Z-order layouts
          (c) Composed Morton-XOR swizzle (`mortonXorSwizzleMat`) preserving full bijection

    Section 6 — Concrete Negative-Control Counterexample / Refutation Theorems (5 counterexamples)
      - Singular GF(2) matrix causes coordinate collision & read-after-write corruption
      - Unswizzled 32x32 row-major layout suffers 32-way column bank conflict
      - Truncated 3-bit XOR mask on 32x32 32-bank tile suffers column bank conflict
      - Unswizzled Morton Z-order layout suffers row bank conflict on 8-bank memory
      - Modular addition modulo 2^k breaks self-inverse (involution) property

    Section 7 — Master Soundness Theorem & Zero-Trust Kernel Axiom Audit
      - `gf2_swizzle_morton_bijection_layout_sound`
      - `#print axioms` audit confirming only standard Lean 4 core axioms

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/Gf2SwizzleMortonBijectionSound.lean
-/

namespace ZedVerify.Gf2SwizzleMortonBijectionSound

/-- Standalone bijectivity predicate (injective ∧ surjective) without Mathlib. -/
def Bijective {α β : Sort _} (f : α → β) : Prop :=
  Function.Injective f ∧ Function.Surjective f

/-! ============================================================================
    SECTION 1: GF(2) FIELD ALGEBRA & BIT-VECTOR SPACE F_2^n
    ============================================================================ -/

/-- Addition in GF(2) is boolean XOR. -/
@[inline] def gf2Add (a b : Bool) : Bool := xor a b

/-- Multiplication in GF(2) is boolean AND. -/
@[inline] def gf2Mul (a b : Bool) : Bool := a && b

theorem gf2Add_comm (a b : Bool) : gf2Add a b = gf2Add b a := by
  cases a <;> cases b <;> rfl

theorem gf2Add_assoc (a b c : Bool) : gf2Add (gf2Add a b) c = gf2Add a (gf2Add b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem gf2Add_false_left (a : Bool) : gf2Add false a = a := by
  cases a <;> rfl

theorem gf2Add_false_right (a : Bool) : gf2Add a false = a := by
  cases a <;> rfl

theorem gf2Add_self (a : Bool) : gf2Add a a = false := by
  cases a <;> rfl

theorem gf2Add_cancel_right (a b : Bool) : gf2Add (gf2Add a b) b = a := by
  cases a <;> cases b <;> rfl

theorem gf2Add_cancel_left (a b : Bool) : gf2Add a (gf2Add a b) = b := by
  cases a <;> cases b <;> rfl

theorem gf2Mul_comm (a b : Bool) : gf2Mul a b = gf2Mul b a := by
  cases a <;> cases b <;> rfl

theorem gf2Mul_assoc (a b c : Bool) : gf2Mul (gf2Mul a b) c = gf2Mul a (gf2Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem gf2Mul_true_left (a : Bool) : gf2Mul true a = a := by
  cases a <;> rfl

theorem gf2Mul_true_right (a : Bool) : gf2Mul a true = a := by
  cases a <;> rfl

theorem gf2Mul_false_left (a : Bool) : gf2Mul false a = false := by
  rfl

theorem gf2Mul_false_right (a : Bool) : gf2Mul a false = false := by
  cases a <;> rfl

theorem gf2Mul_add_left (a b c : Bool) :
    gf2Mul a (gf2Add b c) = gf2Add (gf2Mul a b) (gf2Mul a c) := by
  cases a <;> cases b <;> cases c <;> rfl

theorem gf2Mul_add_right (a b c : Bool) :
    gf2Mul (gf2Add a b) c = gf2Add (gf2Mul a c) (gf2Mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

/-- Sum over `Fin n` in GF(2) (iterated XOR). -/
def foldXor : {n : Nat} → (Fin n → Bool) → Bool
  | 0, _ => false
  | _ + 1, f => gf2Add (foldXor (fun i => f i.castSucc)) (f (Fin.last _))

theorem foldXor_congr {n : Nat} {f g : Fin n → Bool} (h : ∀ i, f i = g i) :
    foldXor f = foldXor g := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [foldXor]
    rw [ih (fun i => h i.castSucc), h (Fin.last m)]

theorem foldXor_zero (n : Nat) : foldXor (fun (_ : Fin n) => false) = false := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [foldXor, ih, gf2Add_false_left]

theorem foldXor_add {n : Nat} (f g : Fin n → Bool) :
    foldXor (fun i => gf2Add (f i) (g i)) = gf2Add (foldXor f) (foldXor g) := by
  induction n with
  | zero => rfl
  | succ m ih =>
    simp only [foldXor]
    rw [ih (fun i => f i.castSucc) (fun i => g i.castSucc)]
    cases foldXor (fun i => f i.castSucc) <;>
    cases foldXor (fun i => g i.castSucc) <;>
    cases f (Fin.last m) <;>
    cases g (Fin.last m) <;> rfl

theorem foldXor_scale_left {n : Nat} (a : Bool) (f : Fin n → Bool) :
    foldXor (fun i => gf2Mul a (f i)) = gf2Mul a (foldXor f) := by
  induction n with
  | zero => simp [foldXor, gf2Mul_false_right]
  | succ m ih =>
    simp only [foldXor]
    rw [ih (fun i => f i.castSucc), gf2Mul_add_left]

theorem foldXor_scale_right {n : Nat} (f : Fin n → Bool) (a : Bool) :
    foldXor (fun i => gf2Mul (f i) a) = gf2Mul (foldXor f) a := by
  induction n with
  | zero => simp [foldXor, gf2Mul_false_left]
  | succ m ih =>
    simp only [foldXor]
    rw [ih (fun i => f i.castSucc), gf2Mul_add_right]

/-- Fubini double-sum exchange theorem over GF(2). -/
theorem foldXor_swap {m n : Nat} (f : Fin m → Fin n → Bool) :
    foldXor (fun i => foldXor (fun j => f i j)) =
    foldXor (fun j => foldXor (fun i => f i j)) := by
  induction m with
  | zero =>
    simp only [foldXor]
    symm
    exact foldXor_zero n
  | succ k ih =>
    simp only [foldXor]
    rw [ih (fun i j => f i.castSucc j)]
    rw [← foldXor_add]

/-- Kronecker delta indicator sum over `Fin n`. -/
theorem foldXor_ite_eq_right {n : Nat} (k : Fin n) (f : Fin n → Bool) :
    foldXor (fun i => gf2Mul (decide (i = k)) (f i)) = f k := by
  induction n with
  | zero => exact Fin.elim0 k
  | succ m ih =>
    simp only [foldXor]
    by_cases hk : k = Fin.last m
    · subst hk
      have hzero : foldXor (fun (i : Fin m) =>
          gf2Mul (decide (i.castSucc = Fin.last m)) (f i.castSucc)) = false := by
        rw [foldXor_congr (g := fun _ => false)]
        · exact foldXor_zero m
        · intro i
          have hne : i.castSucc ≠ Fin.last m := by
            intro heq
            have hval := congrArg Fin.val heq
            simp only [Fin.val_castSucc, Fin.val_last] at hval
            omega
          simp [hne, gf2Mul_false_left]
      rw [hzero, gf2Add_false_left]
      simp [gf2Mul_true_left]
    · have hlt : k.val < m := by
        have hle := k.isLt
        have hne : k.val ≠ m := by
          intro heq
          apply hk
          exact Fin.ext heq
        omega
      let k' : Fin m := ⟨k.val, hlt⟩
      have hk_eq : k = k'.castSucc := Fin.ext rfl
      have hlast_ne : Fin.last m ≠ k := fun h => hk h.symm
      simp only [hlast_ne, decide_false, gf2Mul_false_left, gf2Add_false_right]
      have hcongr :
          foldXor (fun (i : Fin m) => gf2Mul (decide (i.castSucc = k)) (f i.castSucc)) =
          foldXor (fun (i : Fin m) => gf2Mul (decide (i = k')) (f i.castSucc)) := by
        apply foldXor_congr
        intro i
        by_cases h : i = k'
        · subst h
          simp [hk_eq]
        · have h' : i.castSucc ≠ k := by
            intro hc
            have hval : i.castSucc.val = k.val := congrArg Fin.val hc
            exact h (Fin.ext hval)
          simp [h, h']
      rw [hcongr, ih k' (fun i => f i.castSucc), ← hk_eq]

theorem foldXor_ite_eq_left {n : Nat} (k : Fin n) (f : Fin n → Bool) :
    foldXor (fun i => gf2Mul (decide (k = i)) (f i)) = f k := by
  have hcongr :
      foldXor (fun i => gf2Mul (decide (k = i)) (f i)) =
      foldXor (fun i => gf2Mul (decide (i = k)) (f i)) := by
    apply foldXor_congr
    intro i
    by_cases h : i = k
    · subst h; simp
    · have h' : k ≠ i := fun hc => h hc.symm
      simp [h, h']
  rw [hcongr]
  exact foldXor_ite_eq_right k f

/-- An n-bit vector over GF(2). -/
abbrev BitVecF2 (n : Nat) := Fin n → Bool

def vecZero (n : Nat) : BitVecF2 n := fun _ => false

def vecAdd {n : Nat} (u v : BitVecF2 n) : BitVecF2 n :=
  fun i => gf2Add (u i) (v i)

def vecDot {n : Nat} (u v : BitVecF2 n) : Bool :=
  foldXor (fun i => gf2Mul (u i) (v i))

theorem vecAdd_comm {n : Nat} (u v : BitVecF2 n) : vecAdd u v = vecAdd v u := by
  funext i; exact gf2Add_comm (u i) (v i)

theorem vecAdd_assoc {n : Nat} (u v w : BitVecF2 n) :
    vecAdd (vecAdd u v) w = vecAdd u (vecAdd v w) := by
  funext i; exact gf2Add_assoc (u i) (v i) (w i)

theorem vecAdd_self {n : Nat} (u : BitVecF2 n) : vecAdd u u = vecZero n := by
  funext i; exact gf2Add_self (u i)

theorem vecAdd_zero_left {n : Nat} (u : BitVecF2 n) : vecAdd (vecZero n) u = u := by
  funext i; exact gf2Add_false_left (u i)

theorem vecAdd_zero_right {n : Nat} (u : BitVecF2 n) : vecAdd u (vecZero n) = u := by
  funext i; exact gf2Add_false_right (u i)

theorem vecDot_zero_right {n : Nat} (u : BitVecF2 n) : vecDot u (vecZero n) = false := by
  unfold vecDot vecZero
  rw [foldXor_congr (g := fun _ => false) (fun i => gf2Mul_false_right (u i))]
  exact foldXor_zero n

theorem vecDot_add_right {n : Nat} (u v w : BitVecF2 n) :
    vecDot u (vecAdd v w) = gf2Add (vecDot u v) (vecDot u w) := by
  unfold vecDot vecAdd
  rw [foldXor_congr (g := fun i => gf2Add (gf2Mul (u i) (v i)) (gf2Mul (u i) (w i)))
        (fun i => gf2Mul_add_left (u i) (v i) (w i))]
  exact foldXor_add _ _

theorem vecDot_add_left {n : Nat} (u v w : BitVecF2 n) :
    vecDot (vecAdd u v) w = gf2Add (vecDot u w) (vecDot v w) := by
  unfold vecDot vecAdd
  rw [foldXor_congr (g := fun i => gf2Add (gf2Mul (u i) (w i)) (gf2Mul (v i) (w i)))
        (fun i => gf2Mul_add_right (u i) (v i) (w i))]
  exact foldXor_add _ _

/-! ============================================================================
    SECTION 2: GENERAL n x n GF(2) BIT-MATRICES & GL_n(F_2) GROUP STRUCTURE
    ============================================================================ -/

/-- An n x n matrix over GF(2). -/
abbrev BitMat (n : Nat) := Fin n → Fin n → Bool

def matZero (n : Nat) : BitMat n := fun _ _ => false

def matId (n : Nat) : BitMat n := fun i j => decide (i = j)

def matAdd {n : Nat} (A B : BitMat n) : BitMat n :=
  fun i j => gf2Add (A i j) (B i j)

def matMulVec {n : Nat} (M : BitMat n) (v : BitVecF2 n) : BitVecF2 n :=
  fun i => vecDot (M i) v

def matMul {n : Nat} (A B : BitMat n) : BitMat n :=
  fun i j => vecDot (A i) (fun k => B k j)

theorem matMulVec_zero {n : Nat} (M : BitMat n) : matMulVec M (vecZero n) = vecZero n := by
  funext i; exact vecDot_zero_right (M i)

theorem matMulVec_add {n : Nat} (M : BitMat n) (u v : BitVecF2 n) :
    matMulVec M (vecAdd u v) = vecAdd (matMulVec M u) (matMulVec M v) := by
  funext i; exact vecDot_add_right (M i) u v

theorem matMulVec_id {n : Nat} (v : BitVecF2 n) : matMulVec (matId n) v = v := by
  funext i
  exact foldXor_ite_eq_left i v

theorem matMulVec_assoc {n : Nat} (A B : BitMat n) (v : BitVecF2 n) :
    matMulVec A (matMulVec B v) = matMulVec (matMul A B) v := by
  funext i
  unfold matMulVec matMul vecDot
  have h1 :
      foldXor (fun k => gf2Mul (A i k) (foldXor (fun j => gf2Mul (B k j) (v j)))) =
      foldXor (fun k => foldXor (fun j => gf2Mul (A i k) (gf2Mul (B k j) (v j)))) := by
    apply foldXor_congr
    intro k
    rw [← foldXor_scale_left]
  rw [h1, foldXor_swap]
  apply foldXor_congr
  intro j
  rw [← foldXor_scale_right]
  apply foldXor_congr
  intro k
  exact (gf2Mul_assoc (A i k) (B k j) (v j)).symm

theorem matMul_id_left {n : Nat} (M : BitMat n) : matMul (matId n) M = M := by
  funext i j
  exact foldXor_ite_eq_left i (fun k => M k j)

theorem matMul_id_right {n : Nat} (M : BitMat n) : matMul M (matId n) = M := by
  funext i j
  unfold matMul matId vecDot
  have hcongr :
      foldXor (fun k => gf2Mul (M i k) (decide (k = j))) =
      foldXor (fun k => gf2Mul (decide (k = j)) (M i k)) := by
    apply foldXor_congr
    intro k
    exact gf2Mul_comm (M i k) (decide (k = j))
  rw [hcongr]
  exact foldXor_ite_eq_right j (fun k => M i k)

theorem matMul_assoc {n : Nat} (A B C : BitMat n) :
    matMul (matMul A B) C = matMul A (matMul B C) := by
  funext i j
  have h := congrFun (matMulVec_assoc A B (fun k => C k j)) i
  exact h.symm

theorem matMul_add_left {n : Nat} (A B C : BitMat n) :
    matMul A (matAdd B C) = matAdd (matMul A B) (matMul A C) := by
  funext i j
  exact vecDot_add_right (A i) (fun k => B k j) (fun k => C k j)

theorem matMul_add_right {n : Nat} (A B C : BitMat n) :
    matMul (matAdd A B) C = matAdd (matMul A C) (matMul B C) := by
  funext i j
  exact vecDot_add_left (A i) (B i) (fun k => C k j)

theorem matAdd_self {n : Nat} (A : BitMat n) : matAdd A A = matZero n := by
  funext i j; exact gf2Add_self (A i j)

theorem matAdd_zero_right {n : Nat} (A : BitMat n) : matAdd A (matZero n) = A := by
  funext i j; exact gf2Add_false_right (A i j)

theorem matAdd_assoc {n : Nat} (A B C : BitMat n) :
    matAdd (matAdd A B) C = matAdd A (matAdd B C) := by
  funext i j; exact gf2Add_assoc (A i j) (B i j) (C i j)

/-- A witnessed invertible n x n matrix in GL_n(F_2). -/
structure InvertibleBitMat (n : Nat) where
  fwd : BitMat n
  inv : BitMat n
  leftInv : matMul inv fwd = matId n
  rightInv : matMul fwd inv = matId n

theorem InvertibleBitMat.apply_inv_fwd {n : Nat} (M : InvertibleBitMat n) (v : BitVecF2 n) :
    matMulVec M.inv (matMulVec M.fwd v) = v := by
  rw [matMulVec_assoc, M.leftInv, matMulVec_id]

theorem InvertibleBitMat.apply_fwd_inv {n : Nat} (M : InvertibleBitMat n) (v : BitVecF2 n) :
    matMulVec M.fwd (matMulVec M.inv v) = v := by
  rw [matMulVec_assoc, M.rightInv, matMulVec_id]

theorem InvertibleBitMat.injective {n : Nat} (M : InvertibleBitMat n) :
    Function.Injective (matMulVec M.fwd) := by
  intro u v h
  have h' := congrArg (matMulVec M.inv) h
  rw [M.apply_inv_fwd, M.apply_inv_fwd] at h'
  exact h'

theorem InvertibleBitMat.surjective {n : Nat} (M : InvertibleBitMat n) :
    Function.Surjective (matMulVec M.fwd) := by
  intro y
  exact ⟨matMulVec M.inv y, M.apply_fwd_inv y⟩

theorem InvertibleBitMat.bijective {n : Nat} (M : InvertibleBitMat n) :
    Bijective (matMulVec M.fwd) :=
  ⟨M.injective, M.surjective⟩

/-- Identity element of GL_n(F_2). -/
def InvertibleBitMat.id (n : Nat) : InvertibleBitMat n where
  fwd := matId n
  inv := matId n
  leftInv := matMul_id_left (matId n)
  rightInv := matMul_id_left (matId n)

/-- Group composition in GL_n(F_2): `(A ∘ B)(v) = A(B(v))`. -/
def InvertibleBitMat.comp {n : Nat} (A B : InvertibleBitMat n) : InvertibleBitMat n where
  fwd := matMul A.fwd B.fwd
  inv := matMul B.inv A.inv
  leftInv := by
    rw [matMul_assoc, ← matMul_assoc A.inv A.fwd B.fwd, A.leftInv, matMul_id_left, B.leftInv]
  rightInv := by
    rw [matMul_assoc, ← matMul_assoc B.fwd B.inv A.inv, B.rightInv, matMul_id_left, A.rightInv]

/-- Group inverse in GL_n(F_2). -/
def InvertibleBitMat.symm {n : Nat} (A : InvertibleBitMat n) : InvertibleBitMat n where
  fwd := A.inv
  inv := A.fwd
  leftInv := A.rightInv
  rightInv := A.leftInv

/-- Constructive Family 1: Bit-permutation matrix P_π where `(P_π v)_i = v_{πInv i}`. -/
def permBitMat {n : Nat} (πInv : Fin n → Fin n) : BitMat n :=
  fun i j => decide (πInv i = j)

theorem permBitMat_mulVec {n : Nat} (πInv : Fin n → Fin n) (v : BitVecF2 n) :
    matMulVec (permBitMat πInv) v = fun i => v (πInv i) := by
  funext i
  exact foldXor_ite_eq_left (πInv i) v

def permInvertibleBitMat {n : Nat} (π πInv : Fin n → Fin n)
    (hLeft : ∀ i, πInv (π i) = i) (hRight : ∀ i, π (πInv i) = i) :
    InvertibleBitMat n where
  fwd := permBitMat πInv
  inv := permBitMat π
  leftInv := by
    funext i j
    unfold matMul permBitMat vecDot
    rw [foldXor_ite_eq_left (π i) (fun k => decide (πInv k = j))]
    rw [hLeft i]
    rfl
  rightInv := by
    funext i j
    unfold matMul permBitMat vecDot
    rw [foldXor_ite_eq_left (πInv i) (fun k => decide (π k = j))]
    rw [hRight i]
    rfl

/-- Constructive Family 2: Involutive GF(2) shear matrix `I ⊕ E` where `E^2 = 0`. -/
def involutiveShearMat {n : Nat} (E : BitMat n) (hNilp : matMul E E = matZero n) :
    InvertibleBitMat n where
  fwd := matAdd (matId n) E
  inv := matAdd (matId n) E
  leftInv := by
    rw [matMul_add_left, matMul_add_right, matMul_add_right]
    rw [matMul_id_left, matMul_id_left, matMul_id_right, hNilp]
    rw [matAdd_zero_right, matAdd_assoc, matAdd_self, matAdd_zero_right]
  rightInv := by
    rw [matMul_add_left, matMul_add_right, matMul_add_right]
    rw [matMul_id_left, matMul_id_left, matMul_id_right, hNilp]
    rw [matAdd_zero_right, matAdd_assoc, matAdd_self, matAdd_zero_right]

/-- Constructive Family 3: 2D Tensor Tile GF(2) XOR Swizzle Matrix.
    Address bits `0..c-1` hold `col`, bits `c..c+r-1` hold `row`.
    Swizzle XORs the low `m` bits of `row` (`m ≤ r`, `m ≤ c`) into the low `m` bits of `col`.
    Because row bits are strictly disjoint from column bits, `E^2 = 0`, so `I ⊕ E` is
    self-inverse in GL_{c+r}(F_2). -/
def tileXorShearE (c r m : Nat) : BitMat (c + r) :=
  fun i j => decide (i.val < m ∧ j.val = c + i.val)

theorem tileXorShearE_nilp (c r m : Nat) (hmc : m ≤ c) :
    matMul (tileXorShearE c r m) (tileXorShearE c r m) = matZero (c + r) := by
  funext i j
  unfold matMul tileXorShearE vecDot matZero
  rw [foldXor_congr (g := fun _ => false)]
  · exact foldXor_zero (c + r)
  · intro k
    by_cases h1 : i.val < m ∧ k.val = c + i.val
    · have hk_ge : ¬ (c + i.val < m) := by omega
      simp [h1, hk_ge, gf2Mul]
    · simp [h1, gf2Mul_false_left]

/-- Certified invertible 2D Tensor Tile GF(2) XOR Swizzle matrix in GL_{c+r}(F_2). -/
def tileXorSwizzleMat (c r m : Nat) (hmc : m ≤ c) : InvertibleBitMat (c + r) :=
  involutiveShearMat (tileXorShearE c r m) (tileXorShearE_nilp c r m hmc)

/-! ============================================================================
    SECTION 3: BIT-VECTOR <-> Fin (2^n) ENCODING & LIFTED ADDRESS BIJECTIONS
    ============================================================================ -/

/-- Helper: `1 &&& z = z % 2` for all `z : Nat`. -/
private theorem one_and_eq_mod_two (z : Nat) : (1 &&& z) = z % 2 := by
  rw [Nat.and_comm]
  exact Nat.and_two_pow_sub_one_eq_mod z 1

/-- Helper: Adding a multiple of `2^m` does not change any bit below position `m`. -/
private theorem testBit_add_mul_two_pow (a b m k : Nat) (hkm : k < m) :
    (a + b * 2 ^ m).testBit k = a.testBit k := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  have hpow : 2 ^ m = 2 ^ (m - k) * 2 ^ k := by
    rw [← Nat.pow_add, Nat.sub_add_cancel (Nat.le_of_lt hkm)]
  have hdiv : (a + b * 2 ^ m) / 2 ^ k = a / 2 ^ k + b * 2 ^ (m - k) := by
    rw [hpow, ← Nat.mul_assoc, Nat.add_mul_div_right _ _ (Nat.two_pow_pos k)]
  rw [hdiv, one_and_eq_mod_two, one_and_eq_mod_two]
  have hsub : m - k = (m - k - 1) + 1 := by omega
  rw [hsub, Nat.pow_succ]
  have hmul : b * (2 ^ (m - k - 1) * 2) = (b * 2 ^ (m - k - 1)) * 2 := by
    rw [Nat.mul_assoc]
  rw [hmul]
  have hmod : (a / 2 ^ k + b * 2 ^ (m - k - 1) * 2) % 2 = (a / 2 ^ k) % 2 := by omega
  rw [hmod]

/-- Extract the low `n` bits of a natural number as an F_2^n vector. -/
def toBits (n : Nat) (x : Nat) : BitVecF2 n :=
  fun i => x.testBit i.val

/-- Reconstruct a natural number in `[0, 2^n)` from an F_2^n bit-vector. -/
def fromBits : {n : Nat} → BitVecF2 n → Nat
  | 0, _ => 0
  | m + 1, v => fromBits (fun i : Fin m => v i.castSucc) + (if v (Fin.last m) then 2 ^ m else 0)

theorem fromBits_lt {n : Nat} (v : BitVecF2 n) : fromBits v < 2 ^ n := by
  induction n with
  | zero => simp [fromBits]
  | succ m ih =>
    simp only [fromBits, Nat.pow_succ]
    have hlt := ih (fun i : Fin m => v i.castSucc)
    cases v (Fin.last m) <;> simp <;> omega

theorem testBit_add_pow2 (a : Nat) (m : Nat) (ha : a < 2 ^ m) (b : Bool) (k : Nat) :
    (a + if b then 2 ^ m else 0).testBit k =
    if k < m then a.testBit k else if k = m then b else false := by
  by_cases hkm : k < m
  · simp only [hkm, ↓reduceIte]
    cases b
    · simp
    · simp only [↓reduceIte]
      have h1 : a + 2 ^ m = a + 1 * 2 ^ m := by rw [Nat.one_mul]
      rw [h1]
      exact testBit_add_mul_two_pow a 1 m k hkm
  · simp only [hkm, ↓reduceIte]
    by_cases heq : k = m
    · subst heq
      simp only [↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
      cases b
      · simp only [Bool.false_eq_true, ↓reduceIte, Nat.add_zero]
        rw [Nat.div_eq_of_lt ha]
        rfl
      · simp only [↓reduceIte]
        have hdiv : (a + 2 ^ k) / 2 ^ k = 1 := by
          have h1 : (a + 1 * 2 ^ k) / 2 ^ k = a / 2 ^ k + 1 :=
            Nat.add_mul_div_right a 1 (Nat.two_pow_pos k)
          rw [Nat.one_mul, Nat.div_eq_of_lt ha] at h1
          omega
        rw [hdiv]
        rfl
    · simp only [heq, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
      have hgt : m + 1 ≤ k := by omega
      have hpow_le : 2 ^ (m + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hgt
      have hlt : (a + if b then 2 ^ m else 0) < 2 ^ k := by
        have h2 : 2 ^ (m + 1) = 2 ^ m * 2 := Nat.pow_succ 2 m
        cases b <;> simp <;> omega
      rw [Nat.div_eq_of_lt hlt]
      rfl

theorem testBit_fromBits_lt {n : Nat} (v : BitVecF2 n) (i : Fin n) :
    (fromBits v).testBit i.val = v i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ m ih =>
    simp only [fromBits]
    rw [testBit_add_pow2 _ m (fromBits_lt _)]
    by_cases hlt : i.val < m
    · simp only [hlt, ↓reduceIte]
      have hi : i = (⟨i.val, hlt⟩ : Fin m).castSucc := Fin.ext rfl
      rw [ih (fun j => v j.castSucc) ⟨i.val, hlt⟩, ← hi]
    · have heq : i.val = m := by have := i.isLt; omega
      have hi : i = Fin.last m := Fin.ext heq
      rw [ite_eq_right_of_eq_false _ _ (eq_false hlt), ite_eq_left_of_eq_true _ _ (eq_true heq), hi]

theorem testBit_fromBits_ge {n : Nat} (v : BitVecF2 n) (k : Nat) (hk : n ≤ k) :
    (fromBits v).testBit k = false := by
  have hlt : fromBits v < 2 ^ k :=
    Nat.lt_of_lt_of_le (fromBits_lt v) (Nat.pow_le_pow_right (by omega) hk)
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.div_eq_of_lt hlt]
  rfl

theorem toBits_fromBits {n : Nat} (v : BitVecF2 n) : toBits n (fromBits v) = v := by
  funext i
  exact testBit_fromBits_lt v i

theorem fromBits_toBits {n : Nat} (x : Nat) (hx : x < 2 ^ n) :
    fromBits (toBits n x) = x := by
  apply Nat.eq_of_testBit_eq
  intro k
  by_cases hk : k < n
  · exact testBit_fromBits_lt (toBits n x) ⟨k, hk⟩
  · rw [testBit_fromBits_ge (toBits n x) k (by omega)]
    have hlt : x < 2 ^ k :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by omega) (by omega))
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt hlt]
    rfl

theorem toBits_inj_lt {n : Nat} {x y : Nat} (hx : x < 2 ^ n) (hy : y < 2 ^ n)
    (h : toBits n x = toBits n y) : x = y := by
  rw [← fromBits_toBits x hx, ← fromBits_toBits y hy, h]

theorem fromBits_inj {n : Nat} {u v : BitVecF2 n} (h : fromBits u = fromBits v) : u = v := by
  rw [← toBits_fromBits u, ← toBits_fromBits v, h]

/-- Apply a GF(2) bit-matrix directly to an address in `Fin (2^n)`. -/
def applyAddr {n : Nat} (M : BitMat n) (addr : Fin (2 ^ n)) : Fin (2 ^ n) :=
  ⟨fromBits (matMulVec M (toBits n addr.val)), fromBits_lt _⟩

theorem InvertibleBitMat.applyAddr_left_inv {n : Nat} (M : InvertibleBitMat n)
    (addr : Fin (2 ^ n)) :
    applyAddr M.inv (applyAddr M.fwd addr) = addr := by
  apply Fin.ext
  simp only [applyAddr]
  rw [toBits_fromBits, M.apply_inv_fwd, fromBits_toBits addr.val addr.isLt]

theorem InvertibleBitMat.applyAddr_right_inv {n : Nat} (M : InvertibleBitMat n)
    (addr : Fin (2 ^ n)) :
    applyAddr M.fwd (applyAddr M.inv addr) = addr := by
  apply Fin.ext
  simp only [applyAddr]
  rw [toBits_fromBits, M.apply_fwd_inv, fromBits_toBits addr.val addr.isLt]

theorem InvertibleBitMat.applyAddr_bijective {n : Nat} (M : InvertibleBitMat n) :
    Bijective (applyAddr M.fwd) := by
  refine ⟨?_, ?_⟩
  · intro a b h
    have h' := congrArg (applyAddr M.inv) h
    rw [M.applyAddr_left_inv, M.applyAddr_left_inv] at h'
    exact h'
  · intro y
    exact ⟨applyAddr M.inv y, M.applyAddr_right_inv y⟩

/-- Modulo 2^b of `fromBits v` depends only on the low `b` bits of `v`. -/
theorem fromBits_mod_two_pow {n b : Nat} (hbn : b ≤ n) (v : BitVecF2 n) :
    fromBits v % 2 ^ b = fromBits (fun i : Fin b => v ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbn⟩) := by
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_mod_two_pow]
  by_cases hkb : k < b
  · simp only [hkb, decide_true, Bool.true_and]
    rw [testBit_fromBits_lt v ⟨k, Nat.lt_of_lt_of_le hkb hbn⟩]
    rw [testBit_fromBits_lt _ ⟨k, hkb⟩]
  · simp only [hkb, decide_false, Bool.false_and]
    rw [testBit_fromBits_ge _ k (by omega)]

/-! ============================================================================
    SECTION 4: 2D MORTON Z-ORDER INTERLEAVING, GL_{2k}(F_2) EQUIVALENCE & LOCALITY
    ============================================================================ -/

/-- 2D Morton (Z-order) bit-interleaving of `k`-bit coordinates `(x, y)` into a `2k`-bit index:
    bit `2*i` receives `x.testBit i`, bit `2*i + 1` receives `y.testBit i`. -/
def mortonInterleave : Nat → Nat → Nat → Nat
  | 0, _, _ => 0
  | k + 1, x, y =>
      (x % 2) + 2 * (y % 2) + 4 * mortonInterleave k (x / 2) (y / 2)

/-- Deinterleave the X coordinate from a `2k`-bit Morton index. -/
def mortonDeinterleaveX : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, z => (z % 2) + 2 * mortonDeinterleaveX k (z / 4)

/-- Deinterleave the Y coordinate from a `2k`-bit Morton index. -/
def mortonDeinterleaveY : Nat → Nat → Nat
  | 0, _ => 0
  | k + 1, z => ((z / 2) % 2) + 2 * mortonDeinterleaveY k (z / 4)

theorem mortonInterleave_lt (k x y : Nat) :
    mortonInterleave k x y < 2 ^ (2 * k) := by
  induction k generalizing x y with
  | zero => simp [mortonInterleave]
  | succ m ih =>
    simp only [mortonInterleave]
    have hlt := ih (x / 2) (y / 2)
    have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
      have : 2 * (m + 1) = 2 * m + 2 := by omega
      rw [this, Nat.pow_add]
      omega
    omega

theorem mortonDeinterleaveX_lt (k z : Nat) :
    mortonDeinterleaveX k z < 2 ^ k := by
  induction k generalizing z with
  | zero => simp [mortonDeinterleaveX]
  | succ m ih =>
    simp only [mortonDeinterleaveX, Nat.pow_succ]
    have hlt := ih (z / 4)
    omega

theorem mortonDeinterleaveY_lt (k z : Nat) :
    mortonDeinterleaveY k z < 2 ^ k := by
  induction k generalizing z with
  | zero => simp [mortonDeinterleaveY]
  | succ m ih =>
    simp only [mortonDeinterleaveY, Nat.pow_succ]
    have hlt := ih (z / 4)
    omega

theorem mortonDeinterleaveX_interleave (k x y : Nat) (hx : x < 2 ^ k) :
    mortonDeinterleaveX k (mortonInterleave k x y) = x := by
  induction k generalizing x y with
  | zero => simp [mortonDeinterleaveX]; omega
  | succ m ih =>
    simp only [mortonInterleave, mortonDeinterleaveX]
    have hmod : (x % 2 + 2 * (y % 2) + 4 * mortonInterleave m (x / 2) (y / 2)) % 2 = x % 2 := by
      omega
    have hdiv : (x % 2 + 2 * (y % 2) + 4 * mortonInterleave m (x / 2) (y / 2)) / 4 =
        mortonInterleave m (x / 2) (y / 2) := by
      omega
    rw [hmod, hdiv]
    have hx' : x / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hx; omega
    rw [ih (x / 2) (y / 2) hx']
    omega

theorem mortonDeinterleaveY_interleave (k x y : Nat) (hy : y < 2 ^ k) :
    mortonDeinterleaveY k (mortonInterleave k x y) = y := by
  induction k generalizing x y with
  | zero => simp [mortonDeinterleaveY]; omega
  | succ m ih =>
    simp only [mortonInterleave, mortonDeinterleaveY]
    have hmod : ((x % 2 + 2 * (y % 2) + 4 * mortonInterleave m (x / 2) (y / 2)) / 2) % 2 =
        y % 2 := by
      omega
    have hdiv : (x % 2 + 2 * (y % 2) + 4 * mortonInterleave m (x / 2) (y / 2)) / 4 =
        mortonInterleave m (x / 2) (y / 2) := by
      omega
    rw [hmod, hdiv]
    have hy' : y / 2 < 2 ^ m := by
      rw [Nat.pow_succ] at hy; omega
    rw [ih (x / 2) (y / 2) hy']
    omega

theorem mortonInterleave_deinterleave (k z : Nat) (hz : z < 2 ^ (2 * k)) :
    mortonInterleave k (mortonDeinterleaveX k z) (mortonDeinterleaveY k z) = z := by
  induction k generalizing z with
  | zero => simp [mortonInterleave]; omega
  | succ m ih =>
    simp only [mortonDeinterleaveX, mortonDeinterleaveY, mortonInterleave]
    have hmx : (z % 2 + 2 * mortonDeinterleaveX m (z / 4)) % 2 = z % 2 := by omega
    have hdx : (z % 2 + 2 * mortonDeinterleaveX m (z / 4)) / 2 =
        mortonDeinterleaveX m (z / 4) := by omega
    have hmy : ((z / 2) % 2 + 2 * mortonDeinterleaveY m (z / 4)) % 2 = (z / 2) % 2 := by omega
    have hdy : ((z / 2) % 2 + 2 * mortonDeinterleaveY m (z / 4)) / 2 =
        mortonDeinterleaveY m (z / 4) := by omega
    rw [hmx, hdx, hmy, hdy]
    have hz' : z / 4 < 2 ^ (2 * m) := by
      have hpow : 2 ^ (2 * (m + 1)) = 4 * 2 ^ (2 * m) := by
        have : 2 * (m + 1) = 2 * m + 2 := by omega
        rw [this, Nat.pow_add]; omega
      omega
    rw [ih (z / 4) hz']
    omega

private theorem testBit_zero_eq_mod2 (n : Nat) : n.testBit 0 = decide (n % 2 = 1) := by
  simp only [Nat.testBit, Nat.shiftRight_zero, one_and_eq_mod_two]
  have hmod : n % 2 = 0 ∨ n % 2 = 1 := by omega
  rcases hmod with h | h <;> simp [h]

private theorem testBit_succ_eq_div2 (n i : Nat) : n.testBit (i + 1) = (n / 2).testBit i := by
  simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
  rw [Nat.pow_succ, Nat.mul_comm, ← Nat.div_div_eq_div_mul]

theorem mortonInterleave_testBit_even (k x y i : Nat) (hi : i < k) :
    (mortonInterleave k x y).testBit (2 * i) = x.testBit i := by
  induction k generalizing x y i with
  | zero => omega
  | succ m ih =>
    simp only [mortonInterleave]
    cases i with
    | zero =>
      rw [testBit_zero_eq_mod2, testBit_zero_eq_mod2]
      have hmod : (x % 2 + 2 * (y % 2) + 4 * mortonInterleave m (x / 2) (y / 2)) % 2 = x % 2 := by
        omega
      rw [hmod]
    | succ j =>
      have h2 : 2 * (j + 1) = (2 * j + 1) + 1 := by omega
      rw [h2, testBit_succ_eq_div2, testBit_succ_eq_div2, testBit_succ_eq_div2 (n := x)]
      have hdiv : ((x % 2 + 2 * (y % 2) + 4 * mortonInterleave m (x / 2) (y / 2)) / 2) / 2 =
          mortonInterleave m (x / 2) (y / 2) := by
        omega
      rw [hdiv]
      exact ih (x / 2) (y / 2) j (by omega)

theorem mortonInterleave_testBit_odd (k x y i : Nat) (hi : i < k) :
    (mortonInterleave k x y).testBit (2 * i + 1) = y.testBit i := by
  induction k generalizing x y i with
  | zero => omega
  | succ m ih =>
    simp only [mortonInterleave]
    cases i with
    | zero =>
      rw [show 2 * 0 + 1 = 0 + 1 by rfl, testBit_succ_eq_div2,
          testBit_zero_eq_mod2, testBit_zero_eq_mod2]
      have hmod : ((x % 2 + 2 * (y % 2) + 4 * mortonInterleave m (x / 2) (y / 2)) / 2) % 2 =
          y % 2 := by
        omega
      rw [hmod]
    | succ j =>
      have h2 : 2 * (j + 1) + 1 = ((2 * j + 1) + 1) + 1 := by omega
      rw [h2, testBit_succ_eq_div2, testBit_succ_eq_div2, testBit_succ_eq_div2 (n := y)]
      have hdiv : ((x % 2 + 2 * (y % 2) + 4 * mortonInterleave m (x / 2) (y / 2)) / 2) / 2 =
          mortonInterleave m (x / 2) (y / 2) := by
        omega
      rw [hdiv]
      exact ih (x / 2) (y / 2) j (by omega)

/-- Quadtree Spatial Locality Theorem:
    Coordinates in the same `2^d x 2^d` quadtree block share the exact same Morton block prefix. -/
theorem mortonInterleave_quadtree_prefix (k d x y : Nat) (hdk : d ≤ k) :
    mortonInterleave k x y / 2 ^ (2 * d) =
    mortonInterleave (k - d) (x / 2 ^ d) (y / 2 ^ d) := by
  induction d generalizing k x y with
  | zero => simp
  | succ d' ih =>
    cases k with
    | zero => omega
    | succ k' =>
      simp only [mortonInterleave]
      have hpow : 2 ^ (2 * (d' + 1)) = 4 * 2 ^ (2 * d') := by
        have : 2 * (d' + 1) = 2 * d' + 2 := by omega
        rw [this, Nat.pow_add]; omega
      rw [hpow, ← Nat.div_div_eq_div_mul]
      have hdiv4 : (x % 2 + 2 * (y % 2) + 4 * mortonInterleave k' (x / 2) (y / 2)) / 4 =
          mortonInterleave k' (x / 2) (y / 2) := by omega
      rw [hdiv4]
      rw [ih k' (x / 2) (y / 2) (by omega)]
      have hsub : k' + 1 - (d' + 1) = k' - d' := by omega
      rw [hsub]
      have hdx : (x / 2) / 2 ^ d' = x / 2 ^ (d' + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      have hdy : (y / 2) / 2 ^ d' = y / 2 ^ (d' + 1) := by
        rw [Nat.div_div_eq_div_mul, Nat.pow_succ, Nat.mul_comm]
      rw [hdx, hdy]

/-- Morton bit-index permutation on `Fin (2 * k)`:
    Maps concatenated bit index `j` (`0..k-1` for X, `k..2k-1` for Y)
    to interleaved Morton bit index (`2*j` for X, `2*(j-k)+1` for Y). -/
def mortonPermFwd (k : Nat) (j : Fin (2 * k)) : Fin (2 * k) :=
  if h : j.val < k then
    ⟨2 * j.val, by omega⟩
  else
    ⟨2 * (j.val - k) + 1, by omega⟩

/-- Inverse Morton bit-index permutation on `Fin (2 * k)`:
    Maps interleaved Morton bit index `i` back to `i/2` (if even) or `k + i/2` (if odd). -/
def mortonPermInv (k : Nat) (i : Fin (2 * k)) : Fin (2 * k) :=
  if i.val % 2 = 0 then
    ⟨i.val / 2, by omega⟩
  else
    ⟨k + i.val / 2, by omega⟩

theorem mortonPerm_left_inv (k : Nat) (j : Fin (2 * k)) :
    mortonPermInv k (mortonPermFwd k j) = j := by
  apply Fin.ext
  unfold mortonPermFwd mortonPermInv
  by_cases h : j.val < k
  · simp only [h, ↓reduceDIte]
    have hmod : (2 * j.val) % 2 = 0 := by omega
    simp only [hmod, ↓reduceIte]
    omega
  · simp only [h, ↓reduceDIte]
    have hmod : (2 * (j.val - k) + 1) % 2 ≠ 0 := by omega
    simp only [hmod, ↓reduceIte]
    omega

theorem mortonPerm_right_inv (k : Nat) (i : Fin (2 * k)) :
    mortonPermFwd k (mortonPermInv k i) = i := by
  apply Fin.ext
  unfold mortonPermFwd mortonPermInv
  by_cases h : i.val % 2 = 0
  · simp only [h, ↓reduceIte]
    have hlt : i.val / 2 < k := by have := i.isLt; omega
    simp only [hlt, ↓reduceDIte]
    omega
  · simp only [h, ↓reduceIte]
    have hge : ¬ (k + i.val / 2 < k) := by omega
    simp only [hge, ↓reduceDIte]
    omega

/-- Morton Z-order interleaving realized as a certified invertible GF(2) matrix in GL_{2k}(F_2). -/
def mortonPermMat (k : Nat) : InvertibleBitMat (2 * k) :=
  permInvertibleBitMat (mortonPermFwd k) (mortonPermInv k)
    (mortonPerm_left_inv k) (mortonPerm_right_inv k)

/-- Linear concatenation of `(x, y)` into `x + y * 2^k` has exact bit characterization. -/
theorem testBit_concat (k x y j : Nat) (hx : x < 2 ^ k) :
    (x + y * 2 ^ k).testBit j = if j < k then x.testBit j else y.testBit (j - k) := by
  by_cases hjk : j < k
  · simp only [hjk, ↓reduceIte]
    exact testBit_add_mul_two_pow x y k j hjk
  · simp only [hjk, ↓reduceIte, Nat.testBit, Nat.shiftRight_eq_div_pow]
    have hpow : 2 ^ j = 2 ^ k * 2 ^ (j - k) := by
      rw [← Nat.pow_add, Nat.add_sub_cancel' (by omega)]
    rw [hpow, ← Nat.div_div_eq_div_mul]
    rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos k), Nat.div_eq_of_lt hx, Nat.zero_add]

/-- Unified Algebraic Equivalence Theorem:
    Applying the GF(2) permutation matrix `mortonPermMat k` to the linear address `x + y * 2^k`
    produces the exact Morton Z-order index `mortonInterleave k x y`. -/
theorem mortonPermMat_eq_mortonInterleave (k : Nat) (x y : Fin (2 ^ k)) :
    (applyAddr (mortonPermMat k).fwd ⟨x.val + y.val * 2 ^ k, by
      have hx := x.isLt; have hy := y.isLt
      have hpow : 2 ^ (2 * k) = 2 ^ k * 2 ^ k := by
        rw [← Nat.pow_add, show k + k = 2 * k by omega]
      rw [hpow]
      have h1 : y.val + 1 ≤ 2 ^ k := hy
      have h2 : (y.val + 1) * 2 ^ k ≤ 2 ^ k * 2 ^ k := Nat.mul_le_mul_right (2 ^ k) h1
      rw [Nat.add_mul, Nat.one_mul] at h2
      omega⟩).val = mortonInterleave k x.val y.val := by
  apply Nat.eq_of_testBit_eq
  intro j
  simp only [applyAddr]
  by_cases hj : j < 2 * k
  · rw [testBit_fromBits_lt _ ⟨j, hj⟩]
    simp only [mortonPermMat, permInvertibleBitMat]
    rw [congrFun (permBitMat_mulVec (mortonPermInv k) _) ⟨j, hj⟩]
    simp only [toBits, mortonPermInv]
    by_cases heven : j % 2 = 0
    · simp only [heven, ↓reduceIte]
      rw [testBit_concat k x.val y.val (j / 2) x.isLt]
      have hlt : j / 2 < k := by omega
      simp only [hlt, ↓reduceIte]
      have hj2 : 2 * (j / 2) = j := by omega
      rw [← mortonInterleave_testBit_even k x.val y.val (j / 2) hlt, hj2]
    · simp only [heven, ↓reduceIte]
      rw [testBit_concat k x.val y.val (k + j / 2) x.isLt]
      have hge : ¬ (k + j / 2 < k) := by omega
      simp only [hge, ↓reduceIte]
      have hsub : k + j / 2 - k = j / 2 := by omega
      rw [hsub]
      have hj2 : 2 * (j / 2) + 1 = j := by omega
      rw [← mortonInterleave_testBit_odd k x.val y.val (j / 2) (by omega), hj2]
  · rw [testBit_fromBits_ge _ j (by omega)]
    have hlt : mortonInterleave k x.val y.val < 2 ^ j :=
      Nat.lt_of_lt_of_le (mortonInterleave_lt k x.val y.val)
        (Nat.pow_le_pow_right (by omega) (by omega))
    simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
    rw [Nat.div_eq_of_lt hlt]
    rfl

/-! ============================================================================
    SECTION 5: TENSOR LAYOUT IR, SHARED-MEMORY SEMANTICS & BANK-CONFLICT SOUNDNESS
    ============================================================================ -/

/-- Compiler IR descriptor for a GF(2)-swizzled power-of-2 shared-memory tensor tile. -/
structure SwizzleLayoutIR where
  logCols : Nat
  logRows : Nat
  logBanks : Nat
  hBankBound : logBanks ≤ logCols + logRows
  mat : InvertibleBitMat (logCols + logRows)

/-- Shared-memory physical state mapping linear addresses in `Fin (2^n)` to values. -/
abbrev SmemState (n : Nat) := Fin (2 ^ n) → Nat

/-- Linearize 2D tile coordinate `(row, col)` to `col + row * 2^logCols`. -/
def linCoord {c r : Nat} (row : Fin (2 ^ r)) (col : Fin (2 ^ c)) : Fin (2 ^ (c + r)) :=
  ⟨col.val + row.val * 2 ^ c, by
    have hc := col.isLt; have hr := row.isLt
    rw [Nat.pow_add]
    have h1 : (row.val + 1) * 2 ^ c ≤ 2 ^ r * 2 ^ c := Nat.mul_le_mul_right (2 ^ c) hr
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm (2 ^ r) (2 ^ c)] at h1
    omega⟩

theorem linCoord_inj {c r : Nat} {r1 r2 : Fin (2 ^ r)} {c1 c2 : Fin (2 ^ c)}
    (h : linCoord r1 c1 = linCoord r2 c2) : r1 = r2 ∧ c1 = c2 := by
  have hval := congrArg Fin.val h
  simp only [linCoord] at hval
  have hc1 := c1.isLt; have hc2 := c2.isLt
  have hcol : c1.val = c2.val := by
    have hm1 : (c1.val + r1.val * 2 ^ c) % 2 ^ c = c1.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc1]
    have hm2 : (c2.val + r2.val * 2 ^ c) % 2 ^ c = c2.val := by
      rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hc2]
    rw [← hm1, hval, hm2]
  have hrow : r1.val = r2.val := by
    have hd1 : (c1.val + r1.val * 2 ^ c) / 2 ^ c = r1.val := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos c), Nat.div_eq_of_lt hc1, Nat.zero_add]
    have hd2 : (c2.val + r2.val * 2 ^ c) / 2 ^ c = r2.val := by
      rw [Nat.add_mul_div_right _ _ (Nat.two_pow_pos c), Nat.div_eq_of_lt hc2, Nat.zero_add]
    rw [← hd1, hval, hd2]
  exact ⟨Fin.ext hrow, Fin.ext hcol⟩

/-- Physical shared-memory address under a `SwizzleLayoutIR`. -/
def physAddr (L : SwizzleLayoutIR) (row : Fin (2 ^ L.logRows)) (col : Fin (2 ^ L.logCols)) :
    Fin (2 ^ (L.logCols + L.logRows)) :=
  applyAddr L.mat.fwd (linCoord row col)

/-- Shared-memory bank index modulo `2^logBanks`. -/
def bankOf (logBanks : Nat) (addr : Nat) : Nat :=
  addr % 2 ^ logBanks

/-- Store a scalar element into swizzled shared memory. -/
def storeElem (L : SwizzleLayoutIR) (mem : SmemState (L.logCols + L.logRows))
    (row : Fin (2 ^ L.logRows)) (col : Fin (2 ^ L.logCols)) (val : Nat) :
    SmemState (L.logCols + L.logRows) :=
  fun a => if a = physAddr L row col then val else mem a

/-- Load a scalar element from swizzled shared memory. -/
def loadElem (L : SwizzleLayoutIR) (mem : SmemState (L.logCols + L.logRows))
    (row : Fin (2 ^ L.logRows)) (col : Fin (2 ^ L.logCols)) : Nat :=
  mem (physAddr L row col)

/-- Zero-Aliasing Theorem: Distinct logical coordinates NEVER alias to the same physical address. -/
theorem physAddr_injective (L : SwizzleLayoutIR)
    (r1 r2 : Fin (2 ^ L.logRows)) (c1 c2 : Fin (2 ^ L.logCols))
    (h : physAddr L r1 c1 = physAddr L r2 c2) : r1 = r2 ∧ c1 = c2 := by
  exact linCoord_inj (L.mat.applyAddr_bijective.1 h)

/-- Read-After-Write Data Integrity Theorem for any GL_n(F_2)-swizzled layout. -/
theorem smem_read_after_write_sound (L : SwizzleLayoutIR) (mem : SmemState (L.logCols + L.logRows))
    (r r' : Fin (2 ^ L.logRows)) (c c' : Fin (2 ^ L.logCols)) (val : Nat) :
    loadElem L (storeElem L mem r c val) r' c' =
    if r' = r ∧ c' = c then val else loadElem L mem r' c' := by
  unfold loadElem storeElem
  by_cases h : r' = r ∧ c' = c
  · rcases h with ⟨hr, hc⟩
    subst hr; subst hc
    simp
  · have hne : physAddr L r' c' ≠ physAddr L r c := by
      intro heq
      exact h (physAddr_injective L r' r c' c heq)
    simp [h, hne]

/-- **Master GF(2) Bank-Conflict-Free Criterion**:
    Given any n-bit swizzle matrix `M : BitMat n`, any `b ≤ n` bank bits, and any
    warp/wavefront access slice `slice : Fin (2^b) → Fin (2^n)` whose bit-vector
    is affine `toBits n (slice t) = base ⊕ P(t)` such that the effective `b x b`
    bank projection `(M · P)_low` is invertible (`B_eff : InvertibleBitMat b`),
    then EVERY pair of distinct lanes `t1 ≠ t2` hits DISTINCT shared-memory banks! -/
theorem gf2_affine_slice_bank_conflict_free {n b : Nat} (hbn : b ≤ n)
    (M : BitMat n) (slice : Fin (2 ^ b) → Fin (2 ^ n))
    (base : BitVecF2 n) (B_eff : InvertibleBitMat b)
    (hProj : ∀ (t : Fin (2 ^ b)) (i : Fin b),
      matMulVec M (toBits n (slice t).val) ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbn⟩ =
      gf2Add (matMulVec M base ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbn⟩)
             (matMulVec B_eff.fwd (toBits b t.val) i)) :
    ∀ t1 t2 : Fin (2 ^ b),
      bankOf b (applyAddr M (slice t1)).val = bankOf b (applyAddr M (slice t2)).val →
      t1 = t2 := by
  intro t1 t2 hbank
  unfold bankOf applyAddr at hbank
  rw [fromBits_mod_two_pow hbn, fromBits_mod_two_pow hbn] at hbank
  have hvec := fromBits_inj hbank
  have hlin : matMulVec B_eff.fwd (toBits b t1.val) = matMulVec B_eff.fwd (toBits b t2.val) := by
    funext i
    have hi := congrFun hvec i
    rw [hProj t1 i, hProj t2 i] at hi
    have hcancel := congrArg (gf2Add (matMulVec M base ⟨i.val, Nat.lt_of_lt_of_le i.isLt hbn⟩)) hi
    rw [gf2Add_cancel_left, gf2Add_cancel_left] at hcancel
    exact hcancel
  have hbits := B_eff.injective hlin
  exact Fin.ext (toBits_inj_lt t1.isLt t2.isLt hbits)

/-- Bit-level evaluation of `tileXorSwizzleMat` on any input bit-vector. -/
theorem tileXorSwizzleMat_mulVec (c r m : Nat) (hmc : m ≤ c) (v : BitVecF2 (c + r))
    (i : Fin (c + r)) :
    matMulVec (tileXorSwizzleMat c r m hmc).fwd v i =
    if h : i.val < m ∧ c + i.val < c + r then
      gf2Add (v i) (v ⟨c + i.val, h.2⟩)
    else
      v i := by
  unfold tileXorSwizzleMat involutiveShearMat matMulVec vecDot matAdd matId tileXorShearE
  rw [foldXor_congr (g := fun j =>
        gf2Add (gf2Mul (decide (i = j)) (v j))
               (gf2Mul (decide (i.val < m ∧ j.val = c + i.val)) (v j)))
        (fun j => gf2Mul_add_right _ _ _)]
  rw [foldXor_add, foldXor_ite_eq_left i v]
  by_cases h : i.val < m ∧ c + i.val < c + r
  · rw [dite_eq_left_of_eq_true (eq_true h)]
    have hcongr :
        foldXor (fun j : Fin (c + r) =>
          gf2Mul (decide (i.val < m ∧ j.val = c + i.val)) (v j)) =
        foldXor (fun j : Fin (c + r) =>
          gf2Mul (decide (j = ⟨c + i.val, h.2⟩)) (v j)) := by
      apply foldXor_congr
      intro j
      have hiff : (i.val < m ∧ j.val = c + i.val) ↔ (j = ⟨c + i.val, h.2⟩) := by
        constructor
        · intro ⟨_, hj⟩; exact Fin.ext hj
        · intro hj; exact ⟨h.1, congrArg Fin.val hj⟩
      by_cases hj : j = ⟨c + i.val, h.2⟩
      · simp [hj, hiff.mpr hj]
      · have hj' : ¬ (i.val < m ∧ j.val = c + i.val) := fun hc => hj (hiff.mp hc)
        simp [hj, hj']
    rw [hcongr, foldXor_ite_eq_right ⟨c + i.val, h.2⟩ v]
  · rw [dite_eq_right_of_eq_false (eq_false h)]
    have hzero :
        foldXor (fun j : Fin (c + r) =>
          gf2Mul (decide (i.val < m ∧ j.val = c + i.val)) (v j)) = false := by
      rw [foldXor_congr (g := fun _ => false)]
      · exact foldXor_zero (c + r)
      · intro j
        have hfalse : ¬ (i.val < m ∧ j.val = c + i.val) := by
          intro ⟨h1, h2⟩
          exact h ⟨h1, by have := j.isLt; omega⟩
        simp [hfalse, gf2Mul_false_left]
    rw [hzero, gf2Add_false_right]

/-- Concrete Layout 1: `2^b x 2^b` Tile with Full `b`-bit GF(2) XOR Swizzle (`tileXorSwizzleMat b b b`). -/
def squareXorSwizzleLayout (b : Nat) : SwizzleLayoutIR where
  logCols := b
  logRows := b
  logBanks := b
  hBankBound := by omega
  mat := tileXorSwizzleMat b b b (Nat.le_refl b)

/-- **Zero Row Bank Conflicts** for `squareXorSwizzleLayout b` (e.g., 32x32 32-bank GPU tile when `b = 5`):
    For ANY fixed row, all `2^b` columns hit pairwise distinct banks! -/
theorem squareXorSwizzle_row_bank_conflict_free (b : Nat) (row : Fin (2 ^ b)) :
    ∀ col1 col2 : Fin (2 ^ b),
      bankOf b (physAddr (squareXorSwizzleLayout b) row col1).val =
      bankOf b (physAddr (squareXorSwizzleLayout b) row col2).val →
      col1 = col2 := by
  dsimp only [physAddr, squareXorSwizzleLayout]
  apply gf2_affine_slice_bank_conflict_free (n := b + b) (b := b) (by omega)
    (tileXorSwizzleMat b b b (Nat.le_refl b)).fwd (fun col => linCoord row col)
    (toBits (b + b) (linCoord row ⟨0, Nat.two_pow_pos b⟩).val)
    (InvertibleBitMat.id b)
  intro col i
  rw [tileXorSwizzleMat_mulVec, tileXorSwizzleMat_mulVec]
  have hcond : i.val < b ∧ b + i.val < b + b := ⟨i.isLt, by omega⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hcond)]
  simp only [InvertibleBitMat.id, matMulVec_id]
  simp only [toBits, linCoord]
  rw [testBit_concat b col.val row.val i.val col.isLt]
  rw [testBit_concat b col.val row.val (b + i.val) col.isLt]
  rw [testBit_concat b 0 row.val i.val (Nat.two_pow_pos b)]
  rw [testBit_concat b 0 row.val (b + i.val) (Nat.two_pow_pos b)]
  have hge : ¬ (b + i.val < b) := by omega
  simp only [i.isLt, ↓reduceIte, hge, Nat.zero_testBit, gf2Add_false_left]
  rw [gf2Add_comm]

/-- **Zero Column Bank Conflicts** for `squareXorSwizzleLayout b` (e.g., 32x32 32-bank GPU tile when `b = 5`):
    For ANY fixed column, all `2^b` rows hit pairwise distinct banks! -/
theorem squareXorSwizzle_col_bank_conflict_free (b : Nat) (col : Fin (2 ^ b)) :
    ∀ row1 row2 : Fin (2 ^ b),
      bankOf b (physAddr (squareXorSwizzleLayout b) row1 col).val =
      bankOf b (physAddr (squareXorSwizzleLayout b) row2 col).val →
      row1 = row2 := by
  dsimp only [physAddr, squareXorSwizzleLayout]
  apply gf2_affine_slice_bank_conflict_free (n := b + b) (b := b) (by omega)
    (tileXorSwizzleMat b b b (Nat.le_refl b)).fwd (fun row => linCoord row col)
    (toBits (b + b) (linCoord ⟨0, Nat.two_pow_pos b⟩ col).val)
    (InvertibleBitMat.id b)
  intro row i
  rw [tileXorSwizzleMat_mulVec, tileXorSwizzleMat_mulVec]
  have hcond : i.val < b ∧ b + i.val < b + b := ⟨i.isLt, by omega⟩
  rw [dite_eq_left_of_eq_true (eq_true hcond), dite_eq_left_of_eq_true (eq_true hcond)]
  simp only [InvertibleBitMat.id, matMulVec_id]
  simp only [toBits, linCoord]
  rw [testBit_concat b col.val row.val i.val col.isLt]
  rw [testBit_concat b col.val row.val (b + i.val) col.isLt]
  rw [testBit_concat b col.val 0 i.val col.isLt]
  rw [testBit_concat b col.val 0 (b + i.val) col.isLt]
  have hge : ¬ (b + i.val < b) := by omega
  have hsub : b + i.val - b = i.val := by omega
  simp only [i.isLt, ↓reduceIte, hge, hsub, Nat.zero_testBit, gf2Add_false_right]

/-- Concrete Layout 2: Morton Z-Order `2^k x 2^k` Layout with `2^(2*d)` Banks (`d ≤ k`).
    Every `2^d x 2^d` 2D quadtree sub-tile is bank-conflict-free! -/
theorem mortonSubtileBankConflictFree (k d : Nat) (hdk : d ≤ k)
    (bx by_ : Nat)
    (lx1 ly1 lx2 ly2 : Fin (2 ^ d))
    (hbank : bankOf (2 * d) (mortonInterleave k (bx * 2 ^ d + lx1.val) (by_ * 2 ^ d + ly1.val)) =
             bankOf (2 * d) (mortonInterleave k (bx * 2 ^ d + lx2.val) (by_ * 2 ^ d + ly2.val))) :
    lx1 = lx2 ∧ ly1 = ly2 := by
  have hmod : ∀ (x y : Nat),
      mortonInterleave k (bx * 2 ^ d + x) (by_ * 2 ^ d + y) % 2 ^ (2 * d) =
      mortonInterleave d x y := by
    intro x y
    apply Nat.eq_of_testBit_eq
    intro j
    rw [Nat.testBit_mod_two_pow]
    by_cases hj : j < 2 * d
    · simp only [hj, decide_true, Bool.true_and]
      by_cases heven : j % 2 = 0
      · have hj2 : j = 2 * (j / 2) := by omega
        rw [hj2]
        rw [mortonInterleave_testBit_even k _ _ (j / 2) (by omega)]
        rw [mortonInterleave_testBit_even d _ _ (j / 2) (by omega)]
        rw [Nat.add_comm (bx * 2 ^ d) x]
        exact testBit_add_mul_two_pow x bx d (j / 2) (by omega)
      · have hj2 : j = 2 * (j / 2) + 1 := by omega
        rw [hj2]
        rw [mortonInterleave_testBit_odd k _ _ (j / 2) (by omega)]
        rw [mortonInterleave_testBit_odd d _ _ (j / 2) (by omega)]
        rw [Nat.add_comm (by_ * 2 ^ d) y]
        exact testBit_add_mul_two_pow y by_ d (j / 2) (by omega)
    · simp only [hj, decide_false, Bool.false_and]
      have hlt : mortonInterleave d x y < 2 ^ j :=
        Nat.lt_of_lt_of_le (mortonInterleave_lt d x y)
          (Nat.pow_le_pow_right (by omega) (by omega))
      simp only [Nat.testBit, Nat.shiftRight_eq_div_pow]
      rw [Nat.div_eq_of_lt hlt]
      rfl
  unfold bankOf at hbank
  rw [hmod lx1.val ly1.val, hmod lx2.val ly2.val] at hbank
  have hx := congrArg (mortonDeinterleaveX d) hbank
  have hy := congrArg (mortonDeinterleaveY d) hbank
  rw [mortonDeinterleaveX_interleave d lx1.val ly1.val lx1.isLt,
      mortonDeinterleaveX_interleave d lx2.val ly2.val lx2.isLt] at hx
  rw [mortonDeinterleaveY_interleave d lx1.val ly1.val ly1.isLt,
      mortonDeinterleaveY_interleave d lx2.val ly2.val ly2.isLt] at hy
  exact ⟨Fin.ext hx, Fin.ext hy⟩

/-- Concrete Layout 3: Composed Morton-XOR Swizzle Matrix in GL_{2k}(F_2).
    Applies Morton Z-order bit-interleaving followed by an upper-to-lower GF(2) XOR bank shear. -/
def mortonXorSwizzleMat (k : Nat) : InvertibleBitMat (2 * k) :=
  let shear : InvertibleBitMat (2 * k) :=
    cast (by rw [show k + k = 2 * k by omega]) (tileXorSwizzleMat k k k (Nat.le_refl k))
  InvertibleBitMat.comp shear (mortonPermMat k)

/-- The composed Morton-XOR swizzle is a certified bijection on `Fin (2^(2*k))`. -/
theorem mortonXorSwizzleMat_bijective (k : Nat) :
    Bijective (applyAddr (mortonXorSwizzleMat k).fwd) :=
  (mortonXorSwizzleMat k).applyAddr_bijective

/-! ============================================================================
    SECTION 6: CONCRETE NEGATIVE-CONTROL COUNTEREXAMPLE / REFUTATION THEOREMS
    ============================================================================ -/

/-- Negative Control 1: A singular (rank-deficient) GF(2) bit-matrix is NOT bijective and
    causes two distinct logical coordinates to collide on the same physical address,
    corrupting shared-memory reads after writes. -/
def singularBitMat2 : BitMat 2 :=
  fun _ j => decide (j.val = 0)

theorem neg_ctrl_1_singular_gf2_matrix_not_bijective :
    ¬ Function.Injective (applyAddr singularBitMat2) ∧
    (∃ a b : Fin 4, a ≠ b ∧ applyAddr singularBitMat2 a = applyAddr singularBitMat2 b) := by
  have hcoll : applyAddr singularBitMat2 ⟨0, by omega⟩ = applyAddr singularBitMat2 ⟨2, by omega⟩ := by
    decide
  refine ⟨?_, ⟨⟨0, by omega⟩, ⟨2, by omega⟩, by decide, hcoll⟩⟩
  intro hinj
  have h := hinj hcoll
  exact (by decide : (⟨0, by omega⟩ : Fin 4) ≠ ⟨2, by omega⟩) h

/-- Negative Control 2: Unswizzled 32x32 row-major shared-memory layout (`matId 10`) suffers
    a full 32-way bank conflict along every column stride (all 32 rows hit the exact same bank). -/
def unswizzled32x32Layout : SwizzleLayoutIR where
  logCols := 5
  logRows := 5
  logBanks := 5
  hBankBound := by omega
  mat := InvertibleBitMat.id 10

theorem neg_ctrl_2_unswizzled_column_32way_bank_conflict :
    (∀ (col row : Fin 32),
      bankOf 5 (physAddr unswizzled32x32Layout row col).val = col.val) ∧
    ¬ (∀ row1 row2 : Fin 32,
        bankOf 5 (physAddr unswizzled32x32Layout row1 ⟨0, by decide⟩).val =
        bankOf 5 (physAddr unswizzled32x32Layout row2 ⟨0, by decide⟩).val →
        row1 = row2) := by
  have hall : ∀ (col row : Fin 32),
      bankOf 5 (physAddr unswizzled32x32Layout row col).val = col.val := by
    intro col row
    simp only [bankOf, physAddr, unswizzled32x32Layout, InvertibleBitMat.id, applyAddr,
               matMulVec_id, linCoord]
    rw [fromBits_toBits _ (by
      have hc := col.isLt; have hr := row.isLt; omega)]
    rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt col.isLt]
  refine ⟨hall, ?_⟩
  intro hcf
  have h0 := hall ⟨0, by decide⟩ ⟨0, by decide⟩
  have h1 := hall ⟨0, by decide⟩ ⟨1, by decide⟩
  have heq := hcf ⟨0, by decide⟩ ⟨1, by decide⟩ (h0.trans h1.symm)
  exact (by decide : (⟨0, by decide⟩ : Fin 32) ≠ ⟨1, by decide⟩) heq

/-- Negative Control 3: Truncating the GF(2) XOR swizzle mask from 5 bits to 3 bits on a
    32x32 32-bank tile breaks column bank-conflict freedom: rows 0 and 8 collide on bank 0. -/
def truncatedMask32x32Layout : SwizzleLayoutIR where
  logCols := 5
  logRows := 5
  logBanks := 5
  hBankBound := by omega
  mat := tileXorSwizzleMat 5 5 3 (by omega)

theorem neg_ctrl_3_truncated_xor_mask_col_conflict :
    bankOf 5 (physAddr truncatedMask32x32Layout ⟨0, by decide⟩ ⟨0, by decide⟩).val =
    bankOf 5 (physAddr truncatedMask32x32Layout ⟨8, by decide⟩ ⟨0, by decide⟩).val ∧
    (⟨0, by omega⟩ : Fin 32) ≠ ⟨8, by omega⟩ := by
  decide

/-- Negative Control 4: Raw (unswizzled) Morton Z-order on an 8x8 tile with 8 banks (`b = 3`)
    suffers row bank conflicts: `(row=0, col=0)` and `(row=0, col=4)` both map to bank 0
    because bit 2 of `col` lands at Morton bit 4 (outside the 3-bit bank window). -/
theorem neg_ctrl_4_unswizzled_morton_row_bank_conflict :
    bankOf 3 (mortonInterleave 3 0 0) = bankOf 3 (mortonInterleave 3 4 0) ∧
    (0 : Nat) ≠ 4 := by
  decide

/-- Negative Control 5: Replacing GF(2) XOR with modular addition modulo 2^k breaks the
    self-inverse (involution) property needed for symmetric hardware swizzle/unswizzle. -/
def modAddSwizzle3 (row col : Fin 8) : Fin 8 :=
  ⟨(col.val + row.val) % 8, Nat.mod_lt _ (by omega)⟩

theorem neg_ctrl_5_modular_add_not_involutive :
    ∃ row col : Fin 8, modAddSwizzle3 row (modAddSwizzle3 row col) ≠ col := by
  exact ⟨⟨1, by omega⟩, ⟨0, by omega⟩, by decide⟩

/-! ============================================================================
    SECTION 7: MASTER SOUNDNESS THEOREM & ZERO-TRUST KERNEL AXIOM AUDIT
    ============================================================================ -/

/-- Master Soundness Theorem for GF(2) Invertible Bit-Matrix Tensor Swizzles &
    Morton Z-Order Bank-Conflict-Free Layouts. -/
theorem gf2_swizzle_morton_bijection_layout_sound :
    -- (1) Every witnessed GL_n(F_2) bit-matrix induces an exact address bijection on Fin (2^n)
    (∀ (n : Nat) (M : InvertibleBitMat n),
      Bijective (applyAddr M.fwd) ∧
      (∀ a, applyAddr M.inv (applyAddr M.fwd a) = a) ∧
      (∀ a, applyAddr M.fwd (applyAddr M.inv a) = a)) ∧
    -- (2) Every SwizzleLayoutIR guarantees zero aliasing and exact read-after-write integrity
    (∀ (L : SwizzleLayoutIR) (mem : SmemState (L.logCols + L.logRows))
       (r r' : Fin (2 ^ L.logRows)) (c c' : Fin (2 ^ L.logCols)) (val : Nat),
      loadElem L (storeElem L mem r c val) r' c' =
      if r' = r ∧ c' = c then val else loadElem L mem r' c') ∧
    -- (3) Morton Z-order interleaving is an exact GL_{2k}(F_2) permutation matrix with quadtree locality
    (∀ (k : Nat) (x y : Fin (2 ^ k)),
      mortonDeinterleaveX k (mortonInterleave k x.val y.val) = x.val ∧
      mortonDeinterleaveY k (mortonInterleave k x.val y.val) = y.val) ∧
    (∀ (k d x y : Nat), d ≤ k →
      mortonInterleave k x y / 2 ^ (2 * d) =
      mortonInterleave (k - d) (x / 2 ^ d) (y / 2 ^ d)) ∧
    -- (4) Composed Morton-XOR swizzle is a certified GL_{2k}(F_2) bijection
    (∀ (k : Nat), Bijective (applyAddr (mortonXorSwizzleMat k).fwd)) ∧
    -- (5) Square GF(2) XOR tile swizzle is BOTH row- and column-bank-conflict-free for all 2^b x 2^b tiles
    (∀ (b : Nat) (row : Fin (2 ^ b)) (c1 c2 : Fin (2 ^ b)),
      bankOf b (physAddr (squareXorSwizzleLayout b) row c1).val =
      bankOf b (physAddr (squareXorSwizzleLayout b) row c2).val → c1 = c2) ∧
    (∀ (b : Nat) (col : Fin (2 ^ b)) (r1 r2 : Fin (2 ^ b)),
      bankOf b (physAddr (squareXorSwizzleLayout b) r1 col).val =
      bankOf b (physAddr (squareXorSwizzleLayout b) r2 col).val → r1 = r2) ∧
    -- (6) Morton Z-order layout is bank-conflict-free across every 2^d x 2^d 2D quadtree sub-tile
    (∀ (k d : Nat), d ≤ k →
      ∀ (bx by_ : Nat) (lx1 ly1 lx2 ly2 : Fin (2 ^ d)),
        bankOf (2 * d) (mortonInterleave k (bx * 2 ^ d + lx1.val) (by_ * 2 ^ d + ly1.val)) =
        bankOf (2 * d) (mortonInterleave k (bx * 2 ^ d + lx2.val) (by_ * 2 ^ d + ly2.val)) →
        lx1 = lx2 ∧ ly1 = ly2) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro n M
    exact ⟨M.applyAddr_bijective, M.applyAddr_left_inv, M.applyAddr_right_inv⟩
  · intro L mem r r' c c' val
    exact smem_read_after_write_sound L mem r r' c c' val
  · intro k x y
    exact ⟨mortonDeinterleaveX_interleave k x.val y.val x.isLt,
           mortonDeinterleaveY_interleave k x.val y.val y.isLt⟩
  · intro k d x y hdk
    exact mortonInterleave_quadtree_prefix k d x y hdk
  · intro k
    exact mortonXorSwizzleMat_bijective k
  · intro b row c1 c2 h
    exact squareXorSwizzle_row_bank_conflict_free b row c1 c2 h
  · intro b col r1 r2 h
    exact squareXorSwizzle_col_bank_conflict_free b col r1 r2 h
  · intro k d hdk bx by_ lx1 ly1 lx2 ly2 h
    exact mortonSubtileBankConflictFree k d hdk bx by_ lx1 ly1 lx2 ly2 h

#print axioms ZedVerify.Gf2SwizzleMortonBijectionSound.gf2_swizzle_morton_bijection_layout_sound

end ZedVerify.Gf2SwizzleMortonBijectionSound
