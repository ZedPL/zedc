/-
  Zero-Trust Lean 4.36.0 Formal Soundness Proofs:
  Store-to-Load Forwarding & Non-Aliasing Flat-Array Load Elimination Soundness
  Repository: ZedPL/zedc (pure-Zed self-hosted compiler)
  Module: verify/lean/StlfForwardingSound.lean

  Complete zero-import (`Init` only), zero-trust (`--trust=0 -DwarningAsError=true`),
  kernel-checked formal proofs (zero `sorry`, zero custom `axiom`, zero `admit`,
  zero `native_decide`, zero `unsafe`, zero `implemented_by`, zero `opaque`,
  zero `partial`, zero `Lean.ofReduceBool`, zero `Lean.trustCompiler`) covering:

    Part 1 — Byte/Word Memory State with Disjoint Heap Allocations (`ObjId × Offset`)
      - Little-endian 64-bit word codec (`encodeWordByte`, `decodeWordBytes`, `decodeWord_encodeWord`)
      - Byte and word memory operations (`loadByte`, `storeByte`, `loadWord`, `storeWord`)
      - Disjoint-range and disjoint-object separation laws:
          * `loadByte_storeByte_same`, `loadByte_storeByte_other`
          * `loadWord_storeWord_same`, `loadWord_storeWord_disjoint`
          * `loadWord_storeWord_disjoint_obj`, `loadWord_storeByte_disjoint_obj`
          * `loadByte_storeWord_disjoint_obj`, `storeWord_comm_disjoint`
          * `allocObj_fresh_disjoint_loadWord`

    Part 2 — Flat-Array Straight-Line IR Semantics (`Addr`, `IdxExpr`, `Inst`, `MachState`)
      - Static constant, dynamic register, and affine (`reg + delta`) flat-array indices
      - Fail-closed bounds-checked operational semantics (`stepInst`, `execBlock`, `execBlock_append`)

    Part 3 — Provable Non-Aliasing & Store-to-Load Forwarding / Redundant Load Elimination
      - `noAliasWordAddr` & `noAliasWordAddr_sound`
      - Single-step STLF laws:
          * `stlf_storeWord_loadWord_same`
          * `stlf_storeByte_loadByte_same`
      - Verified straight-line STLF & flat-array load elimination pass (`stlfPass`):
          * `stlfStep_sound`
          * `stlfBlock_sound`
          * `stlfPass_sound` (exact semantic preservation for all blocks and states)

    Part 4 — Cross-Object Load Hoisting Across Disjoint-`ObjId` Intervening Stores
      - `hoistLoadWord_single_sound`
      - `hoistLoadWord_over_disjoint_store_sound`
      - `hoistLoadByte_over_disjoint_store_sound`
      - `hoistLoadWord_over_block_sound` (hoisting across arbitrary safe cross-object blocks)

    Part 5 — Explicit Fail-Closed Aliasing & Clobber Negative-Control Counterexamples
      - `neg_same_obj_unproved_index_blocks_forwarding`
      - `neg_stlfPass_blocks_same_obj_unproved_index`
      - `neg_same_obj_unproved_index_blocks_hoisting`
      - `neg_overlapping_byte_store_blocks_word_forwarding`
      - `neg_val_reg_clobber_blocks_forwarding`
      - `neg_idx_reg_clobber_blocks_forwarding`

    Part 6 — Executable Kernel-Checked `decide` Witnesses & Zero-Trust Axiom Audit

  Check with:
    lean --trust=0 -DwarningAsError=true verify/lean/StlfForwardingSound.lean
-/

namespace ZedVerify.StlfForwardingSound

/-! ============================================================================
    Part 1: Byte/Word Memory State with Disjoint Heap Allocations (ObjId × Offset)
    ============================================================================ -/

/-- Unique heap allocation identifier. Distinct `ObjId`s denote provably disjoint
    flat-array heap objects. -/
abbrev ObjId := Nat

/-- Byte offset within a heap object. -/
abbrev Offset := Nat

/-- Single memory byte. -/
abbrev Byte := UInt8

/-- 64-bit machine word (flat-array element payload). -/
abbrev Word := UInt64

/-- Flat-array element stride in bytes (8 bytes per 64-bit word). -/
abbrev wordBytes : Nat := 8

/-- A heap address is a pair `(ObjId, Offset)`. -/
structure Addr where
  obj : ObjId
  off : Nat
  deriving DecidableEq, Repr

/-- An allocated flat byte-array block of fixed byte length `size`. -/
structure ObjBlock where
  size : Nat
  readByte : Nat → Byte

/-- Disjoint heap memory state mapping each `ObjId` to an optional allocated `ObjBlock`. -/
abbrev Heap := ObjId → Option ObjBlock

/-- Little-endian byte `k` (for `k < 8`) of a 64-bit word. -/
def encodeWordByte (w : Word) (k : Nat) : Byte :=
  UInt8.ofNat ((w.toNat / 2 ^ (8 * k)) % 256)

/-- Reconstruct a 64-bit word from 8 little-endian bytes. -/
def decodeWordBytes (b0 b1 b2 b3 b4 b5 b6 b7 : Byte) : Word :=
  UInt64.ofNat (
    b0.toNat +
    b1.toNat * 2 ^ 8 +
    b2.toNat * 2 ^ 16 +
    b3.toNat * 2 ^ 24 +
    b4.toNat * 2 ^ 32 +
    b5.toNat * 2 ^ 40 +
    b6.toNat * 2 ^ 48 +
    b7.toNat * 2 ^ 56)

theorem encodeWordByte_toNat (w : Word) (k : Nat) :
    (encodeWordByte w k).toNat = (w.toNat / 2 ^ (8 * k)) % 256 := by
  unfold encodeWordByte
  have hmod : (w.toNat / 2 ^ (8 * k)) % 256 < 256 := Nat.mod_lt _ (by decide)
  change ((w.toNat / 2 ^ (8 * k)) % 256) % UInt8.size = (w.toNat / 2 ^ (8 * k)) % 256
  exact Nat.mod_eq_of_lt hmod

/-- Round-trip identity for little-endian 64-bit word encoding and decoding. -/
theorem decodeWord_encodeWord (w : Word) :
    decodeWordBytes
      (encodeWordByte w 0) (encodeWordByte w 1)
      (encodeWordByte w 2) (encodeWordByte w 3)
      (encodeWordByte w 4) (encodeWordByte w 5)
      (encodeWordByte w 6) (encodeWordByte w 7) = w := by
  apply UInt64.eq_of_toBitVec_eq
  apply BitVec.eq_of_toNat_eq
  unfold decodeWordBytes
  simp only [encodeWordByte_toNat]
  have hw : w.toNat < 2 ^ 64 := w.toBitVec.isLt
  have hsum :
      w.toNat / 2 ^ (8 * 0) % 256 +
      w.toNat / 2 ^ (8 * 1) % 256 * 2 ^ 8 +
      w.toNat / 2 ^ (8 * 2) % 256 * 2 ^ 16 +
      w.toNat / 2 ^ (8 * 3) % 256 * 2 ^ 24 +
      w.toNat / 2 ^ (8 * 4) % 256 * 2 ^ 32 +
      w.toNat / 2 ^ (8 * 5) % 256 * 2 ^ 40 +
      w.toNat / 2 ^ (8 * 6) % 256 * 2 ^ 48 +
      w.toNat / 2 ^ (8 * 7) % 256 * 2 ^ 56 = w.toNat := by
    omega
  rw [hsum]
  exact Nat.mod_eq_of_lt hw

/-- Load a single byte at `a = (obj, off)` with bounds check `off < blk.size`. -/
def loadByte (h : Heap) (a : Addr) : Option Byte :=
  match h a.obj with
  | none => none
  | some blk =>
    if a.off < blk.size then
      some (blk.readByte a.off)
    else
      none

/-- Store a single byte `b` at `a = (obj, off)` with bounds check `off < blk.size`. -/
def storeByte (h : Heap) (a : Addr) (b : Byte) : Option Heap :=
  match h a.obj with
  | none => none
  | some blk =>
    if a.off < blk.size then
      let blk' : ObjBlock := {
        size := blk.size
        readByte := fun off => if off = a.off then b else blk.readByte off
      }
      some (fun o => if o = a.obj then some blk' else h o)
    else
      none

/-- Load a little-endian 64-bit word at `a = (obj, off)` with bounds check `off + 8 ≤ blk.size`. -/
def loadWord (h : Heap) (a : Addr) : Option Word :=
  match h a.obj with
  | none => none
  | some blk =>
    if a.off + wordBytes ≤ blk.size then
      some (decodeWordBytes
        (blk.readByte a.off)
        (blk.readByte (a.off + 1))
        (blk.readByte (a.off + 2))
        (blk.readByte (a.off + 3))
        (blk.readByte (a.off + 4))
        (blk.readByte (a.off + 5))
        (blk.readByte (a.off + 6))
        (blk.readByte (a.off + 7)))
    else
      none

/-- Store a little-endian 64-bit word `w` at `a = (obj, off)` with bounds check `off + 8 ≤ blk.size`. -/
def storeWord (h : Heap) (a : Addr) (w : Word) : Option Heap :=
  match h a.obj with
  | none => none
  | some blk =>
    if a.off + wordBytes ≤ blk.size then
      let blk' : ObjBlock := {
        size := blk.size
        readByte := fun off =>
          if a.off ≤ off ∧ off < a.off + wordBytes then
            encodeWordByte w (off - a.off)
          else
            blk.readByte off
      }
      some (fun o => if o = a.obj then some blk' else h o)
    else
      none

/-- Allocate a fresh zero-initialized flat byte-array block at `id` (fails if `id` is already live). -/
def allocObj (h : Heap) (id : ObjId) (size : Nat) : Option Heap :=
  match h id with
  | some _ => none
  | none =>
    let blk : ObjBlock := { size := size, readByte := fun _ => 0 }
    some (fun o => if o = id then some blk else h o)

/-- Two memory accesses `(a₁, w₁)` and `(a₂, w₂)` are provably non-overlapping if they target
    distinct heap objects or disjoint byte intervals within the same object. -/
def DisjointRange (a₁ : Addr) (w₁ : Nat) (a₂ : Addr) (w₂ : Nat) : Prop :=
  a₁.obj ≠ a₂.obj ∨ a₁.off + w₁ ≤ a₂.off ∨ a₂.off + w₂ ≤ a₁.off

theorem disjointObj_implies_disjointRange (a₁ a₂ : Addr) (w₁ w₂ : Nat)
    (h : a₁.obj ≠ a₂.obj) : DisjointRange a₁ w₁ a₂ w₂ :=
  Or.inl h

theorem disjointRange_symm {a₁ a₂ : Addr} {w₁ w₂ : Nat}
    (h : DisjointRange a₁ w₁ a₂ w₂) : DisjointRange a₂ w₂ a₁ w₁ := by
  rcases h with hobj | h1 | h2
  · exact Or.inl (Ne.symm hobj)
  · exact Or.inr (Or.inr h1)
  · exact Or.inr (Or.inl h2)

/-- Byte-level Store-to-Load Forwarding: storing `b` at `a` then loading at `a` returns `some b`. -/
theorem loadByte_storeByte_same (h h' : Heap) (a : Addr) (b : Byte)
    (hs : storeByte h a b = some h') :
    loadByte h' a = some b := by
  unfold storeByte at hs
  cases ho : h a.obj with
  | none => simp [ho] at hs
  | some blk =>
    simp only [ho] at hs
    split at hs
    · rename_i hlt
      injection hs with hEq
      subst hEq
      unfold loadByte
      simp [hlt]
    · cases hs

/-- Byte-level Non-Aliasing: storing at `a₁` does not affect loading a byte at `a₂ ≠ a₁`. -/
theorem loadByte_storeByte_other (h h' : Heap) (a₁ a₂ : Addr) (b : Byte)
    (hs : storeByte h a₁ b = some h')
    (hne : a₁ ≠ a₂) :
    loadByte h' a₂ = loadByte h a₂ := by
  unfold storeByte at hs
  cases ho : h a₁.obj with
  | none => simp [ho] at hs
  | some blk =>
    simp only [ho] at hs
    split at hs
    · injection hs with hEq
      subst hEq
      unfold loadByte
      by_cases hobj : a₂.obj = a₁.obj
      · have hoff : a₂.off ≠ a₁.off := by
          intro heq
          apply hne
          cases a₁; cases a₂; simp_all
        simp [hobj, ho, hoff]
      · simp [hobj]
    · cases hs

/-- Word-level Store-to-Load Forwarding: storing word `w` at `a` then loading word at `a`
    returns `some w`. -/
theorem loadWord_storeWord_same (h h' : Heap) (a : Addr) (w : Word)
    (hs : storeWord h a w = some h') :
    loadWord h' a = some w := by
  unfold storeWord at hs
  cases ho : h a.obj with
  | none => simp [ho] at hs
  | some blk =>
    simp only [ho] at hs
    split at hs
    · rename_i hle
      injection hs with hEq
      subst hEq
      unfold loadWord
      simp only [↓reduceIte, hle]
      have h0 : a.off ≤ a.off ∧ a.off < a.off + wordBytes := ⟨Nat.le_refl _, Nat.lt_add_of_pos_right (by decide)⟩
      have h1 : a.off ≤ a.off + 1 ∧ a.off + 1 < a.off + wordBytes := ⟨by omega, by dsimp [wordBytes]; omega⟩
      have h2 : a.off ≤ a.off + 2 ∧ a.off + 2 < a.off + wordBytes := ⟨by omega, by dsimp [wordBytes]; omega⟩
      have h3 : a.off ≤ a.off + 3 ∧ a.off + 3 < a.off + wordBytes := ⟨by omega, by dsimp [wordBytes]; omega⟩
      have h4 : a.off ≤ a.off + 4 ∧ a.off + 4 < a.off + wordBytes := ⟨by omega, by dsimp [wordBytes]; omega⟩
      have h5 : a.off ≤ a.off + 5 ∧ a.off + 5 < a.off + wordBytes := ⟨by omega, by dsimp [wordBytes]; omega⟩
      have h6 : a.off ≤ a.off + 6 ∧ a.off + 6 < a.off + wordBytes := ⟨by omega, by dsimp [wordBytes]; omega⟩
      have h7 : a.off ≤ a.off + 7 ∧ a.off + 7 < a.off + wordBytes := ⟨by omega, by dsimp [wordBytes]; omega⟩
      simp only [h0, h1, h2, h3, h4, h5, h6, h7, Nat.sub_self, Nat.add_sub_cancel_left]
      exact congrArg some (decodeWord_encodeWord w)
    · cases hs

/-- Word-level Non-Aliasing: storing a word at `a₁` does not affect loading a word at `a₂`
    whenever `(a₁, 8)` and `(a₂, 8)` are disjoint ranges. -/
theorem loadWord_storeWord_disjoint (h h' : Heap) (a₁ a₂ : Addr) (w : Word)
    (hs : storeWord h a₁ w = some h')
    (hdisj : DisjointRange a₁ wordBytes a₂ wordBytes) :
    loadWord h' a₂ = loadWord h a₂ := by
  unfold storeWord at hs
  cases ho : h a₁.obj with
  | none => simp [ho] at hs
  | some blk =>
    simp only [ho] at hs
    split at hs
    · injection hs with hEq
      subst hEq
      unfold loadWord
      by_cases hobj : a₂.obj = a₁.obj
      · have hrange : a₁.off + wordBytes ≤ a₂.off ∨ a₂.off + wordBytes ≤ a₁.off := by
          rcases hdisj with hne | h1 | h2
          · exact absurd hobj.symm hne
          · exact Or.inl h1
          · exact Or.inr h2
        have hnot : ∀ k, k < wordBytes → ¬(a₁.off ≤ a₂.off + k ∧ a₂.off + k < a₁.off + wordBytes) := by
          intro k hk
          dsimp only [wordBytes] at hk hrange ⊢
          rcases hrange with h1 | h2 <;> omega
        have hn0 : ¬(a₁.off ≤ a₂.off ∧ a₂.off < a₁.off + wordBytes) := by
          simpa using hnot 0 (by decide)
        have hn1 := hnot 1 (by decide)
        have hn2 := hnot 2 (by decide)
        have hn3 := hnot 3 (by decide)
        have hn4 := hnot 4 (by decide)
        have hn5 := hnot 5 (by decide)
        have hn6 := hnot 6 (by decide)
        have hn7 := hnot 7 (by decide)
        simp [hobj, ho, hn0, hn1, hn2, hn3, hn4, hn5, hn6, hn7]
      · simp [hobj]
    · cases hs

/-- Cross-object word load invariance across a word store to a distinct `ObjId`. -/
theorem loadWord_storeWord_disjoint_obj (h h' : Heap) (a₁ a₂ : Addr) (w : Word)
    (hs : storeWord h a₁ w = some h')
    (hne : a₁.obj ≠ a₂.obj) :
    loadWord h' a₂ = loadWord h a₂ :=
  loadWord_storeWord_disjoint h h' a₁ a₂ w hs (Or.inl hne)

/-- Cross-object word load invariance across a byte store to a distinct `ObjId`. -/
theorem loadWord_storeByte_disjoint_obj (h h' : Heap) (a₁ a₂ : Addr) (b : Byte)
    (hs : storeByte h a₁ b = some h')
    (hne : a₁.obj ≠ a₂.obj) :
    loadWord h' a₂ = loadWord h a₂ := by
  unfold storeByte at hs
  cases ho : h a₁.obj with
  | none => simp [ho] at hs
  | some blk =>
    simp only [ho] at hs
    split at hs
    · injection hs with hEq
      subst hEq
      unfold loadWord
      have hne' : a₂.obj ≠ a₁.obj := Ne.symm hne
      simp [hne']
    · cases hs

/-- Cross-object byte load invariance across a word store to a distinct `ObjId`. -/
theorem loadByte_storeWord_disjoint_obj (h h' : Heap) (a₁ a₂ : Addr) (w : Word)
    (hs : storeWord h a₁ w = some h')
    (hne : a₁.obj ≠ a₂.obj) :
    loadByte h' a₂ = loadByte h a₂ := by
  unfold storeWord at hs
  cases ho : h a₁.obj with
  | none => simp [ho] at hs
  | some blk =>
    simp only [ho] at hs
    split at hs
    · injection hs with hEq
      subst hEq
      unfold loadByte
      have hne' : a₂.obj ≠ a₁.obj := Ne.symm hne
      simp [hne']
    · cases hs

/-- Word-store commutativity: two word stores to disjoint ranges commute byte-for-byte. -/
theorem storeWord_comm_disjoint (h h₁ h₁₂ h₂ h₂₁ : Heap) (a₁ a₂ : Addr) (w₁ w₂ : Word)
    (hs1 : storeWord h a₁ w₁ = some h₁)
    (hs12 : storeWord h₁ a₂ w₂ = some h₁₂)
    (hs2 : storeWord h a₂ w₂ = some h₂)
    (hs21 : storeWord h₂ a₁ w₁ = some h₂₁)
    (hdisj : DisjointRange a₁ wordBytes a₂ wordBytes) :
    ∀ a, loadByte h₁₂ a = loadByte h₂₁ a := by
  intro a
  unfold storeWord at hs1 hs12 hs2 hs21
  cases ho1 : h a₁.obj with
  | none => simp [ho1] at hs1
  | some blk1 =>
    simp only [ho1] at hs1
    split at hs1
    · rename_i hle1
      injection hs1 with h1Eq
      subst h1Eq
      cases ho2 : h a₂.obj with
      | none => simp [ho2] at hs2
      | some blk2 =>
        simp only [ho2] at hs2
        split at hs2
        · rename_i hle2
          injection hs2 with h2Eq
          subst h2Eq
          by_cases hobj : a₁.obj = a₂.obj
          · have hblkEq : blk1 = blk2 := by
              rw [hobj] at ho1
              rw [ho1] at ho2
              injection ho2
            subst hblkEq
            simp only [hobj, ↓reduceIte, hle2] at hs12
            injection hs12 with h12Eq
            subst h12Eq
            simp only [hobj, ↓reduceIte, hle1] at hs21
            injection hs21 with h21Eq
            subst h21Eq
            unfold loadByte
            by_cases ha : a.obj = a₂.obj
            · have hrange : a₁.off + wordBytes ≤ a₂.off ∨ a₂.off + wordBytes ≤ a₁.off := by
                rcases hdisj with hne | hlt1 | hlt2
                · exact absurd hobj hne
                · exact Or.inl hlt1
                · exact Or.inr hlt2
              simp only [ha, ↓reduceIte]
              split
              · congr 1
                by_cases hc1 : a₁.off ≤ a.off ∧ a.off < a₁.off + wordBytes
                · have hc2 : ¬(a₂.off ≤ a.off ∧ a.off < a₂.off + wordBytes) := by
                    dsimp only [wordBytes] at hc1 hrange ⊢
                    rcases hrange with hlt1 | hlt2 <;> omega
                  simp [hc1, hc2]
                · simp [hc1]
              · rfl
            · simp [ha]
          · have hobj' : a₂.obj ≠ a₁.obj := Ne.symm hobj
            simp only [hobj', ↓reduceIte, ho2, hle2] at hs12
            injection hs12 with h12Eq
            subst h12Eq
            simp only [hobj, ↓reduceIte, ho1, hle1] at hs21
            injection hs21 with h21Eq
            subst h21Eq
            unfold loadByte
            by_cases ha1 : a.obj = a₁.obj
            · simp [ha1, hobj]
            · by_cases ha2 : a.obj = a₂.obj
              · simp [ha2, hobj']
              · simp [ha1, ha2]
        · cases hs2
    · cases hs1

/-- Allocating a fresh `ObjId` never disturbs word loads from any previously existing object. -/
theorem allocObj_fresh_disjoint_loadWord (h h' : Heap) (freshId : ObjId) (sz : Nat) (a : Addr)
    (halloc : allocObj h freshId sz = some h')
    (hlive : h a.obj ≠ none) :
    loadWord h' a = loadWord h a := by
  unfold allocObj at halloc
  cases hfresh : h freshId with
  | some _ => simp [hfresh] at halloc
  | none =>
    simp only [hfresh] at halloc
    injection halloc with hEq
    subst hEq
    have hne : a.obj ≠ freshId := by
      intro heq
      rw [heq] at hlive
      exact hlive hfresh
    unfold loadWord
    simp [hne]

/-! ============================================================================
    Part 2: Flat-Array Straight-Line IR Semantics
    ============================================================================ -/

/-- Virtual or physical scalar register identifier. -/
abbrev Reg := Nat

/-- Register file mapping each register to a 64-bit word. -/
abbrev RegFile := Reg → Word

/-- Pointwise register-file update. -/
def rfUpdate (rf : RegFile) (r : Reg) (v : Word) : RegFile :=
  fun r' => if r' = r then v else rf r'

theorem rfUpdate_same (rf : RegFile) (r : Reg) (v : Word) :
    rfUpdate rf r v r = v := by
  simp [rfUpdate]

theorem rfUpdate_other (rf : RegFile) (r r' : Reg) (v : Word) (h : r' ≠ r) :
    rfUpdate rf r v r' = rf r' := by
  simp [rfUpdate, h]

/-- Index expression into a flat array:
    - `const k`: statically known element/byte index `k`
    - `reg r`: dynamic index held in register `r` (unproved at compile time)
    - `regAdd r delta`: affine offset `rf r + delta` from base index register `r` -/
inductive IdxExpr where
  | const (k : Nat)
  | reg (r : Reg)
  | regAdd (r : Reg) (delta : Nat)
  deriving DecidableEq, Repr

/-- Evaluate an index expression against a register file. -/
def evalIdx (rf : RegFile) : IdxExpr → Nat
  | .const k => k
  | .reg r => (rf r).toNat
  | .regAdd r delta => (rf r).toNat + delta

/-- Check whether an index expression reads register `r`. -/
def idxUsesReg (r : Reg) : IdxExpr → Bool
  | .const _ => false
  | .reg r' => r' == r
  | .regAdd r' _ => r' == r

theorem evalIdx_rfUpdate_unused (rf : RegFile) (r : Reg) (v : Word) (idx : IdxExpr)
    (h : idxUsesReg r idx = false) :
    evalIdx (rfUpdate rf r v) idx = evalIdx rf idx := by
  cases idx with
  | const k => rfl
  | reg r' =>
    simp only [idxUsesReg, beq_eq_false_iff_ne] at h
    simp [evalIdx, rfUpdate, h]
  | regAdd r' d =>
    simp only [idxUsesReg, beq_eq_false_iff_ne] at h
    simp [evalIdx, rfUpdate, h]

/-- Straight-line IR instruction set for flat-array word/byte memory and scalar ALU ops. -/
inductive Inst where
  | const (dst : Reg) (val : Word)
  | mov (dst : Reg) (src : Reg)
  | add (dst : Reg) (lhs rhs : Reg)
  | loadWord (dst : Reg) (obj : ObjId) (idx : IdxExpr)
  | storeWord (obj : ObjId) (idx : IdxExpr) (src : Reg)
  | loadByte (dst : Reg) (obj : ObjId) (idx : IdxExpr)
  | storeByte (obj : ObjId) (idx : IdxExpr) (src : Reg)
  | barrier
  deriving DecidableEq, Repr

/-- Machine state combining a scalar register file and a disjoint-object byte/word heap. -/
structure MachState where
  rf : RegFile
  heap : Heap

/-- Compute the flat-array word address `(obj, 8 * evalIdx rf idx)`. -/
def wordAddr (rf : RegFile) (obj : ObjId) (idx : IdxExpr) : Addr :=
  { obj := obj, off := wordBytes * evalIdx rf idx }

/-- Compute the flat-array byte address `(obj, evalIdx rf idx)`. -/
def byteAddr (rf : RegFile) (obj : ObjId) (idx : IdxExpr) : Addr :=
  { obj := obj, off := evalIdx rf idx }

/-- Single-instruction fail-closed operational semantics. -/
def stepInst (inst : Inst) (st : MachState) : Option MachState :=
  match inst with
  | .const dst val =>
    some { st with rf := rfUpdate st.rf dst val }
  | .mov dst src =>
    some { st with rf := rfUpdate st.rf dst (st.rf src) }
  | .add dst lhs rhs =>
    some { st with rf := rfUpdate st.rf dst (st.rf lhs + st.rf rhs) }
  | .loadWord dst obj idx =>
    match loadWord st.heap (wordAddr st.rf obj idx) with
    | none => none
    | some w => some { st with rf := rfUpdate st.rf dst w }
  | .storeWord obj idx src =>
    match storeWord st.heap (wordAddr st.rf obj idx) (st.rf src) with
    | none => none
    | some h' => some { st with heap := h' }
  | .loadByte dst obj idx =>
    match loadByte st.heap (byteAddr st.rf obj idx) with
    | none => none
    | some b => some { st with rf := rfUpdate st.rf dst b.toUInt64 }
  | .storeByte obj idx src =>
    match storeByte st.heap (byteAddr st.rf obj idx) (st.rf src).toUInt8 with
    | none => none
    | some h' => some { st with heap := h' }
  | .barrier =>
    some st

/-- Execute a straight-line basic block of instructions. -/
def execBlock : List Inst → MachState → Option MachState
  | [], st => some st
  | i :: is, st =>
    match stepInst i st with
    | none => none
    | some st' => execBlock is st'

theorem execBlock_append (b₁ b₂ : List Inst) (st : MachState) :
    execBlock (b₁ ++ b₂) st = (execBlock b₁ st).bind (execBlock b₂) := by
  induction b₁ generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp only [List.cons_append, execBlock]
    cases stepInst i st with
    | none => rfl
    | some st' => exact ih st'

/-! ============================================================================
    Part 3: Provable Non-Aliasing & Store-to-Load Forwarding Soundness
    ============================================================================ -/

/-- Decidable syntactic non-aliasing check for two flat-array element indices.
    Returns `true` ONLY when the indices are provably distinct for every register file;
    returns `false` (fail-closed) whenever either index is an unproved dynamic register. -/
def idxDisjoint : IdxExpr → IdxExpr → Bool
  | .const k₁, .const k₂ => k₁ != k₂
  | .regAdd r₁ d₁, .regAdd r₂ d₂ => (r₁ == r₂) && (d₁ != d₂)
  | .reg r₁, .regAdd r₂ d₂ => (r₁ == r₂) && (d₂ != 0)
  | .regAdd r₁ d₁, .reg r₂ => (r₁ == r₂) && (d₁ != 0)
  | _, _ => false

/-- Soundness of `idxDisjoint`: provably disjoint element indices never evaluate equal. -/
theorem idxDisjoint_sound (i₁ i₂ : IdxExpr) (rf : RegFile)
    (h : idxDisjoint i₁ i₂ = true) :
    evalIdx rf i₁ ≠ evalIdx rf i₂ := by
  cases i₁ <;> cases i₂ <;> simp [idxDisjoint] at h
  · simp [evalIdx, h]
  · simp [evalIdx, h.1]; omega
  · simp [evalIdx, h.1]; omega
  · simp [evalIdx, h.1]; omega

/-- Decidable non-aliasing check for two flat-array word accesses `(o₁, i₁)` and `(o₂, i₂)`.
    Two accesses are provably non-aliasing if they target distinct `ObjId`s OR provably
    disjoint flat-array indices within the same object. -/
def noAliasWordAddr (o₁ : ObjId) (i₁ : IdxExpr) (o₂ : ObjId) (i₂ : IdxExpr) : Bool :=
  (o₁ != o₂) || idxDisjoint i₁ i₂

/-- Soundness of `noAliasWordAddr`: implies 8-byte `DisjointRange` for every register file. -/
theorem noAliasWordAddr_sound (o₁ : ObjId) (i₁ : IdxExpr) (o₂ : ObjId) (i₂ : IdxExpr) (rf : RegFile)
    (h : noAliasWordAddr o₁ i₁ o₂ i₂ = true) :
    DisjointRange (wordAddr rf o₁ i₁) wordBytes (wordAddr rf o₂ i₂) wordBytes := by
  unfold noAliasWordAddr at h
  simp only [Bool.or_eq_true, bne_iff_ne] at h
  rcases h with hobj | hidx
  · exact Or.inl hobj
  · have hne := idxDisjoint_sound i₁ i₂ rf hidx
    unfold DisjointRange wordAddr
    dsimp only [wordBytes]
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · exact Or.inr (Or.inl (by omega))
    · exact Or.inr (Or.inr (by omega))

/-- Fundamental 2-instruction Store-to-Load Forwarding theorem (64-bit word):
    `storeWord obj idx src; loadWord dst obj idx` is semantically identical to
    `storeWord obj idx src; mov dst src` for every machine state (including traps). -/
theorem stlf_storeWord_loadWord_same (obj : ObjId) (idx : IdxExpr) (src dst : Reg) (st : MachState) :
    execBlock [.storeWord obj idx src, .loadWord dst obj idx] st =
    execBlock [.storeWord obj idx src, .mov dst src] st := by
  simp only [execBlock, stepInst]
  cases hs : storeWord st.heap (wordAddr st.rf obj idx) (st.rf src) with
  | none => rfl
  | some h' =>
    have hload := loadWord_storeWord_same st.heap h' (wordAddr st.rf obj idx) (st.rf src) hs
    simp [hload]

/-- Fundamental 2-instruction Store-to-Load Forwarding theorem (byte):
    `storeByte obj idx src; loadByte dst obj idx` yields the exact low byte of `src`. -/
theorem stlf_storeByte_loadByte_same (obj : ObjId) (idx : IdxExpr) (src dst : Reg) (st : MachState) :
    execBlock [.storeByte obj idx src, .loadByte dst obj idx] st =
    execBlock [.storeByte obj idx src, .const dst (st.rf src).toUInt8.toUInt64] st := by
  simp only [execBlock, stepInst]
  cases hs : storeByte st.heap (byteAddr st.rf obj idx) (st.rf src).toUInt8 with
  | none => rfl
  | some h' =>
    have hload := loadByte_storeByte_same st.heap h' (byteAddr st.rf obj idx)
      (st.rf src).toUInt8 hs
    simp [hload]

/-- A forwarding cache entry recording that `wordAddr rf obj idx` currently holds `rf valReg`. -/
structure FwdEntry where
  obj : ObjId
  idx : IdxExpr
  valReg : Reg
  deriving DecidableEq, Repr

/-- Straight-line forwarding environment: list of currently valid `(obj, idx, valReg)` facts. -/
abbrev FwdEnv := List FwdEntry

/-- Semantic invariant: every entry in `env` faithfully reflects `st.heap` and `st.rf`. -/
def FwdEnvSound (env : FwdEnv) (st : MachState) : Prop :=
  ∀ e ∈ env, loadWord st.heap (wordAddr st.rf e.obj e.idx) = some (st.rf e.valReg)

/-- Kill all forwarding entries whose value register or index expression depends on `r`. -/
def killReg (r : Reg) (env : FwdEnv) : FwdEnv :=
  env.filter fun e => (e.valReg != r) && !(idxUsesReg r e.idx)

/-- Kill all forwarding entries that may alias a word store to `(obj, idx)`. -/
def killMayAliasWord (obj : ObjId) (idx : IdxExpr) (env : FwdEnv) : FwdEnv :=
  env.filter fun e => noAliasWordAddr e.obj e.idx obj idx

/-- Kill all forwarding entries on `obj` (conservative for byte stores to `obj`,
    preserving all entries on provably disjoint `ObjId`s). -/
def killSameObj (obj : ObjId) (env : FwdEnv) : FwdEnv :=
  env.filter fun e => e.obj != obj

/-- Look up a matching `(obj, idx)` entry in `env` to find a forwardable value register. -/
def lookupFwd (obj : ObjId) (idx : IdxExpr) : FwdEnv → Option Reg
  | [] => none
  | e :: es =>
    if e.obj == obj && e.idx == idx then
      some e.valReg
    else
      lookupFwd obj idx es

theorem lookupFwd_sound (env : FwdEnv) (st : MachState) (obj : ObjId) (idx : IdxExpr) (r : Reg)
    (hsound : FwdEnvSound env st)
    (hlook : lookupFwd obj idx env = some r) :
    loadWord st.heap (wordAddr st.rf obj idx) = some (st.rf r) := by
  induction env with
  | nil => simp [lookupFwd] at hlook
  | cons e es ih =>
    unfold lookupFwd at hlook
    split at hlook
    · rename_i hcond
      injection hlook with hrEq
      subst hrEq
      simp only [Bool.and_eq_true, beq_iff_eq] at hcond
      have he := hsound e (List.Mem.head _)
      rw [hcond.1, hcond.2] at he
      exact he
    · exact ih (fun e' hm => hsound e' (List.Mem.tail _ hm)) hlook

theorem killReg_preserves_sound (env : FwdEnv) (st : MachState) (r : Reg) (v : Word)
    (hsound : FwdEnvSound env st) :
    FwdEnvSound (killReg r env) { st with rf := rfUpdate st.rf r v } := by
  intro e hm
  unfold killReg at hm
  rw [List.mem_filter] at hm
  rcases hm with ⟨hmem, hkeep⟩
  simp only [Bool.and_eq_true, bne_iff_ne, Bool.not_eq_true'] at hkeep
  rcases hkeep with ⟨hneVal, hnoIdx⟩
  have hidx := evalIdx_rfUpdate_unused st.rf r v e.idx hnoIdx
  have haddr : wordAddr (rfUpdate st.rf r v) e.obj e.idx = wordAddr st.rf e.obj e.idx := by
    unfold wordAddr
    rw [hidx]
  dsimp only
  rw [haddr, rfUpdate_other st.rf r e.valReg v hneVal]
  exact hsound e hmem

theorem killMayAliasWord_preserves_sound (env : FwdEnv) (st : MachState) (h' : Heap)
    (obj : ObjId) (idx : IdxExpr) (w : Word)
    (hsound : FwdEnvSound env st)
    (hs : storeWord st.heap (wordAddr st.rf obj idx) w = some h') :
    FwdEnvSound (killMayAliasWord obj idx env) { st with heap := h' } := by
  intro e hm
  unfold killMayAliasWord at hm
  rw [List.mem_filter] at hm
  rcases hm with ⟨hmem, hnoAlias⟩
  have hdisj := disjointRange_symm (noAliasWordAddr_sound e.obj e.idx obj idx st.rf hnoAlias)
  dsimp only
  rw [loadWord_storeWord_disjoint st.heap h' (wordAddr st.rf obj idx) (wordAddr st.rf e.obj e.idx) w hs hdisj]
  exact hsound e hmem

theorem killSameObj_preserves_sound_byte (env : FwdEnv) (st : MachState) (h' : Heap)
    (obj : ObjId) (idx : IdxExpr) (b : Byte)
    (hsound : FwdEnvSound env st)
    (hs : storeByte st.heap (byteAddr st.rf obj idx) b = some h') :
    FwdEnvSound (killSameObj obj env) { st with heap := h' } := by
  intro e hm
  unfold killSameObj at hm
  rw [List.mem_filter] at hm
  rcases hm with ⟨hmem, hneObj⟩
  simp only [bne_iff_ne] at hneObj
  have hne : (byteAddr st.rf obj idx).obj ≠ (wordAddr st.rf e.obj e.idx).obj := Ne.symm hneObj
  dsimp only
  rw [loadWord_storeByte_disjoint_obj st.heap h' (byteAddr st.rf obj idx) (wordAddr st.rf e.obj e.idx) b hs hne]
  exact hsound e hmem

/-- Single-instruction STLF & redundant flat-array load elimination transformer.
    Returns `(rewrittenInst, updatedFwdEnv)`. -/
def stlfStep (env : FwdEnv) (inst : Inst) : Inst × FwdEnv :=
  match inst with
  | .const dst val =>
    (.const dst val, killReg dst env)
  | .mov dst src =>
    (.mov dst src, killReg dst env)
  | .add dst lhs rhs =>
    (.add dst lhs rhs, killReg dst env)
  | .loadWord dst obj idx =>
    match lookupFwd obj idx env with
    | some src =>
      let env' := killReg dst env
      let env'' := if idxUsesReg dst idx then env' else ⟨obj, idx, dst⟩ :: env'
      (.mov dst src, env'')
    | none =>
      let env' := killReg dst env
      let env'' := if idxUsesReg dst idx then env' else ⟨obj, idx, dst⟩ :: env'
      (.loadWord dst obj idx, env'')
  | .storeWord obj idx src =>
    let env' := killMayAliasWord obj idx env
    (.storeWord obj idx src, ⟨obj, idx, src⟩ :: env')
  | .loadByte dst obj idx =>
    (.loadByte dst obj idx, killReg dst env)
  | .storeByte obj idx src =>
    (.storeByte obj idx src, killSameObj obj env)
  | .barrier =>
    (.barrier, [])

/-- Straight-line STLF & non-aliasing flat-array load elimination pass over a block. -/
def stlfBlock (env : FwdEnv) : List Inst → List Inst
  | [] => []
  | i :: is =>
    let (i', env') := stlfStep env i
    i' :: stlfBlock env' is

/-- Top-level STLF pass starting from an empty forwarding environment. -/
def stlfPass (blk : List Inst) : List Inst :=
  stlfBlock [] blk

/-- Stepwise soundness of `stlfStep`:
    1. `stepInst inst' st = stepInst inst st` (exact semantic & trap equivalence),
    2. If `stepInst inst st = some st'`, then `FwdEnvSound env' st'`. -/
theorem stlfStep_sound (env : FwdEnv) (inst : Inst) (st : MachState)
    (hsound : FwdEnvSound env st) :
    let (inst', env') := stlfStep env inst
    stepInst inst' st = stepInst inst st ∧
    ∀ st', stepInst inst st = some st' → FwdEnvSound env' st' := by
  cases inst with
  | const dst val =>
    refine ⟨rfl, fun st' hst => ?_⟩
    injection hst with hEq
    subst hEq
    exact killReg_preserves_sound env st dst val hsound
  | mov dst src =>
    refine ⟨rfl, fun st' hst => ?_⟩
    injection hst with hEq
    subst hEq
    exact killReg_preserves_sound env st dst (st.rf src) hsound
  | add dst lhs rhs =>
    refine ⟨rfl, fun st' hst => ?_⟩
    injection hst with hEq
    subst hEq
    exact killReg_preserves_sound env st dst (st.rf lhs + st.rf rhs) hsound
  | loadWord dst obj idx =>
    dsimp only [stlfStep]
    cases hlook : lookupFwd obj idx env with
    | some src =>
      have hload := lookupFwd_sound env st obj idx src hsound hlook
      refine ⟨by simp [stepInst, hload], fun st' hst => ?_⟩
      simp only [stepInst, hload] at hst
      injection hst with hEq
      subst hEq
      have hkill := killReg_preserves_sound env st dst (st.rf src) hsound
      cases huse : idxUsesReg dst idx with
      | true => simpa using hkill
      | false =>
        intro e hm
        simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons] at hm
        rcases hm with rfl | htail
        · have hidx := evalIdx_rfUpdate_unused st.rf dst (st.rf src) idx huse
          have haddr : wordAddr (rfUpdate st.rf dst (st.rf src)) obj idx = wordAddr st.rf obj idx := by
            unfold wordAddr; rw [hidx]
          dsimp only
          rw [haddr, rfUpdate_same]
          exact hload
        · exact hkill e htail
    | none =>
      refine ⟨rfl, fun st' hst => ?_⟩
      simp only [stepInst] at hst
      cases hload : loadWord st.heap (wordAddr st.rf obj idx) with
      | none => rw [hload] at hst; cases hst
      | some w =>
        rw [hload] at hst
        injection hst with hEq
        subst hEq
        have hkill := killReg_preserves_sound env st dst w hsound
        cases huse : idxUsesReg dst idx with
        | true => simpa using hkill
        | false =>
          intro e hm
          simp only [↓reduceIte, Bool.false_eq_true, List.mem_cons] at hm
          rcases hm with rfl | htail
          · have hidx := evalIdx_rfUpdate_unused st.rf dst w idx huse
            have haddr : wordAddr (rfUpdate st.rf dst w) obj idx = wordAddr st.rf obj idx := by
              unfold wordAddr; rw [hidx]
            dsimp only
            rw [haddr, rfUpdate_same]
            exact hload
          · exact hkill e htail
  | storeWord obj idx src =>
    refine ⟨rfl, fun st' hst => ?_⟩
    simp only [stepInst] at hst
    cases hs : storeWord st.heap (wordAddr st.rf obj idx) (st.rf src) with
    | none => rw [hs] at hst; cases hst
    | some h' =>
      rw [hs] at hst
      injection hst with hEq
      subst hEq
      have hkill := killMayAliasWord_preserves_sound env st h' obj idx (st.rf src) hsound hs
      intro e hm
      rw [List.mem_cons] at hm
      rcases hm with rfl | htail
      · exact loadWord_storeWord_same st.heap h' (wordAddr st.rf obj idx) (st.rf src) hs
      · exact hkill e htail
  | loadByte dst obj idx =>
    refine ⟨rfl, fun st' hst => ?_⟩
    simp only [stepInst] at hst
    cases hload : loadByte st.heap (byteAddr st.rf obj idx) with
    | none => rw [hload] at hst; cases hst
    | some b =>
      rw [hload] at hst
      injection hst with hEq
      subst hEq
      exact killReg_preserves_sound env st dst b.toUInt64 hsound
  | storeByte obj idx src =>
    refine ⟨rfl, fun st' hst => ?_⟩
    simp only [stepInst] at hst
    cases hs : storeByte st.heap (byteAddr st.rf obj idx) (st.rf src).toUInt8 with
    | none => rw [hs] at hst; cases hst
    | some h' =>
      rw [hs] at hst
      injection hst with hEq
      subst hEq
      exact killSameObj_preserves_sound_byte env st h' obj idx (st.rf src).toUInt8 hsound hs
  | barrier =>
    refine ⟨rfl, fun st' _ e hm => nomatch hm⟩

/-- Block-level soundness of `stlfBlock` under any sound initial forwarding environment. -/
theorem stlfBlock_sound (blk : List Inst) (env : FwdEnv) (st : MachState)
    (hsound : FwdEnvSound env st) :
    execBlock (stlfBlock env blk) st = execBlock blk st := by
  induction blk generalizing env st with
  | nil => rfl
  | cons i is ih =>
    have hstep := stlfStep_sound env i st hsound
    dsimp only [stlfBlock]
    cases hpair : stlfStep env i with
    | mk i' env' =>
      rw [hpair] at hstep
      rcases hstep with ⟨hsem, hpres⟩
      simp only [execBlock, hsem]
      cases hst : stepInst i st with
      | none => rfl
      | some st' => exact ih env' st' (hpres st' hst)

/-- Headline Theorem 1: End-to-End Soundness of Store-to-Load Forwarding & Non-Aliasing
    Flat-Array Load Elimination (`stlfPass`). -/
theorem stlfPass_sound (blk : List Inst) (st : MachState) :
    execBlock (stlfPass blk) st = execBlock blk st :=
  stlfBlock_sound blk [] st (fun _ hm => nomatch hm)

/-! ============================================================================
    Part 4: Cross-Object Load Hoisting Across Disjoint-ObjId Intervening Stores
    ============================================================================ -/

/-- Decidable check that `inst` writes register `r`. -/
def instWritesReg (r : Reg) : Inst → Bool
  | .const dst _ => dst == r
  | .mov dst _ => dst == r
  | .add dst _ _ => dst == r
  | .loadWord dst _ _ => dst == r
  | .loadByte dst _ _ => dst == r
  | .storeWord _ _ _ => false
  | .storeByte _ _ _ => false
  | .barrier => false

/-- Decidable check that `inst` reads register `r`. -/
def instReadsReg (r : Reg) : Inst → Bool
  | .const _ _ => false
  | .mov _ src => src == r
  | .add _ lhs rhs => (lhs == r) || (rhs == r)
  | .loadWord _ _ idx => idxUsesReg r idx
  | .storeWord _ idx src => idxUsesReg r idx || (src == r)
  | .loadByte _ _ idx => idxUsesReg r idx
  | .storeByte _ idx src => idxUsesReg r idx || (src == r)
  | .barrier => false

/-- Check whether a single instruction `inst` is safe to hoist `loadWord dst obj idx` across:
    - `inst` does not read or write `dst`,
    - `inst` does not write any register used by `idx`,
    - `inst` is not a `barrier`,
    - Any memory store in `inst` targets a provably disjoint `ObjId` (or provably non-aliasing
      flat-array word index). -/
def safeToHoistWordOverInst (dst : Reg) (obj : ObjId) (idx : IdxExpr) (inst : Inst) : Bool :=
  !instWritesReg dst inst &&
  !instReadsReg dst inst &&
  match inst with
  | .const w _ => !idxUsesReg w idx
  | .mov w _ => !idxUsesReg w idx
  | .add w _ _ => !idxUsesReg w idx
  | .loadWord w _ _ => !idxUsesReg w idx
  | .loadByte w _ _ => !idxUsesReg w idx
  | .storeWord obj' idx' _ => noAliasWordAddr obj idx obj' idx'
  | .storeByte obj' _ _ => obj != obj'
  | .barrier => false

/-- Check whether `loadWord dst obj idx` can be hoisted above an entire intervening block `mid`. -/
def safeToHoistWordOverBlock (dst : Reg) (obj : ObjId) (idx : IdxExpr) (mid : List Inst) : Bool :=
  mid.all (safeToHoistWordOverInst dst obj idx)

theorem rfUpdate_comm (rf : RegFile) (r₁ r₂ : Reg) (v₁ v₂ : Word) (hne : r₁ ≠ r₂) :
    rfUpdate (rfUpdate rf r₁ v₁) r₂ v₂ = rfUpdate (rfUpdate rf r₂ v₂) r₁ v₁ := by
  funext r
  by_cases h1 : r = r₁
  · subst h1
    simp [rfUpdate, hne]
  · by_cases h2 : r = r₂
    · subst h2
      simp [rfUpdate, h1]
    · simp [rfUpdate, h1, h2]

/-- Single-instruction cross-object word load hoisting soundness:
    when `safeToHoistWordOverInst dst obj idx inst = true` and `inst` succeeds on `st`,
    hoisting `loadWord dst obj idx` before `inst` produces the exact same final state
    as executing `inst` followed by `loadWord dst obj idx`. -/
theorem hoistLoadWord_single_sound (dst : Reg) (obj : ObjId) (idx : IdxExpr) (inst : Inst)
    (st stMid : MachState)
    (hsafe : safeToHoistWordOverInst dst obj idx inst = true)
    (hmid : stepInst inst st = some stMid) :
    execBlock [.loadWord dst obj idx, inst] st =
    execBlock [inst, .loadWord dst obj idx] st := by
  unfold safeToHoistWordOverInst at hsafe
  cases inst with
  | const w val =>
    simp only [instWritesReg, instReadsReg, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hsafe
    rcases hsafe with ⟨⟨hwNe, _⟩, hnoIdx⟩
    have hidx := evalIdx_rfUpdate_unused st.rf w val idx hnoIdx
    have haddr : wordAddr (rfUpdate st.rf w val) obj idx = wordAddr st.rf obj idx := by
      unfold wordAddr; rw [hidx]
    simp only [execBlock, stepInst, haddr]
    cases hload : loadWord st.heap (wordAddr st.rf obj idx) with
    | none => rfl
    | some v =>
      simp only [Option.some.injEq]
      congr 1
      exact rfUpdate_comm st.rf dst w v val (Ne.symm hwNe)
  | mov w src =>
    simp only [instWritesReg, instReadsReg, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hsafe
    rcases hsafe with ⟨⟨hwNe, hsrcNe⟩, hnoIdx⟩
    have hidx := evalIdx_rfUpdate_unused st.rf w (st.rf src) idx hnoIdx
    have haddr : wordAddr (rfUpdate st.rf w (st.rf src)) obj idx = wordAddr st.rf obj idx := by
      unfold wordAddr; rw [hidx]
    simp only [execBlock, stepInst, haddr]
    cases hload : loadWord st.heap (wordAddr st.rf obj idx) with
    | none => rfl
    | some v =>
      simp only [rfUpdate_other st.rf dst src v hsrcNe, Option.some.injEq]
      congr 1
      exact rfUpdate_comm st.rf dst w v (st.rf src) (Ne.symm hwNe)
  | add w lhs rhs =>
    simp only [instWritesReg, instReadsReg, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hsafe
    rcases hsafe with ⟨⟨hwNe, ⟨hlhsNe, hrhsNe⟩⟩, hnoIdx⟩
    have hidx := evalIdx_rfUpdate_unused st.rf w (st.rf lhs + st.rf rhs) idx hnoIdx
    have haddr : wordAddr (rfUpdate st.rf w (st.rf lhs + st.rf rhs)) obj idx =
        wordAddr st.rf obj idx := by
      unfold wordAddr; rw [hidx]
    simp only [execBlock, stepInst, haddr]
    cases hload : loadWord st.heap (wordAddr st.rf obj idx) with
    | none => rfl
    | some v =>
      simp only [rfUpdate_other st.rf dst lhs v hlhsNe, rfUpdate_other st.rf dst rhs v hrhsNe,
        Option.some.injEq]
      congr 1
      exact rfUpdate_comm st.rf dst w v (st.rf lhs + st.rf rhs) (Ne.symm hwNe)
  | loadWord w obj' idx' =>
    simp only [instWritesReg, instReadsReg, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hsafe
    rcases hsafe with ⟨⟨hwNe, hnoIdx'⟩, hnoIdx⟩
    simp only [stepInst] at hmid
    cases hload' : loadWord st.heap (wordAddr st.rf obj' idx') with
    | none => rw [hload'] at hmid; cases hmid
    | some v' =>
      have hidx := evalIdx_rfUpdate_unused st.rf w v' idx hnoIdx
      have haddr : wordAddr (rfUpdate st.rf w v') obj idx = wordAddr st.rf obj idx := by
        unfold wordAddr; rw [hidx]
      simp only [execBlock, stepInst, hload', haddr]
      cases hload : loadWord st.heap (wordAddr st.rf obj idx) with
      | none => rfl
      | some v =>
        have hidx' := evalIdx_rfUpdate_unused st.rf dst v idx' hnoIdx'
        have haddr' : wordAddr (rfUpdate st.rf dst v) obj' idx' = wordAddr st.rf obj' idx' := by
          unfold wordAddr; rw [hidx']
        simp only [haddr', hload', Option.some.injEq]
        congr 1
        exact rfUpdate_comm st.rf dst w v v' (Ne.symm hwNe)
  | loadByte w obj' idx' =>
    simp only [instWritesReg, instReadsReg, Bool.and_eq_true, Bool.not_eq_true',
      beq_eq_false_iff_ne] at hsafe
    rcases hsafe with ⟨⟨hwNe, hnoIdx'⟩, hnoIdx⟩
    simp only [stepInst] at hmid
    cases hload' : loadByte st.heap (byteAddr st.rf obj' idx') with
    | none => rw [hload'] at hmid; cases hmid
    | some b' =>
      have hidx := evalIdx_rfUpdate_unused st.rf w b'.toUInt64 idx hnoIdx
      have haddr : wordAddr (rfUpdate st.rf w b'.toUInt64) obj idx =
          wordAddr st.rf obj idx := by
        unfold wordAddr; rw [hidx]
      simp only [execBlock, stepInst, hload', haddr]
      cases hload : loadWord st.heap (wordAddr st.rf obj idx) with
      | none => rfl
      | some v =>
        have hidx' := evalIdx_rfUpdate_unused st.rf dst v idx' hnoIdx'
        have haddr' : byteAddr (rfUpdate st.rf dst v) obj' idx' = byteAddr st.rf obj' idx' := by
          unfold byteAddr; rw [hidx']
        simp only [haddr', hload', Option.some.injEq]
        congr 1
        exact rfUpdate_comm st.rf dst w v b'.toUInt64 (Ne.symm hwNe)
  | storeWord obj' idx' src =>
    simp only [instWritesReg, instReadsReg, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, beq_eq_false_iff_ne] at hsafe
    rcases hsafe with ⟨⟨_, ⟨hnoIdx', hsrcNe⟩⟩, hnoAlias⟩
    simp only [stepInst] at hmid
    cases hs : storeWord st.heap (wordAddr st.rf obj' idx') (st.rf src) with
    | none => rw [hs] at hmid; cases hmid
    | some h' =>
      have hdisj := disjointRange_symm (noAliasWordAddr_sound obj idx obj' idx' st.rf hnoAlias)
      have hinv := loadWord_storeWord_disjoint st.heap h' (wordAddr st.rf obj' idx')
        (wordAddr st.rf obj idx) (st.rf src) hs hdisj
      simp only [execBlock, stepInst, hs, hinv]
      cases hload : loadWord st.heap (wordAddr st.rf obj idx) with
      | none => rfl
      | some v =>
        have hidx' := evalIdx_rfUpdate_unused st.rf dst v idx' hnoIdx'
        have haddr' : wordAddr (rfUpdate st.rf dst v) obj' idx' = wordAddr st.rf obj' idx' := by
          unfold wordAddr; rw [hidx']
        simp [haddr', rfUpdate_other st.rf dst src v hsrcNe, hs]
  | storeByte obj' idx' src =>
    simp only [instWritesReg, instReadsReg, Bool.and_eq_true, Bool.not_eq_true',
      Bool.or_eq_false_iff, beq_eq_false_iff_ne, bne_iff_ne] at hsafe
    rcases hsafe with ⟨⟨_, ⟨hnoIdx', hsrcNe⟩⟩, hneObj⟩
    simp only [stepInst] at hmid
    cases hs : storeByte st.heap (byteAddr st.rf obj' idx') (st.rf src).toUInt8 with
    | none => rw [hs] at hmid; cases hmid
    | some h' =>
      have hne : (byteAddr st.rf obj' idx').obj ≠ (wordAddr st.rf obj idx).obj := Ne.symm hneObj
      have hinv := loadWord_storeByte_disjoint_obj st.heap h' (byteAddr st.rf obj' idx')
        (wordAddr st.rf obj idx) (st.rf src).toUInt8 hs hne
      simp only [execBlock, stepInst, hs, hinv]
      cases hload : loadWord st.heap (wordAddr st.rf obj idx) with
      | none => rfl
      | some v =>
        have hidx' := evalIdx_rfUpdate_unused st.rf dst v idx' hnoIdx'
        have haddr' : byteAddr (rfUpdate st.rf dst v) obj' idx' = byteAddr st.rf obj' idx' := by
          unfold byteAddr; rw [hidx']
        simp [haddr', rfUpdate_other st.rf dst src v hsrcNe, hs]
  | barrier =>
    simp at hsafe

/-- Headline Theorem 2: Cross-Object Word Load Hoisting Over Disjoint-`ObjId` Store. -/
theorem hoistLoadWord_over_disjoint_store_sound
    (dst src : Reg) (obj obj' : ObjId) (idx idx' : IdxExpr) (st stMid : MachState)
    (hneObj : obj ≠ obj')
    (hsrcNe : src ≠ dst)
    (hnoIdx' : idxUsesReg dst idx' = false)
    (hstoreOk : stepInst (.storeWord obj' idx' src) st = some stMid) :
    execBlock [.loadWord dst obj idx, .storeWord obj' idx' src] st =
    execBlock [.storeWord obj' idx' src, .loadWord dst obj idx] st := by
  apply hoistLoadWord_single_sound dst obj idx (.storeWord obj' idx' src) st stMid _ hstoreOk
  simp [safeToHoistWordOverInst, instWritesReg, instReadsReg, noAliasWordAddr,
    hnoIdx', hsrcNe, hneObj]

/-- Cross-Object Byte Load Hoisting Over Disjoint-`ObjId` Word Store. -/
theorem hoistLoadByte_over_disjoint_store_sound
    (dst src : Reg) (obj obj' : ObjId) (idx idx' : IdxExpr) (st stMid : MachState)
    (hneObj : obj ≠ obj')
    (hsrcNe : src ≠ dst)
    (hnoIdx' : idxUsesReg dst idx' = false)
    (hstoreOk : stepInst (.storeWord obj' idx' src) st = some stMid) :
    execBlock [.loadByte dst obj idx, .storeWord obj' idx' src] st =
    execBlock [.storeWord obj' idx' src, .loadByte dst obj idx] st := by
  simp only [stepInst] at hstoreOk
  cases hs : storeWord st.heap (wordAddr st.rf obj' idx') (st.rf src) with
  | none => rw [hs] at hstoreOk; cases hstoreOk
  | some h' =>
    have hne : (wordAddr st.rf obj' idx').obj ≠ (byteAddr st.rf obj idx).obj := Ne.symm hneObj
    have hinv := loadByte_storeWord_disjoint_obj st.heap h' (wordAddr st.rf obj' idx')
      (byteAddr st.rf obj idx) (st.rf src) hs hne
    simp only [execBlock, stepInst, hs, hinv]
    cases hload : loadByte st.heap (byteAddr st.rf obj idx) with
    | none => rfl
    | some b =>
      have hidx' := evalIdx_rfUpdate_unused st.rf dst b.toUInt64 idx' hnoIdx'
      have haddr' : wordAddr (rfUpdate st.rf dst b.toUInt64) obj' idx' =
          wordAddr st.rf obj' idx' := by
        unfold wordAddr; rw [hidx']
      simp [haddr', rfUpdate_other st.rf dst src b.toUInt64 hsrcNe, hs]

/-- Headline Theorem 3: Inductive Cross-Object Load Hoisting Across an Arbitrary
    Intervening Block `mid` of Disjoint-`ObjId` Stores and Independent ALU/Load Ops. -/
theorem hoistLoadWord_over_block_sound (dst : Reg) (obj : ObjId) (idx : IdxExpr)
    (mid : List Inst) (st stMid : MachState)
    (hsafe : safeToHoistWordOverBlock dst obj idx mid = true)
    (hmid : execBlock mid st = some stMid) :
    execBlock (.loadWord dst obj idx :: mid) st =
    execBlock (mid ++ [.loadWord dst obj idx]) st := by
  induction mid generalizing st with
  | nil => rfl
  | cons i is ih =>
    simp only [safeToHoistWordOverBlock, List.all_cons, Bool.and_eq_true] at hsafe
    rcases hsafe with ⟨hsafeI, hsafeIs⟩
    simp only [execBlock] at hmid
    cases hi : stepInst i st with
    | none => rw [hi] at hmid; cases hmid
    | some st1 =>
      rw [hi] at hmid
      have hswap := hoistLoadWord_single_sound dst obj idx i st st1 hsafeI hi
      have hcons : execBlock (.loadWord dst obj idx :: i :: is) st =
          (execBlock [.loadWord dst obj idx, i] st).bind (execBlock is) := by
        simpa [List.cons_append] using execBlock_append [.loadWord dst obj idx, i] is st
      rw [hcons, hswap]
      have hleft : (execBlock [i, .loadWord dst obj idx] st).bind (execBlock is) =
          execBlock (.loadWord dst obj idx :: is) st1 := by
        simp only [execBlock, hi]
        cases stepInst (.loadWord dst obj idx) st1 <;> rfl
      rw [hleft, ih st1 hsafeIs hmid]
      simp only [List.cons_append, execBlock, hi]

/-! ============================================================================
    Part 5: Explicit Fail-Closed Aliasing & Clobber Negative-Control Counterexamples
    ============================================================================ -/

/-- Helper: a single-object heap with `obj 0` allocated of size 64 bytes (8 words), zeroed. -/
def testHeap1 : Heap :=
  fun o => if o = 0 then some { size := 64, readByte := fun _ => 0 } else none

/-- Helper: concrete register file with `r0 = 0` (dynamic index), `r1 = 42`, `r2 = 99`. -/
def testRfAlias : RegFile
  | 0 => 0
  | 1 => 42
  | 2 => 99
  | _ => 0

/-- Concrete initial machine state for same-object aliasing counterexamples. -/
def testStateAlias : MachState :=
  { rf := testRfAlias, heap := testHeap1 }

/-- Counterexample Program 1:
    1. `storeWord 0 (const 0) r1`   (`obj0[0] := 42`)
    2. `storeWord 0 (reg 0)   r2`   (`obj0[r0] := 99`, same object, unproved dynamic index!)
    3. `loadWord  3 0 (const 0)`    (`r3 := obj0[0]`) -/
def aliasProg : List Inst :=
  [ .storeWord 0 (.const 0) 1
  , .storeWord 0 (.reg 0) 2
  , .loadWord 3 0 (.const 0) ]

/-- Unsound STLF transformation that forwards `r1` across the same-object unproved-index store. -/
def unsoundForwardedAliasProg : List Inst :=
  [ .storeWord 0 (.const 0) 1
  , .storeWord 0 (.reg 0) 2
  , .mov 3 1 ]

/-- Negative Control 1: Same-object unproved-index store MUST block STLF.
    At runtime `r0 = 0`, so `aliasProg` observes `r3 = 99`, whereas unsound forwarding
    produces `r3 = 42` (`42 ≠ 99`). -/
theorem neg_same_obj_unproved_index_blocks_forwarding :
    ∃ stOrig stBad,
      execBlock aliasProg testStateAlias = some stOrig ∧
      execBlock unsoundForwardedAliasProg testStateAlias = some stBad ∧
      stOrig.rf 3 = 99 ∧
      stBad.rf 3 = 42 ∧
      stOrig.rf 3 ≠ stBad.rf 3 := by
  have h1 : (execBlock aliasProg testStateAlias).map (fun s => s.rf 3) = some 99 := by
    decide
  have h2 : (execBlock unsoundForwardedAliasProg testStateAlias).map (fun s => s.rf 3) = some 42 := by
    decide
  cases ho : execBlock aliasProg testStateAlias with
  | none => simp [ho] at h1
  | some stOrig =>
    cases hb : execBlock unsoundForwardedAliasProg testStateAlias with
    | none => simp [hb] at h2
    | some stBad =>
      simp only [ho, Option.map_some, Option.some.injEq] at h1
      simp only [hb, Option.map_some, Option.some.injEq] at h2
      refine ⟨stOrig, stBad, rfl, rfl, h1, h2, ?_⟩
      rw [h1, h2]
      decide

/-- Positive Fail-Closed Check: our verified `stlfPass` refuses to forward `aliasProg`
    because `noAliasWordAddr 0 (.const 0) 0 (.reg 0) = false`. -/
theorem neg_stlfPass_blocks_same_obj_unproved_index :
    stlfPass aliasProg = aliasProg := by
  decide

/-- Counterexample Program 2: hoisting `loadWord 3 0 (const 0)` above the same-object
    unproved-index store `storeWord 0 (reg 0) r2`. -/
def aliasHoistOrig : List Inst :=
  [ .storeWord 0 (.reg 0) 2
  , .loadWord 3 0 (.const 0) ]

def aliasHoistBad : List Inst :=
  [ .loadWord 3 0 (.const 0)
  , .storeWord 0 (.reg 0) 2 ]

/-- Negative Control 2: Same-object unproved-index store MUST block load hoisting.
    Original reads `99`; hoisted reads stale `0` (`99 ≠ 0`). -/
theorem neg_same_obj_unproved_index_blocks_hoisting :
    ∃ stOrig stBad,
      execBlock aliasHoistOrig testStateAlias = some stOrig ∧
      execBlock aliasHoistBad testStateAlias = some stBad ∧
      stOrig.rf 3 = 99 ∧
      stBad.rf 3 = 0 ∧
      stOrig.rf 3 ≠ stBad.rf 3 := by
  have h1 : (execBlock aliasHoistOrig testStateAlias).map (fun s => s.rf 3) = some 99 := by
    decide
  have h2 : (execBlock aliasHoistBad testStateAlias).map (fun s => s.rf 3) = some 0 := by
    decide
  cases ho : execBlock aliasHoistOrig testStateAlias with
  | none => simp [ho] at h1
  | some stOrig =>
    cases hb : execBlock aliasHoistBad testStateAlias with
    | none => simp [hb] at h2
    | some stBad =>
      simp only [ho, Option.map_some, Option.some.injEq] at h1
      simp only [hb, Option.map_some, Option.some.injEq] at h2
      refine ⟨stOrig, stBad, rfl, rfl, h1, h2, ?_⟩
      rw [h1, h2]
      decide

/-- Counterexample Program 3: overlapping same-object byte store (`off = 1`) corrupts
    cached 64-bit word at `obj0[0]` (bytes `[0..8)`). -/
def byteOverlapOrig : List Inst :=
  [ .storeWord 0 (.const 0) 1
  , .storeByte 0 (.const 1) 2
  , .loadWord 3 0 (.const 0) ]

def byteOverlapBad : List Inst :=
  [ .storeWord 0 (.const 0) 1
  , .storeByte 0 (.const 1) 2
  , .mov 3 1 ]

/-- Negative Control 3: Overlapping same-object byte store MUST kill word forwarding.
    Original reads `42 + 99 * 256 = 25386`; unsound forwarding reads `42`. -/
theorem neg_overlapping_byte_store_blocks_word_forwarding :
    ∃ stOrig stBad,
      execBlock byteOverlapOrig testStateAlias = some stOrig ∧
      execBlock byteOverlapBad testStateAlias = some stBad ∧
      stOrig.rf 3 = 25386 ∧
      stBad.rf 3 = 42 ∧
      stOrig.rf 3 ≠ stBad.rf 3 := by
  have h1 : (execBlock byteOverlapOrig testStateAlias).map (fun s => s.rf 3) = some 25386 := by
    decide
  have h2 : (execBlock byteOverlapBad testStateAlias).map (fun s => s.rf 3) = some 42 := by
    decide
  cases ho : execBlock byteOverlapOrig testStateAlias with
  | none => simp [ho] at h1
  | some stOrig =>
    cases hb : execBlock byteOverlapBad testStateAlias with
    | none => simp [hb] at h2
    | some stBad =>
      simp only [ho, Option.map_some, Option.some.injEq] at h1
      simp only [hb, Option.map_some, Option.some.injEq] at h2
      refine ⟨stOrig, stBad, rfl, rfl, h1, h2, ?_⟩
      rw [h1, h2]
      decide

/-- Counterexample Program 4: value register `r1` is clobbered between store and load. -/
def valClobberOrig : List Inst :=
  [ .storeWord 0 (.const 0) 1
  , .const 1 777
  , .loadWord 3 0 (.const 0) ]

def valClobberBad : List Inst :=
  [ .storeWord 0 (.const 0) 1
  , .const 1 777
  , .mov 3 1 ]

/-- Negative Control 4: Clobbering the stored value register MUST kill STLF. -/
theorem neg_val_reg_clobber_blocks_forwarding :
    ∃ stOrig stBad,
      execBlock valClobberOrig testStateAlias = some stOrig ∧
      execBlock valClobberBad testStateAlias = some stBad ∧
      stOrig.rf 3 = 42 ∧
      stBad.rf 3 = 777 ∧
      stOrig.rf 3 ≠ stBad.rf 3 := by
  have h1 : (execBlock valClobberOrig testStateAlias).map (fun s => s.rf 3) = some 42 := by
    decide
  have h2 : (execBlock valClobberBad testStateAlias).map (fun s => s.rf 3) = some 777 := by
    decide
  cases ho : execBlock valClobberOrig testStateAlias with
  | none => simp [ho] at h1
  | some stOrig =>
    cases hb : execBlock valClobberBad testStateAlias with
    | none => simp [hb] at h2
    | some stBad =>
      simp only [ho, Option.map_some, Option.some.injEq] at h1
      simp only [hb, Option.map_some, Option.some.injEq] at h2
      refine ⟨stOrig, stBad, rfl, rfl, h1, h2, ?_⟩
      rw [h1, h2]
      decide

/-- Counterexample Program 5: index register `r0` is modified between store and load. -/
def idxClobberOrig : List Inst :=
  [ .storeWord 0 (.reg 0) 1
  , .const 0 1
  , .loadWord 3 0 (.reg 0) ]

def idxClobberBad : List Inst :=
  [ .storeWord 0 (.reg 0) 1
  , .const 0 1
  , .mov 3 1 ]

/-- Negative Control 5: Modifying the dynamic index register MUST kill STLF. -/
theorem neg_idx_reg_clobber_blocks_forwarding :
    ∃ stOrig stBad,
      execBlock idxClobberOrig testStateAlias = some stOrig ∧
      execBlock idxClobberBad testStateAlias = some stBad ∧
      stOrig.rf 3 = 0 ∧
      stBad.rf 3 = 42 ∧
      stOrig.rf 3 ≠ stBad.rf 3 := by
  have h1 : (execBlock idxClobberOrig testStateAlias).map (fun s => s.rf 3) = some 0 := by
    decide
  have h2 : (execBlock idxClobberBad testStateAlias).map (fun s => s.rf 3) = some 42 := by
    decide
  cases ho : execBlock idxClobberOrig testStateAlias with
  | none => simp [ho] at h1
  | some stOrig =>
    cases hb : execBlock idxClobberBad testStateAlias with
    | none => simp [hb] at h2
    | some stBad =>
      simp only [ho, Option.map_some, Option.some.injEq] at h1
      simp only [hb, Option.map_some, Option.some.injEq] at h2
      refine ⟨stOrig, stBad, rfl, rfl, h1, h2, ?_⟩
      rw [h1, h2]
      decide

/-! ============================================================================
    Part 6: Executable Kernel-Checked `decide` Witnesses & Zero-Trust Axiom Audit
    ============================================================================ -/

/-- Witness 1: `stlfPass` forwards a load from `obj0[0]` across an intervening store to
    disjoint `obj1[r0]` (even with an unproved dynamic index on `obj1`!). -/
theorem witness_cross_obj_stlf_forwards :
    stlfPass
      [ .storeWord 0 (.const 0) 1
      , .storeWord 1 (.reg 0) 2
      , .loadWord 3 0 (.const 0) ] =
    [ .storeWord 0 (.const 0) 1
    , .storeWord 1 (.reg 0) 2
    , .mov 3 1 ] := by
  decide

/-- Witness 2: `stlfPass` forwards a load from `obj0[r0]` across a provably disjoint
    affine store `obj0[r0 + 1]`. -/
theorem witness_affine_same_obj_stlf_forwards :
    stlfPass
      [ .storeWord 0 (.reg 0) 1
      , .storeWord 0 (.regAdd 0 1) 2
      , .loadWord 3 0 (.reg 0) ] =
    [ .storeWord 0 (.reg 0) 1
    , .storeWord 0 (.regAdd 0 1) 2
    , .mov 3 1 ] := by
  decide

/-- Witness 3: `safeToHoistWordOverBlock` approves hoisting `loadWord 3 0 (.const 0)`
    across multiple disjoint-`ObjId` stores (`obj1`, `obj2`) and independent ALU ops. -/
theorem witness_cross_obj_hoist_approved :
    safeToHoistWordOverBlock 3 0 (.const 0)
      [ .storeWord 1 (.reg 0) 2
      , .storeByte 2 (.const 5) 1
      , .add 4 1 2 ] = true := by
  decide

/-- Witness 4: `safeToHoistWordOverBlock` rejects hoisting across a same-object
    unproved-index store. -/
theorem witness_same_obj_hoist_rejected :
    safeToHoistWordOverBlock 3 0 (.const 0)
      [ .storeWord 0 (.reg 0) 2 ] = false := by
  decide

/--
info: 'ZedVerify.StlfForwardingSound.decodeWord_encodeWord' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.decodeWord_encodeWord

/--
info: 'ZedVerify.StlfForwardingSound.loadWord_storeWord_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.loadWord_storeWord_same

/--
info: 'ZedVerify.StlfForwardingSound.loadWord_storeWord_disjoint_obj' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.loadWord_storeWord_disjoint_obj

/--
info: 'ZedVerify.StlfForwardingSound.stlf_storeWord_loadWord_same' depends on axioms: [propext, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.stlf_storeWord_loadWord_same

/--
info: 'ZedVerify.StlfForwardingSound.stlfPass_sound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.stlfPass_sound

/--
info: 'ZedVerify.StlfForwardingSound.hoistLoadWord_over_disjoint_store_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.hoistLoadWord_over_disjoint_store_sound

/--
info: 'ZedVerify.StlfForwardingSound.hoistLoadWord_over_block_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.hoistLoadWord_over_block_sound

/--
info: 'ZedVerify.StlfForwardingSound.neg_same_obj_unproved_index_blocks_forwarding' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.neg_same_obj_unproved_index_blocks_forwarding

/--
info: 'ZedVerify.StlfForwardingSound.neg_same_obj_unproved_index_blocks_hoisting' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.neg_same_obj_unproved_index_blocks_hoisting

/--
info: 'ZedVerify.StlfForwardingSound.neg_overlapping_byte_store_blocks_word_forwarding' depends on axioms: [propext]
-/
#guard_msgs in
#print axioms ZedVerify.StlfForwardingSound.neg_overlapping_byte_store_blocks_word_forwarding

end ZedVerify.StlfForwardingSound
