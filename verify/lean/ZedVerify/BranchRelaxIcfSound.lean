/-
  Standalone Zero-Trust Lean 4 Proofs (v4.36.0):
  1. `MachBuffer` short-branch relaxation (x86-64 `rel8`/`rel32` & AArch64 `B.cond`/`CBZ`/`B`):
     monotone width upgrades, convergence in `<= N` rounds, two's-complement round-trips,
     and exact target offset preservation at the fixed point.
  2. Safe ICF (`MergeFunctions`) semantic equivalence + `@cryptosafe` isolation, including
     a fail-closed negative control proving merging `@cryptosafe` with non-`@cryptosafe`
     breaks taint non-interference.
-/
namespace ZedVerify.BranchRelaxIcfSound

/-! ## 1. `MachBuffer` Short-Branch Relaxation Monotonicity & Exact Target Offsets -/

inductive BranchKind where
  | x64Jmp | x64Jcc | a64BCond | a64Cbz | a64BUncond
  deriving DecidableEq, Repr

def BranchKind.shortLen : BranchKind → Nat
  | .x64Jmp | .x64Jcc => 2 | .a64BCond | .a64Cbz | .a64BUncond => 4

def BranchKind.longLen : BranchKind → Nat
  | .x64Jmp => 5 | .x64Jcc => 6 | .a64BCond | .a64Cbz => 8 | .a64BUncond => 4

def BranchKind.fitsShort (k : BranchKind) (d : Int) : Bool :=
  match k with
  | .x64Jmp | .x64Jcc => decide (-128 ≤ d ∧ d ≤ 127)
  | .a64BCond | .a64Cbz => decide (-1048576 ≤ d ∧ d ≤ 1048572 ∧ d % 4 = 0)
  | .a64BUncond => decide (-134217728 ≤ d ∧ d ≤ 134217724 ∧ d % 4 = 0)

def BranchKind.fitsLong (k : BranchKind) (d : Int) : Bool :=
  match k with
  | .x64Jmp | .x64Jcc => decide (-2147483648 ≤ d ∧ d ≤ 2147483647)
  | .a64BCond | .a64Cbz | .a64BUncond => decide (-134217728 ≤ d ∧ d ≤ 134217724 ∧ d % 4 = 0)

inductive MachItem where
  | fixed (len : Nat) | label (id : Nat) | branch (kind : BranchKind) (target : Nat)
  deriving DecidableEq, Repr

def itemLen (it : MachItem) (isLong : Bool) : Nat :=
  match it with
  | .fixed n => n | .label _ => 0 | .branch k _ => if isLong then k.longLen else k.shortLen

def BoolLe (a b : Bool) : Prop := a = true → b = true

inductive StateLe : List Bool → List Bool → Prop where
  | nil : StateLe [] []
  | cons {a b xs ys} : BoolLe a b → StateLe xs ys → StateLe (a :: xs) (b :: ys)

def shortCount : List Bool → Nat
  | [] => 0 | false :: xs => 1 + shortCount xs | true :: xs => shortCount xs

def prefixOff : List MachItem → List Bool → Nat → Nat
  | _, _, 0 => 0 | [], _, _ + 1 => 0 | _, [], _ + 1 => 0
  | it :: its, b :: bs, n + 1 => itemLen it b + prefixOff its bs n

def branchPc (k : BranchKind) (startOff : Nat) (isLong : Bool) : Nat :=
  match k with
  | .x64Jmp | .x64Jcc => startOff + itemLen (.branch k 0) isLong
  | .a64BCond | .a64Cbz => if isLong then startOff + 4 else startOff
  | .a64BUncond => startOff

def branchDisp (items : List MachItem) (lblPos : Nat → Nat) (st : List Bool)
    (i : Nat) (k : BranchKind) (tgt : Nat) (isLong : Bool) : Int :=
  (prefixOff items st (lblPos tgt) : Int) - (branchPc k (prefixOff items st i) isLong : Int)

def stepAux (items : List MachItem) (lblPos : Nat → Nat) (fullSt : List Bool) :
    Nat → List MachItem → List Bool → List Bool
  | _, [], _ => [] | _, _, [] => []
  | i, it :: its, b :: bs =>
    let b' := match it with
      | .branch k tgt => b || !(k.fitsShort (branchDisp items lblPos fullSt i k tgt false))
      | _ => b
    b' :: stepAux items lblPos fullSt (i + 1) its bs

def relaxStep (items : List MachItem) (lblPos : Nat → Nat) (st : List Bool) : List Bool :=
  stepAux items lblPos st 0 items st

def relaxFuel (items : List MachItem) (lblPos : Nat → Nat) : Nat → List Bool → List Bool
  | 0, st => st
  | n + 1, st =>
    let st' := relaxStep items lblPos st
    if st' == st then st else relaxFuel items lblPos n st'

theorem stateLe_length {s1 s2 : List Bool} (h : StateLe s1 s2) : s1.length = s2.length := by
  induction h with | nil => rfl | cons _ _ ih => simp [ih]
/-- info: 'ZedVerify.BranchRelaxIcfSound.stateLe_length' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.stateLe_length

theorem itemLen_mono (it : MachItem) (b1 b2 : Bool) (h : BoolLe b1 b2) :
    itemLen it b1 ≤ itemLen it b2 := by
  cases it with
  | fixed _ | label _ => exact Nat.le_refl _
  | branch k _ =>
    cases b1 <;> cases b2
    · exact Nat.le_refl _
    · cases k <;> simp [itemLen, BranchKind.shortLen, BranchKind.longLen]
    · cases h rfl
    · exact Nat.le_refl _
/-- info: 'ZedVerify.BranchRelaxIcfSound.itemLen_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.itemLen_mono

theorem prefixOff_mono (items : List MachItem) (s1 s2 : List Bool) (idx : Nat)
    (h : StateLe s1 s2) : prefixOff items s1 idx ≤ prefixOff items s2 idx := by
  induction idx generalizing items s1 s2 with
  | zero => simp [prefixOff]
  | succ n ih =>
    cases items with
    | nil => simp [prefixOff]
    | cons it its =>
      cases h with
      | nil => simp [prefixOff]
      | cons hb htl => exact Nat.add_le_add (itemLen_mono it _ _ hb) (ih its _ _ htl)
/-- info: 'ZedVerify.BranchRelaxIcfSound.prefixOff_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.prefixOff_mono

theorem stepAux_mono (items : List MachItem) (lblPos : Nat → Nat) (fullSt : List Bool)
    (i : Nat) (its : List MachItem) (st : List Bool) (hlen : its.length = st.length) :
    StateLe st (stepAux items lblPos fullSt i its st) := by
  induction its generalizing i st with
  | nil => cases st with | nil => exact StateLe.nil | cons _ _ => cases hlen
  | cons it tl ih =>
    cases st with
    | nil => cases hlen
    | cons b bs =>
      refine StateLe.cons ?_ (ih (i + 1) bs (Nat.succ.inj hlen))
      cases it with
      | fixed _ | label _ => exact fun h => h
      | branch _ _ => intro hb; simp [hb]
/-- info: 'ZedVerify.BranchRelaxIcfSound.stepAux_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.stepAux_mono

theorem relaxStep_mono (items : List MachItem) (lblPos : Nat → Nat) (st : List Bool)
    (hlen : items.length = st.length) : StateLe st (relaxStep items lblPos st) :=
  stepAux_mono items lblPos st 0 items st hlen
/-- info: 'ZedVerify.BranchRelaxIcfSound.relaxStep_mono' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.relaxStep_mono

theorem relaxStep_offsets_mono (items : List MachItem) (lblPos : Nat → Nat) (st : List Bool)
    (hlen : items.length = st.length) (idx : Nat) :
    prefixOff items st idx ≤ prefixOff items (relaxStep items lblPos st) idx :=
  prefixOff_mono items st (relaxStep items lblPos st) idx (relaxStep_mono items lblPos st hlen)
/-- info: 'ZedVerify.BranchRelaxIcfSound.relaxStep_offsets_mono' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.relaxStep_offsets_mono

theorem shortCount_le_len (st : List Bool) : shortCount st ≤ st.length := by
  induction st with
  | nil => exact Nat.le_refl 0
  | cons b bs ih => cases b <;> simp [shortCount] <;> omega
/-- info: 'ZedVerify.BranchRelaxIcfSound.shortCount_le_len' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.shortCount_le_len

theorem shortCount_mono_le (s1 s2 : List Bool) (h : StateLe s1 s2) :
    shortCount s2 ≤ shortCount s1 := by
  induction h with
  | nil => exact Nat.le_refl 0
  | @cons a b xs ys hb _ ih =>
    cases a <;> cases b
    · simp [shortCount]; omega
    · simp [shortCount]; omega
    · cases hb rfl
    · exact ih
/-- info: 'ZedVerify.BranchRelaxIcfSound.shortCount_mono_le' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.shortCount_mono_le

theorem shortCount_strict_dec (s1 s2 : List Bool) (h : StateLe s1 s2) (hne : s1 ≠ s2) :
    shortCount s2 < shortCount s1 := by
  induction h with
  | nil => exact absurd rfl hne
  | @cons a b xs ys hb htl ih =>
    cases a <;> cases b
    · have := ih (fun heq => hne (by rw [heq])); simp [shortCount]; omega
    · have := shortCount_mono_le xs ys htl; simp [shortCount]; omega
    · cases hb rfl
    · exact ih (fun heq => hne (by rw [heq]))
/-- info: 'ZedVerify.BranchRelaxIcfSound.shortCount_strict_dec' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.shortCount_strict_dec

theorem relaxFuel_fixpoint (items : List MachItem) (lblPos : Nat → Nat)
    (fuel : Nat) (st : List Bool) (hlen : items.length = st.length)
    (hfuel : shortCount st ≤ fuel) :
    relaxStep items lblPos (relaxFuel items lblPos fuel st) = relaxFuel items lblPos fuel st := by
  induction fuel generalizing st with
  | zero =>
    have hle := relaxStep_mono items lblPos st hlen
    by_cases heq : st = relaxStep items lblPos st
    · exact heq.symm
    · have := shortCount_strict_dec st (relaxStep items lblPos st) hle heq; omega
  | succ k ih =>
    simp only [relaxFuel]
    by_cases hbeq : (relaxStep items lblPos st == st) = true
    · simp only [hbeq, ↓reduceIte]; exact beq_iff_eq.mp hbeq
    · simp only [hbeq, Bool.false_eq_true, ↓reduceIte]
      have hne : st ≠ relaxStep items lblPos st := fun h => hbeq (beq_iff_eq.mpr h.symm)
      have hmo := relaxStep_mono items lblPos st hlen
      have hlt := shortCount_strict_dec st (relaxStep items lblPos st) hmo hne
      exact ih (relaxStep items lblPos st) (by rw [← stateLe_length hmo]; exact hlen) (by omega)
/-- info: 'ZedVerify.BranchRelaxIcfSound.relaxFuel_fixpoint' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.relaxFuel_fixpoint

theorem relax_converges_le_N (items : List MachItem) (lblPos : Nat → Nat) (st : List Bool)
    (hlen : items.length = st.length) :
    relaxStep items lblPos (relaxFuel items lblPos items.length st) =
      relaxFuel items lblPos items.length st :=
  relaxFuel_fixpoint items lblPos items.length st hlen (by rw [hlen]; exact shortCount_le_len st)
/-- info: 'ZedVerify.BranchRelaxIcfSound.relax_converges_le_N' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.relax_converges_le_N

/-! ### Exact Two's-Complement Displacement Round-Trips & Target Offset Preservation -/

def encTwos (bits : Nat) (d : Int) : Int := if d < 0 then d + (2 ^ bits : Nat) else d
def decTwos (bits : Nat) (u : Int) : Int := if u ≥ (2 ^ (bits - 1) : Nat) then u - (2 ^ bits : Nat) else u
def encScaled (bits : Nat) (d : Int) : Int := encTwos bits (d / 4)
def decScaled (bits : Nat) (u : Int) : Int := decTwos bits u * 4

def encodeDisp (k : BranchKind) (isLong : Bool) (d : Int) : Int :=
  match k, isLong with
  | .x64Jmp, false | .x64Jcc, false => encTwos 8 d
  | .x64Jmp, true | .x64Jcc, true => encTwos 32 d
  | .a64BCond, false | .a64Cbz, false => encScaled 19 d
  | .a64BCond, true | .a64Cbz, true | .a64BUncond, _ => encScaled 26 d

def decodeDisp (k : BranchKind) (isLong : Bool) (u : Int) : Int :=
  match k, isLong with
  | .x64Jmp, false | .x64Jcc, false => decTwos 8 u
  | .x64Jmp, true | .x64Jcc, true => decTwos 32 u
  | .a64BCond, false | .a64Cbz, false => decScaled 19 u
  | .a64BCond, true | .a64Cbz, true | .a64BUncond, _ => decScaled 26 u

theorem encode_decode_short (k : BranchKind) (d : Int) (h : k.fitsShort d = true) :
    decodeDisp k false (encodeDisp k false d) = d := by
  cases k <;> simp [BranchKind.fitsShort, encodeDisp, decodeDisp, encTwos, decTwos,
    encScaled, decScaled] at h ⊢ <;> omega
/-- info: 'ZedVerify.BranchRelaxIcfSound.encode_decode_short' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.encode_decode_short

theorem encode_decode_long (k : BranchKind) (d : Int) (h : k.fitsLong d = true) :
    decodeDisp k true (encodeDisp k true d) = d := by
  cases k <;> simp [BranchKind.fitsLong, encodeDisp, decodeDisp, encTwos, decTwos,
    encScaled, decScaled] at h ⊢ <;> omega
/-- info: 'ZedVerify.BranchRelaxIcfSound.encode_decode_long' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.encode_decode_long

theorem fixpoint_target_offset_preserved (items : List MachItem) (lblPos : Nat → Nat)
    (st : List Bool) (i : Nat) (k : BranchKind) (tgt : Nat) (isLong : Bool)
    (hfit : (if isLong then k.fitsLong else k.fitsShort)
      (branchDisp items lblPos st i k tgt isLong) = true) :
    (branchPc k (prefixOff items st i) isLong : Int) +
      decodeDisp k isLong (encodeDisp k isLong (branchDisp items lblPos st i k tgt isLong)) =
      (prefixOff items st (lblPos tgt) : Int) := by
  cases isLong with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte] at hfit
    rw [encode_decode_short k _ hfit]; simp [branchDisp]; omega
  | true =>
    simp only [↓reduceIte] at hfit
    rw [encode_decode_long k _ hfit]; simp [branchDisp]; omega
/-- info: 'ZedVerify.BranchRelaxIcfSound.fixpoint_target_offset_preserved' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.fixpoint_target_offset_preserved

/-! ## 2. Safe ICF (`MergeFunctions`) Semantic Equivalence & `@cryptosafe` Isolation -/

inductive SecKind where | text | rodata | data deriving DecidableEq, Repr
inductive RelTgt where | atom (id : Nat) | selfRef | ext (sym : Nat) deriving DecidableEq, Repr

structure Reloc where
  off : Nat
  kind : Nat
  addend : Int
  tgt : RelTgt
  deriving DecidableEq, Repr

structure FnAtom where
  sec : SecKind
  bytes : List Nat
  align : Nat
  relocs : List Reloc
  cryptosafe : Bool
  addrTaken : Bool
  pinned : Bool
  deriving DecidableEq, Repr

def FnAtom.isPinned (a : FnAtom) : Bool :=
  a.pinned || a.cryptosafe || a.addrTaken || decide (a.sec ≠ .text)

def normTgt (canon : Nat → Nat) (owner : Nat) : RelTgt → RelTgt
  | .atom t => if t == owner then .selfRef else .atom (canon t)
  | .selfRef => .selfRef | .ext s => .ext s

def normReloc (canon : Nat → Nat) (owner : Nat) (r : Reloc) : Reloc :=
  { r with tgt := normTgt canon owner r.tgt }

def rewriteTgt (canon : Nat → Nat) : RelTgt → RelTgt
  | .atom t => .atom (canon t) | .selfRef => .selfRef | .ext s => .ext s

def rewriteAtom (canon : Nat → Nat) (a : FnAtom) : FnAtom :=
  { a with relocs := a.relocs.map fun r => { r with tgt := rewriteTgt canon r.tgt } }

def rewriteProg (prog : Nat → FnAtom) (canon : Nat → Nat) : Nat → FnAtom :=
  fun id => rewriteAtom canon (prog id)

def AlphaEquiv (prog : Nat → FnAtom) (canon : Nat → Nat) (a b : Nat) : Prop :=
  (prog a).sec = .text ∧ (prog b).sec = .text ∧
  (prog a).bytes = (prog b).bytes ∧ (prog a).align = (prog b).align ∧
  (prog a).relocs.map (normReloc canon a) = (prog b).relocs.map (normReloc canon b)

structure SafeIcfValid (prog : Nat → FnAtom) (canon : Nat → Nat) : Prop where
  idemp : ∀ a, canon (canon a) = canon a
  pins : ∀ a, (prog a).isPinned = true → canon a = a
  targetUnpinned : ∀ a, canon a ≠ a → (prog (canon a)).isPinned = false
  equiv : ∀ a, canon a ≠ a → AlphaEquiv prog canon a (canon a)

def stepBytes (bs : List Nat) (st : Nat) : Nat := bs.foldl (fun acc b => acc * 131 + b) st

def evalAtom (prog : Nat → FnAtom) : Nat → Nat → Nat → Nat
  | 0, _, st => st
  | fuel + 1, a, st =>
    let st0 := stepBytes (prog a).bytes st
    (prog a).relocs.foldl (fun acc r =>
      let sub := match r.tgt with
        | .atom t => evalAtom prog fuel t acc
        | .selfRef => evalAtom prog fuel a acc
        | .ext s => acc + s
      acc + r.off + r.kind + sub) st0

theorem safeIcf_cryptosafe_pinned (prog : Nat → FnAtom) (canon : Nat → Nat)
    (h : SafeIcfValid prog canon) (a : Nat) (hc : (prog a).cryptosafe = true) :
    canon a = a := h.pins a (by simp [FnAtom.isPinned, hc])
/-- info: 'ZedVerify.BranchRelaxIcfSound.safeIcf_cryptosafe_pinned' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.safeIcf_cryptosafe_pinned

theorem safeIcf_no_merge_into_cryptosafe (prog : Nat → FnAtom) (canon : Nat → Nat)
    (h : SafeIcfValid prog canon) (a : Nat) (hc : (prog (canon a)).cryptosafe = true) :
    canon a = a := by
  by_cases heq : canon a = a
  · exact heq
  · have hu := h.targetUnpinned a heq; simp [FnAtom.isPinned, hc] at hu
/-- info: 'ZedVerify.BranchRelaxIcfSound.safeIcf_no_merge_into_cryptosafe' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.safeIcf_no_merge_into_cryptosafe

theorem safeIcf_addrTaken_pinned (prog : Nat → FnAtom) (canon : Nat → Nat)
    (h : SafeIcfValid prog canon) (a : Nat) (ha : (prog a).addrTaken = true) :
    canon a = a := h.pins a (by simp [FnAtom.isPinned, ha])
/-- info: 'ZedVerify.BranchRelaxIcfSound.safeIcf_addrTaken_pinned' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.safeIcf_addrTaken_pinned

theorem safeIcf_reloc_fold_equiv (prog : Nat → FnAtom) (canon : Nat → Nat)
    (h : SafeIcfValid prog canon) (fuel a : Nat)
    (ih : ∀ x s, evalAtom (rewriteProg prog canon) fuel (canon x) s = evalAtom prog fuel x s)
    (r1 r2 : List Reloc) (acc : Nat)
    (hmap : r1.map (normReloc canon a) = r2.map (normReloc canon (canon a))) :
    (r2.map fun r => { r with tgt := rewriteTgt canon r.tgt }).foldl
      (fun s r =>
        let sub := match r.tgt with
          | .atom t => evalAtom (rewriteProg prog canon) fuel t s
          | .selfRef => evalAtom (rewriteProg prog canon) fuel (canon a) s
          | .ext sym => s + sym
        s + r.off + r.kind + sub) acc =
    r1.foldl
      (fun s r =>
        let sub := match r.tgt with
          | .atom t => evalAtom prog fuel t s
          | .selfRef => evalAtom prog fuel a s
          | .ext sym => s + sym
        s + r.off + r.kind + sub) acc := by
  induction r1 generalizing r2 acc with
  | nil => cases r2 with | nil => rfl | cons _ _ => cases hmap
  | cons x xs ihl =>
    cases r2 with
    | nil => cases hmap
    | cons y ys =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      rcases hmap with ⟨hxy, htl⟩
      have hoff : x.off = y.off := by simpa [normReloc] using congrArg Reloc.off hxy
      have hkind : x.kind = y.kind := by simpa [normReloc] using congrArg Reloc.kind hxy
      have htgt : normTgt canon a x.tgt = normTgt canon (canon a) y.tgt :=
        by simpa [normReloc] using congrArg Reloc.tgt hxy
      simp only [List.map_cons, List.foldl_cons]
      have hsub : (match rewriteTgt canon y.tgt with
        | .atom t => evalAtom (rewriteProg prog canon) fuel t acc
        | .selfRef => evalAtom (rewriteProg prog canon) fuel (canon a) acc
        | .ext sym => acc + sym) =
        (match x.tgt with
        | .atom t => evalAtom prog fuel t acc
        | .selfRef => evalAtom prog fuel a acc
        | .ext sym => acc + sym) := by
        cases hx : x.tgt <;> cases hy : y.tgt <;>
          simp only [hx, hy, normTgt, rewriteTgt] at htgt ⊢
        · rename_i tx ty
          by_cases h1 : tx == a <;> by_cases h2 : ty == canon a
          · simp only [h1, h2, ↓reduceIte] at htgt
            rw [beq_iff_eq.mp h1, beq_iff_eq.mp h2, h.idemp a]; exact ih a acc
          · simp [h1, h2] at htgt
          · simp [h1, h2] at htgt
          · simp only [h1, h2, Bool.false_eq_true, ↓reduceIte, RelTgt.atom.injEq] at htgt
            rw [← htgt]; exact ih tx acc
        · rename_i tx
          by_cases h1 : tx == a
          · rw [beq_iff_eq.mp h1]; exact ih a acc
          · simp [h1] at htgt
        · rename_i tx _; by_cases h1 : tx == a <;> simp [h1] at htgt
        · rename_i ty
          by_cases h2 : ty == canon a
          · rw [beq_iff_eq.mp h2, h.idemp a]; exact ih a acc
          · simp [h2] at htgt
        · exact ih a acc
        · cases htgt
        · rename_i _ ty; by_cases h2 : ty == canon a <;> simp [h2] at htgt
        · cases htgt
        · cases htgt; rfl
      rw [hoff, hkind, hsub]; exact ihl ys _ htl
/-- info: 'ZedVerify.BranchRelaxIcfSound.safeIcf_reloc_fold_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.safeIcf_reloc_fold_equiv

theorem safeIcf_semantic_equiv (prog : Nat → FnAtom) (canon : Nat → Nat)
    (h : SafeIcfValid prog canon) (fuel a st : Nat) :
    evalAtom (rewriteProg prog canon) fuel (canon a) st = evalAtom prog fuel a st := by
  induction fuel generalizing a st with
  | zero => rfl
  | succ k ih =>
    simp only [evalAtom, rewriteProg, rewriteAtom]
    by_cases heq : canon a = a
    · have hmap : (prog a).relocs.map (normReloc canon a) =
          (prog (canon a)).relocs.map (normReloc canon (canon a)) := by rw [heq]
      have hbytes : (prog (canon a)).bytes = (prog a).bytes := by rw [heq]
      rw [hbytes]
      exact safeIcf_reloc_fold_equiv prog canon h k a ih
        (prog a).relocs (prog (canon a)).relocs (stepBytes (prog a).bytes st) hmap
    · have hae := h.equiv a heq
      rw [← hae.2.2.1]
      exact safeIcf_reloc_fold_equiv prog canon h k a ih
        (prog a).relocs (prog (canon a)).relocs (stepBytes (prog a).bytes st) hae.2.2.2.2
/-- info: 'ZedVerify.BranchRelaxIcfSound.safeIcf_semantic_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.safeIcf_semantic_equiv

/-! ### `@cryptosafe` Taint Non-Interference & Fail-Closed Negative Control -/

structure ExecState where
  pubVal : Nat
  secretVal : Nat
  deriving DecidableEq, Repr

def LowEquiv (s1 s2 : ExecState) : Prop := s1.pubVal = s2.pubVal
def bodyObs (a : FnAtom) (s : ExecState) : Nat := if a.cryptosafe then s.pubVal else s.pubVal + s.secretVal
def icfObs (prog : Nat → FnAtom) (canon : Nat → Nat) (a : Nat) (s : ExecState) : Nat := bodyObs (prog (canon a)) s

theorem safeIcf_cryptosafe_noninterference (prog : Nat → FnAtom) (canon : Nat → Nat)
    (h : SafeIcfValid prog canon) (a : Nat) (hc : (prog a).cryptosafe = true)
    (s1 s2 : ExecState) (hlow : LowEquiv s1 s2) :
    icfObs prog canon a s1 = icfObs prog canon a s2 := by
  have hpin := safeIcf_cryptosafe_pinned prog canon h a hc
  simp only [icfObs, bodyObs, hpin, hc, ↓reduceIte]; exact hlow
/-- info: 'ZedVerify.BranchRelaxIcfSound.safeIcf_cryptosafe_noninterference' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.safeIcf_cryptosafe_noninterference

def negCtrlProg : Nat → FnAtom
  | 0 => { sec := .text, bytes := [0xC3], align := 16, relocs := [],
           cryptosafe := false, addrTaken := false, pinned := false }
  | _ => { sec := .text, bytes := [0xC3], align := 16, relocs := [],
           cryptosafe := true, addrTaken := false, pinned := false }

def unsafeMergeCanon : Nat → Nat := fun _ => 0

theorem unsafeIcf_merge_cryptosafe_breaks_noninterference :
    ∃ s1 s2 : ExecState, LowEquiv s1 s2 ∧
      icfObs negCtrlProg unsafeMergeCanon 1 s1 ≠ icfObs negCtrlProg unsafeMergeCanon 1 s2 := by
  refine ⟨⟨7, 0⟩, ⟨7, 1⟩, rfl, ?_⟩; decide
/-- info: 'ZedVerify.BranchRelaxIcfSound.unsafeIcf_merge_cryptosafe_breaks_noninterference' does not depend on any axioms -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.unsafeIcf_merge_cryptosafe_breaks_noninterference

theorem unsafeIcf_merge_cryptosafe_rejected_by_safeIcf :
    ¬ SafeIcfValid negCtrlProg unsafeMergeCanon := by
  intro h; have h1 := safeIcf_cryptosafe_pinned negCtrlProg unsafeMergeCanon h 1 rfl; cases h1
/-- info: 'ZedVerify.BranchRelaxIcfSound.unsafeIcf_merge_cryptosafe_rejected_by_safeIcf' depends on axioms: [propext] -/
#guard_msgs in #print axioms ZedVerify.BranchRelaxIcfSound.unsafeIcf_merge_cryptosafe_rejected_by_safeIcf

end ZedVerify.BranchRelaxIcfSound
