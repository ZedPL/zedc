/-!
# Loop-Backedge Parameterized Alignment & Multi-Byte NOP Sled Soundness
Standalone zero-trust Lean 4 formalization (zero `import`, zero `sorry`, zero `admit`,
zero `axiom`, zero `native_decide`, zero `unsafe`, zero `partial`, zero `#eval`) modeling
`zed/selfhost/stage1_driver/ir_opt_v9_block_layout_helpers.zed` (`target_loop_align_bytes`)
and `zed/backend/x64_full/loop_align.zed` (`emit_nop_pad`, `align_loop_header_bytes`):
1. Parameterized alignment policy (`0`/`1` = unaligned cold/WASM, `16` = depth-1 x64 / arm64,
   `32` = hot/nested x64) with optional `maxPad` budget.
2. Canonical multi-byte NOP sleds (`1..=9` bytes per NOP, `MAX_SINGLE_NOP = 9`) with exact
   instruction count `ceil(pad / 9) = (pad + 8) / 9` and exact byte length `pad`.
3. Alignment soundness (`backedge_header_aligned`), unaligned preservation
   (`unaligned_header_no_pad`), branch-target relocation invariants, bidirectional CFG
   reachability (`cfgReach_iff`), and zero growth on acyclic/non-backedge spans.
4. Concrete witnesses: depth-1 header at offset 16 mod 32 stays at 16 under `align = 16`,
   31-byte pad emits 4 NOPs (`[9, 9, 9, 4]`), and cold header emits 0 NOPs.
-/
namespace W106LoopBackedgeAlignSound

/-! ## 1. Instructions, Byte Lengths & Relocation -/
inductive Instr where
  | nop (len : Nat) | alu (dst delta len : Nat) | jmp (tgt len : Nat)
  | brz (reg tgt len : Nat) | halt (len : Nat)
  deriving DecidableEq
def Instr.byteLen : Instr → Nat
  | .nop l | .alu _ _ l | .jmp _ l | .brz _ _ l | .halt l => l
def Instr.branchTarget? : Instr → Option Nat
  | .jmp t _ | .brz _ t _ => some t
  | _ => none
def Instr.remapTarget (f : Nat → Nat) : Instr → Instr
  | .jmp t l => .jmp (f t) l | .brz r t l => .brz r (f t) l | ins => ins
theorem Instr.byteLen_remapTarget (f : Nat → Nat) (ins : Instr) :
    (ins.remapTarget f).byteLen = ins.byteLen := by cases ins <;> rfl
theorem Instr.branchTarget_remapTarget (f : Nat → Nat) (ins : Instr) :
    (ins.remapTarget f).branchTarget? = ins.branchTarget?.map f := by cases ins <;> rfl
abbrev Program := List Instr
def progByteLen : Program → Nat
  | []      => 0
  | i :: is => i.byteLen + progByteLen is
theorem progByteLen_append (a b : Program) : progByteLen (a ++ b) = progByteLen a + progByteLen b := by
  induction a with | nil => simp [progByteLen] | cons _ _ ih => simp [progByteLen, ih, Nat.add_assoc]
theorem progByteLen_replicate (n : Nat) (ins : Instr) :
    progByteLen (List.replicate n ins) = n * ins.byteLen := by
  induction n with | zero => simp [progByteLen] | succ k ih => simp [List.replicate_succ, progByteLen, ih, Nat.succ_mul, Nat.add_comm]
private theorem lt_len_of_getElem?_some {α : Type} {xs : List α} {k : Nat} {v : α}
    (h : xs[k]? = some v) : k < xs.length := by
  by_cases hk : k < xs.length
  · exact hk
  · rw [List.getElem?_eq_none (Nat.le_of_not_lt hk)] at h; cases h

/-! ## 2. True Loop Backedge Header Predicate (`target PC < branch PC`) -/
def isBackedgeAt (ins : Instr) (branchPc hdr : Nat) : Bool :=
  match ins.branchTarget? with
  | some t => decide (t = hdr ∧ hdr < branchPc)
  | none   => false
def scanBackedge (hdr : Nat) : Nat → List Instr → Bool
  | _, []        => false
  | b, ins :: rs => isBackedgeAt ins b hdr || scanBackedge hdr (b + 1) rs
def hasBackedgeTo (p : Program) (hdr : Nat) : Bool := scanBackedge hdr 0 p
def isBackedgeHeader (p : Program) (hdr : Nat) : Prop :=
  ∃ b ins, p[b]? = some ins ∧ ins.branchTarget? = some hdr ∧ hdr < b
private theorem scanBackedge_eq_true_iff (hdr : Nat) : ∀ (base : Nat) (xs : List Instr),
      scanBackedge hdr base xs = true ↔
        ∃ j ins, xs[j]? = some ins ∧ ins.branchTarget? = some hdr ∧ hdr < base + j
  | _, [] => by simp [scanBackedge]
  | base, x :: xs => by
    simp only [scanBackedge, Bool.or_eq_true]
    rw [scanBackedge_eq_true_iff hdr (base + 1) xs]
    constructor
    · intro h; cases h with
      | inl hx =>
        cases ht : x.branchTarget? with
        | none => simp [isBackedgeAt, ht] at hx
        | some t =>
          simp only [isBackedgeAt, ht, decide_eq_true_eq] at hx
          exact ⟨0, x, rfl, by rw [ht, hx.1], by omega⟩
      | inr hxs => rcases hxs with ⟨j, ins, hget, ht, hlt⟩; exact ⟨j + 1, ins, hget, ht, by omega⟩
    · intro h; rcases h with ⟨j, ins, hget, ht, hlt⟩
      cases j with
      | zero =>
        left; simp only [List.getElem?_cons_zero, Option.some.injEq] at hget; subst hget
        simp only [isBackedgeAt, ht, decide_eq_true_eq]; exact ⟨trivial, by omega⟩
      | succ j' => right; exact ⟨j', ins, hget, ht, by omega⟩
theorem hasBackedgeTo_eq_true_iff (p : Program) (hdr : Nat) :
    hasBackedgeTo p hdr = true ↔ isBackedgeHeader p hdr := by
  unfold hasBackedgeTo isBackedgeHeader; rw [scanBackedge_eq_true_iff]; simp only [Nat.zero_add]
theorem hasBackedgeTo_eq_false_iff (p : Program) (hdr : Nat) :
    hasBackedgeTo p hdr = false ↔ ¬ isBackedgeHeader p hdr := by
  rw [← hasBackedgeTo_eq_true_iff]; cases hasBackedgeTo p hdr <;> simp

/-! ## 3. Parameterized Alignment & Canonical `1..9`-Byte NOP Sled -/
def MAX_SINGLE_NOP : Nat := 9
structure AlignPolicy where
  align  : Nat → Nat
  maxPad : Nat → Nat
def alignPad (align byteOff : Nat) : Nat := if align ≤ 1 then 0 else (align - byteOff % align) % align
def boundedPad (align maxPad byteOff : Nat) : Nat :=
  let raw := alignPad align byteOff
  if maxPad > 0 && raw > maxPad then 0 else raw
theorem alignPad_lt (align off : Nat) (ha : 1 < align) : alignPad align off < align := by
  unfold alignPad
  have hnot : ¬ align ≤ 1 := Nat.not_le.mpr ha; simp only [hnot, ↓reduceIte]; exact Nat.mod_lt _ (by omega)
theorem alignPad_aligned (align off : Nat) (ha : 1 < align) :
    (off + alignPad align off) % align = 0 := by
  unfold alignPad
  have hnot : ¬ align ≤ 1 := Nat.not_le.mpr ha; simp only [hnot, ↓reduceIte]; have hmod : off % align < align := Nat.mod_lt off (by omega)
  by_cases h0 : off % align = 0
  · rw [h0, Nat.sub_zero, Nat.mod_self, Nat.add_zero]; exact h0
  · have hlt : align - off % align < align := by omega
    rw [Nat.mod_eq_of_lt hlt]
    have hdiv := Nat.div_add_mod off align
    have hms : align * (off / align + 1) = align * (off / align) + align := by rw [Nat.mul_add, Nat.mul_one]
    have heq : off + (align - off % align) = align * (off / align + 1) := by omega
    rw [heq, Nat.mul_mod_right]
theorem alignPad_eq_zero_iff (align off : Nat) (ha : 1 < align) :
    alignPad align off = 0 ↔ off % align = 0 := by
  unfold alignPad
  have hnot : ¬ align ≤ 1 := Nat.not_le.mpr ha; simp only [hnot, ↓reduceIte]; have hmod : off % align < align := Nat.mod_lt off (by omega)
  constructor
  · intro h
    by_cases h0 : off % align = 0
    · exact h0
    · rw [Nat.mod_eq_of_lt (by omega)] at h; omega
  · intro h; rw [h, Nat.sub_zero, Nat.mod_self]
/-- Canonical multi-byte NOP sled (`1..9` bytes per NOP, `ceil(pad / 9)` instructions). -/
def emitNopSled (pad : Nat) : List Instr :=
  List.replicate (pad / MAX_SINGLE_NOP) (.nop MAX_SINGLE_NOP) ++
    if pad % MAX_SINGLE_NOP = 0 then [] else [.nop (pad % MAX_SINGLE_NOP)]
def nopCountOfPad (pad : Nat) : Nat := (pad + 8) / 9
theorem emitNopSled_length (pad : Nat) : (emitNopSled pad).length = nopCountOfPad pad := by
  unfold emitNopSled nopCountOfPad MAX_SINGLE_NOP
  by_cases h : pad % 9 = 0 <;> simp [h] <;> omega
theorem emitNopSled_byteLen (pad : Nat) : progByteLen (emitNopSled pad) = pad := by
  unfold emitNopSled MAX_SINGLE_NOP
  by_cases h : pad % 9 = 0
  · simp [h, progByteLen_replicate, Instr.byteLen]; omega
  · simp [h, progByteLen_append, progByteLen_replicate, progByteLen, Instr.byteLen]; omega
theorem emitNopSled_get_is_nop (pad i : Nat) (ins : Instr) (hget : (emitNopSled pad)[i]? = some ins) :
    ∃ l, ins = .nop l ∧ 1 ≤ l ∧ l ≤ MAX_SINGLE_NOP := by
  unfold emitNopSled at hget; unfold MAX_SINGLE_NOP at hget ⊢
  by_cases hlt : i < pad / 9
  · have hlen : i < (List.replicate (pad / 9) (Instr.nop 9)).length := by simpa using hlt
    rw [List.getElem?_append_left hlen, List.getElem?_replicate] at hget
    simp only [hlt, ↓reduceIte, Option.some.injEq] at hget
    exact ⟨9, hget.symm, by omega, by omega⟩
  · have hge : (List.replicate (pad / 9) (Instr.nop 9)).length ≤ i := by simpa using Nat.le_of_not_lt hlt
    rw [List.getElem?_append_right hge, List.length_replicate] at hget
    by_cases hmod : pad % 9 = 0
    · simp [hmod] at hget
    · simp only [hmod, ↓reduceIte] at hget
      cases hsub : i - pad / 9 with
      | zero =>
        rw [hsub] at hget; simp at hget
        exact ⟨pad % 9, hget.symm, by omega, by omega⟩
      | succ _ => rw [hsub] at hget; simp at hget

/-! ## 4. Parameterized Layout Map & Multi-NOP Alignment Transformation -/
def padNeeded (pol : AlignPolicy) (p : Program) (k byteOff : Nat) : Nat :=
  if hasBackedgeTo p k then boundedPad (pol.align k) (pol.maxPad k) byteOff else 0
def endByteOff (pol : AlignPolicy) (p : Program) : Nat → Nat
  | 0     => 0
  | k + 1 =>
    let prev := endByteOff pol p k
    prev + padNeeded pol p k prev + ((p[k]?.map Instr.byteLen).getD 0)
def startByteOff (pol : AlignPolicy) (p : Program) (k : Nat) : Nat :=
  endByteOff pol p k + padNeeded pol p k (endByteOff pol p k)
def nopCount (pol : AlignPolicy) (p : Program) (k : Nat) : Nat :=
  nopCountOfPad (padNeeded pol p k (endByteOff pol p k))
def endPc (pol : AlignPolicy) (p : Program) : Nat → Nat
  | 0     => 0
  | k + 1 => endPc pol p k + nopCount pol p k + 1
def relocPc (pol : AlignPolicy) (p : Program) (k : Nat) : Nat := endPc pol p k + nopCount pol p k
def emitChunk (pol : AlignPolicy) (p : Program) (k : Nat) (ins : Instr) : List Instr :=
  emitNopSled (padNeeded pol p k (endByteOff pol p k)) ++ [ins.remapTarget (relocPc pol p)]
def alignPrefix (pol : AlignPolicy) (p : Program) : Nat → Program
  | 0     => []
  | k + 1 => alignPrefix pol p k ++ match p[k]? with | some ins => emitChunk pol p k ins | none => []
def alignBackedges (pol : AlignPolicy) (p : Program) : Program := alignPrefix pol p p.length
theorem padNeeded_eq_zero_of_not_backedge (pol : AlignPolicy) (p : Program) (k off : Nat)
    (h : ¬ isBackedgeHeader p k) : padNeeded pol p k off = 0 := by
  unfold padNeeded; rw [(hasBackedgeTo_eq_false_iff p k).mpr h]; rfl
theorem nopCount_eq_zero_of_not_backedge (pol : AlignPolicy) (p : Program) (k : Nat)
    (h : ¬ isBackedgeHeader p k) : nopCount pol p k = 0 := by
  unfold nopCount; rw [padNeeded_eq_zero_of_not_backedge pol p k _ h]; rfl
theorem unaligned_header_no_pad (pol : AlignPolicy) (p : Program) (k : Nat)
    (h : pol.align k ≤ 1 ∨ (pol.maxPad k > 0 ∧ alignPad (pol.align k) (endByteOff pol p k) > pol.maxPad k)) :
    padNeeded pol p k (endByteOff pol p k) = 0 ∧ nopCount pol p k = 0 := by
  have hpad : padNeeded pol p k (endByteOff pol p k) = 0 := by
    unfold padNeeded boundedPad
    cases hasBackedgeTo p k with
    | false => rfl
    | true =>
      simp only [↓reduceIte]
      rcases h with hal | ⟨hmp, hgt⟩
      · have h0 : alignPad (pol.align k) (endByteOff pol p k) = 0 := by simp [alignPad, hal]
        simp [h0]
      · have hcond : (pol.maxPad k > 0 && alignPad (pol.align k) (endByteOff pol p k) > pol.maxPad k) = true := by
          simp [hmp, hgt]
        simp [hcond]
  exact ⟨hpad, by unfold nopCount; rw [hpad]; rfl⟩
theorem backedge_header_aligned (pol : AlignPolicy) (p : Program) (k : Nat)
    (hbe : isBackedgeHeader p k) (ha : 1 < pol.align k)
    (hbud : pol.maxPad k = 0 ∨ alignPad (pol.align k) (endByteOff pol p k) ≤ pol.maxPad k) :
    startByteOff pol p k % pol.align k = 0 := by
  unfold startByteOff padNeeded boundedPad
  rw [(hasBackedgeTo_eq_true_iff p k).mpr hbe]; simp only [↓reduceIte]
  have hnot : (pol.maxPad k > 0 && alignPad (pol.align k) (endByteOff pol p k) > pol.maxPad k) = false := by
    rcases hbud with h0 | hle
    · simp [h0]
    · simp [Nat.not_lt.mpr hle]
  rw [hnot]; simp only [Bool.false_eq_true, ↓reduceIte]
  exact alignPad_aligned (pol.align k) (endByteOff pol p k) ha
theorem relocPc_succ_eq_endPc (pol : AlignPolicy) (p : Program) (k : Nat) :
    relocPc pol p k + 1 = endPc pol p (k + 1) := rfl
theorem endPc_mono (pol : AlignPolicy) (p : Program) {i j : Nat} (h : i ≤ j) :
    endPc pol p i ≤ endPc pol p j := by
  induction h with | refl => exact Nat.le_refl _ | @step _ _ ih => simp only [endPc]; omega
theorem relocPc_strictMono (pol : AlignPolicy) (p : Program) {i j : Nat} (h : i < j) :
    relocPc pol p i < relocPc pol p j := by
  have h1 : relocPc pol p i < endPc pol p (i + 1) := by simp only [endPc, relocPc]; omega
  have h2 : endPc pol p (i + 1) ≤ endPc pol p j := endPc_mono pol p h; have h3 : endPc pol p j ≤ relocPc pol p j := Nat.le_add_right _ _; omega
theorem relocPc_injective (pol : AlignPolicy) (p : Program) {i j : Nat}
    (h : relocPc pol p i = relocPc pol p j) : i = j := by
  rcases Nat.lt_trichotomy i j with hlt | heq | hgt
  · exact absurd h (Nat.ne_of_lt (relocPc_strictMono pol p hlt))
  · exact heq
  · exact absurd h.symm (Nat.ne_of_lt (relocPc_strictMono pol p hgt))
theorem relocPc_lt_iff (pol : AlignPolicy) (p : Program) (i j : Nat) :
    relocPc pol p i < relocPc pol p j ↔ i < j := by
  constructor
  · intro h
    rcases Nat.lt_trichotomy i j with hlt | heq | hgt
    · exact hlt
    · subst heq; exact absurd h (Nat.lt_irrefl _)
    · exact absurd (Nat.lt_trans h (relocPc_strictMono pol p hgt)) (Nat.lt_irrefl _)
  · exact relocPc_strictMono pol p
theorem emitChunk_length (pol : AlignPolicy) (p : Program) (k : Nat) (ins : Instr) :
    (emitChunk pol p k ins).length = nopCount pol p k + 1 := by
  simp [emitChunk, nopCount, emitNopSled_length]
theorem emitChunk_byteLen (pol : AlignPolicy) (p : Program) (k : Nat) (ins : Instr) :
    progByteLen (emitChunk pol p k ins) = padNeeded pol p k (endByteOff pol p k) + ins.byteLen := by
  simp [emitChunk, progByteLen_append, emitNopSled_byteLen, progByteLen, Instr.byteLen_remapTarget]
theorem alignPrefix_length (pol : AlignPolicy) (p : Program) :
    ∀ k ≤ p.length, (alignPrefix pol p k).length = endPc pol p k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt := Nat.lt_of_succ_le hk; have ih := alignPrefix_length pol p k (Nat.le_of_lt hlt); have hget := List.getElem?_eq_getElem hlt
    simp only [alignPrefix, hget, List.length_append, ih, emitChunk_length, endPc]; omega
theorem alignBackedges_length (pol : AlignPolicy) (p : Program) :
    (alignBackedges pol p).length = endPc pol p p.length :=
  alignPrefix_length pol p p.length (Nat.le_refl _)
theorem alignPrefix_byteLen (pol : AlignPolicy) (p : Program) :
    ∀ k ≤ p.length, progByteLen (alignPrefix pol p k) = endByteOff pol p k
  | 0, _ => rfl
  | k + 1, hk => by
    have hlt := Nat.lt_of_succ_le hk; have ih := alignPrefix_byteLen pol p k (Nat.le_of_lt hlt); have hget := List.getElem?_eq_getElem hlt
    simp only [alignPrefix, hget, progByteLen_append, ih, emitChunk_byteLen,
      endByteOff, Option.map_some, Option.getD_some, Nat.add_assoc]
theorem relocPc_lt_aligned_len (pol : AlignPolicy) (p : Program) {k : Nat} (hk : k < p.length) :
    relocPc pol p k < (alignBackedges pol p).length := by
  rw [alignBackedges_length]
  exact Nat.lt_of_lt_of_le (by simp [endPc, relocPc]) (endPc_mono pol p hk)
private theorem alignPrefix_get_lt (pol : AlignPolicy) (p : Program) {m n idx : Nat}
    (hmn : m ≤ n) (hn : n ≤ p.length) (hidx : idx < (alignPrefix pol p m).length) :
    (alignPrefix pol p n)[idx]? = (alignPrefix pol p m)[idx]? := by
  induction hmn with
  | refl => rfl
  | @step j hmj ih =>
    have hle : j ≤ p.length := Nat.le_of_succ_le hn
    have hltj : idx < (alignPrefix pol p j).length := by
      rw [alignPrefix_length pol p j hle]
      rw [alignPrefix_length pol p m (Nat.le_trans hmj hle)] at hidx
      exact Nat.lt_of_lt_of_le hidx (endPc_mono pol p hmj)
    simp only [alignPrefix]; rw [List.getElem?_append_left hltj]; exact ih hle
theorem alignBackedges_get_reloc (pol : AlignPolicy) (p : Program) {k : Nat} {ins : Instr}
    (hget : p[k]? = some ins) :
    (alignBackedges pol p)[relocPc pol p k]? = some (ins.remapTarget (relocPc pol p)) := by
  have hk : k < p.length := lt_len_of_getElem?_some hget
  have hlt : relocPc pol p k < (alignPrefix pol p (k + 1)).length := by
    rw [alignPrefix_length pol p (k + 1) hk]; simp [endPc, relocPc]
  rw [alignBackedges, alignPrefix_get_lt pol p hk (Nat.le_refl _) hlt]
  simp only [alignPrefix, hget]
  have hlen := alignPrefix_length pol p k (Nat.le_of_lt hk)
  have hge : (alignPrefix pol p k).length ≤ relocPc pol p k := by rw [hlen]; simp [relocPc]
  rw [List.getElem?_append_right hge, hlen]; unfold emitChunk relocPc nopCount
  have hsl : (emitNopSled (padNeeded pol p k (endByteOff pol p k))).length =
      nopCountOfPad (padNeeded pol p k (endByteOff pol p k)) := emitNopSled_length _
  rw [Nat.add_sub_cancel_left, List.getElem?_append_right (Nat.le_of_eq hsl), hsl, Nat.sub_self]; rfl
theorem alignBackedges_get_nop (pol : AlignPolicy) (p : Program) {k j : Nat}
    (hk : k < p.length) (hj : j < nopCount pol p k) :
    ∃ l, (alignBackedges pol p)[endPc pol p k + j]? = some (.nop l) ∧ 1 ≤ l ∧ l ≤ MAX_SINGLE_NOP := by
  have hlt : endPc pol p k + j < (alignPrefix pol p (k + 1)).length := by
    rw [alignPrefix_length pol p (k + 1) hk]; simp [endPc]; omega
  rw [alignBackedges, alignPrefix_get_lt pol p hk (Nat.le_refl _) hlt]
  have hget : p[k]? = some p[k] := List.getElem?_eq_getElem hk
  simp only [alignPrefix, hget]
  have hlen := alignPrefix_length pol p k (Nat.le_of_lt hk)
  rw [List.getElem?_append_right (by rw [hlen]; omega), hlen, Nat.add_sub_cancel_left]
  unfold emitChunk
  have hsl : j < (emitNopSled (padNeeded pol p k (endByteOff pol p k))).length := by
    rw [emitNopSled_length]; exact hj
  rw [List.getElem?_append_left hsl]
  have hsome : (emitNopSled (padNeeded pol p k (endByteOff pol p k)))[j]? =
      some (emitNopSled (padNeeded pol p k (endByteOff pol p k)))[j] :=
    List.getElem?_eq_getElem hsl
  rcases emitNopSled_get_is_nop _ j _ hsome with ⟨l, hl, h1, h9⟩
  exact ⟨l, by rw [hsome, hl], h1, h9⟩

/-! ## 5. Branch-Target Relocation & Bidirectional CFG Reachability -/
theorem aligned_branch_target_relocated (pol : AlignPolicy) (p : Program) {b t : Nat} {ins : Instr}
    (hget : p[b]? = some ins) (ht : ins.branchTarget? = some t) :
    ∃ ins', (alignBackedges pol p)[relocPc pol p b]? = some ins' ∧
      ins'.branchTarget? = some (relocPc pol p t) := by
  refine ⟨ins.remapTarget (relocPc pol p), alignBackedges_get_reloc pol p hget, ?_⟩
  rw [Instr.branchTarget_remapTarget, ht]; rfl
theorem backedge_direction_preserved (pol : AlignPolicy) (p : Program) (b t : Nat) :
    t < b ↔ relocPc pol p t < relocPc pol p b := (relocPc_lt_iff pol p t b).symm
def CfgStep (p : Program) (u v : Nat) : Prop :=
  ∃ ins, p[u]? = some ins ∧ match ins with
    | .nop _ | .alu _ _ _ => v = u + 1 | .jmp t _ => v = t | .brz _ t _ => v = t ∨ v = u + 1 | .halt _ => False
inductive CfgReach (p : Program) : Nat → Nat → Prop where
  | refl (u : Nat) : CfgReach p u u
  | step {u v w : Nat} : CfgStep p u v → CfgReach p v w → CfgReach p u w
theorem CfgReach.trans {p : Program} {u v w : Nat}
    (h1 : CfgReach p u v) (h2 : CfgReach p v w) : CfgReach p u w := by
  induction h1 with | refl _ => exact h2 | step hs _ ih => exact .step hs (ih h2)
theorem CfgReach.single {p : Program} {u v : Nat} (h : CfgStep p u v) :
    CfgReach p u v := .step h (.refl v)
def WFTargets (p : Program) : Prop :=
  ∀ (b : Nat) (ins : Instr) (t : Nat),
    p[b]? = some ins → ins.branchTarget? = some t → t < p.length
private theorem fallthrough_reach_from (pol : AlignPolicy) (p : Program) {k : Nat} (hk : k < p.length) :
    ∀ d, d ≤ nopCount pol p k →
      CfgReach (alignBackedges pol p) (endPc pol p k + (nopCount pol p k - d)) (relocPc pol p k)
  | 0, _ => by
    have : endPc pol p k + (nopCount pol p k - 0) = relocPc pol p k := by simp [relocPc]
    rw [this]; exact .refl _
  | d + 1, hd => by
    have hj : nopCount pol p k - (d + 1) < nopCount pol p k := by omega
    rcases alignBackedges_get_nop pol p hk hj with ⟨l, hget, _, _⟩
    exact .step ⟨.nop l, hget, by omega⟩ (fallthrough_reach_from pol p hk d (by omega))
private theorem fallthrough_reach (pol : AlignPolicy) (p : Program) {k : Nat} (hk : k < p.length) :
    CfgReach (alignBackedges pol p) (endPc pol p k) (relocPc pol p k) := by
  simpa using fallthrough_reach_from pol p hk (nopCount pol p k) (Nat.le_refl _)
theorem cfgStep_sim_forward (pol : AlignPolicy) (p : Program) {u v : Nat}
    (hstep : CfgStep p u v) (hv : v < p.length) :
    CfgReach (alignBackedges pol p) (relocPc pol p u) (relocPc pol p v) := by
  rcases hstep with ⟨ins, hget, hbr⟩
  have hrel := alignBackedges_get_reloc pol p hget
  cases ins with
  | nop l | alu _ _ l => subst hbr; exact .step ⟨_, hrel, rfl⟩ (fallthrough_reach pol p hv)
  | jmp t l => subst hbr; exact CfgReach.single ⟨.jmp (relocPc pol p v) l, hrel, rfl⟩
  | brz r t l =>
    cases hbr with
    | inl ht => subst ht; exact CfgReach.single ⟨.brz r (relocPc pol p v) l, hrel, Or.inl rfl⟩
    | inr hf =>
      subst hf; exact .step ⟨.brz r (relocPc pol p t) l, hrel, Or.inr rfl⟩ (fallthrough_reach pol p hv)
  | halt _ => exact False.elim hbr
theorem cfgReach_forward (pol : AlignPolicy) (p : Program) {u v : Nat}
    (hreach : CfgReach p u v) (hv : v < p.length) :
    CfgReach (alignBackedges pol p) (relocPc pol p u) (relocPc pol p v) := by
  induction hreach with
  | refl _ => exact .refl _
  | @step a b c hab hbc ih =>
    cases hbc with
    | refl _ => exact cfgStep_sim_forward pol p hab hv
    | step hbd _ =>
      rcases hbd with ⟨_, hget, _⟩
      exact (cfgStep_sim_forward pol p hab (lt_len_of_getElem?_some hget)).trans (ih hv)
def AlignSlot (pol : AlignPolicy) (p : Program) (x k : Nat) : Prop :=
  k < p.length ∧ endPc pol p k ≤ x ∧ x ≤ relocPc pol p k
private theorem alignSlot_unique (pol : AlignPolicy) (p : Program) {x k1 k2 : Nat}
    (h1 : AlignSlot pol p x k1) (h2 : AlignSlot pol p x k2) : k1 = k2 := by
  have hlo1 := h1.2.1; have hlo2 := h2.2.1
  have hb1 : x < endPc pol p (k1 + 1) := by have := h1.2.2; simp [endPc, relocPc] at *; omega
  have hb2 : x < endPc pol p (k2 + 1) := by have := h2.2.2; simp [endPc, relocPc] at *; omega
  rcases Nat.lt_trichotomy k1 k2 with hlt | heq | hgt
  · have hle : endPc pol p (k1 + 1) ≤ endPc pol p k2 := endPc_mono pol p hlt; omega
  · exact heq
  · have hle : endPc pol p (k2 + 1) ≤ endPc pol p k1 := endPc_mono pol p hgt; omega
private theorem alignSlot_of_endPc (pol : AlignPolicy) (p : Program) {k : Nat} (hk : k < p.length) :
    AlignSlot pol p (endPc pol p k) k := ⟨hk, Nat.le_refl _, by simp [relocPc]⟩
private theorem alignSlot_of_reloc (pol : AlignPolicy) (p : Program) {k : Nat} (hk : k < p.length) :
    AlignSlot pol p (relocPc pol p k) k := ⟨hk, by simp [relocPc], Nat.le_refl _⟩
private theorem lt_len_of_endPc_lt (pol : AlignPolicy) (p : Program) {k : Nat}
    (h : endPc pol p k < (alignBackedges pol p).length) : k < p.length := by
  rw [alignBackedges_length] at h
  by_cases hk : k < p.length; exact hk; have := endPc_mono pol p (Nat.le_of_not_lt hk); omega
private theorem cfgStep_sim_backward (pol : AlignPolicy) (p : Program) (hwf : WFTargets p) {x y k : Nat}
    (hs : AlignSlot pol p x k) (hstep : CfgStep (alignBackedges pol p) x y)
    (hy : y < (alignBackedges pol p).length) :
    ∃ k', AlignSlot pol p y k' ∧ CfgReach p k k' := by
  rcases hs with ⟨hk, hlo, hhi⟩
  by_cases hxeq : x = relocPc pol p k
  · subst hxeq
    have hget : p[k]? = some p[k] := List.getElem?_eq_getElem hk
    have hrel := alignBackedges_get_reloc pol p hget
    rcases hstep with ⟨ins', hget', hbr⟩
    rw [hrel, Option.some.injEq] at hget'; subst hget'
    cases hpk : p[k] with
    | nop l | alu _ _ l =>
      simp only [hpk, Instr.remapTarget] at hbr; subst hbr; rw [relocPc_succ_eq_endPc] at hy ⊢
      exact ⟨k + 1, alignSlot_of_endPc pol p (lt_len_of_endPc_lt pol p hy),
        CfgReach.single ⟨_, by simpa [hpk] using hget, rfl⟩⟩
    | jmp t l =>
      simp only [hpk, Instr.remapTarget] at hbr; subst hbr
      have ht := hwf k _ t (by simpa [hpk] using hget) rfl
      exact ⟨t, alignSlot_of_reloc pol p ht, CfgReach.single ⟨.jmp t l, by simpa [hpk] using hget, rfl⟩⟩
    | brz r t l =>
      simp only [hpk, Instr.remapTarget] at hbr
      cases hbr with
      | inl ht =>
        subst ht; have htb := hwf k _ t (by simpa [hpk] using hget) rfl
        exact ⟨t, alignSlot_of_reloc pol p htb,
          CfgReach.single ⟨.brz r t l, by simpa [hpk] using hget, Or.inl rfl⟩⟩
      | inr hf =>
        subst hf; rw [relocPc_succ_eq_endPc] at hy ⊢
        exact ⟨k + 1, alignSlot_of_endPc pol p (lt_len_of_endPc_lt pol p hy),
          CfgReach.single ⟨.brz r t l, by simpa [hpk] using hget, Or.inr rfl⟩⟩
    | halt _ => simp only [hpk, Instr.remapTarget] at hbr
  · have hj : x - endPc pol p k < nopCount pol p k := by unfold relocPc at hhi hxeq; omega
    rcases alignBackedges_get_nop pol p hk hj with ⟨l, hnop, _, _⟩
    have hxadd : endPc pol p k + (x - endPc pol p k) = x := by omega
    rw [hxadd] at hnop
    rcases hstep with ⟨ins', hget', hbr⟩
    rw [hnop, Option.some.injEq] at hget'; subst hget'
    simp only at hbr; subst hbr
    exact ⟨k, ⟨hk, by omega, by omega⟩, .refl k⟩
private theorem cfgReach_backward_aux (pol : AlignPolicy) (p : Program) (hwf : WFTargets p) {x y : Nat}
    (hreach : CfgReach (alignBackedges pol p) x y) :
    ∀ u v, AlignSlot pol p x u → AlignSlot pol p y v → CfgReach p u v := by
  induction hreach with
  | refl _ => intro u v hu hv; rw [alignSlot_unique pol p hu hv]; exact .refl v
  | @step a b c hab hbc ih =>
    intro u v hu hv
    have hb : b < (alignBackedges pol p).length := by
      cases hbc with
      | refl _ => exact Nat.lt_of_le_of_lt hv.2.2 (relocPc_lt_aligned_len pol p hv.1)
      | step hbd _ => rcases hbd with ⟨_, hget', _⟩; exact lt_len_of_getElem?_some hget'
    rcases cfgStep_sim_backward pol p hwf hu hab hb with ⟨w, hw, huw⟩
    exact huw.trans (ih w v hw hv)
theorem cfgReach_iff (pol : AlignPolicy) (p : Program) (hwf : WFTargets p) {u v : Nat}
    (hu : u < p.length) (hv : v < p.length) :
    CfgReach (alignBackedges pol p) (relocPc pol p u) (relocPc pol p v) ↔ CfgReach p u v :=
  ⟨fun h => cfgReach_backward_aux pol p hwf h u v (alignSlot_of_reloc pol p hu) (alignSlot_of_reloc pol p hv),
   fun h => cfgReach_forward pol p h hv⟩

/-! ## 6. Zero Growth on Acyclic Spans & Concrete Witnesses -/
theorem backedge_free_span_no_growth (pol : AlignPolicy) (p : Program) (lo hi : Nat) (hle : lo ≤ hi)
    (hfree : ∀ k, lo ≤ k → k < hi → ¬ isBackedgeHeader p k) :
    endPc pol p hi - endPc pol p lo = hi - lo := by
  induction hle with
  | refl => simp
  | @step m hlm ih =>
    have hprev := ih (fun k hk1 hk2 => hfree k hk1 (Nat.lt_succ_of_lt hk2))
    have hnop : nopCount pol p m = 0 :=
      nopCount_eq_zero_of_not_backedge pol p m (hfree m hlm (Nat.lt_succ_self m))
    have hmle : endPc pol p lo ≤ endPc pol p m := endPc_mono pol p hlm
    have hsucc : endPc pol p (m + 1) = endPc pol p m + 1 := by simp [endPc, hnop]
    change endPc pol p (m + 1) - endPc pol p lo = (m + 1) - lo
    rw [hsucc, Nat.sub_add_comm hmle, hprev, ← Nat.sub_add_comm hlm]
theorem acyclic_no_nops (pol : AlignPolicy) (p : Program)
    (hacyc : ∀ k, k < p.length → ¬ isBackedgeHeader p k) :
    (alignBackedges pol p).length = p.length := by
  rw [alignBackedges_length]
  have h := backedge_free_span_no_growth pol p 0 p.length (Nat.zero_le _) (fun k _ hk => hacyc k hk)
  simp [endPc] at h; exact h
def pol16   : AlignPolicy := { align := fun _ => 16, maxPad := fun _ => 0 }
def pol32   : AlignPolicy := { align := fun _ => 32, maxPad := fun _ => 0 }
def polCold : AlignPolicy := { align := fun _ => 0,  maxPad := fun _ => 0 }
def depth1At16Prog : Program := [ .alu 0 1 16, .alu 1 1 4, .brz 0 1 6, .halt 1 ]
def hotPad31Prog   : Program := [ .alu 0 1 1,  .alu 1 1 4, .brz 0 1 6, .halt 1 ]
theorem witness_depth1_align16_no_pad :
    hasBackedgeTo depth1At16Prog 1 = true ∧ startByteOff pol16 depth1At16Prog 1 = 16 ∧
    startByteOff pol16 depth1At16Prog 1 % 32 = 16 ∧ nopCount pol16 depth1At16Prog 1 = 0 := by decide
theorem witness_pad31_four_nops :
    hasBackedgeTo hotPad31Prog 1 = true ∧ padNeeded pol32 hotPad31Prog 1 1 = 31 ∧
    nopCount pol32 hotPad31Prog 1 = 4 ∧ emitNopSled 31 = [.nop 9, .nop 9, .nop 9, .nop 4] ∧
    startByteOff pol32 hotPad31Prog 1 = 32 ∧ relocPc pol32 hotPad31Prog 1 = 5 := by decide
theorem witness_cold_header_unaligned :
    hasBackedgeTo hotPad31Prog 1 = true ∧ padNeeded polCold hotPad31Prog 1 1 = 0 ∧
    nopCount polCold hotPad31Prog 1 = 0 ∧ startByteOff polCold hotPad31Prog 1 = 1 := by decide
/-- info: 'W106LoopBackedgeAlignSound.backedge_header_aligned' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms backedge_header_aligned
/-- info: 'W106LoopBackedgeAlignSound.emitNopSled_length' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms emitNopSled_length
/-- info: 'W106LoopBackedgeAlignSound.cfgReach_iff' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms cfgReach_iff

/-! ## 7. Exact Step-Count Preservation for Acyclic / Straight-Line & Diamond Code (L81) -/

abbrev ExecState := Nat × (Nat → Nat)

def execStep (p : Program) (st : ExecState) : Option ExecState :=
  let (pc, regs) := st
  match p[pc]? with
  | none => none
  | some (.nop _) => some (pc + 1, regs)
  | some (.alu dst delta _) =>
    some (pc + 1, fun r => if r = dst then regs r + delta else regs r)
  | some (.jmp tgt _) => some (tgt, regs)
  | some (.brz reg tgt _) => some (if regs reg = 0 then tgt else pc + 1, regs)
  | some (.halt _) => none

def execN (p : Program) : Nat → ExecState → Option ExecState
  | 0, st => some st
  | n + 1, st =>
    match execStep p st with
    | none => none
    | some st' => execN p n st'

theorem relocPc_eq_self_when_no_backedge (pol : AlignPolicy) (p : Program)
    (hacyc : ∀ k, k < p.length → ¬ isBackedgeHeader p k) {k : Nat} (hk : k < p.length) :
    relocPc pol p k = k := by
  have hspan := backedge_free_span_no_growth pol p 0 k (Nat.zero_le k)
    (fun j _ hj => hacyc j (Nat.lt_trans hj hk))
  simp [endPc] at hspan
  have hnop : nopCount pol p k = 0 := nopCount_eq_zero_of_not_backedge pol p k (hacyc k hk)
  unfold relocPc
  omega

theorem alignBackedges_getElem?_eq_when_no_backedge (pol : AlignPolicy) (p : Program)
    (hwf : WFTargets p) (hacyc : ∀ k, k < p.length → ¬ isBackedgeHeader p k) (k : Nat) :
    (alignBackedges pol p)[k]? = p[k]? := by
  by_cases hk : k < p.length
  · have hget : p[k]? = some p[k] := List.getElem?_eq_getElem hk
    have hrel := alignBackedges_get_reloc pol p hget
    rw [relocPc_eq_self_when_no_backedge pol p hacyc hk] at hrel
    rw [hrel, hget]
    congr 1
    cases hpk : p[k] with
    | nop _ | alu _ _ _ | halt _ => rfl
    | jmp t l =>
      have ht : t < p.length := hwf k (.jmp t l) t (by simpa [hpk] using hget) rfl
      simp [Instr.remapTarget, relocPc_eq_self_when_no_backedge pol p hacyc ht]
    | brz r t l =>
      have ht : t < p.length := hwf k (.brz r t l) t (by simpa [hpk] using hget) rfl
      simp [Instr.remapTarget, relocPc_eq_self_when_no_backedge pol p hacyc ht]
  · have hge : p.length ≤ k := Nat.le_of_not_lt hk
    have hlen : (alignBackedges pol p).length = p.length := acyclic_no_nops pol p hacyc
    rw [List.getElem?_eq_none (by omega), List.getElem?_eq_none hge]

theorem execStep_exact_when_no_backedge (pol : AlignPolicy) (p : Program)
    (hwf : WFTargets p) (hacyc : ∀ k, k < p.length → ¬ isBackedgeHeader p k) (st : ExecState) :
    execStep (alignBackedges pol p) st = execStep p st := by
  rcases st with ⟨pc, regs⟩
  simp only [execStep, alignBackedges_getElem?_eq_when_no_backedge pol p hwf hacyc pc]

theorem exec_straight_line_exact_steps (pol : AlignPolicy) (p : Program)
    (hwf : WFTargets p) (hacyc : ∀ k, k < p.length → ¬ isBackedgeHeader p k)
    (n : Nat) (st : ExecState) :
    execN (alignBackedges pol p) n st = execN p n st := by
  induction n generalizing st with
  | zero => rfl
  | succ k ih =>
    simp only [execN, execStep_exact_when_no_backedge pol p hwf hacyc st]
    cases execStep p st with
    | none => rfl
    | some st' => exact ih st'

def diamondProg : Program :=
  [ .brz 0 3 6, .alu 1 10 4, .jmp 4 5, .alu 1 20 4, .halt 1 ]

theorem diamondProg_wf : WFTargets diamondProg := by
  intro k ins t hget hbr
  have hk : k < 5 := lt_len_of_getElem?_some hget
  match k, hk with
  | 0, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr; subst hbr; decide
  | 1, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr
  | 2, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr; subst hbr; decide
  | 3, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr
  | 4, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr

theorem diamondProg_no_backedge : ∀ k, k < diamondProg.length → ¬ isBackedgeHeader diamondProg k := by
  intro k hk ⟨b, ins, hget, hbr, hlt⟩
  have hb : b < 5 := lt_len_of_getElem?_some hget
  match b, hb with
  | 0, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr; omega
  | 1, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr
  | 2, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr; omega
  | 3, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr
  | 4, _ => simp [diamondProg] at hget; subst hget; simp [Instr.branchTarget?] at hbr

theorem diamond_merge_no_nops (pol : AlignPolicy) (n : Nat) (st : ExecState) :
    (alignBackedges pol diamondProg).length = diamondProg.length ∧
    execN (alignBackedges pol diamondProg) n st = execN diamondProg n st :=
  ⟨acyclic_no_nops pol diamondProg diamondProg_no_backedge,
   exec_straight_line_exact_steps pol diamondProg diamondProg_wf diamondProg_no_backedge n st⟩

/-- info: 'W106LoopBackedgeAlignSound.exec_straight_line_exact_steps' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms exec_straight_line_exact_steps
/-- info: 'W106LoopBackedgeAlignSound.diamond_merge_no_nops' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in #print axioms diamond_merge_no_nops

end W106LoopBackedgeAlignSound
