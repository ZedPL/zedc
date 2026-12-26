/-
  Wave 73 — Formal Zero-Trust Lean 4.36 Soundness Proof
  Repository: ZedPL/zedc
  Module: verify/lean/CoreutilsPosixExitAndStreamDeterminismSound.lean

  Deterministic POSIX Coreutils Streaming Filter & Exit-Code Soundness:
  Formalizes and machine-proves that deterministic POSIX coreutils streaming
  filters satisfy exact chunk-size invariance and strict associative-monoid
  parallel chunk-merging equivalence against sequential byte-by-byte execution:

    1. Byte streams, arbitrary chunk partitions (`flattenChunks`), fixed-size
       chunking (`chunkBy`), and arbitrary binary parallel merge trees (`MergeTree`).
    2. Strict associative monoid (`StrictMonoid`) and streaming reducer
       (`StreamReducer`) framework with universal proofs of:
         - sequential chunk-boundary invariance (`reduceChunkedSeq_chunk_invariant`),
         - parallel left-fold chunk-merge soundness (`reduceChunksParLeft_eq_reduceStream`),
         - arbitrary parallel binary reduction tree invariance (`reduceTreePar_eq_reduceStream`),
         - chunk-size invariance across any two positive buffer sizes `k₁, k₂`
           (`reduceStream_chunkBy_invariant`),
         - product-monoid composition (`StrictMonoid.prod`).
    3. Concrete decidable POSIX coreutils streaming reducers:
         - Modular polynomial rolling hash monoid (`PolyHashState`, `polyHashReducer`)
           plus generic `B`-byte block-buffered hash streaming (`BlockHashState`,
           `blockFeed_chunk_invariant`) modeling `cksum`/`md5sum`/`sha256sum`.
         - POSIX `wc -l -w -c` exact associative monoid (`WcState`, `WordFlux`,
           `wcReducer`) handling cross-chunk word-boundary stitching without subtraction.
         - POSIX delimited field-splitting monoid (`FieldSplitState`, `fieldSplitReducer`)
           modeling `cut -d`/`awk -F` with exact cross-chunk token stitching.
    4. Deterministic POSIX exit-code severity lattice (`PosixExitCode`, `mergeExit`)
       proved to be an associative, commutative, idempotent monoid, composed into
       a full `CoreutilsPipelineState` product reducer.
    5. Fail-closed static eligibility verifier (`verifyStreamPipeline`) tied
       directly to whole-pipeline determinism and chunk-size invariance.
    6. Concrete executable positive witnesses (`decide`) + 4 fail-closed
       negative-control counterexample theorems:
         - naive boundary-blind `wc` word counting diverges on split words,
         - naive boundary-blind field splitting fabricates phantom fields,
         - last-chunk-wins exit aggregation silently drops fatal errors,
         - unscaled hash combining is non-associative across merge trees.
    7. Zero-trust kernel axiom audits via `#guard_msgs in #print axioms`.

  Verify:
    lean --trust=0 -DwarningAsError=true verify/lean/CoreutilsPosixExitAndStreamDeterminismSound.lean
-/

namespace ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound

/-! ## Section 1: Byte Streams, Chunk Partitions & Parallel Merge Trees -/

/-- Raw 8-bit byte in a POSIX byte stream. -/
abbrev Byte := UInt8

/-- Contiguous POSIX byte stream. -/
abbrev ByteStream := List Byte

/-- Sequence of arbitrary-length chunks partitioning a byte stream. -/
abbrev ChunkedStream := List ByteStream

/-- Flatten a chunked stream back into its canonical contiguous byte stream. -/
def flattenChunks : ChunkedStream → ByteStream
  | []      => []
  | c :: cs => c ++ flattenChunks cs

theorem flattenChunks_nil : flattenChunks [] = [] := rfl

theorem flattenChunks_cons (c : ByteStream) (cs : ChunkedStream) :
    flattenChunks (c :: cs) = c ++ flattenChunks cs := rfl

theorem flattenChunks_singleton (s : ByteStream) :
    flattenChunks [s] = s := by
  simp [flattenChunks]

theorem flattenChunks_append (xs ys : ChunkedStream) :
    flattenChunks (xs ++ ys) = flattenChunks xs ++ flattenChunks ys := by
  induction xs with
  | nil => simp [flattenChunks]
  | cons c cs ih =>
    simp [flattenChunks, ih, List.append_assoc]

/-- Deterministic fixed-size buffer chunker splitting a stream into chunks of at most `k` bytes. -/
def chunkByAux (k : Nat) : Nat → ByteStream → ChunkedStream
  | 0,     _  => []
  | _ + 1, [] => []
  | n + 1, s  => s.take k :: chunkByAux k n (s.drop k)

/-- Split `s` into fixed-size chunks of `k` bytes (requires `k > 0` for exactness). -/
def chunkBy (k : Nat) (s : ByteStream) : ChunkedStream :=
  chunkByAux k s.length s

theorem chunkByAux_flatten (k : Nat) (hk : 0 < k) :
    ∀ (fuel : Nat) (s : ByteStream), s.length ≤ fuel →
      flattenChunks (chunkByAux k fuel s) = s := by
  intro fuel
  induction fuel with
  | zero =>
    intro s hs
    cases s with
    | nil => rfl
    | cons _ _ => simp at hs
  | succ n ih =>
    intro s hs
    cases s with
    | nil => rfl
    | cons b bs =>
      have hdrop : (List.drop k (b :: bs)).length ≤ n := by
        simp only [List.length_drop, List.length_cons] at hs ⊢
        omega
      simp only [chunkByAux, flattenChunks]
      rw [ih (List.drop k (b :: bs)) hdrop]
      exact List.take_append_drop k (b :: bs)

/-- Theorem 1: Fixed-size chunking for any buffer size `k > 0` losslessly partitions any stream. -/
theorem flattenChunks_chunkBy (k : Nat) (hk : 0 < k) (s : ByteStream) :
    flattenChunks (chunkBy k s) = s :=
  chunkByAux_flatten k hk s.length s (Nat.le_refl _)

/-- Arbitrary binary parallel reduction tree over chunks. -/
inductive MergeTree (α : Type) where
  | leaf : α → MergeTree α
  | node : MergeTree α → MergeTree α → MergeTree α
  deriving DecidableEq, Repr

/-- Canonical in-order stream flattening of a binary chunk tree. -/
def MergeTree.flatten : MergeTree ByteStream → ByteStream
  | .leaf c   => c
  | .node l r => l.flatten ++ r.flatten

/-! ## Section 2: Strict Associative Monoid & Streaming Reducer Framework -/

/-- A strict associative monoid `(M, empty, combine)` with machine-checked laws. -/
structure StrictMonoid (M : Type) where
  empty    : M
  combine  : M → M → M
  left_id  : ∀ x : M, combine empty x = x
  right_id : ∀ x : M, combine x empty = x
  assoc    : ∀ x y z : M, combine (combine x y) z = combine x (combine y z)

/-- Product monoid combinator preserving strict associativity and identity laws. -/
def StrictMonoid.prod {A B : Type} (mA : StrictMonoid A) (mB : StrictMonoid B) :
    StrictMonoid (A × B) where
  empty := (mA.empty, mB.empty)
  combine x y := (mA.combine x.1 y.1, mB.combine x.2 y.2)
  left_id x := by
    cases x
    simp [mA.left_id, mB.left_id]
  right_id x := by
    cases x
    simp [mA.right_id, mB.right_id]
  assoc x y z := by
    cases x; cases y; cases z
    simp [mA.assoc, mB.assoc]

/-- A deterministic streaming byte reducer backed by a strict associative monoid. -/
structure StreamReducer (M : Type) where
  monoid : StrictMonoid M
  embed  : Byte → M

/-- Helper: fold bytes into an arbitrary running accumulator. -/
def feedBytes {M : Type} (R : StreamReducer M) (acc : M) (s : ByteStream) : M :=
  s.foldl (fun a b => R.monoid.combine a (R.embed b)) acc

/-- Canonical sequential single-byte POSIX stream reduction. -/
def reduceStream {M : Type} (R : StreamReducer M) (s : ByteStream) : M :=
  feedBytes R R.monoid.empty s

/-- Sequential chunked streaming: feed each chunk into the running state in order. -/
def reduceChunkedSeq {M : Type} (R : StreamReducer M) (chunks : ChunkedStream) : M :=
  chunks.foldl (feedBytes R) R.monoid.empty

/-- Parallel chunk-local reduction followed by left-to-right monoid merging. -/
def reduceChunksParLeft {M : Type} (R : StreamReducer M) (chunks : ChunkedStream) : M :=
  (chunks.map (reduceStream R)).foldl R.monoid.combine R.monoid.empty

/-- Parallel chunk-local reduction over an arbitrary binary reduction tree topology. -/
def reduceTreePar {M : Type} (R : StreamReducer M) : MergeTree ByteStream → M
  | .leaf c   => reduceStream R c
  | .node l r => R.monoid.combine (reduceTreePar R l) (reduceTreePar R r)

theorem feedBytes_nil {M : Type} (R : StreamReducer M) (acc : M) :
    feedBytes R acc [] = acc := rfl

theorem feedBytes_cons {M : Type} (R : StreamReducer M) (acc : M) (b : Byte) (bs : ByteStream) :
    feedBytes R acc (b :: bs) = feedBytes R (R.monoid.combine acc (R.embed b)) bs := rfl

theorem feedBytes_append {M : Type} (R : StreamReducer M) (acc : M) (s₁ s₂ : ByteStream) :
    feedBytes R acc (s₁ ++ s₂) = feedBytes R (feedBytes R acc s₁) s₂ := by
  induction s₁ generalizing acc with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, feedBytes_cons]
    exact ih (R.monoid.combine acc (R.embed b))

/-- Key Homomorphism Lemma: feeding bytes into `acc` equals combining `acc` with `reduceStream R s`. -/
theorem feedBytes_eq_combine {M : Type} (R : StreamReducer M) (acc : M) (s : ByteStream) :
    feedBytes R acc s = R.monoid.combine acc (reduceStream R s) := by
  induction s generalizing acc with
  | nil =>
    simp [reduceStream, feedBytes, R.monoid.right_id]
  | cons b bs ih =>
    have h1 := ih (R.monoid.combine acc (R.embed b))
    have h2 := ih (R.monoid.combine R.monoid.empty (R.embed b))
    simp only [reduceStream, feedBytes_cons] at h2 ⊢
    rw [h1, h2, R.monoid.left_id, R.monoid.assoc]
    rfl

/-- Theorem 2: `reduceStream` is a monoid homomorphism from `(ByteStream, ++)` to `R.monoid`. -/
theorem reduceStream_append {M : Type} (R : StreamReducer M) (s₁ s₂ : ByteStream) :
    reduceStream R (s₁ ++ s₂) = R.monoid.combine (reduceStream R s₁) (reduceStream R s₂) := by
  unfold reduceStream
  rw [feedBytes_append, feedBytes_eq_combine]
  rfl

theorem foldl_feedBytes_eq {M : Type} (R : StreamReducer M) (acc : M) (chunks : ChunkedStream) :
    chunks.foldl (feedBytes R) acc = feedBytes R acc (flattenChunks chunks) := by
  induction chunks generalizing acc with
  | nil => rfl
  | cons c cs ih =>
    simp only [List.foldl_cons, flattenChunks_cons]
    rw [ih (feedBytes R acc c), feedBytes_append]

/-- Theorem 3: Sequential chunked streaming is strictly invariant to chunk boundaries. -/
theorem reduceChunkedSeq_chunk_invariant {M : Type} (R : StreamReducer M) (chunks : ChunkedStream) :
    reduceChunkedSeq R chunks = reduceStream R (flattenChunks chunks) :=
  foldl_feedBytes_eq R R.monoid.empty chunks

theorem foldl_combine_map_eq {M : Type} (R : StreamReducer M) (acc : M) (chunks : ChunkedStream) :
    (chunks.map (reduceStream R)).foldl R.monoid.combine acc =
      R.monoid.combine acc (reduceStream R (flattenChunks chunks)) := by
  induction chunks generalizing acc with
  | nil =>
    simp [flattenChunks, reduceStream, feedBytes, R.monoid.right_id]
  | cons c cs ih =>
    simp only [List.map_cons, List.foldl_cons, flattenChunks_cons]
    rw [ih (R.monoid.combine acc (reduceStream R c)), reduceStream_append, R.monoid.assoc]

/-- Theorem 4: Parallel chunk-local map-reduce equals sequential single-byte reduction. -/
theorem reduceChunksParLeft_eq_reduceStream {M : Type} (R : StreamReducer M)
    (chunks : ChunkedStream) :
    reduceChunksParLeft R chunks = reduceStream R (flattenChunks chunks) := by
  unfold reduceChunksParLeft
  rw [foldl_combine_map_eq, R.monoid.left_id]

/-- Theorem 5: Arbitrary binary parallel merge tree topology produces the exact sequential result. -/
theorem reduceTreePar_eq_reduceStream {M : Type} (R : StreamReducer M)
    (t : MergeTree ByteStream) :
    reduceTreePar R t = reduceStream R t.flatten := by
  induction t with
  | leaf c => rfl
  | node l r ihl ihr =>
    simp only [reduceTreePar, MergeTree.flatten]
    rw [ihl, ihr, ← reduceStream_append]

/-- Theorem 6: Chunk-size invariance between any two positive buffer sizes `k₁, k₂`. -/
theorem reduceStream_chunkBy_invariant {M : Type} (R : StreamReducer M)
    (k₁ k₂ : Nat) (hk₁ : 0 < k₁) (hk₂ : 0 < k₂) (s : ByteStream) :
    reduceChunksParLeft R (chunkBy k₁ s) = reduceChunksParLeft R (chunkBy k₂ s) := by
  rw [reduceChunksParLeft_eq_reduceStream, reduceChunksParLeft_eq_reduceStream,
      flattenChunks_chunkBy k₁ hk₁ s, flattenChunks_chunkBy k₂ hk₂ s]

/-! ## Section 3: Concrete POSIX Coreutils Streaming Reducers -/

/-! ### 3A. Modular Polynomial Rolling Hash Monoid & Block-Buffered Streaming Hasher -/

/-- Prime modulus `65521` (largest 16-bit prime, as in Adler/modular rolling checksums). -/
def HASH_MOD : Nat := 65521

/-- Polynomial rolling hash base `257` (coprime to `65521`). -/
def HASH_BASE : Nat := 257

/-- Strict monoid state for length-tracked modular polynomial hashing:
    `digest = (∑ bᵢ · BASE^(n-1-i)) mod HASH_MOD` and `scale = BASE^n mod HASH_MOD`. -/
structure PolyHashState where
  digest : Fin HASH_MOD
  scale  : Fin HASH_MOD
  deriving DecidableEq, Repr

def PolyHashState.empty : PolyHashState :=
  ⟨⟨0, by decide⟩, ⟨1, by decide⟩⟩

def PolyHashState.combine (a b : PolyHashState) : PolyHashState :=
  ⟨⟨(a.digest.val * b.scale.val + b.digest.val) % HASH_MOD,
    Nat.mod_lt _ (by decide)⟩,
   ⟨(a.scale.val * b.scale.val) % HASH_MOD,
    Nat.mod_lt _ (by decide)⟩⟩

def PolyHashState.embed (b : Byte) : PolyHashState :=
  ⟨⟨b.toNat % HASH_MOD, Nat.mod_lt _ (by decide)⟩,
   ⟨HASH_BASE % HASH_MOD, Nat.mod_lt _ (by decide)⟩⟩

theorem polyHash_left_id (x : PolyHashState) :
    PolyHashState.combine PolyHashState.empty x = x := by
  cases x with
  | mk d s =>
    simp only [PolyHashState.combine, PolyHashState.empty, Nat.zero_mul, Nat.zero_add, Nat.one_mul]
    congr 1
    · exact Fin.ext (Nat.mod_eq_of_lt d.isLt)
    · exact Fin.ext (Nat.mod_eq_of_lt s.isLt)

theorem polyHash_right_id (x : PolyHashState) :
    PolyHashState.combine x PolyHashState.empty = x := by
  cases x with
  | mk d s =>
    simp only [PolyHashState.combine, PolyHashState.empty, Nat.mul_one, Nat.add_zero]
    congr 1
    · exact Fin.ext (Nat.mod_eq_of_lt d.isLt)
    · exact Fin.ext (Nat.mod_eq_of_lt s.isLt)

theorem mod_mul_left_cancel (a b m : Nat) : ((a % m) * b) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem mod_mul_right_cancel (a b m : Nat) : (a * (b % m)) % m = (a * b) % m := by
  rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]

theorem polyHash_assoc (x y z : PolyHashState) :
    PolyHashState.combine (PolyHashState.combine x y) z =
      PolyHashState.combine x (PolyHashState.combine y z) := by
  cases x with
  | mk xd xs =>
    cases y with
    | mk yd ys =>
      cases z with
      | mk zd zs =>
        simp only [PolyHashState.combine]
        congr 1
        · apply Fin.ext
          show (((xd.val * ys.val + yd.val) % HASH_MOD) * zs.val + zd.val) % HASH_MOD =
               (xd.val * ((ys.val * zs.val) % HASH_MOD) + (yd.val * zs.val + zd.val) % HASH_MOD) % HASH_MOD
          calc (((xd.val * ys.val + yd.val) % HASH_MOD) * zs.val + zd.val) % HASH_MOD
              = ((((xd.val * ys.val + yd.val) % HASH_MOD) * zs.val) % HASH_MOD + zd.val % HASH_MOD) % HASH_MOD := by
                rw [Nat.add_mod]
            _ = (((xd.val * ys.val + yd.val) * zs.val) % HASH_MOD + zd.val % HASH_MOD) % HASH_MOD := by
                rw [mod_mul_left_cancel]
            _ = ((xd.val * ys.val + yd.val) * zs.val + zd.val) % HASH_MOD := by
                rw [← Nat.add_mod]
            _ = (xd.val * (ys.val * zs.val) + (yd.val * zs.val + zd.val)) % HASH_MOD := by
                rw [Nat.add_mul, Nat.mul_assoc, Nat.add_assoc]
            _ = ((xd.val * (ys.val * zs.val)) % HASH_MOD + (yd.val * zs.val + zd.val) % HASH_MOD) % HASH_MOD := by
                rw [Nat.add_mod]
            _ = ((xd.val * ((ys.val * zs.val) % HASH_MOD)) % HASH_MOD + ((yd.val * zs.val + zd.val) % HASH_MOD) % HASH_MOD) % HASH_MOD := by
                rw [← mod_mul_right_cancel, Nat.mod_mod]
            _ = (xd.val * ((ys.val * zs.val) % HASH_MOD) + (yd.val * zs.val + zd.val) % HASH_MOD) % HASH_MOD := by
                rw [← Nat.add_mod]
        · apply Fin.ext
          show (((xs.val * ys.val) % HASH_MOD) * zs.val) % HASH_MOD =
               (xs.val * ((ys.val * zs.val) % HASH_MOD)) % HASH_MOD
          rw [mod_mul_left_cancel, mod_mul_right_cancel, Nat.mul_assoc]

def polyHashMonoid : StrictMonoid PolyHashState where
  empty    := PolyHashState.empty
  combine  := PolyHashState.combine
  left_id  := polyHash_left_id
  right_id := polyHash_right_id
  assoc    := polyHash_assoc

def polyHashReducer : StreamReducer PolyHashState where
  monoid := polyHashMonoid
  embed  := PolyHashState.embed

/-- Generic `B`-byte block-buffered Merkle-Damgård streaming hasher
    (models POSIX `md5sum`/`sha256sum`/`cksum` incremental `update(chunk)` + `finalize()`). -/
structure BlockCompressor (H : Type) where
  blockSize : Nat
  init      : H
  compress  : H → ByteStream → H
  finalize  : H → ByteStream → Nat → H

structure BlockHashState (H : Type) where
  acc      : H
  buf      : ByteStream
  totalLen : Nat
  deriving DecidableEq, Repr

def BlockHashState.init {H : Type} (C : BlockCompressor H) : BlockHashState H :=
  ⟨C.init, [], 0⟩

/-- Feed a single byte into a block-buffered hasher, compressing whenever `buf` reaches `blockSize`. -/
def blockStepByte {H : Type} (C : BlockCompressor H) (st : BlockHashState H) (b : Byte) :
    BlockHashState H :=
  let nextBuf := st.buf ++ [b]
  if nextBuf.length == C.blockSize then
    ⟨C.compress st.acc nextBuf, [], st.totalLen + 1⟩
  else
    ⟨st.acc, nextBuf, st.totalLen + 1⟩

def blockFeed {H : Type} (C : BlockCompressor H) (st : BlockHashState H) (s : ByteStream) :
    BlockHashState H :=
  s.foldl (blockStepByte C) st

def blockDigest {H : Type} (C : BlockCompressor H) (st : BlockHashState H) : H :=
  C.finalize st.acc st.buf st.totalLen

theorem blockFeed_append {H : Type} (C : BlockCompressor H) (st : BlockHashState H)
    (s₁ s₂ : ByteStream) :
    blockFeed C st (s₁ ++ s₂) = blockFeed C (blockFeed C st s₁) s₂ := by
  induction s₁ generalizing st with
  | nil => rfl
  | cons b bs ih =>
    simp only [List.cons_append, blockFeed, List.foldl_cons]
    exact ih (blockStepByte C st b)

/-- Theorem 7: Block-buffered streaming digest (`md5sum`/`sha256sum`) is strictly chunk-size invariant. -/
theorem blockFeed_chunk_invariant {H : Type} (C : BlockCompressor H) (chunks : ChunkedStream) :
    blockDigest C (chunks.foldl (blockFeed C) (BlockHashState.init C)) =
      blockDigest C (blockFeed C (BlockHashState.init C) (flattenChunks chunks)) := by
  suffices h : ∀ (st : BlockHashState H) (cs : ChunkedStream),
      cs.foldl (blockFeed C) st = blockFeed C st (flattenChunks cs) by
    rw [h]
  intro st cs
  induction cs generalizing st with
  | nil => rfl
  | cons c rest ih =>
    simp only [List.foldl_cons, flattenChunks_cons]
    rw [ih (blockFeed C st c), blockFeed_append]

/-! ### 3B. POSIX `wc -l -w -c` Exact Associative Monoid (`WordFlux` + `WcState`) -/

/-- POSIX ASCII whitespace predicate (`' '`, `'\t'`, `'\n'`, `'\v'`, `'\f'`, `'\r'`). -/
def isPosixSpace (b : Byte) : Bool :=
  b == 0x20 || b == 0x09 || b == 0x0A || b == 0x0B || b == 0x0C || b == 0x0D

/-- POSIX newline byte (`'\n' = 0x0A`). -/
def isNewline (b : Byte) : Bool := b == 0x0A

/-- Subtraction-free Guy Steele `WordFlux` monoid for exact parallel word counting:
    - `empty`: 0 bytes seen
    - `allNonWs`: non-empty run of strictly non-whitespace bytes
    - `span l m r`: chunk with at least one whitespace byte, tracking whether
      a non-ws prefix (`l`) or suffix (`r`) touches the boundary, plus `m` complete
      interior words strictly between the first and last whitespace byte. -/
inductive WordFlux where
  | empty
  | allNonWs
  | span (leftNonWs : Bool) (midWords : Nat) (rightNonWs : Bool)
  deriving DecidableEq, Repr

def WordFlux.combine : WordFlux → WordFlux → WordFlux
  | .empty,          y               => y
  | x,               .empty          => x
  | .allNonWs,       .allNonWs       => .allNonWs
  | .allNonWs,       .span _ m r     => .span true m r
  | .span l m _,     .allNonWs       => .span l m true
  | .span l₁ m₁ r₁,  .span l₂ m₂ r₂  =>
      .span l₁ (m₁ + m₂ + (if r₁ || l₂ then 1 else 0)) r₂

def WordFlux.wordCount : WordFlux → Nat
  | .empty      => 0
  | .allNonWs   => 1
  | .span l m r => (if l then 1 else 0) + m + (if r then 1 else 0)

def WordFlux.embed (b : Byte) : WordFlux :=
  if isPosixSpace b then .span false 0 false else .allNonWs

theorem wordFlux_left_id (x : WordFlux) : WordFlux.combine .empty x = x := rfl

theorem wordFlux_right_id (x : WordFlux) : WordFlux.combine x .empty = x := by
  cases x <;> rfl

theorem wordFlux_assoc (x y z : WordFlux) :
    WordFlux.combine (WordFlux.combine x y) z = WordFlux.combine x (WordFlux.combine y z) := by
  cases x with
  | empty => rfl
  | allNonWs =>
    cases y with
    | empty => rfl
    | allNonWs =>
      cases z <;> rfl
    | span l₂ m₂ r₂ =>
      cases z <;> rfl
  | span l₁ m₁ r₁ =>
    cases y with
    | empty => rfl
    | allNonWs =>
      cases z with
      | empty => rfl
      | allNonWs => rfl
      | span l₃ m₃ r₃ =>
        simp [WordFlux.combine]
    | span l₂ m₂ r₂ =>
      cases z with
      | empty => rfl
      | allNonWs => rfl
      | span l₃ m₃ r₃ =>
        simp only [WordFlux.combine]
        congr 1
        omega

/-- Full POSIX `wc -l -w -c` state combining byte count, line count, and `WordFlux`. -/
structure WcState where
  bytes : Nat
  lines : Nat
  flux  : WordFlux
  deriving DecidableEq, Repr

def WcState.empty : WcState := ⟨0, 0, .empty⟩

def WcState.combine (a b : WcState) : WcState :=
  ⟨a.bytes + b.bytes, a.lines + b.lines, WordFlux.combine a.flux b.flux⟩

def WcState.embed (b : Byte) : WcState :=
  ⟨1, if isNewline b then 1 else 0, WordFlux.embed b⟩

def WcState.wordCount (st : WcState) : Nat := st.flux.wordCount

def wcMonoid : StrictMonoid WcState where
  empty := WcState.empty
  combine := WcState.combine
  left_id x := by
    cases x
    simp [WcState.combine, WcState.empty, wordFlux_left_id]
  right_id x := by
    cases x
    simp [WcState.combine, WcState.empty, wordFlux_right_id]
  assoc x y z := by
    cases x; cases y; cases z
    simp [WcState.combine, Nat.add_assoc, wordFlux_assoc]

def wcReducer : StreamReducer WcState where
  monoid := wcMonoid
  embed  := WcState.embed

/-! ### 3C. POSIX Delimited Field-Split Reducer (`cut -d` / `awk -F`) -/

/-- Exact associative monoid for splitting a byte stream on a delimiter byte `delim`.
    - `empty`: 0 bytes seen
    - `single buf`: non-empty fragment with zero delimiters
    - `split first mid last`: fragment containing ≥ 1 delimiter, with leading fragment
      `first`, completed interior fields `mid`, and trailing fragment `last`. -/
inductive FieldSplitState where
  | empty
  | single (buf : ByteStream)
  | split  (first : ByteStream) (mid : List ByteStream) (last : ByteStream)
  deriving DecidableEq, Repr

def FieldSplitState.combine : FieldSplitState → FieldSplitState → FieldSplitState
  | .empty,             y                  => y
  | x,                  .empty             => x
  | .single a,          .single b          => .single (a ++ b)
  | .single a,          .split f m l       => .split (a ++ f) m l
  | .split f m l,       .single b          => .split f m (l ++ b)
  | .split f₁ m₁ l₁,    .split f₂ m₂ l₂    => .split f₁ (m₁ ++ (l₁ ++ f₂) :: m₂) l₂

def FieldSplitState.embed (delim : Byte) (b : Byte) : FieldSplitState :=
  if b == delim then .split [] [] [] else .single [b]

/-- Materialize the final list of delimited fields. -/
def FieldSplitState.toFields : FieldSplitState → List ByteStream
  | .empty       => []
  | .single a    => [a]
  | .split f m l => f :: (m ++ [l])

theorem fieldSplit_left_id (x : FieldSplitState) :
    FieldSplitState.combine .empty x = x := rfl

theorem fieldSplit_right_id (x : FieldSplitState) :
    FieldSplitState.combine x .empty = x := by
  cases x <;> rfl

theorem fieldSplit_assoc (x y z : FieldSplitState) :
    FieldSplitState.combine (FieldSplitState.combine x y) z =
      FieldSplitState.combine x (FieldSplitState.combine y z) := by
  cases x with
  | empty => rfl
  | single a =>
    cases y with
    | empty => rfl
    | single b =>
      cases z with
      | empty => rfl
      | single c => simp [FieldSplitState.combine, List.append_assoc]
      | split f m l => simp [FieldSplitState.combine, List.append_assoc]
    | split f m l =>
      cases z with
      | empty => rfl
      | single c => rfl
      | split f₂ m₂ l₂ => rfl
  | split f₁ m₁ l₁ =>
    cases y with
    | empty => rfl
    | single b =>
      cases z with
      | empty => rfl
      | single c => simp [FieldSplitState.combine, List.append_assoc]
      | split f₂ m₂ l₂ => simp [FieldSplitState.combine, List.append_assoc]
    | split f₂ m₂ l₂ =>
      cases z with
      | empty => rfl
      | single c => rfl
      | split f₃ m₃ l₃ =>
        simp [FieldSplitState.combine, List.append_assoc]

def fieldSplitMonoid : StrictMonoid FieldSplitState where
  empty    := .empty
  combine  := FieldSplitState.combine
  left_id  := fieldSplit_left_id
  right_id := fieldSplit_right_id
  assoc    := fieldSplit_assoc

def fieldSplitReducer (delim : Byte) : StreamReducer FieldSplitState where
  monoid := fieldSplitMonoid
  embed  := FieldSplitState.embed delim

/-! ## Section 4: Deterministic POSIX Exit-Code Lattice & Full Coreutils Pipeline -/

/-- POSIX coreutils exit status hierarchy:
    - `ok` (0): normal completion / match / identical
    - `minor` (1): no match (`grep`), difference (`cmp`/`diff`), non-fatal warning
    - `fatal` (2): I/O error, usage error, invalid input
    - `signal s` (128 + s): terminated by POSIX signal `s` (e.g., `SIGPIPE = 13 → 141`). -/
inductive PosixExitCode where
  | ok
  | minor
  | fatal
  | signal (sig : Nat)
  deriving DecidableEq, Repr

def PosixExitCode.toNat : PosixExitCode → Nat
  | .ok       => 0
  | .minor    => 1
  | .fatal    => 2
  | .signal s => 128 + s

/-- Monotone, associative, commutative, idempotent POSIX exit-code join:
    higher severity always dominates (`ok < minor < fatal < signal`). -/
def PosixExitCode.merge : PosixExitCode → PosixExitCode → PosixExitCode
  | .ok,        y          => y
  | x,          .ok        => x
  | .minor,     .minor     => .minor
  | .minor,     .fatal     => .fatal
  | .minor,     .signal s  => .signal s
  | .fatal,     .minor     => .fatal
  | .fatal,     .fatal     => .fatal
  | .fatal,     .signal s  => .signal s
  | .signal s,  .minor     => .signal s
  | .signal s,  .fatal     => .signal s
  | .signal s₁, .signal s₂ => .signal (Nat.max s₁ s₂)

theorem posixExit_left_id (x : PosixExitCode) : PosixExitCode.merge .ok x = x := rfl

theorem posixExit_right_id (x : PosixExitCode) : PosixExitCode.merge x .ok = x := by
  cases x <;> rfl

theorem posixExit_comm (x y : PosixExitCode) :
    PosixExitCode.merge x y = PosixExitCode.merge y x := by
  cases x <;> cases y <;> simp [PosixExitCode.merge, Nat.max_comm]

theorem posixExit_idem (x : PosixExitCode) :
    PosixExitCode.merge x x = x := by
  cases x <;> simp [PosixExitCode.merge]

theorem posixExit_assoc (x y z : PosixExitCode) :
    PosixExitCode.merge (PosixExitCode.merge x y) z =
      PosixExitCode.merge x (PosixExitCode.merge y z) := by
  cases x <;> cases y <;> cases z <;> simp [PosixExitCode.merge, Nat.max_assoc]

/-- Theorem 8: POSIX exit-code merging preserves fatal/signal errors monotonically. -/
theorem posixExit_monotone_toNat (x y : PosixExitCode) :
    x.toNat ≤ (PosixExitCode.merge x y).toNat ∧
    y.toNat ≤ (PosixExitCode.merge x y).toNat := by
  cases x <;> cases y <;> simp [PosixExitCode.merge, PosixExitCode.toNat, Nat.le_max_left, Nat.le_max_right] <;> omega

def posixExitMonoid : StrictMonoid PosixExitCode where
  empty    := .ok
  combine  := PosixExitCode.merge
  left_id  := posixExit_left_id
  right_id := posixExit_right_id
  assoc    := posixExit_assoc

/-- Byte-level exit classifier (e.g., flag NUL byte `0x00` as minor warning in text-only filter). -/
def textByteExit (rejectNul : Bool) (b : Byte) : PosixExitCode :=
  if rejectNul && b == 0x00 then .minor else .ok

def posixExitReducer (rejectNul : Bool) : StreamReducer PosixExitCode where
  monoid := posixExitMonoid
  embed  := textByteExit rejectNul

/-- Combined full POSIX coreutils streaming pipeline state:
    `(PosixExitCode × PolyHashState) × (WcState × FieldSplitState)`. -/
abbrev CoreutilsPipelineState :=
  (PosixExitCode × PolyHashState) × (WcState × FieldSplitState)

def coreutilsPipelineMonoid : StrictMonoid CoreutilsPipelineState :=
  StrictMonoid.prod
    (StrictMonoid.prod posixExitMonoid polyHashMonoid)
    (StrictMonoid.prod wcMonoid fieldSplitMonoid)

def coreutilsPipelineReducer (delim : Byte) (rejectNul : Bool) :
    StreamReducer CoreutilsPipelineState where
  monoid := coreutilsPipelineMonoid
  embed  := fun b =>
    ((textByteExit rejectNul b, PolyHashState.embed b),
     (WcState.embed b, FieldSplitState.embed delim b))

/-! ## Section 5: Fail-Closed Static Verifier Gate & Whole-Pipeline Soundness -/

/-- Static execution configuration for a chunked/parallel POSIX coreutils streaming pipeline. -/
structure StreamPipelineSpec where
  chunkSize                : Nat
  delim                    : Byte
  rejectNul                : Bool
  strictMonoidMerge        : Bool
  deterministicExitLattice : Bool
  deriving DecidableEq, Repr

/-- Fail-closed static eligibility gate for chunked and parallel POSIX streaming execution. -/
def verifyStreamPipeline (spec : StreamPipelineSpec) : Bool :=
  (spec.chunkSize > 0) &&
  spec.strictMonoidMerge &&
  spec.deterministicExitLattice

/-- Theorem 9 (Main End-to-End Soundness):
    Whenever `verifyStreamPipeline spec = true`, fixed-size chunked parallel execution
    and arbitrary binary parallel merge trees produce the exact bit-identical
    `(PosixExitCode, PolyHashState, WcState, FieldSplitState)` output as sequential
    single-byte POSIX execution on every byte stream `s`. -/
theorem verifyStreamPipeline_sound (spec : StreamPipelineSpec)
    (hOk : verifyStreamPipeline spec = true) (s : ByteStream)
    (t : MergeTree ByteStream) (ht : t.flatten = s) :
    let R := coreutilsPipelineReducer spec.delim spec.rejectNul
    reduceChunksParLeft R (chunkBy spec.chunkSize s) = reduceStream R s ∧
    reduceChunkedSeq R (chunkBy spec.chunkSize s) = reduceStream R s ∧
    reduceTreePar R t = reduceStream R s := by
  have hChunkPos : 0 < spec.chunkSize := by
    unfold verifyStreamPipeline at hOk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hOk
    exact hOk.1.1
  refine ⟨?_, ?_, ?_⟩
  · rw [reduceChunksParLeft_eq_reduceStream, flattenChunks_chunkBy spec.chunkSize hChunkPos s]
  · rw [reduceChunkedSeq_chunk_invariant, flattenChunks_chunkBy spec.chunkSize hChunkPos s]
  · rw [reduceTreePar_eq_reduceStream, ht]

/-! ## Section 6: Concrete Positive Witnesses & Fail-Closed Negative Controls -/

/-- Helper byte constants for concrete ASCII test streams. -/
def B_H     : Byte := 0x68 -- 'h'
def B_E     : Byte := 0x65 -- 'e'
def B_L     : Byte := 0x6C -- 'l'
def B_O     : Byte := 0x6F -- 'o'
def B_W     : Byte := 0x77 -- 'w'
def B_R     : Byte := 0x72 -- 'r'
def B_D     : Byte := 0x64 -- 'd'
def B_SP    : Byte := 0x20 -- ' '
def B_NL    : Byte := 0x0A -- '\n'
def B_COMMA : Byte := 0x2C -- ','

/-- Sample stream `"hello,world\n"` (12 bytes, 1 line, 1 word, 2 comma-delimited fields). -/
def sampleStream : ByteStream :=
  [B_H, B_E, B_L, B_L, B_O, B_COMMA, B_W, B_O, B_R, B_L, B_D, B_NL]

/-- Sample stream `"hello world\n"` (12 bytes, 1 line, 2 words). -/
def sampleWords : ByteStream :=
  [B_H, B_E, B_L, B_L, B_O, B_SP, B_W, B_O, B_R, B_L, B_D, B_NL]

def posSpec : StreamPipelineSpec :=
  { chunkSize := 3
    delim := B_COMMA
    rejectNul := true
    strictMonoidMerge := true
    deterministicExitLattice := true }

/-- Positive Witness 1: Pipeline gate accepts `posSpec` and 3-byte chunked parallel
    execution matches 5-byte chunked execution and sequential execution bit-for-bit. -/
theorem witness_pos1_chunk_size_parity :
    verifyStreamPipeline posSpec = true ∧
    reduceChunksParLeft (coreutilsPipelineReducer B_COMMA true) (chunkBy 3 sampleStream) =
      reduceStream (coreutilsPipelineReducer B_COMMA true) sampleStream ∧
    reduceChunksParLeft (coreutilsPipelineReducer B_COMMA true) (chunkBy 5 sampleStream) =
      reduceStream (coreutilsPipelineReducer B_COMMA true) sampleStream ∧
    (reduceStream wcReducer sampleWords).bytes = 12 ∧
    (reduceStream wcReducer sampleWords).lines = 1 ∧
    (reduceStream wcReducer sampleWords).wordCount = 2 ∧
    (reduceStream (fieldSplitReducer B_COMMA) sampleStream).toFields =
      [[B_H, B_E, B_L, B_L, B_O], [B_W, B_O, B_R, B_L, B_D, B_NL]] := by
  decide

/-- Positive Witness 2: Unbalanced parallel merge tree over arbitrary split boundaries
    produces exact parity with sequential single-byte execution. -/
def sampleTree : MergeTree ByteStream :=
  .node
    (.leaf [B_H, B_E])
    (.node (.leaf [B_L, B_L, B_O, B_COMMA, B_W]) (.leaf [B_O, B_R, B_L, B_D, B_NL]))

theorem witness_pos2_parallel_tree_parity :
    sampleTree.flatten = sampleStream ∧
    reduceTreePar (coreutilsPipelineReducer B_COMMA true) sampleTree =
      reduceStream (coreutilsPipelineReducer B_COMMA true) sampleStream := by
  decide

/-! ### Fail-Closed Negative-Control Counterexample Theorems -/

/-- Negative Control 1: A naive parallel `wc` that simply adds per-chunk word counts
    without boundary stitching (`WordFlux`) over-counts whenever a word crosses a chunk
    boundary (`["hel", "lo"]` yields `2 ≠ 1`), and the static gate rejects `strictMonoidMerge = false`. -/
def naiveParWordCount (chunks : ChunkedStream) : Nat :=
  chunks.foldl (fun acc c => acc + (reduceStream wcReducer c).wordCount) 0

def negSpecNonMonoid : StreamPipelineSpec :=
  { posSpec with strictMonoidMerge := false }

def splitHelloChunks : ChunkedStream :=
  [[B_H, B_E, B_L], [B_L, B_O]]

theorem control_neg1_naive_wordcount_chunk_split_diverges :
    verifyStreamPipeline negSpecNonMonoid = false ∧
    naiveParWordCount splitHelloChunks = 2 ∧
    (reduceStream wcReducer (flattenChunks splitHelloChunks)).wordCount = 1 ∧
    naiveParWordCount splitHelloChunks ≠
      (reduceStream wcReducer (flattenChunks splitHelloChunks)).wordCount := by
  decide

/-- Negative Control 2: A naive chunk-local field splitter that appends per-chunk field lists
    without stitching boundary fragments fabricates phantom fields on `["hel", "lo,world\n"]`
    (3 fields instead of 2). -/
def naiveParFieldSplit (delim : Byte) (chunks : ChunkedStream) : List ByteStream :=
  chunks.foldl (fun acc c => acc ++ (reduceStream (fieldSplitReducer delim) c).toFields) []

def splitCsvChunks : ChunkedStream :=
  [[B_H, B_E, B_L], [B_L, B_O, B_COMMA, B_W, B_O, B_R, B_L, B_D, B_NL]]

theorem control_neg2_naive_fieldsplit_chunk_boundary_diverges :
    (naiveParFieldSplit B_COMMA splitCsvChunks).length = 3 ∧
    (reduceStream (fieldSplitReducer B_COMMA) (flattenChunks splitCsvChunks)).toFields.length = 2 ∧
    naiveParFieldSplit B_COMMA splitCsvChunks ≠
      (reduceStream (fieldSplitReducer B_COMMA) (flattenChunks splitCsvChunks)).toFields := by
  decide

/-- Negative Control 3: A non-monotone last-chunk-wins exit combiner silently drops a fatal
    I/O error (`fatal`, exit 2) in chunk 1 when chunk 2 succeeds (`ok`, exit 0), returning
    `0 ≠ 2`; the static gate rejects `deterministicExitLattice = false`. -/
def naiveLastWinsExit (_a b : PosixExitCode) : PosixExitCode := b

def negSpecBadExit : StreamPipelineSpec :=
  { posSpec with deterministicExitLattice := false }

theorem control_neg3_last_chunk_exit_overwrite_loses_error :
    verifyStreamPipeline negSpecBadExit = false ∧
    (naiveLastWinsExit .fatal .ok).toNat = 0 ∧
    (PosixExitCode.merge .fatal .ok).toNat = 2 ∧
    naiveLastWinsExit .fatal .ok ≠ PosixExitCode.merge .fatal .ok := by
  decide

/-- Negative Control 4: An unscaled hash combiner `(h1 * 257 + h2) % 65521` without
    tracking `BASE^(len)` fails associativity across chunk groupings `[[1, 2], [3]]`
    vs `[[1], [2, 3]]` and diverges from the strict rolling hash monoid. -/
def naiveHashCombine (h1 h2 : Nat) : Nat := (h1 * HASH_BASE + h2) % HASH_MOD

def naiveHashStream (s : ByteStream) : Nat :=
  s.foldl (fun acc b => naiveHashCombine acc b.toNat) 0

def naiveHashTree : MergeTree ByteStream → Nat
  | .leaf c   => naiveHashStream c
  | .node l r => naiveHashCombine (naiveHashTree l) (naiveHashTree r)

def treeLeftGrouped : MergeTree ByteStream :=
  .node (.leaf [1, 2]) (.leaf [3])

def treeRightGrouped : MergeTree ByteStream :=
  .node (.leaf [1]) (.leaf [2, 3])

theorem control_neg4_unscaled_hash_tree_nonassoc_diverges :
    treeLeftGrouped.flatten = treeRightGrouped.flatten ∧
    naiveHashTree treeLeftGrouped ≠ naiveHashTree treeRightGrouped ∧
    (reduceTreePar polyHashReducer treeLeftGrouped).digest =
      (reduceTreePar polyHashReducer treeRightGrouped).digest := by
  decide

end ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound

/-! ## Section 7: Zero-Trust Kernel Axiom Audits (`#guard_msgs in #print axioms`) -/

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.flattenChunks_chunkBy' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.flattenChunks_chunkBy

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.reduceChunkedSeq_chunk_invariant' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.reduceChunkedSeq_chunk_invariant

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.reduceChunksParLeft_eq_reduceStream' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.reduceChunksParLeft_eq_reduceStream

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.reduceTreePar_eq_reduceStream' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.reduceTreePar_eq_reduceStream

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.reduceStream_chunkBy_invariant' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.reduceStream_chunkBy_invariant

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.blockFeed_chunk_invariant' does not depend on any axioms -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.blockFeed_chunk_invariant

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.posixExit_monotone_toNat' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.posixExit_monotone_toNat

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.verifyStreamPipeline_sound' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.verifyStreamPipeline_sound

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.control_neg1_naive_wordcount_chunk_split_diverges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.control_neg1_naive_wordcount_chunk_split_diverges

/-- info: 'ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.control_neg4_unscaled_hash_tree_nonassoc_diverges' depends on axioms: [propext] -/
#guard_msgs in
#print axioms ZedVerify.CoreutilsPosixExitAndStreamDeterminismSound.control_neg4_unscaled_hash_tree_nonassoc_diverges
