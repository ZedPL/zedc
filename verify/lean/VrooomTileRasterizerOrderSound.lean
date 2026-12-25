/-!
===============================================================================
  VROOOM Wave O24 — Zero-Trust Standalone Lean 4.36.0 Formalization
  File: `verify/lean/VrooomTileRasterizerOrderSound.lean`
  Repository: `ZedPL/zedc`

  SUBJECT:
  Deterministic tile-binned software Vulkan 1.4 triangle rasterization and
  early-Z depth-buffer order independence across tiles (mirroring VROOOM's
  `benchmarks/c_vs_zed/vulkan_sw_rast/vulkan_sw_rast.zed` and the Vulkan 1.4
  rasterization / Early-Z specification).

  CONTENTS:
    Part 1  — Screen Grid, Tile Partition & Bijective Linear Indexing
    Part 2  — Exact 2× Integer Edge Functions, Top-Left Rule & 4-Corner Reject
    Part 3  — Vulkan 1.4 Fragment Pipeline, Early-Z vs. Late-Z & Pixel Locality
    Part 4  — Barycentric BBox Completeness, Tile Binning, Global & Tiled Passes
    Part 5  — Cross-Tile Order Independence & Parallel Tile Merge Soundness
    Part 6  — Master Equivalence (Tile-Binned Early-Z == Global Late-Z)
    Part 7  — Intra-Tile Triangle Order Independence & Depth-Buffer Ties
    Part 8  — Bounded Tile-Bin Capacity & Deterministic FNV-64 Checksums
    Part 9  — 9 Constructive Negative-Control Counterexamples
    Part 10 — Concrete Multi-Tile End-to-End Witness & Kernel Dependency Audits
===============================================================================
-/

namespace ZedVerify.VrooomTileRasterizerOrderSound

/-!
===============================================================================
  PART 1: SCREEN GRID, TILE PARTITION & BIJECTIVE LINEAR INDEXING
===============================================================================
-/

/-- Framebuffer & tile grid configuration (e.g., `128×128` with `8×8` tiles
    in `vulkan_sw_rast.zed`). -/
structure ScreenConfig where
  width  : Nat
  height : Nat
  tileW  : Nat
  tileH  : Nat
  deriving DecidableEq, Repr

/-- Well-formedness predicate: positive framebuffer dimensions and positive tile dimensions. -/
structure ValidScreenConfig (cfg : ScreenConfig) : Prop where
  tileW_pos  : 0 < cfg.tileW
  tileH_pos  : 0 < cfg.tileH
  width_pos  : 0 < cfg.width
  height_pos : 0 < cfg.height

/-- Number of tiles horizontally (ceiling division to cover any incomplete edge tile). -/
def ScreenConfig.numTilesX (cfg : ScreenConfig) : Nat :=
  (cfg.width + cfg.tileW - 1) / cfg.tileW

/-- Number of tiles vertically (ceiling division to cover any incomplete edge tile). -/
def ScreenConfig.numTilesY (cfg : ScreenConfig) : Nat :=
  (cfg.height + cfg.tileH - 1) / cfg.tileH

/-- Integer pixel coordinate `(px, py)` in screen space. -/
structure Pixel where
  px : Nat
  py : Nat
  deriving DecidableEq, Repr

/-- Integer tile coordinate `(tx, ty)` in the tile grid. -/
structure TileId where
  tx : Nat
  ty : Nat
  deriving DecidableEq, Repr

/-- Predicate: pixel `p` lies inside the framebuffer `[0, width) × [0, height)`. -/
def inScreen (cfg : ScreenConfig) (p : Pixel) : Prop :=
  p.px < cfg.width ∧ p.py < cfg.height

instance (cfg : ScreenConfig) (p : Pixel) : Decidable (inScreen cfg p) :=
  inferInstanceAs (Decidable (p.px < cfg.width ∧ p.py < cfg.height))

/-- Predicate: tile `t` lies inside the tile grid `[0, numTilesX) × [0, numTilesY)`. -/
def inTileGrid (cfg : ScreenConfig) (t : TileId) : Prop :=
  t.tx < cfg.numTilesX ∧ t.ty < cfg.numTilesY

instance (cfg : ScreenConfig) (t : TileId) : Decidable (inTileGrid cfg t) :=
  inferInstanceAs (Decidable (t.tx < cfg.numTilesX ∧ t.ty < cfg.numTilesY))

/-- Canonical owning tile of pixel `p` via integer division `(px / tileW, py / tileH)`. -/
def tileOf (cfg : ScreenConfig) (p : Pixel) : TileId :=
  { tx := p.px / cfg.tileW, ty := p.py / cfg.tileH }

/-- Predicate: pixel `p` belongs to tile `t`'s `[tx*tileW, (tx+1)*tileW) × [ty*tileH, (ty+1)*tileH)` box. -/
def inTile (cfg : ScreenConfig) (t : TileId) (p : Pixel) : Prop :=
  t.tx * cfg.tileW ≤ p.px ∧ p.px < (t.tx + 1) * cfg.tileW ∧
  t.ty * cfg.tileH ≤ p.py ∧ p.py < (t.ty + 1) * cfg.tileH

instance (cfg : ScreenConfig) (t : TileId) (p : Pixel) : Decidable (inTile cfg t p) :=
  inferInstanceAs (Decidable (
    t.tx * cfg.tileW ≤ p.px ∧ p.px < (t.tx + 1) * cfg.tileW ∧
    t.ty * cfg.tileH ≤ p.py ∧ p.py < (t.ty + 1) * cfg.tileH))

/-- Arithmetic characterization of integer division: `k * d ≤ n < (k + 1) * d ↔ n / d = k`. -/
theorem nat_div_eq_iff (n d k : Nat) (hd : 0 < d) :
    k * d ≤ n ∧ n < (k + 1) * d ↔ n / d = k := by
  constructor
  · rintro ⟨hlo, hhi⟩
    have hdiv_ge : k ≤ n / d := by
      have := Nat.div_le_div_right (c := d) hlo
      rw [Nat.mul_div_cancel k hd] at this
      exact this
    have hdiv_lt : n / d < k + 1 := by
      rw [Nat.div_lt_iff_lt_mul hd]
      exact hhi
    omega
  · intro heq
    have hmod := Nat.div_add_mod n d
    have hrem := Nat.mod_lt n hd
    rw [heq] at hmod
    have hmul : k * d = d * k := Nat.mul_comm k d
    have hmul1 : (k + 1) * d = d * k + d := by
      rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm]
    omega

/-- **Tile Ownership Equivalence**:
    Under `ValidScreenConfig cfg`, pixel `p` is in tile `t` iff `tileOf cfg p = t`. -/
theorem inTile_iff_tileOf_eq (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (t : TileId) (p : Pixel) :
    inTile cfg t p ↔ tileOf cfg p = t := by
  unfold inTile tileOf
  have hx := nat_div_eq_iff p.px cfg.tileW t.tx hvalid.tileW_pos
  have hy := nat_div_eq_iff p.py cfg.tileH t.ty hvalid.tileH_pos
  constructor
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    have htx : p.px / cfg.tileW = t.tx := hx.mp ⟨hx0, hx1⟩
    have hty : p.py / cfg.tileH = t.ty := hy.mp ⟨hy0, hy1⟩
    cases t
    simp only [TileId.mk.injEq]
    exact ⟨htx, hty⟩
  · intro heq
    have htx : p.px / cfg.tileW = t.tx := congrArg TileId.tx heq
    have hty : p.py / cfg.tileH = t.ty := congrArg TileId.ty heq
    obtain ⟨hx0, hx1⟩ := hx.mpr htx
    obtain ⟨hy0, hy1⟩ := hy.mpr hty
    exact ⟨hx0, hx1, hy0, hy1⟩

/-- **Tile Disjointness Theorem**:
    Two distinct tiles `t₁ ≠ t₂` never share any pixel `p`. -/
theorem tile_disjoint (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (t₁ t₂ : TileId) (hne : t₁ ≠ t₂) (p : Pixel)
    (h1 : inTile cfg t₁ p) (h2 : inTile cfg t₂ p) : False := by
  have e1 := (inTile_iff_tileOf_eq cfg hvalid t₁ p).mp h1
  have e2 := (inTile_iff_tileOf_eq cfg hvalid t₂ p).mp h2
  exact hne (e1.symm.trans e2)

/-- **Unique Tile Partition Theorem**:
    Every pixel belongs to a unique tile (`tileOf cfg p`). -/
theorem tile_partition_unique (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg) (p : Pixel) :
    inTile cfg (tileOf cfg p) p ∧ ∀ t, inTile cfg t p → t = tileOf cfg p := by
  constructor
  · exact (inTile_iff_tileOf_eq cfg hvalid (tileOf cfg p) p).mpr rfl
  · intro t ht
    exact ((inTile_iff_tileOf_eq cfg hvalid t p).mp ht).symm

/-- Every in-screen pixel maps to an in-grid tile via `tileOf`. -/
theorem tileOf_inTileGrid (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (p : Pixel) (hsc : inScreen cfg p) :
    inTileGrid cfg (tileOf cfg p) := by
  unfold inScreen at hsc
  unfold inTileGrid tileOf ScreenConfig.numTilesX ScreenConfig.numTilesY; dsimp only
  constructor
  · have h1 : p.px + cfg.tileW ≤ cfg.width + cfg.tileW - 1 := by omega
    have h2 : (p.px + cfg.tileW) / cfg.tileW ≤ (cfg.width + cfg.tileW - 1) / cfg.tileW :=
      Nat.div_le_div_right h1
    rw [Nat.add_div_right p.px hvalid.tileW_pos] at h2
    omega
  · have h1 : p.py + cfg.tileH ≤ cfg.height + cfg.tileH - 1 := by omega
    have h2 : (p.py + cfg.tileH) / cfg.tileH ≤ (cfg.height + cfg.tileH - 1) / cfg.tileH :=
      Nat.div_le_div_right h1
    rw [Nat.add_div_right p.py hvalid.tileH_pos] at h2
    omega

/-- Linear pixel index `py * width + px` (mirrors `pix = py * 128 + px` in `vulkan_sw_rast.zed`). -/
def pixelIdx (cfg : ScreenConfig) (p : Pixel) : Nat :=
  p.py * cfg.width + p.px

/-- Linear tile index `ty * numTilesX + tx` (mirrors `tid = ty * 16 + tx` in `vulkan_sw_rast.zed`). -/
def tileIdx (cfg : ScreenConfig) (t : TileId) : Nat :=
  t.ty * cfg.numTilesX + t.tx

/-- Injectivity of linear pixel indexing on in-screen pixels. -/
theorem pixelIdx_inj (cfg : ScreenConfig) (p₁ p₂ : Pixel)
    (h1 : inScreen cfg p₁) (h2 : inScreen cfg p₂)
    (heq : pixelIdx cfg p₁ = pixelIdx cfg p₂) :
    p₁ = p₂ := by
  unfold pixelIdx at heq
  unfold inScreen at h1 h2
  have hpy : p₁.py = p₂.py := by
    rcases Nat.lt_trichotomy p₁.py p₂.py with hlt | heq' | hgt
    · have hle : p₁.py + 1 ≤ p₂.py := hlt
      have hmul : (p₁.py + 1) * cfg.width ≤ p₂.py * cfg.width := Nat.mul_le_mul_right cfg.width hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · exact heq'
    · have hle : p₂.py + 1 ≤ p₁.py := hgt
      have hmul : (p₂.py + 1) * cfg.width ≤ p₁.py * cfg.width := Nat.mul_le_mul_right cfg.width hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have hpx : p₁.px = p₂.px := by
    rw [hpy] at heq
    omega
  cases p₁; cases p₂
  simp only [Pixel.mk.injEq]
  exact ⟨hpx, hpy⟩

/-- Injectivity of linear tile indexing on in-grid tiles. -/
theorem tileIdx_inj (cfg : ScreenConfig) (t₁ t₂ : TileId)
    (h1 : inTileGrid cfg t₁) (h2 : inTileGrid cfg t₂)
    (heq : tileIdx cfg t₁ = tileIdx cfg t₂) :
    t₁ = t₂ := by
  unfold tileIdx at heq
  unfold inTileGrid at h1 h2
  have hty : t₁.ty = t₂.ty := by
    rcases Nat.lt_trichotomy t₁.ty t₂.ty with hlt | heq' | hgt
    · have hle : t₁.ty + 1 ≤ t₂.ty := hlt
      have hmul : (t₁.ty + 1) * cfg.numTilesX ≤ t₂.ty * cfg.numTilesX :=
        Nat.mul_le_mul_right cfg.numTilesX hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
    · exact heq'
    · have hle : t₂.ty + 1 ≤ t₁.ty := hgt
      have hmul : (t₂.ty + 1) * cfg.numTilesX ≤ t₁.ty * cfg.numTilesX :=
        Nat.mul_le_mul_right cfg.numTilesX hle
      rw [Nat.add_mul, Nat.one_mul] at hmul
      omega
  have htx : t₁.tx = t₂.tx := by
    rw [hty] at heq
    omega
  cases t₁; cases t₂
  simp only [TileId.mk.injEq]
  exact ⟨htx, hty⟩

/-- Enumerate all `tileW * tileH` pixels in tile `t` in row-major order. -/
def tilePixels (cfg : ScreenConfig) (t : TileId) : List Pixel :=
  (List.range cfg.tileH).flatMap fun dy =>
    (List.range cfg.tileW).map fun dx =>
      { px := t.tx * cfg.tileW + dx, py := t.ty * cfg.tileH + dy }

/-- Exact membership characterization of `tilePixels`. -/
theorem mem_tilePixels_iff (cfg : ScreenConfig) (t : TileId) (p : Pixel) :
    p ∈ tilePixels cfg t ↔ inTile cfg t p := by
  unfold tilePixels inTile
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨dy, hdy, dx, hdx, heq⟩
    rw [← heq]; dsimp only
    have hxw : (t.tx + 1) * cfg.tileW = t.tx * cfg.tileW + cfg.tileW := by rw [Nat.add_mul, Nat.one_mul]
    have hyh : (t.ty + 1) * cfg.tileH = t.ty * cfg.tileH + cfg.tileH := by rw [Nat.add_mul, Nat.one_mul]
    omega
  · rintro ⟨hx0, hx1, hy0, hy1⟩
    have hxw : (t.tx + 1) * cfg.tileW = t.tx * cfg.tileW + cfg.tileW := by rw [Nat.add_mul, Nat.one_mul]
    have hyh : (t.ty + 1) * cfg.tileH = t.ty * cfg.tileH + cfg.tileH := by rw [Nat.add_mul, Nat.one_mul]
    refine ⟨p.py - t.ty * cfg.tileH, by omega, p.px - t.tx * cfg.tileW, by omega, ?_⟩
    cases p
    simp only [Pixel.mk.injEq] at *
    omega

/-- Helper: `List.flatMap` over a `Nodup` list of pairwise-disjoint `Nodup` lists is `Nodup`. -/
theorem nodup_flatMap_of_disjoint {α β : Type} (l : List α) (f : α → List β)
    (hl : l.Nodup)
    (hf : ∀ a ∈ l, (f a).Nodup)
    (hdisj : ∀ a₁ ∈ l, ∀ a₂ ∈ l, a₁ ≠ a₂ → ∀ b, b ∈ f a₁ → b ∉ f a₂) :
    (l.flatMap f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    obtain ⟨ha_not, hrest_nd⟩ := hl
    simp only [List.flatMap_cons]
    rw [List.nodup_append]
    refine ⟨hf a (List.mem_cons_self ..), ?_, ?_⟩
    · exact ih hrest_nd
        (fun x hx => hf x (List.mem_cons_of_mem a hx))
        (fun x hx y hy hne => hdisj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hne)
    · intro b₁ hb1 b₂ hb2 heq
      subst heq
      rw [List.mem_flatMap] at hb2
      obtain ⟨a₂, ha₂, hba₂⟩ := hb2
      have hne : a ≠ a₂ := fun heq => ha_not (heq ▸ ha₂)
      exact hdisj a (List.mem_cons_self ..) a₂ (List.mem_cons_of_mem a ha₂) hne b₁ hb1 hba₂

/-- Helper: `List.map` of an injective function preserves `Nodup`. -/
theorem nodup_map_of_inj {α β : Type} (f : α → β) (l : List α)
    (hinj : ∀ a₁ a₂, f a₁ = f a₂ → a₁ = a₂) (hl : l.Nodup) :
    (l.map f).Nodup := by
  induction l with
  | nil => simp
  | cons a rest ih =>
    rw [List.nodup_cons] at hl
    simp only [List.map_cons, List.nodup_cons, List.mem_map]
    refine ⟨?_, ih hl.2⟩
    rintro ⟨a', ha', heq⟩
    have := hinj a' a heq
    subst this
    exact hl.1 ha'

/-- `tilePixels cfg t` contains no duplicate pixels. -/
theorem tilePixels_nodup (cfg : ScreenConfig) (t : TileId) :
    (tilePixels cfg t).Nodup := by
  unfold tilePixels
  apply nodup_flatMap_of_disjoint _ _ (List.nodup_range)
  · intro dy _
    apply nodup_map_of_inj _ _ _ (List.nodup_range)
    intro x₁ x₂ heq
    simp only [Pixel.mk.injEq] at heq
    omega
  · intro dy₁ _ dy₂ _ hne p h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨dx₁, _, e1⟩ := h1
    obtain ⟨dx₂, _, e2⟩ := h2
    have hpy1 : p.py = t.ty * cfg.tileH + dy₁ := by rw [← e1]
    have hpy2 : p.py = t.ty * cfg.tileH + dy₂ := by rw [← e2]
    omega

/-- Enumerate all in-grid tiles in row-major order. -/
def allTiles (cfg : ScreenConfig) : List TileId :=
  (List.range cfg.numTilesY).flatMap fun ty =>
    (List.range cfg.numTilesX).map fun tx =>
      { tx := tx, ty := ty }

/-- Exact membership characterization of `allTiles`. -/
theorem mem_allTiles_iff (cfg : ScreenConfig) (t : TileId) :
    t ∈ allTiles cfg ↔ inTileGrid cfg t := by
  unfold allTiles inTileGrid
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨ty, hty, tx, htx, heq⟩
    rw [← heq]
    exact ⟨htx, hty⟩
  · rintro ⟨htx, hty⟩
    refine ⟨t.ty, hty, t.tx, htx, ?_⟩
    cases t; rfl

/-- `allTiles cfg` contains no duplicate tiles. -/
theorem allTiles_nodup (cfg : ScreenConfig) :
    (allTiles cfg).Nodup := by
  unfold allTiles
  apply nodup_flatMap_of_disjoint _ _ (List.nodup_range)
  · intro ty _
    apply nodup_map_of_inj _ _ _ (List.nodup_range)
    intro x₁ x₂ heq
    simp only [TileId.mk.injEq] at heq
    exact heq.1
  · intro ty₁ _ ty₂ _ hne t h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨tx₁, _, e1⟩ := h1
    obtain ⟨tx₂, _, e2⟩ := h2
    have h1y : t.ty = ty₁ := by rw [← e1]
    have h2y : t.ty = ty₂ := by rw [← e2]
    exact hne (h1y.symm.trans h2y)

/-- Enumerate all in-screen pixels in row-major order. -/
def screenPixels (cfg : ScreenConfig) : List Pixel :=
  (List.range cfg.height).flatMap fun py =>
    (List.range cfg.width).map fun px =>
      { px := px, py := py }

/-- Exact membership characterization of `screenPixels`. -/
theorem mem_screenPixels_iff (cfg : ScreenConfig) (p : Pixel) :
    p ∈ screenPixels cfg ↔ inScreen cfg p := by
  unfold screenPixels inScreen
  simp only [List.mem_flatMap, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨py, hpy, px, hpx, heq⟩
    rw [← heq]
    exact ⟨hpx, hpy⟩
  · rintro ⟨hpx, hpy⟩
    refine ⟨p.py, hpy, p.px, hpx, ?_⟩
    cases p; rfl

/-- `screenPixels cfg` contains no duplicate pixels. -/
theorem screenPixels_nodup (cfg : ScreenConfig) :
    (screenPixels cfg).Nodup := by
  unfold screenPixels
  apply nodup_flatMap_of_disjoint _ _ (List.nodup_range)
  · intro py _
    apply nodup_map_of_inj _ _ _ (List.nodup_range)
    intro x₁ x₂ heq
    simp only [Pixel.mk.injEq] at heq
    exact heq.1
  · intro py₁ _ py₂ _ hne p h1 h2
    simp only [List.mem_map] at h1 h2
    obtain ⟨px₁, _, e1⟩ := h1
    obtain ⟨px₂, _, e2⟩ := h2
    have h1y : p.py = py₁ := by rw [← e1]
    have h2y : p.py = py₂ := by rw [← e2]
    exact hne (h1y.symm.trans h2y)

/-!
===============================================================================
  PART 2: EXACT 2× INTEGER EDGE FUNCTIONS, TOP-LEFT RULE & 4-CORNER REJECT
===============================================================================
-/

/-- 2D point in exact 2× integer subpixel coordinates (so half-integer pixel center
    `(px + 0.5, py + 0.5)` is represented losslessly as `(2*px + 1, 2*py + 1)`). -/
structure Point2D where
  x : Int
  y : Int
  deriving DecidableEq, Repr

/-- Exact 2× integer pixel center `(2*px + 1, 2*py + 1)`. -/
def pixelCenter (p : Pixel) : Point2D :=
  { x := 2 * (p.px : Int) + 1, y := 2 * (p.py : Int) + 1 }

/-- Exact 2D signed edge function (mirrors `edge_fn` in `vulkan_sw_rast.zed`):
    `(b.x - a.x) * (p.y - a.y) - (b.y - a.y) * (p.x - a.x)`. -/
def edgeFn (a b p : Point2D) : Int :=
  (b.x - a.x) * (p.y - a.y) - (b.y - a.y) * (p.x - a.x)

/-- Anti-symmetry of the edge function when reversing edge orientation `a ↔ b`. -/
theorem edgeFn_swap (a b p : Point2D) :
    edgeFn b a p = - edgeFn a b p := by
  unfold edgeFn
  grind

/-- Triangle screen-space geometry with cached tile bounding-box bounds. -/
structure TriGeom where
  v0    : Point2D
  v1    : Point2D
  v2    : Point2D
  minTx : Nat
  maxTx : Nat
  minTy : Nat
  maxTy : Nat
  deriving DecidableEq, Repr

/-- Twice signed triangle area `edgeFn v0 v1 v2` (`> 0` for front-facing CCW triangles). -/
def TriGeom.area2 (g : TriGeom) : Int :=
  edgeFn g.v0 g.v1 g.v2

/-- **Barycentric Sum Identity**:
    `edgeFn v1 v2 p + edgeFn v2 v0 p + edgeFn v0 v1 p = g.area2` for every point `p`. -/
theorem edgeFn_sum_eq_area2 (g : TriGeom) (p : Point2D) :
    edgeFn g.v1 g.v2 p + edgeFn g.v2 g.v0 p + edgeFn g.v0 g.v1 p = g.area2 := by
  unfold TriGeom.area2 edgeFn
  grind

/-- Inclusive edge coverage test (`e0 ≥ 0 ∧ e1 ≥ 0 ∧ e2 ≥ 0`, mirrors `vulkan_sw_rast.zed`). -/
def triCoversIncl (g : TriGeom) (p : Point2D) : Bool :=
  decide (edgeFn g.v1 g.v2 p ≥ 0 ∧ edgeFn g.v2 g.v0 p ≥ 0 ∧ edgeFn g.v0 g.v1 p ≥ 0)

/-- **Backface Rejection Theorem**:
    Any back-facing triangle (`g.area2 < 0`) covers zero points under `triCoversIncl`. -/
theorem backface_uncovered (g : TriGeom) (p : Point2D) (hbf : g.area2 < 0) :
    triCoversIncl g p = false := by
  unfold triCoversIncl
  rw [decide_eq_false_iff_not]
  intro ⟨h0, h1, h2⟩
  have hsum := edgeFn_sum_eq_area2 g p
  omega

/-- Vulkan 1.4 Top-Left edge predicate (screen coordinates with `+y` downward):
    An edge `a → b` is a top edge (`a.y = b.y ∧ b.x < a.x`) or a left edge (`a.y < b.y`). -/
def isTopLeftEdge (a b : Point2D) : Bool :=
  decide ((a.y = b.y ∧ b.x < a.x) ∨ a.y < b.y)

/-- Top-left edge coverage: `≥ 0` on top-left edges, strictly `> 0` on bottom-right edges. -/
def edgeCoversTopLeft (a b p : Point2D) : Bool :=
  if isTopLeftEdge a b then decide (edgeFn a b p ≥ 0) else decide (edgeFn a b p > 0)

/-- Vulkan 1.4 exact top-left fill-rule triangle coverage. -/
def triCoversTopLeft (g : TriGeom) (p : Point2D) : Bool :=
  edgeCoversTopLeft g.v1 g.v2 p && edgeCoversTopLeft g.v2 g.v0 p && edgeCoversTopLeft g.v0 g.v1 p

/-- Top-left coverage implies inclusive coverage. -/
theorem triCoversTopLeft_implies_incl (g : TriGeom) (p : Point2D)
    (h : triCoversTopLeft g p = true) :
    triCoversIncl g p = true := by
  unfold triCoversTopLeft at h
  simp only [Bool.and_eq_true] at h
  obtain ⟨⟨h0, h1⟩, h2⟩ := h
  have lift : ∀ a b, edgeCoversTopLeft a b p = true → edgeFn a b p ≥ 0 := by
    intro a b he
    unfold edgeCoversTopLeft at he
    cases htl : isTopLeftEdge a b
    · rw [htl] at he; simp only [Bool.false_eq_true, ↓reduceIte, decide_eq_true_eq] at he; omega
    · rw [htl] at he; simp only [↓reduceIte, decide_eq_true_eq] at he; exact he
  unfold triCoversIncl
  simp only [decide_eq_true_eq]
  exact ⟨lift _ _ h0, lift _ _ h1, lift _ _ h2⟩

/-- **Top-Left Edge Exclusivity**:
    An edge `a → b` and its reverse `b → a` cannot BOTH be top-left edges. -/
theorem isTopLeftEdge_exclusive (a b : Point2D) :
    ¬ (isTopLeftEdge a b = true ∧ isTopLeftEdge b a = true) := by
  unfold isTopLeftEdge
  simp only [decide_eq_true_eq]
  omega

/-- **Top-Left Edge Exhaustiveness**:
    For any non-degenerate edge `a ≠ b`, at least one of `a → b` or `b → a` is a top-left edge. -/
theorem isTopLeftEdge_exhaustive (a b : Point2D) (hne : a ≠ b) :
    isTopLeftEdge a b = true ∨ isTopLeftEdge b a = true := by
  unfold isTopLeftEdge
  simp only [decide_eq_true_eq]
  by_cases hy : a.y = b.y
  · have hx : a.x ≠ b.x := by
      intro hx
      apply hne
      cases a; cases b
      simp only [Point2D.mk.injEq] at *
      exact ⟨hx, hy⟩
    omega
  · omega

/-- **Shared Interior Edge Exclusivity (Zero Double-Shading under Top-Left Rule)**:
    If point `p` lies directly on a shared edge (`edgeFn a b p = 0`), then `edgeCoversTopLeft a b p`
    and `edgeCoversTopLeft b a p` cannot BOTH be true! -/
theorem shared_edge_topLeft_exclusive (a b p : Point2D) (hon : edgeFn a b p = 0) :
    ¬ (edgeCoversTopLeft a b p = true ∧ edgeCoversTopLeft b a p = true) := by
  intro ⟨h1, h2⟩
  have hba : edgeFn b a p = 0 := by rw [edgeFn_swap, hon]; omega
  unfold edgeCoversTopLeft at h1 h2
  cases ht1 : isTopLeftEdge a b <;> cases ht2 : isTopLeftEdge b a
  · rw [ht1, hon] at h1; simp at h1
  · rw [ht1, hon] at h1; simp at h1
  · rw [ht2, hba] at h2; simp at h2
  · exact isTopLeftEdge_exclusive a b ⟨ht1, ht2⟩

/-- **Shared Interior Edge Uniqueness (Crack-Free under Top-Left Rule)**:
    For any non-degenerate shared edge `a ≠ b` and point `p` on the edge (`edgeFn a b p = 0`),
    EXACTLY ONE of `edgeCoversTopLeft a b p` and `edgeCoversTopLeft b a p` is true! -/
theorem shared_edge_topLeft_unique (a b p : Point2D) (hne : a ≠ b) (hon : edgeFn a b p = 0) :
    (edgeCoversTopLeft a b p = true ∧ edgeCoversTopLeft b a p = false) ∨
    (edgeCoversTopLeft a b p = false ∧ edgeCoversTopLeft b a p = true) := by
  have hba : edgeFn b a p = 0 := by rw [edgeFn_swap, hon]; omega
  rcases isTopLeftEdge_exhaustive a b hne with htl | htl
  · left
    have hnot : isTopLeftEdge b a = false := by
      cases h : isTopLeftEdge b a
      · rfl
      · exact absurd ⟨htl, h⟩ (isTopLeftEdge_exclusive a b)
    unfold edgeCoversTopLeft
    rw [htl, hnot, hon, hba]
    simp
  · right
    have hnot : isTopLeftEdge a b = false := by
      cases h : isTopLeftEdge a b
      · rfl
      · exact absurd ⟨h, htl⟩ (isTopLeftEdge_exclusive a b)
    unfold edgeCoversTopLeft
    rw [htl, hnot, hon, hba]
    simp

/-- **Bilinear Rectangle Maximum Principle**:
    Since `edgeFn a b p` is affine in `(p.x, p.y)`, for any point `p` inside rectangle
    `[x0, x1] × [y0, y1]`, `edgeFn a b p` is bounded above by at least one of the 4 corners! -/
theorem edgeFn_le_some_corner (a b p : Point2D) (x0 x1 y0 y1 : Int)
    (hx0 : x0 ≤ p.x) (hx1 : p.x ≤ x1) (hy0 : y0 ≤ p.y) (hy1 : p.y ≤ y1) :
    edgeFn a b p ≤ edgeFn a b { x := x0, y := y0 } ∨
    edgeFn a b p ≤ edgeFn a b { x := x1, y := y0 } ∨
    edgeFn a b p ≤ edgeFn a b { x := x0, y := y1 } ∨
    edgeFn a b p ≤ edgeFn a b { x := x1, y := y1 } := by
  unfold edgeFn; dsimp only
  by_cases hdx : 0 ≤ b.x - a.x
  · by_cases hdy : 0 ≤ b.y - a.y
    · -- Want small x (x0), large y (y1)
      right; right; left
      have h1 : (b.x - a.x) * (p.y - a.y) ≤ (b.x - a.x) * (y1 - a.y) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hdx
      have h2 : (b.y - a.y) * (x0 - a.x) ≤ (b.y - a.y) * (p.x - a.x) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hdy
      omega
    · -- Want large x (x1), large y (y1)
      right; right; right
      have hdy' : 0 ≤ a.y - b.y := by omega
      have h1 : (b.x - a.x) * (p.y - a.y) ≤ (b.x - a.x) * (y1 - a.y) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hdx
      have h2 : (a.y - b.y) * (p.x - a.x) ≤ (a.y - b.y) * (x1 - a.x) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hdy'
      have h2' : -((b.y - a.y) * (p.x - a.x)) ≤ -((b.y - a.y) * (x1 - a.x)) := by
        have e1 : (a.y - b.y) * (p.x - a.x) = -((b.y - a.y) * (p.x - a.x)) := by grind
        have e2 : (a.y - b.y) * (x1 - a.x) = -((b.y - a.y) * (x1 - a.x)) := by grind
        omega
      omega
  · by_cases hdy : 0 ≤ b.y - a.y
    · -- Want small x (x0), small y (y0)
      left
      have hdx' : 0 ≤ a.x - b.x := by omega
      have h1 : (a.x - b.x) * (y0 - a.y) ≤ (a.x - b.x) * (p.y - a.y) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hdx'
      have h1' : (b.x - a.x) * (p.y - a.y) ≤ (b.x - a.x) * (y0 - a.y) := by
        have e1 : (a.x - b.x) * (y0 - a.y) = -((b.x - a.x) * (y0 - a.y)) := by grind
        have e2 : (a.x - b.x) * (p.y - a.y) = -((b.x - a.x) * (p.y - a.y)) := by grind
        omega
      have h2 : (b.y - a.y) * (x0 - a.x) ≤ (b.y - a.y) * (p.x - a.x) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hdy
      omega
    · -- Want large x (x1), small y (y0)
      right; left
      have hdx' : 0 ≤ a.x - b.x := by omega
      have hdy' : 0 ≤ a.y - b.y := by omega
      have h1 : (a.x - b.x) * (y0 - a.y) ≤ (a.x - b.x) * (p.y - a.y) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hdx'
      have h1' : (b.x - a.x) * (p.y - a.y) ≤ (b.x - a.x) * (y0 - a.y) := by
        have e1 : (a.x - b.x) * (y0 - a.y) = -((b.x - a.x) * (y0 - a.y)) := by grind
        have e2 : (a.x - b.x) * (p.y - a.y) = -((b.x - a.x) * (p.y - a.y)) := by grind
        omega
      have h2 : (a.y - b.y) * (p.x - a.x) ≤ (a.y - b.y) * (x1 - a.x) :=
        Int.mul_le_mul_of_nonneg_left (by omega) hdy'
      have h2' : -((b.y - a.y) * (p.x - a.x)) ≤ -((b.y - a.y) * (x1 - a.x)) := by
        have e1 : (a.y - b.y) * (p.x - a.x) = -((b.y - a.y) * (p.x - a.x)) := by grind
        have e2 : (a.y - b.y) * (x1 - a.x) = -((b.y - a.y) * (x1 - a.x)) := by grind
        omega
      omega

/-- 4-corner single-edge rejector (mirrors `edge_rej` in `vulkan_sw_rast.zed`). -/
def edgeRej (a b : Point2D) (x0 x1 y0 y1 : Int) : Bool :=
  decide (
    edgeFn a b { x := x0, y := y0 } < 0 ∧
    edgeFn a b { x := x1, y := y0 } < 0 ∧
    edgeFn a b { x := x0, y := y1 } < 0 ∧
    edgeFn a b { x := x1, y := y1 } < 0)

/-- Soundness of `edgeRej`: if all 4 rectangle corners have `edgeFn < 0`, every interior point has `edgeFn < 0`. -/
theorem edgeRej_sound (a b p : Point2D) (x0 x1 y0 y1 : Int)
    (hrej : edgeRej a b x0 x1 y0 y1 = true)
    (hx0 : x0 ≤ p.x) (hx1 : p.x ≤ x1) (hy0 : y0 ≤ p.y) (hy1 : p.y ≤ y1) :
    edgeFn a b p < 0 := by
  unfold edgeRej at hrej
  simp only [decide_eq_true_eq] at hrej
  obtain ⟨c00, c10, c01, c11⟩ := hrej
  rcases edgeFn_le_some_corner a b p x0 x1 y0 y1 hx0 hx1 hy0 hy1 with h | h | h | h <;> omega

/-- 3-edge 4-corner tile rejector (mirrors `bin_tri` in `vulkan_sw_rast.zed`). -/
def tileCornerReject (cfg : ScreenConfig) (g : TriGeom) (t : TileId) : Bool :=
  let x0 : Int := 2 * Int.ofNat (t.tx * cfg.tileW)
  let x1 : Int := 2 * Int.ofNat ((t.tx + 1) * cfg.tileW)
  let y0 : Int := 2 * Int.ofNat (t.ty * cfg.tileH)
  let y1 : Int := 2 * Int.ofNat ((t.ty + 1) * cfg.tileH)
  edgeRej g.v1 g.v2 x0 x1 y0 y1 ||
  edgeRej g.v2 g.v0 x0 x1 y0 y1 ||
  edgeRej g.v0 g.v1 x0 x1 y0 y1

/-- Every pixel in tile `t` has its 2× integer center inside tile `t`'s 2× integer rectangle. -/
theorem pixelCenter_in_tile_rect (cfg : ScreenConfig) (t : TileId) (p : Pixel)
    (hin : inTile cfg t p) :
    2 * ((t.tx * cfg.tileW : Nat) : Int) ≤ (pixelCenter p).x ∧
    (pixelCenter p).x ≤ 2 * (((t.tx + 1) * cfg.tileW : Nat) : Int) ∧
    2 * ((t.ty * cfg.tileH : Nat) : Int) ≤ (pixelCenter p).y ∧
    (pixelCenter p).y ≤ 2 * (((t.ty + 1) * cfg.tileH : Nat) : Int) := by
  unfold inTile at hin
  unfold pixelCenter
  simp only
  omega

/-- **Tile Corner Rejection Soundness (Inclusive Rule)**:
    If `tileCornerReject` rejects tile `t`, then NO pixel in tile `t` is covered under `triCoversIncl`. -/
theorem tileCornerReject_sound_incl (cfg : ScreenConfig) (g : TriGeom) (t : TileId)
    (hrej : tileCornerReject cfg g t = true) (p : Pixel) (hin : inTile cfg t p) :
    triCoversIncl g (pixelCenter p) = false := by
  obtain ⟨hx0, hx1, hy0, hy1⟩ := pixelCenter_in_tile_rect cfg t p hin
  unfold tileCornerReject at hrej
  simp only [Bool.or_eq_true] at hrej
  unfold triCoversIncl
  rw [decide_eq_false_iff_not]
  intro ⟨he0, he1, he2⟩
  rcases hrej with (h0 | h1) | h2
  · have hlt := edgeRej_sound g.v1 g.v2 (pixelCenter p) _ _ _ _ h0 hx0 hx1 hy0 hy1; omega
  · have hlt := edgeRej_sound g.v2 g.v0 (pixelCenter p) _ _ _ _ h1 hx0 hx1 hy0 hy1; omega
  · have hlt := edgeRej_sound g.v0 g.v1 (pixelCenter p) _ _ _ _ h2 hx0 hx1 hy0 hy1; omega

/-- **Tile Corner Rejection Soundness (Top-Left Rule)**:
    If `tileCornerReject` rejects tile `t`, then NO pixel in tile `t` is covered under `triCoversTopLeft`. -/
theorem tileCornerReject_sound_topLeft (cfg : ScreenConfig) (g : TriGeom) (t : TileId)
    (hrej : tileCornerReject cfg g t = true) (p : Pixel) (hin : inTile cfg t p) :
    triCoversTopLeft g (pixelCenter p) = false := by
  cases h : triCoversTopLeft g (pixelCenter p)
  · rfl
  · exfalso
    have hincl := triCoversTopLeft_implies_incl g (pixelCenter p) h
    have hfalse := tileCornerReject_sound_incl cfg g t hrej p hin
    rw [hfalse] at hincl
    exact Bool.false_ne_true hincl

/-!
===============================================================================
  PART 3: VULKAN 1.4 FRAGMENT PIPELINE, EARLY-Z VS. LATE-Z & PIXEL LOCALITY
===============================================================================
-/

/-- Packed RGB color value (e.g., 24-bit `q8(r)*65536 + q8(g)*256 + q8(b)` in `vulkan_sw_rast.zed`). -/
abbrev Color := Nat

/-- Quantized fixed-point depth value (e.g., 24-bit/32-bit UNORM depth in `[0, depthMax]`). -/
abbrev Depth := Nat

/-- Vulkan 1.4 `VkCompareOp` depth comparison operators. -/
inductive DepthOp where
  | vkNever
  | vkLess
  | vkEqual
  | vkLessOrEqual
  | vkGreater
  | vkNotEqual
  | vkGreaterOrEqual
  | vkAlways
  deriving DecidableEq, Repr

/-- Exact semantics of `VkCompareOp`. -/
def depthCompare (op : DepthOp) (zFrag zBuf : Depth) : Bool :=
  match op with
  | .vkNever          => false
  | .vkLess           => decide (zFrag < zBuf)
  | .vkEqual          => decide (zFrag = zBuf)
  | .vkLessOrEqual    => decide (zFrag ≤ zBuf)
  | .vkGreater        => decide (zFrag > zBuf)
  | .vkNotEqual       => decide (zFrag ≠ zBuf)
  | .vkGreaterOrEqual => decide (zFrag ≥ zBuf)
  | .vkAlways         => true

/-- Rasterizer edge coverage rule selector. -/
inductive CoverageRule where
  | topLeft
  | inclusive
  deriving DecidableEq, Repr

/-- Fragment color blend mode (`solid` replacement vs. rational Porter-Duff `alphaOver`). -/
inductive BlendMode where
  | solid
  | alphaOver (alphaNum : Nat) (alphaDen : Nat)
  deriving DecidableEq, Repr

/-- Deterministic color blending function. -/
def blendColor (mode : BlendMode) (src dst : Color) : Color :=
  match mode with
  | .solid => src
  | .alphaOver a d =>
      if d = 0 then src
      else if a ≥ d then src
      else (a * src + (d - a) * dst) / d

/-- Vulkan 1.4 Fragment & Depth-Test Pipeline State Configuration. -/
structure FragPipelineCfg where
  coverageRule         : CoverageRule
  depthTestEnable      : Bool
  depthWriteEnable     : Bool
  depthOp              : DepthOp
  depthMax             : Depth
  blendMode            : BlendMode
  shaderSideEffectFree : Bool
  shaderModifiesDepth  : Bool
  shaderDiscards       : Bool
  deriving DecidableEq, Repr

/-- **Vulkan 1.4 Early-Z Soundness Precondition** (Vulkan 1.4 Spec §28.2):
    Early fragment tests are observationally equivalent to late fragment tests when the
    fragment shader has no memory side effects, does not write `FragDepth`, and does not discard. -/
def EarlyZSoundPrecond (pcfg : FragPipelineCfg) : Prop :=
  pcfg.shaderSideEffectFree = true ∧
  pcfg.shaderModifiesDepth = false ∧
  pcfg.shaderDiscards = false

/-- Complete framebuffer + depth-buffer machine state. -/
structure RasterBuf where
  fb : Pixel → Color
  zb : Pixel → Depth

@[ext]
theorem RasterBuf.ext {b₁ b₂ : RasterBuf}
    (hfb : ∀ p, b₁.fb p = b₂.fb p) (hzb : ∀ p, b₁.zb p = b₂.zb p) :
    b₁ = b₂ := by
  cases b₁; cases b₂
  simp only [RasterBuf.mk.injEq]
  exact ⟨funext hfb, funext hzb⟩

/-- Update both color and depth at pixel `p`. -/
def RasterBuf.setPixel (buf : RasterBuf) (p : Pixel) (c : Color) (z : Depth) : RasterBuf where
  fb := fun q => if q = p then c else buf.fb q
  zb := fun q => if q = p then z else buf.zb q

/-- Update depth only at pixel `p`. -/
def RasterBuf.setDepthOnly (buf : RasterBuf) (p : Pixel) (z : Depth) : RasterBuf where
  fb := buf.fb
  zb := fun q => if q = p then z else buf.zb q

/-- Update color only at pixel `p`. -/
def RasterBuf.setColorOnly (buf : RasterBuf) (p : Pixel) (c : Color) : RasterBuf where
  fb := fun q => if q = p then c else buf.fb q
  zb := buf.zb

/-- Triangle primitive with geometry, interpolated depth/color, and optional fragment discard/depth override. -/
structure Triangle where
  triId             : Nat
  geom              : TriGeom
  evalDepth         : Pixel → Depth
  evalColor         : Pixel → Color
  fragDiscard       : Pixel → Bool
  fragDepthOverride : Pixel → Depth

/-- Evaluate triangle coverage at pixel `p` under the configured `CoverageRule`. -/
def triCovers (rule : CoverageRule) (tri : Triangle) (p : Pixel) : Bool :=
  match rule with
  | .topLeft   => triCoversTopLeft tri.geom (pixelCenter p)
  | .inclusive => triCoversIncl tri.geom (pixelCenter p)

/-- Depth range clip test (`0 ≤ z ≤ depthMax`, mirrors `0.0 <= z <= 1.0`). -/
def depthInRange (pcfg : FragPipelineCfg) (z : Depth) : Bool :=
  decide (z ≤ pcfg.depthMax)

/-- Depth comparison test (always passes when `depthTestEnable = false`). -/
def passesDepthTest (pcfg : FragPipelineCfg) (zFrag zBuf : Depth) : Bool :=
  if pcfg.depthTestEnable then depthCompare pcfg.depthOp zFrag zBuf else true

/-- **Early-Z Single-Pixel Fragment Pipeline Step**:
    Tests depth range & depth comparison BEFORE running the fragment shader (discard/color). -/
def rasterPixelEarlyZ (pcfg : FragPipelineCfg) (tri : Triangle) (p : Pixel) (buf : RasterBuf) : RasterBuf :=
  if triCovers pcfg.coverageRule tri p then
    let z := tri.evalDepth p
    if depthInRange pcfg z && passesDepthTest pcfg z (buf.zb p) then
      let bufZ := if pcfg.depthWriteEnable then buf.setDepthOnly p z else buf
      if pcfg.shaderDiscards && tri.fragDiscard p then
        bufZ
      else
        bufZ.setColorOnly p (blendColor pcfg.blendMode (tri.evalColor p) (bufZ.fb p))
    else
      buf
  else
    buf

/-- **Late-Z Single-Pixel Fragment Pipeline Step** (Vulkan 1.4 baseline):
    Runs fragment discard and `FragDepth` override BEFORE depth range & depth comparison. -/
def rasterPixelLateZ (pcfg : FragPipelineCfg) (tri : Triangle) (p : Pixel) (buf : RasterBuf) : RasterBuf :=
  if triCovers pcfg.coverageRule tri p then
    if pcfg.shaderDiscards && tri.fragDiscard p then
      buf
    else
      let zEff := if pcfg.shaderModifiesDepth then tri.fragDepthOverride p else tri.evalDepth p
      if depthInRange pcfg zEff && passesDepthTest pcfg zEff (buf.zb p) then
        let newCol := blendColor pcfg.blendMode (tri.evalColor p) (buf.fb p)
        if pcfg.depthWriteEnable then
          buf.setPixel p newCol zEff
        else
          buf.setColorOnly p newCol
      else
        buf
  else
    buf

/-- Helper: `setDepthOnly` followed by `setColorOnly` at the same pixel equals `setPixel`. -/
theorem setDepthOnly_setColorOnly_eq_setPixel (buf : RasterBuf) (p : Pixel) (c : Color) (z : Depth) :
    (buf.setDepthOnly p z).setColorOnly p c = buf.setPixel p c z := by
  ext q <;> rfl

/-- **Vulkan 1.4 Early-Z / Late-Z Equivalence Theorem**:
    Whenever `EarlyZSoundPrecond pcfg` holds, Early-Z is bit-for-bit identical to Late-Z! -/
theorem earlyZ_eq_lateZ_when_pure (pcfg : FragPipelineCfg)
    (hpure : EarlyZSoundPrecond pcfg) (tri : Triangle) (p : Pixel) (buf : RasterBuf) :
    rasterPixelEarlyZ pcfg tri p buf = rasterPixelLateZ pcfg tri p buf := by
  obtain ⟨_, hnomod, hnodisc⟩ := hpure
  unfold rasterPixelEarlyZ rasterPixelLateZ
  rw [hnomod, hnodisc]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte]
  split
  · split
    · cases hdw : pcfg.depthWriteEnable
      · simp
      · simp only [↓reduceIte]
        exact setDepthOnly_setColorOnly_eq_setPixel buf p
          (blendColor pcfg.blendMode (tri.evalColor p) (buf.fb p)) (tri.evalDepth p)
    · rfl
  · rfl

/-- **Pixel Locality Theorem (Early-Z)**:
    Rasterizing pixel `p` never modifies `fb q` or `zb q` for any other pixel `q ≠ p`. -/
theorem rasterPixelEarlyZ_other_unchanged (pcfg : FragPipelineCfg) (tri : Triangle)
    (p q : Pixel) (hne : q ≠ p) (buf : RasterBuf) :
    (rasterPixelEarlyZ pcfg tri p buf).fb q = buf.fb q ∧
    (rasterPixelEarlyZ pcfg tri p buf).zb q = buf.zb q := by
  unfold rasterPixelEarlyZ
  dsimp only
  cases hcov : triCovers pcfg.coverageRule tri p
  · exact ⟨rfl, rfl⟩
  · cases hpass : (depthInRange pcfg (tri.evalDepth p) && passesDepthTest pcfg (tri.evalDepth p) (buf.zb p))
    · exact ⟨rfl, rfl⟩
    · cases hdw : pcfg.depthWriteEnable
      · cases hdisc : (pcfg.shaderDiscards && tri.fragDiscard p)
        · simp [RasterBuf.setColorOnly, hne]
        · exact ⟨rfl, rfl⟩
      · cases hdisc : (pcfg.shaderDiscards && tri.fragDiscard p)
        · simp [RasterBuf.setColorOnly, RasterBuf.setDepthOnly, hne]
        · simp [RasterBuf.setDepthOnly, hne]

/-- **Pixel Locality Theorem (Late-Z)**:
    Late-Z rasterizing pixel `p` never modifies `fb q` or `zb q` for any other pixel `q ≠ p`. -/
theorem rasterPixelLateZ_other_unchanged (pcfg : FragPipelineCfg) (tri : Triangle)
    (p q : Pixel) (hne : q ≠ p) (buf : RasterBuf) :
    (rasterPixelLateZ pcfg tri p buf).fb q = buf.fb q ∧
    (rasterPixelLateZ pcfg tri p buf).zb q = buf.zb q := by
  unfold rasterPixelLateZ
  dsimp only
  cases hcov : triCovers pcfg.coverageRule tri p
  · exact ⟨rfl, rfl⟩
  · cases hdisc : (pcfg.shaderDiscards && tri.fragDiscard p)
    · generalize hzEff : (if pcfg.shaderModifiesDepth = true then tri.fragDepthOverride p else tri.evalDepth p) = zEff
      cases hpass : (depthInRange pcfg zEff && passesDepthTest pcfg zEff (buf.zb p))
      · exact ⟨rfl, rfl⟩
      · cases hdw : pcfg.depthWriteEnable
        · simp [RasterBuf.setColorOnly, hne]
        · simp [RasterBuf.setPixel, hne]
    · exact ⟨rfl, rfl⟩

/-- **Non-Covering Triangle No-Op Theorem**:
    If `triCovers pcfg.coverageRule tri p = false`, then `rasterPixelEarlyZ` is the identity. -/
theorem rasterPixelEarlyZ_uncovered_id (pcfg : FragPipelineCfg) (tri : Triangle)
    (p : Pixel) (buf : RasterBuf) (hnc : triCovers pcfg.coverageRule tri p = false) :
    rasterPixelEarlyZ pcfg tri p buf = buf := by
  unfold rasterPixelEarlyZ
  rw [hnc]
  rfl

/-- **Early-Z Depth Monotonicity (`vkLess`)**:
    Under `depthTestEnable = true`, `depthOp = .vkLess`,
    the depth buffer value at every pixel is monotonically non-increasing. -/
theorem earlyZ_depth_monotone_less (pcfg : FragPipelineCfg)
    (hdt : pcfg.depthTestEnable = true) (hop : pcfg.depthOp = .vkLess)
    (tri : Triangle) (p q : Pixel) (buf : RasterBuf) :
    (rasterPixelEarlyZ pcfg tri p buf).zb q ≤ buf.zb q := by
  by_cases hqp : q = p
  · subst hqp
    unfold rasterPixelEarlyZ
    dsimp only
    cases hcov : triCovers pcfg.coverageRule tri q
    · exact Nat.le_refl _
    · cases hpass : (depthInRange pcfg (tri.evalDepth q) && passesDepthTest pcfg (tri.evalDepth q) (buf.zb q))
      · exact Nat.le_refl _
      · have hcmp : passesDepthTest pcfg (tri.evalDepth q) (buf.zb q) = true := (Bool.and_eq_true _ _ |>.mp hpass).2
        unfold passesDepthTest at hcmp
        rw [hdt, hop] at hcmp
        simp only [↓reduceIte, depthCompare, decide_eq_true_eq] at hcmp
        cases hdw : pcfg.depthWriteEnable
        · cases hdisc : (pcfg.shaderDiscards && tri.fragDiscard q)
          · simp [RasterBuf.setColorOnly]
          · exact Nat.le_refl _
        · cases hdisc : (pcfg.shaderDiscards && tri.fragDiscard q)
          · simp [RasterBuf.setColorOnly, RasterBuf.setDepthOnly]; exact Nat.le_of_lt hcmp
          · simp [RasterBuf.setDepthOnly]; exact Nat.le_of_lt hcmp
  · have h := (rasterPixelEarlyZ_other_unchanged pcfg tri p q hqp buf).2
    rw [h]
    exact Nat.le_refl _

/-- **Early-Z Depth Monotonicity (`vkLessOrEqual`)**:
    Under `depthTestEnable = true`, `depthOp = .vkLessOrEqual`,
    the depth buffer value at every pixel is monotonically non-increasing. -/
theorem earlyZ_depth_monotone_le (pcfg : FragPipelineCfg)
    (hdt : pcfg.depthTestEnable = true) (hop : pcfg.depthOp = .vkLessOrEqual)
    (tri : Triangle) (p q : Pixel) (buf : RasterBuf) :
    (rasterPixelEarlyZ pcfg tri p buf).zb q ≤ buf.zb q := by
  by_cases hqp : q = p
  · subst hqp
    unfold rasterPixelEarlyZ
    dsimp only
    cases hcov : triCovers pcfg.coverageRule tri q
    · exact Nat.le_refl _
    · cases hpass : (depthInRange pcfg (tri.evalDepth q) && passesDepthTest pcfg (tri.evalDepth q) (buf.zb q))
      · exact Nat.le_refl _
      · have hcmp : passesDepthTest pcfg (tri.evalDepth q) (buf.zb q) = true := (Bool.and_eq_true _ _ |>.mp hpass).2
        unfold passesDepthTest at hcmp
        rw [hdt, hop] at hcmp
        simp only [↓reduceIte, depthCompare, decide_eq_true_eq] at hcmp
        cases hdw : pcfg.depthWriteEnable
        · cases hdisc : (pcfg.shaderDiscards && tri.fragDiscard q)
          · simp [RasterBuf.setColorOnly]
          · exact Nat.le_refl _
        · cases hdisc : (pcfg.shaderDiscards && tri.fragDiscard q)
          · simp [RasterBuf.setColorOnly, RasterBuf.setDepthOnly]; exact hcmp
          · simp [RasterBuf.setDepthOnly]; exact hcmp
  · have h := (rasterPixelEarlyZ_other_unchanged pcfg tri p q hqp buf).2
    rw [h]
    exact Nat.le_refl _

/-- **Pixel Read-Independence (Self-Containment)**:
    The result of `rasterPixelEarlyZ` at pixel `p` depends ONLY on `buf.fb p` and `buf.zb p`. -/
theorem rasterPixelEarlyZ_depends_only_on_self (pcfg : FragPipelineCfg) (tri : Triangle)
    (p : Pixel) (b₁ b₂ : RasterBuf)
    (hfb : b₁.fb p = b₂.fb p) (hzb : b₁.zb p = b₂.zb p) :
    (rasterPixelEarlyZ pcfg tri p b₁).fb p = (rasterPixelEarlyZ pcfg tri p b₂).fb p ∧
    (rasterPixelEarlyZ pcfg tri p b₁).zb p = (rasterPixelEarlyZ pcfg tri p b₂).zb p := by
  unfold rasterPixelEarlyZ
  dsimp only
  rw [hzb]
  cases hcov : triCovers pcfg.coverageRule tri p
  · exact ⟨hfb, hzb⟩
  · cases hpass : (depthInRange pcfg (tri.evalDepth p) && passesDepthTest pcfg (tri.evalDepth p) (b₂.zb p))
    · exact ⟨hfb, hzb⟩
    · cases hdw : pcfg.depthWriteEnable
      · cases hdisc : (pcfg.shaderDiscards && tri.fragDiscard p)
        · simp [RasterBuf.setColorOnly, hfb, hzb]
        · exact ⟨hfb, hzb⟩
      · cases hdisc : (pcfg.shaderDiscards && tri.fragDiscard p)
        · simp [RasterBuf.setColorOnly, RasterBuf.setDepthOnly, hfb]
        · simp [RasterBuf.setDepthOnly, hfb]

/-- **Distinct-Pixel Commutativity**:
    For any two distinct pixels `p₁ ≠ p₂`, rasterizing `p₁` then `p₂` produces the exact
    same `RasterBuf` as rasterizing `p₂` then `p₁`. -/
theorem rasterPixelEarlyZ_commute_distinct_pixels (pcfg : FragPipelineCfg)
    (tri₁ tri₂ : Triangle) (p₁ p₂ : Pixel) (hne : p₁ ≠ p₂) (buf : RasterBuf) :
    rasterPixelEarlyZ pcfg tri₁ p₁ (rasterPixelEarlyZ pcfg tri₂ p₂ buf) =
    rasterPixelEarlyZ pcfg tri₂ p₂ (rasterPixelEarlyZ pcfg tri₁ p₁ buf) := by
  ext q
  · by_cases hq1 : q = p₁
    · subst hq1
      have hne' : q ≠ p₂ := hne
      have hr := (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hne'
        (rasterPixelEarlyZ pcfg tri₁ q buf)).1
      rw [hr]
      have hl := rasterPixelEarlyZ_depends_only_on_self pcfg tri₁ q
        (rasterPixelEarlyZ pcfg tri₂ p₂ buf) buf
        (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hne' buf).1
        (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hne' buf).2
      exact hl.1
    · by_cases hq2 : q = p₂
      · subst hq2
        have hne' : q ≠ p₁ := Ne.symm hne
        have hl := (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hne'
          (rasterPixelEarlyZ pcfg tri₂ q buf)).1
        rw [hl]
        have hr := rasterPixelEarlyZ_depends_only_on_self pcfg tri₂ q
          buf (rasterPixelEarlyZ pcfg tri₁ p₁ buf)
          (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hne' buf).1.symm
          (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hne' buf).2.symm
        exact hr.1
      · have hl1 := (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hq1
          (rasterPixelEarlyZ pcfg tri₂ p₂ buf)).1
        have hl2 := (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hq2 buf).1
        have hr1 := (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hq2
          (rasterPixelEarlyZ pcfg tri₁ p₁ buf)).1
        have hr2 := (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hq1 buf).1
        rw [hl1, hl2, hr1, hr2]
  · by_cases hq1 : q = p₁
    · subst hq1
      have hne' : q ≠ p₂ := hne
      have hr := (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hne'
        (rasterPixelEarlyZ pcfg tri₁ q buf)).2
      rw [hr]
      have hl := rasterPixelEarlyZ_depends_only_on_self pcfg tri₁ q
        (rasterPixelEarlyZ pcfg tri₂ p₂ buf) buf
        (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hne' buf).1
        (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hne' buf).2
      exact hl.2
    · by_cases hq2 : q = p₂
      · subst hq2
        have hne' : q ≠ p₁ := Ne.symm hne
        have hl := (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hne'
          (rasterPixelEarlyZ pcfg tri₂ q buf)).2
        rw [hl]
        have hr := rasterPixelEarlyZ_depends_only_on_self pcfg tri₂ q
          buf (rasterPixelEarlyZ pcfg tri₁ p₁ buf)
          (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hne' buf).1.symm
          (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hne' buf).2.symm
        exact hr.2
      · have hl1 := (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hq1
          (rasterPixelEarlyZ pcfg tri₂ p₂ buf)).2
        have hl2 := (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hq2 buf).2
        have hr1 := (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p₂ q hq2
          (rasterPixelEarlyZ pcfg tri₁ p₁ buf)).2
        have hr2 := (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p₁ q hq1 buf).2
        rw [hl1, hl2, hr1, hr2]


/-!
===============================================================================
  PART 4: TILE BINNING, BBOX COMPLETENESS, GLOBAL & TILED RASTERIZERS
===============================================================================
-/

/-- Minimum of three integers. -/
def min3 (a b c : Int) : Int :=
  if a ≤ b then (if a ≤ c then a else c) else (if b ≤ c then b else c)

/-- Maximum of three integers. -/
def max3 (a b c : Int) : Int :=
  if a ≥ b then (if a ≥ c then a else c) else (if b ≥ c then b else c)

theorem min3_le_left (a b c : Int) : min3 a b c ≤ a := by
  unfold min3; split <;> split <;> omega

theorem min3_le_mid (a b c : Int) : min3 a b c ≤ b := by
  unfold min3; split <;> split <;> omega

theorem min3_le_right (a b c : Int) : min3 a b c ≤ c := by
  unfold min3; split <;> split <;> omega

theorem left_le_max3 (a b c : Int) : a ≤ max3 a b c := by
  unfold max3; split <;> split <;> omega

theorem mid_le_max3 (a b c : Int) : b ≤ max3 a b c := by
  unfold max3; split <;> split <;> omega

theorem right_le_max3 (a b c : Int) : c ≤ max3 a b c := by
  unfold max3; split <;> split <;> omega

/-- **Barycentric X Identity**:
    `e1 * v0.x + e2 * v1.x + e0 * v2.x = area2 * p.x`. -/
theorem barycentric_x_identity (g : TriGeom) (p : Point2D) :
    edgeFn g.v1 g.v2 p * g.v0.x +
    edgeFn g.v2 g.v0 p * g.v1.x +
    edgeFn g.v0 g.v1 p * g.v2.x =
    g.area2 * p.x := by
  unfold TriGeom.area2 edgeFn
  grind

/-- **Barycentric Y Identity**:
    `e1 * v0.y + e2 * v1.y + e0 * v2.y = area2 * p.y`. -/
theorem barycentric_y_identity (g : TriGeom) (p : Point2D) :
    edgeFn g.v1 g.v2 p * g.v0.y +
    edgeFn g.v2 g.v0 p * g.v1.y +
    edgeFn g.v0 g.v1 p * g.v2.y =
    g.area2 * p.y := by
  unfold TriGeom.area2 edgeFn
  grind

/-- **Covered-Point Bounding-Box Containment**:
    If `0 < g.area2` (non-degenerate CCW triangle) and `p` satisfies all three edge
    inequalities `edgeFn ≥ 0`, then `p` lies inside the vertex bounding box. -/
theorem covered_in_tri_bbox (g : TriGeom) (p : Point2D)
    (harea : 0 < g.area2)
    (hcov : triCoversIncl g p = true) :
    min3 g.v0.x g.v1.x g.v2.x ≤ p.x ∧ p.x ≤ max3 g.v0.x g.v1.x g.v2.x ∧
    min3 g.v0.y g.v1.y g.v2.y ≤ p.y ∧ p.y ≤ max3 g.v0.y g.v1.y g.v2.y := by
  unfold triCoversIncl at hcov
  simp only [decide_eq_true_eq] at hcov
  obtain ⟨he0, he1, he2⟩ := hcov
  have hsum := edgeFn_sum_eq_area2 g p
  have hx := barycentric_x_identity g p
  have hy := barycentric_y_identity g p
  have hminx : min3 g.v0.x g.v1.x g.v2.x ≤ p.x := by
    have h0 := Int.mul_le_mul_of_nonneg_left (min3_le_left g.v0.x g.v1.x g.v2.x) he0
    have h1 := Int.mul_le_mul_of_nonneg_left (min3_le_mid g.v0.x g.v1.x g.v2.x) he1
    have h2 := Int.mul_le_mul_of_nonneg_left (min3_le_right g.v0.x g.v1.x g.v2.x) he2
    have hcomb : g.area2 * min3 g.v0.x g.v1.x g.v2.x ≤ g.area2 * p.x := by
      rw [← hx]
      have hrew : (edgeFn g.v1 g.v2 p + edgeFn g.v2 g.v0 p + edgeFn g.v0 g.v1 p) * min3 g.v0.x g.v1.x g.v2.x =
          edgeFn g.v1 g.v2 p * min3 g.v0.x g.v1.x g.v2.x +
          edgeFn g.v2 g.v0 p * min3 g.v0.x g.v1.x g.v2.x +
          edgeFn g.v0 g.v1 p * min3 g.v0.x g.v1.x g.v2.x := by
        simp only [Int.add_mul]
      have harea_eq : edgeFn g.v1 g.v2 p + edgeFn g.v2 g.v0 p + edgeFn g.v0 g.v1 p = g.area2 := by omega
      rw [← harea_eq, hrew]
      omega
    have hmul : 0 ≤ g.area2 * (p.x - min3 g.v0.x g.v1.x g.v2.x) := by
      rw [Int.mul_sub]; omega
    exact Int.sub_nonneg.mp (Int.nonneg_of_mul_nonneg_right hmul harea)
  have hmaxx : p.x ≤ max3 g.v0.x g.v1.x g.v2.x := by
    have h0 := Int.mul_le_mul_of_nonneg_left (left_le_max3 g.v0.x g.v1.x g.v2.x) he0
    have h1 := Int.mul_le_mul_of_nonneg_left (mid_le_max3 g.v0.x g.v1.x g.v2.x) he1
    have h2 := Int.mul_le_mul_of_nonneg_left (right_le_max3 g.v0.x g.v1.x g.v2.x) he2
    have hcomb : g.area2 * p.x ≤ g.area2 * max3 g.v0.x g.v1.x g.v2.x := by
      rw [← hx]
      have hrew : (edgeFn g.v1 g.v2 p + edgeFn g.v2 g.v0 p + edgeFn g.v0 g.v1 p) * max3 g.v0.x g.v1.x g.v2.x =
          edgeFn g.v1 g.v2 p * max3 g.v0.x g.v1.x g.v2.x +
          edgeFn g.v2 g.v0 p * max3 g.v0.x g.v1.x g.v2.x +
          edgeFn g.v0 g.v1 p * max3 g.v0.x g.v1.x g.v2.x := by
        simp only [Int.add_mul]
      have harea_eq : edgeFn g.v1 g.v2 p + edgeFn g.v2 g.v0 p + edgeFn g.v0 g.v1 p = g.area2 := by omega
      rw [← harea_eq, hrew]
      omega
    have hmul : 0 ≤ g.area2 * (max3 g.v0.x g.v1.x g.v2.x - p.x) := by
      rw [Int.mul_sub]; omega
    exact Int.sub_nonneg.mp (Int.nonneg_of_mul_nonneg_right hmul harea)
  have hminy : min3 g.v0.y g.v1.y g.v2.y ≤ p.y := by
    have h0 := Int.mul_le_mul_of_nonneg_left (min3_le_left g.v0.y g.v1.y g.v2.y) he0
    have h1 := Int.mul_le_mul_of_nonneg_left (min3_le_mid g.v0.y g.v1.y g.v2.y) he1
    have h2 := Int.mul_le_mul_of_nonneg_left (min3_le_right g.v0.y g.v1.y g.v2.y) he2
    have hcomb : g.area2 * min3 g.v0.y g.v1.y g.v2.y ≤ g.area2 * p.y := by
      rw [← hy]
      have hrew : (edgeFn g.v1 g.v2 p + edgeFn g.v2 g.v0 p + edgeFn g.v0 g.v1 p) * min3 g.v0.y g.v1.y g.v2.y =
          edgeFn g.v1 g.v2 p * min3 g.v0.y g.v1.y g.v2.y +
          edgeFn g.v2 g.v0 p * min3 g.v0.y g.v1.y g.v2.y +
          edgeFn g.v0 g.v1 p * min3 g.v0.y g.v1.y g.v2.y := by
        simp only [Int.add_mul]
      have harea_eq : edgeFn g.v1 g.v2 p + edgeFn g.v2 g.v0 p + edgeFn g.v0 g.v1 p = g.area2 := by omega
      rw [← harea_eq, hrew]
      omega
    have hmul : 0 ≤ g.area2 * (p.y - min3 g.v0.y g.v1.y g.v2.y) := by
      rw [Int.mul_sub]; omega
    exact Int.sub_nonneg.mp (Int.nonneg_of_mul_nonneg_right hmul harea)
  have hmaxy : p.y ≤ max3 g.v0.y g.v1.y g.v2.y := by
    have h0 := Int.mul_le_mul_of_nonneg_left (left_le_max3 g.v0.y g.v1.y g.v2.y) he0
    have h1 := Int.mul_le_mul_of_nonneg_left (mid_le_max3 g.v0.y g.v1.y g.v2.y) he1
    have h2 := Int.mul_le_mul_of_nonneg_left (right_le_max3 g.v0.y g.v1.y g.v2.y) he2
    have hcomb : g.area2 * p.y ≤ g.area2 * max3 g.v0.y g.v1.y g.v2.y := by
      rw [← hy]
      have hrew : (edgeFn g.v1 g.v2 p + edgeFn g.v2 g.v0 p + edgeFn g.v0 g.v1 p) * max3 g.v0.y g.v1.y g.v2.y =
          edgeFn g.v1 g.v2 p * max3 g.v0.y g.v1.y g.v2.y +
          edgeFn g.v2 g.v0 p * max3 g.v0.y g.v1.y g.v2.y +
          edgeFn g.v0 g.v1 p * max3 g.v0.y g.v1.y g.v2.y := by
        simp only [Int.add_mul]
      have harea_eq : edgeFn g.v1 g.v2 p + edgeFn g.v2 g.v0 p + edgeFn g.v0 g.v1 p = g.area2 := by omega
      rw [← harea_eq, hrew]
      omega
    have hmul : 0 ≤ g.area2 * (max3 g.v0.y g.v1.y g.v2.y - p.y) := by
      rw [Int.mul_sub]; omega
    exact Int.sub_nonneg.mp (Int.nonneg_of_mul_nonneg_right hmul harea)
  exact ⟨hminx, hmaxx, hminy, hmaxy⟩

/-- Tile bounding-box overlap test in exact 2× integer pixel coordinates. -/
def triBBoxIntersectsTile (cfg : ScreenConfig) (g : TriGeom) (t : TileId) : Bool :=
  let x0 : Int := 2 * Int.ofNat (t.tx * cfg.tileW)
  let x1 : Int := 2 * Int.ofNat ((t.tx + 1) * cfg.tileW)
  let y0 : Int := 2 * Int.ofNat (t.ty * cfg.tileH)
  let y1 : Int := 2 * Int.ofNat ((t.ty + 1) * cfg.tileH)
  decide (min3 g.v0.x g.v1.x g.v2.x ≤ x1) &&
  decide (x0 ≤ max3 g.v0.x g.v1.x g.v2.x) &&
  decide (min3 g.v0.y g.v1.y g.v2.y ≤ y1) &&
  decide (y0 ≤ max3 g.v0.y g.v1.y g.v2.y)

/-- **BBox Binning Completeness**:
    If `0 < g.area2` and triangle `g` covers pixel `p` in tile `t`, then
    `triBBoxIntersectsTile cfg g t = true`. -/
theorem triBBoxIntersectsTile_sound (cfg : ScreenConfig) (g : TriGeom) (t : TileId) (p : Pixel)
    (harea : 0 < g.area2) (ht : inTile cfg t p)
    (hcov : triCoversIncl g (pixelCenter p) = true) :
    triBBoxIntersectsTile cfg g t = true := by
  obtain ⟨hrx0, hrx1, hry0, hry1⟩ := pixelCenter_in_tile_rect cfg t p ht
  obtain ⟨hbx0, hbx1, hby0, hby1⟩ := covered_in_tri_bbox g (pixelCenter p) harea hcov
  unfold triBBoxIntersectsTile
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩ <;> exact Int.le_trans ‹_› ‹_›

/-- Combined VROOOM tile-binning predicate (`bin_tri`):
    A triangle is binned into tile `t` iff its bounding box overlaps tile `t` AND
    the 4-corner edge rejector `tileCornerReject` does NOT reject it. -/
def binPredicate (cfg : ScreenConfig) (g : TriGeom) (t : TileId) : Bool :=
  triBBoxIntersectsTile cfg g t && !(tileCornerReject cfg g t)

/-- **Master Tile-Binning Completeness Theorem**:
    For any coverage rule (`inclusive` or `topLeft`), any non-degenerate CCW triangle
    (`0 < tri.geom.area2`), and any pixel `p` in tile `t`:
    if `tri` covers `p`, then `binPredicate cfg tri.geom t = true` (zero false negatives!). -/
theorem binPredicate_complete (cfg : ScreenConfig) (rule : CoverageRule)
    (tri : Triangle) (t : TileId) (p : Pixel)
    (harea : 0 < tri.geom.area2) (ht : inTile cfg t p)
    (hcov : triCovers rule tri p = true) :
    binPredicate cfg tri.geom t = true := by
  have hincl : triCoversIncl tri.geom (pixelCenter p) = true := by
    cases rule with
    | inclusive => exact hcov
    | topLeft => exact triCoversTopLeft_implies_incl tri.geom (pixelCenter p) hcov
  have hbb := triBBoxIntersectsTile_sound cfg tri.geom t p harea ht hincl
  have hnr : tileCornerReject cfg tri.geom t = false := by
    cases hrej : tileCornerReject cfg tri.geom t
    · rfl
    · exfalso
      have hfalse := tileCornerReject_sound_incl cfg tri.geom t hrej p ht
      rw [hfalse] at hincl
      exact Bool.false_ne_true hincl
  unfold binPredicate
  rw [hbb, hnr]
  rfl

/-- Unbounded per-tile triangle bin preserving exact submission order (`bin_tri`). -/
def buildTileBin (cfg : ScreenConfig) (scene : List Triangle) (t : TileId) : List Triangle :=
  scene.filter (fun tri => binPredicate cfg tri.geom t)

/-- Rasterize a single triangle over an ordered list of pixels using Early-Z. -/
def rasterTriPixels (pcfg : FragPipelineCfg) (tri : Triangle) (ps : List Pixel) (buf : RasterBuf) : RasterBuf :=
  ps.foldl (fun b p => rasterPixelEarlyZ pcfg tri p b) buf

/-- Rasterize a single triangle over an ordered list of pixels using Late-Z. -/
def rasterTriPixelsLateZ (pcfg : FragPipelineCfg) (tri : Triangle) (ps : List Pixel) (buf : RasterBuf) : RasterBuf :=
  ps.foldl (fun b p => rasterPixelLateZ pcfg tri p b) buf

/-- Reference global (non-tiled) Early-Z rasterizer over all screen pixels in submission order. -/
def rasterSceneGlobal (cfg : ScreenConfig) (pcfg : FragPipelineCfg)
    (scene : List Triangle) (buf : RasterBuf) : RasterBuf :=
  scene.foldl (fun b tri => rasterTriPixels pcfg tri (screenPixels cfg) b) buf

/-- Reference global (non-tiled) Late-Z rasterizer (Vulkan 1.4 specification baseline). -/
def rasterSceneGlobalLateZ (cfg : ScreenConfig) (pcfg : FragPipelineCfg)
    (scene : List Triangle) (buf : RasterBuf) : RasterBuf :=
  scene.foldl (fun b tri => rasterTriPixelsLateZ pcfg tri (screenPixels cfg) b) buf

/-- Rasterize all triangles binned into tile `t` over `tilePixels cfg t` (`rast_tile_tri`). -/
def rasterTile (cfg : ScreenConfig) (pcfg : FragPipelineCfg)
    (scene : List Triangle) (t : TileId) (buf : RasterBuf) : RasterBuf :=
  (buildTileBin cfg scene t).foldl (fun b tri => rasterTriPixels pcfg tri (tilePixels cfg t) b) buf

/-- Tile-binned Early-Z rasterizer executing tiles in an arbitrary schedule `schedule`. -/
def rasterSceneTiled (cfg : ScreenConfig) (pcfg : FragPipelineCfg)
    (scene : List Triangle) (schedule : List TileId) (buf : RasterBuf) : RasterBuf :=
  schedule.foldl (fun b t => rasterTile cfg pcfg scene t b) buf

/-- Pixel-list locality: if `q ∉ ps`, `rasterTriPixels` leaves `fb q` and `zb q` unchanged. -/
theorem rasterTriPixels_preserves_not_mem (pcfg : FragPipelineCfg) (tri : Triangle)
    (ps : List Pixel) (q : Pixel) (hnot : q ∉ ps) (buf : RasterBuf) :
    (rasterTriPixels pcfg tri ps buf).fb q = buf.fb q ∧
    (rasterTriPixels pcfg tri ps buf).zb q = buf.zb q := by
  induction ps generalizing buf with
  | nil => exact ⟨rfl, rfl⟩
  | cons p rest ih =>
    simp only [List.mem_cons, not_or] at hnot
    obtain ⟨hne, hnotrest⟩ := hnot
    unfold rasterTriPixels
    simp only [List.foldl_cons]
    have hrest := ih hnotrest (rasterPixelEarlyZ pcfg tri p buf)
    have hstep := rasterPixelEarlyZ_other_unchanged pcfg tri p q hne buf
    exact ⟨hrest.1.trans hstep.1, hrest.2.trans hstep.2⟩

/-- Pixel-list read-independence: `rasterTriPixels` at `q` depends only on `buf.fb q` and `buf.zb q`. -/
theorem rasterTriPixels_depends_only_on_self (pcfg : FragPipelineCfg) (tri : Triangle)
    (ps : List Pixel) (q : Pixel) (b₁ b₂ : RasterBuf)
    (hfb : b₁.fb q = b₂.fb q) (hzb : b₁.zb q = b₂.zb q) :
    (rasterTriPixels pcfg tri ps b₁).fb q = (rasterTriPixels pcfg tri ps b₂).fb q ∧
    (rasterTriPixels pcfg tri ps b₁).zb q = (rasterTriPixels pcfg tri ps b₂).zb q := by
  induction ps generalizing b₁ b₂ with
  | nil => exact ⟨hfb, hzb⟩
  | cons p rest ih =>
    unfold rasterTriPixels
    simp only [List.foldl_cons]
    by_cases hqp : q = p
    · subst hqp
      have hstep := rasterPixelEarlyZ_depends_only_on_self pcfg tri q b₁ b₂ hfb hzb
      exact ih (rasterPixelEarlyZ pcfg tri q b₁) (rasterPixelEarlyZ pcfg tri q b₂) hstep.1 hstep.2
    · have hs1 := rasterPixelEarlyZ_other_unchanged pcfg tri p q hqp b₁
      have hs2 := rasterPixelEarlyZ_other_unchanged pcfg tri p q hqp b₂
      exact ih (rasterPixelEarlyZ pcfg tri p b₁) (rasterPixelEarlyZ pcfg tri p b₂)
        (hs1.1.trans (hfb.trans hs2.1.symm))
        (hs1.2.trans (hzb.trans hs2.2.symm))

/-- **Exact Single-Pixel Evaluation of `rasterTriPixels`**:
    If `ps.Nodup` and `q ∈ ps`, then rasterizing `tri` over `ps` updates pixel `q`
    identically to calling `rasterPixelEarlyZ pcfg tri q buf` directly! -/
theorem rasterTriPixels_at_mem_nodup (pcfg : FragPipelineCfg) (tri : Triangle)
    (ps : List Pixel) (q : Pixel) (hnd : ps.Nodup) (hmem : q ∈ ps) (buf : RasterBuf) :
    (rasterTriPixels pcfg tri ps buf).fb q = (rasterPixelEarlyZ pcfg tri q buf).fb q ∧
    (rasterTriPixels pcfg tri ps buf).zb q = (rasterPixelEarlyZ pcfg tri q buf).zb q := by
  induction ps generalizing buf with
  | nil => simp at hmem
  | cons p rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨hp_not, hnd_rest⟩ := hnd
    unfold rasterTriPixels
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with hqp | hmem_rest
    · subst hqp
      exact rasterTriPixels_preserves_not_mem pcfg tri rest q hp_not (rasterPixelEarlyZ pcfg tri q buf)
    · have hne : q ≠ p := fun heq => hp_not (heq ▸ hmem_rest)
      have hih := ih hnd_rest hmem_rest (rasterPixelEarlyZ pcfg tri p buf)
      have hself := rasterPixelEarlyZ_depends_only_on_self pcfg tri q
        (rasterPixelEarlyZ pcfg tri p buf) buf
        (rasterPixelEarlyZ_other_unchanged pcfg tri p q hne buf).1
        (rasterPixelEarlyZ_other_unchanged pcfg tri p q hne buf).2
      exact ⟨hih.1.trans hself.1, hih.2.trans hself.2⟩

/-- Helper: folding `rasterTriPixels` over a list of triangles preserves any pixel `q ∉ ps`. -/
theorem foldl_rasterTriPixels_preserves_not_mem (pcfg : FragPipelineCfg)
    (tris : List Triangle) (ps : List Pixel) (q : Pixel) (hnot : q ∉ ps) (buf : RasterBuf) :
    (tris.foldl (fun b tri => rasterTriPixels pcfg tri ps b) buf).fb q = buf.fb q ∧
    (tris.foldl (fun b tri => rasterTriPixels pcfg tri ps b) buf).zb q = buf.zb q := by
  induction tris generalizing buf with
  | nil => exact ⟨rfl, rfl⟩
  | cons tri rest ih =>
    simp only [List.foldl_cons]
    have hrest := ih (rasterTriPixels pcfg tri ps buf)
    have hstep := rasterTriPixels_preserves_not_mem pcfg tri ps q hnot buf
    exact ⟨hrest.1.trans hstep.1, hrest.2.trans hstep.2⟩

/-- Helper: folding `rasterTriPixels` over a list of triangles depends only on `buf.fb q`, `buf.zb q`. -/
theorem foldl_rasterTriPixels_depends_only_on_self (pcfg : FragPipelineCfg)
    (tris : List Triangle) (ps : List Pixel) (q : Pixel) (b₁ b₂ : RasterBuf)
    (hfb : b₁.fb q = b₂.fb q) (hzb : b₁.zb q = b₂.zb q) :
    (tris.foldl (fun b tri => rasterTriPixels pcfg tri ps b) b₁).fb q =
    (tris.foldl (fun b tri => rasterTriPixels pcfg tri ps b) b₂).fb q ∧
    (tris.foldl (fun b tri => rasterTriPixels pcfg tri ps b) b₁).zb q =
    (tris.foldl (fun b tri => rasterTriPixels pcfg tri ps b) b₂).zb q := by
  induction tris generalizing b₁ b₂ with
  | nil => exact ⟨hfb, hzb⟩
  | cons tri rest ih =>
    simp only [List.foldl_cons]
    have hstep := rasterTriPixels_depends_only_on_self pcfg tri ps q b₁ b₂ hfb hzb
    exact ih (rasterTriPixels pcfg tri ps b₁) (rasterTriPixels pcfg tri ps b₂) hstep.1 hstep.2

/-- **Tile Locality Theorem**:
    Rasterizing tile `t` never modifies `fb q` or `zb q` for any pixel `q` outside tile `t`. -/
theorem rasterTile_preserves_outside (cfg : ScreenConfig) (pcfg : FragPipelineCfg)
    (scene : List Triangle) (t : TileId) (q : Pixel)
    (hout : ¬ inTile cfg t q) (buf : RasterBuf) :
    (rasterTile cfg pcfg scene t buf).fb q = buf.fb q ∧
    (rasterTile cfg pcfg scene t buf).zb q = buf.zb q := by
  have hnot : q ∉ tilePixels cfg t := by
    intro hmem
    exact hout ((mem_tilePixels_iff cfg t q).mp hmem)
  exact foldl_rasterTriPixels_preserves_not_mem pcfg (buildTileBin cfg scene t) (tilePixels cfg t) q hnot buf

/-- **Tile Read-Independence Theorem**:
    `rasterTile` at any pixel `q` depends only on `buf.fb q` and `buf.zb q`. -/
theorem rasterTile_depends_only_on_self (cfg : ScreenConfig) (pcfg : FragPipelineCfg)
    (scene : List Triangle) (t : TileId) (q : Pixel) (b₁ b₂ : RasterBuf)
    (hfb : b₁.fb q = b₂.fb q) (hzb : b₁.zb q = b₂.zb q) :
    (rasterTile cfg pcfg scene t b₁).fb q = (rasterTile cfg pcfg scene t b₂).fb q ∧
    (rasterTile cfg pcfg scene t b₁).zb q = (rasterTile cfg pcfg scene t b₂).zb q :=
  foldl_rasterTriPixels_depends_only_on_self pcfg (buildTileBin cfg scene t) (tilePixels cfg t) q b₁ b₂ hfb hzb

/-- **Early-Z / Late-Z Equivalence for Global Scene Rasterization**:
    When `EarlyZSoundPrecond pcfg` holds, `rasterSceneGlobal` equals `rasterSceneGlobalLateZ`. -/
theorem rasterSceneGlobal_eq_lateZ (cfg : ScreenConfig) (pcfg : FragPipelineCfg)
    (hpure : EarlyZSoundPrecond pcfg) (scene : List Triangle) (buf : RasterBuf) :
    rasterSceneGlobal cfg pcfg scene buf = rasterSceneGlobalLateZ cfg pcfg scene buf := by
  have htri : ∀ (tri : Triangle) (ps : List Pixel) (b : RasterBuf),
      rasterTriPixels pcfg tri ps b = rasterTriPixelsLateZ pcfg tri ps b := by
    intro tri ps
    induction ps with
    | nil => intro b; rfl
    | cons p rest ih =>
      intro b
      unfold rasterTriPixels rasterTriPixelsLateZ
      simp only [List.foldl_cons]
      rw [earlyZ_eq_lateZ_when_pure pcfg hpure tri p b]
      exact ih (rasterPixelLateZ pcfg tri p b)
  unfold rasterSceneGlobal rasterSceneGlobalLateZ
  induction scene generalizing buf with
  | nil => rfl
  | cons tri rest ih =>
    simp only [List.foldl_cons]
    rw [htri tri (screenPixels cfg) buf]
    exact ih (rasterTriPixelsLateZ pcfg tri (screenPixels cfg) buf)

/-!
===============================================================================
  PART 5: CROSS-TILE ORDER INDEPENDENCE & PARALLEL TILE MERGE SOUNDNESS
===============================================================================
-/

/-- **Distinct-Tile Commutativity Theorem**:
    For any two distinct tiles `t₁ ≠ t₂`, rasterizing `t₁` then `t₂` equals `t₂` then `t₁`. -/
theorem rasterTile_commute_distinct (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (t₁ t₂ : TileId) (hne : t₁ ≠ t₂) (buf : RasterBuf) :
    rasterTile cfg pcfg scene t₁ (rasterTile cfg pcfg scene t₂ buf) =
    rasterTile cfg pcfg scene t₂ (rasterTile cfg pcfg scene t₁ buf) := by
  ext q
  · by_cases h1 : inTile cfg t₁ q
    · have hnot2 : ¬ inTile cfg t₂ q := fun h2 => tile_disjoint cfg hvalid t₁ t₂ hne q h1 h2
      have hr := (rasterTile_preserves_outside cfg pcfg scene t₂ q hnot2
        (rasterTile cfg pcfg scene t₁ buf)).1
      rw [hr]
      have hl := rasterTile_depends_only_on_self cfg pcfg scene t₁ q
        (rasterTile cfg pcfg scene t₂ buf) buf
        (rasterTile_preserves_outside cfg pcfg scene t₂ q hnot2 buf).1
        (rasterTile_preserves_outside cfg pcfg scene t₂ q hnot2 buf).2
      exact hl.1
    · by_cases h2 : inTile cfg t₂ q
      · have hl := (rasterTile_preserves_outside cfg pcfg scene t₁ q h1
          (rasterTile cfg pcfg scene t₂ buf)).1
        rw [hl]
        have hr := rasterTile_depends_only_on_self cfg pcfg scene t₂ q
          buf (rasterTile cfg pcfg scene t₁ buf)
          (rasterTile_preserves_outside cfg pcfg scene t₁ q h1 buf).1.symm
          (rasterTile_preserves_outside cfg pcfg scene t₁ q h1 buf).2.symm
        exact hr.1
      · have hl1 := (rasterTile_preserves_outside cfg pcfg scene t₁ q h1
          (rasterTile cfg pcfg scene t₂ buf)).1
        have hl2 := (rasterTile_preserves_outside cfg pcfg scene t₂ q h2 buf).1
        have hr1 := (rasterTile_preserves_outside cfg pcfg scene t₂ q h2
          (rasterTile cfg pcfg scene t₁ buf)).1
        have hr2 := (rasterTile_preserves_outside cfg pcfg scene t₁ q h1 buf).1
        rw [hl1, hl2, hr1, hr2]
  · by_cases h1 : inTile cfg t₁ q
    · have hnot2 : ¬ inTile cfg t₂ q := fun h2 => tile_disjoint cfg hvalid t₁ t₂ hne q h1 h2
      have hr := (rasterTile_preserves_outside cfg pcfg scene t₂ q hnot2
        (rasterTile cfg pcfg scene t₁ buf)).2
      rw [hr]
      have hl := rasterTile_depends_only_on_self cfg pcfg scene t₁ q
        (rasterTile cfg pcfg scene t₂ buf) buf
        (rasterTile_preserves_outside cfg pcfg scene t₂ q hnot2 buf).1
        (rasterTile_preserves_outside cfg pcfg scene t₂ q hnot2 buf).2
      exact hl.2
    · by_cases h2 : inTile cfg t₂ q
      · have hl := (rasterTile_preserves_outside cfg pcfg scene t₁ q h1
          (rasterTile cfg pcfg scene t₂ buf)).2
        rw [hl]
        have hr := rasterTile_depends_only_on_self cfg pcfg scene t₂ q
          buf (rasterTile cfg pcfg scene t₁ buf)
          (rasterTile_preserves_outside cfg pcfg scene t₁ q h1 buf).1.symm
          (rasterTile_preserves_outside cfg pcfg scene t₁ q h1 buf).2.symm
        exact hr.2
      · have hl1 := (rasterTile_preserves_outside cfg pcfg scene t₁ q h1
          (rasterTile cfg pcfg scene t₂ buf)).2
        have hl2 := (rasterTile_preserves_outside cfg pcfg scene t₂ q h2 buf).2
        have hr1 := (rasterTile_preserves_outside cfg pcfg scene t₂ q h2
          (rasterTile cfg pcfg scene t₁ buf)).2
        have hr2 := (rasterTile_preserves_outside cfg pcfg scene t₁ q h1 buf).2
        rw [hl1, hl2, hr1, hr2]

/-- **Unconditional Tile Commutativity**:
    For ANY two tiles `t₁, t₂` (distinct or equal), `rasterTile` operations commute. -/
theorem rasterTile_commute (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (t₁ t₂ : TileId) (buf : RasterBuf) :
    rasterTile cfg pcfg scene t₁ (rasterTile cfg pcfg scene t₂ buf) =
    rasterTile cfg pcfg scene t₂ (rasterTile cfg pcfg scene t₁ buf) := by
  by_cases h : t₁ = t₂
  · subst h; rfl
  · exact rasterTile_commute_distinct cfg hvalid pcfg scene t₁ t₂ h buf

/-- Self-contained inductive list permutation relation (`Init`-only). -/
inductive ListPerm {α : Type} : List α → List α → Prop where
  | nil : ListPerm [] []
  | cons (x : α) {l₁ l₂ : List α} : ListPerm l₁ l₂ → ListPerm (x :: l₁) (x :: l₂)
  | swap (x y : α) (l : List α) : ListPerm (y :: x :: l) (x :: y :: l)
  | trans {l₁ l₂ l₃ : List α} : ListPerm l₁ l₂ → ListPerm l₂ l₃ → ListPerm l₁ l₃

theorem ListPerm.refl {α : Type} : ∀ (l : List α), ListPerm l l
  | [] => .nil
  | x :: xs => .cons x (ListPerm.refl xs)

theorem ListPerm.symm {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) : ListPerm l₂ l₁ := by
  induction h with
  | nil => exact .nil
  | cons x _ ih => exact .cons x ih
  | swap x y l => exact .swap y x l
  | trans _ _ ih1 ih2 => exact .trans ih2 ih1

/-- **Cross-Tile Schedule Permutation Invariance Theorem**:
    For any two tile schedules `s₁, s₂` related by `ListPerm s₁ s₂`,
    `rasterSceneTiled` produces bit-for-bit identical framebuffers and depth buffers! -/
theorem rasterSceneTiled_perm_invariant (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (s₁ s₂ : List TileId) (hperm : ListPerm s₁ s₂) (buf : RasterBuf) :
    rasterSceneTiled cfg pcfg scene s₁ buf = rasterSceneTiled cfg pcfg scene s₂ buf := by
  unfold rasterSceneTiled
  induction hperm generalizing buf with
  | nil => rfl
  | cons t _ ih =>
    simp only [List.foldl_cons]
    exact ih (rasterTile cfg pcfg scene t buf)
  | swap t₁ t₂ rest =>
    simp only [List.foldl_cons]
    rw [rasterTile_commute cfg hvalid pcfg scene t₁ t₂ buf]
  | trans _ _ ih1 ih2 =>
    exact (ih1 buf).trans (ih2 buf)

/-- **Parallel Tile Worker Execution + Merge Model**:
    Each worker independently rasterizes its tile `t` from `initBuf`, and the merge step
    routes each in-screen pixel `p` to worker `tileOf cfg p`. -/
def mergeTileOutputs (cfg : ScreenConfig) (pcfg : FragPipelineCfg)
    (scene : List Triangle) (initBuf : RasterBuf) : RasterBuf where
  fb := fun p =>
    if p.px < cfg.width ∧ p.py < cfg.height then
      (rasterTile cfg pcfg scene (tileOf cfg p) initBuf).fb p
    else
      initBuf.fb p
  zb := fun p =>
    if p.px < cfg.width ∧ p.py < cfg.height then
      (rasterTile cfg pcfg scene (tileOf cfg p) initBuf).zb p
    else
      initBuf.zb p

/-- Helper: if `schedule` contains no tile covering `q`, `rasterSceneTiled` preserves `q`. -/
theorem rasterSceneTiled_preserves_if_no_covering_tile (cfg : ScreenConfig)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (schedule : List TileId) (q : Pixel)
    (hnone : ∀ t ∈ schedule, ¬ inTile cfg t q) (buf : RasterBuf) :
    (rasterSceneTiled cfg pcfg scene schedule buf).fb q = buf.fb q ∧
    (rasterSceneTiled cfg pcfg scene schedule buf).zb q = buf.zb q := by
  unfold rasterSceneTiled
  induction schedule generalizing buf with
  | nil => exact ⟨rfl, rfl⟩
  | cons t rest ih =>
    simp only [List.foldl_cons]
    have ht : ¬ inTile cfg t q := hnone t (List.mem_cons_self ..)
    have hrest_none : ∀ t' ∈ rest, ¬ inTile cfg t' q :=
      fun t' hm => hnone t' (List.mem_cons_of_mem t hm)
    have h1 := ih hrest_none (rasterTile cfg pcfg scene t buf)
    have h2 := rasterTile_preserves_outside cfg pcfg scene t q ht buf
    exact ⟨h1.1.trans h2.1, h1.2.trans h2.2⟩

/-- Helper: if `schedule.Nodup` and `t ∈ schedule` with `inTile cfg t q`, then
    `rasterSceneTiled` at `q` equals `rasterTile ... t buf` at `q`. -/
theorem rasterSceneTiled_at_covered_pixel (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (schedule : List TileId) (t : TileId) (q : Pixel)
    (hnd : schedule.Nodup) (hmem : t ∈ schedule) (ht : inTile cfg t q) (buf : RasterBuf) :
    (rasterSceneTiled cfg pcfg scene schedule buf).fb q = (rasterTile cfg pcfg scene t buf).fb q ∧
    (rasterSceneTiled cfg pcfg scene schedule buf).zb q = (rasterTile cfg pcfg scene t buf).zb q := by
  unfold rasterSceneTiled
  induction schedule generalizing buf with
  | nil => simp at hmem
  | cons t' rest ih =>
    rw [List.nodup_cons] at hnd
    obtain ⟨ht'_not, hnd_rest⟩ := hnd
    simp only [List.foldl_cons]
    rcases List.mem_cons.mp hmem with heq | hmem_rest
    · subst heq
      have hnone : ∀ u ∈ rest, ¬ inTile cfg u q := by
        intro u hu hin_u
        have hne : t ≠ u := fun h => ht'_not (h ▸ hu)
        exact tile_disjoint cfg hvalid t u hne q ht hin_u
      exact rasterSceneTiled_preserves_if_no_covering_tile cfg pcfg scene rest q hnone
        (rasterTile cfg pcfg scene t buf)
    · have hne : t' ≠ t := fun h => ht'_not (h ▸ hmem_rest)
      have hnot_t' : ¬ inTile cfg t' q := fun hin' => tile_disjoint cfg hvalid t' t hne q hin' ht
      have hih := ih hnd_rest hmem_rest (rasterTile cfg pcfg scene t' buf)
      have hdep := rasterTile_depends_only_on_self cfg pcfg scene t q
        (rasterTile cfg pcfg scene t' buf) buf
        (rasterTile_preserves_outside cfg pcfg scene t' q hnot_t' buf).1
        (rasterTile_preserves_outside cfg pcfg scene t' q hnot_t' buf).2
      exact ⟨hih.1.trans hdep.1, hih.2.trans hdep.2⟩

/-- A tile schedule is valid & complete for `cfg` iff it has no duplicates and
    contains every tile in `inTileGrid cfg` (and only tiles in `inTileGrid cfg`). -/
def CompleteTileSchedule (cfg : ScreenConfig) (schedule : List TileId) : Prop :=
  schedule.Nodup ∧ ∀ t : TileId, t ∈ schedule ↔ inTileGrid cfg t

/-- The canonical row-major schedule `allTiles cfg` is a `CompleteTileSchedule`. -/
theorem allTiles_complete_schedule (cfg : ScreenConfig) :
    CompleteTileSchedule cfg (allTiles cfg) :=
  ⟨allTiles_nodup cfg, fun t => mem_allTiles_iff cfg t⟩

/-- A screen configuration is tile-aligned when `width` and `height` are exact multiples
    of `tileW` and `tileH` (as in VROOOM's `128×128` framebuffer with `8×8` tiles). -/
structure TileAlignedConfig (cfg : ScreenConfig) : Prop where
  valid     : ValidScreenConfig cfg
  width_eq  : cfg.width = cfg.numTilesX * cfg.tileW
  height_eq : cfg.height = cfg.numTilesY * cfg.tileH

/-- Helper: under `TileAlignedConfig`, any pixel in an in-grid tile is in-screen. -/
theorem inTile_implies_inScreen_aligned (cfg : ScreenConfig) (halign : TileAlignedConfig cfg)
    (t : TileId) (q : Pixel) (hgrid : inTileGrid cfg t) (hin : inTile cfg t q) :
    inScreen cfg q := by
  unfold inTile at hin
  unfold inTileGrid at hgrid
  unfold inScreen
  have hx : q.px < cfg.width := by
    have h1 : (t.tx + 1) * cfg.tileW ≤ cfg.numTilesX * cfg.tileW :=
      Nat.mul_le_mul_right cfg.tileW hgrid.1
    rw [halign.width_eq]; omega
  have hy : q.py < cfg.height := by
    have h1 : (t.ty + 1) * cfg.tileH ≤ cfg.numTilesY * cfg.tileH :=
      Nat.mul_le_mul_right cfg.tileH hgrid.2
    rw [halign.height_eq]; omega
  exact ⟨hx, hy⟩

/-- **Parallel Tile-Merge Soundness Theorem (Screen-Interior, Any Resolution)**. -/
theorem parallel_tile_merge_eq_sequential_inScreen (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (schedule : List TileId) (hcomp : CompleteTileSchedule cfg schedule)
    (initBuf : RasterBuf) (q : Pixel) (hsc : inScreen cfg q) :
    (mergeTileOutputs cfg pcfg scene initBuf).fb q =
      (rasterSceneTiled cfg pcfg scene schedule initBuf).fb q ∧
    (mergeTileOutputs cfg pcfg scene initBuf).zb q =
      (rasterSceneTiled cfg pcfg scene schedule initBuf).zb q := by
  obtain ⟨hnd, hiff⟩ := hcomp
  have htgrid : inTileGrid cfg (tileOf cfg q) := tileOf_inTileGrid cfg hvalid q hsc
  have hmem : tileOf cfg q ∈ schedule := (hiff _).mpr htgrid
  have hin : inTile cfg (tileOf cfg q) q := (inTile_iff_tileOf_eq cfg hvalid (tileOf cfg q) q).mpr rfl
  have hres := rasterSceneTiled_at_covered_pixel cfg hvalid pcfg scene schedule (tileOf cfg q) q
    hnd hmem hin initBuf
  unfold mergeTileOutputs
  simp only [inScreen] at hsc
  simp only [hsc]
  exact ⟨hres.1.symm, hres.2.symm⟩

/-- **Parallel Tile-Merge Soundness Theorem (Full Buffer Equality, Tile-Aligned)**. -/
theorem parallel_tile_merge_eq_sequential (cfg : ScreenConfig) (halign : TileAlignedConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (schedule : List TileId) (hcomp : CompleteTileSchedule cfg schedule)
    (initBuf : RasterBuf) :
    mergeTileOutputs cfg pcfg scene initBuf =
    rasterSceneTiled cfg pcfg scene schedule initBuf := by
  obtain ⟨hnd, hiff⟩ := hcomp
  ext q
  · by_cases hsc : inScreen cfg q
    · exact (parallel_tile_merge_eq_sequential_inScreen cfg halign.valid pcfg scene schedule ⟨hnd, hiff⟩ initBuf q hsc).1
    · unfold mergeTileOutputs
      simp only [inScreen] at hsc
      simp only [hsc, ↓reduceIte]
      have hnone : ∀ t ∈ schedule, ¬ inTile cfg t q := fun t htm hin =>
        hsc (inTile_implies_inScreen_aligned cfg halign t q ((hiff t).mp htm) hin)
      exact (rasterSceneTiled_preserves_if_no_covering_tile cfg pcfg scene schedule q hnone initBuf).1.symm
  · by_cases hsc : inScreen cfg q
    · exact (parallel_tile_merge_eq_sequential_inScreen cfg halign.valid pcfg scene schedule ⟨hnd, hiff⟩ initBuf q hsc).2
    · unfold mergeTileOutputs
      simp only [inScreen] at hsc
      simp only [hsc, ↓reduceIte]
      have hnone : ∀ t ∈ schedule, ¬ inTile cfg t q := fun t htm hin =>
        hsc (inTile_implies_inScreen_aligned cfg halign t q ((hiff t).mp htm) hin)
      exact (rasterSceneTiled_preserves_if_no_covering_tile cfg pcfg scene schedule q hnone initBuf).2.symm

/-!
===============================================================================
  PART 6: MASTER EQUIVALENCE — TILED EARLY-Z == GLOBAL LATE-Z
===============================================================================
-/

/-- Per-pixel direct scene fold: rasterizes `scene` at a single fixed pixel `q` in submission order. -/
def rasterSceneAtPixel (pcfg : FragPipelineCfg) (scene : List Triangle) (q : Pixel) (buf : RasterBuf) : RasterBuf :=
  scene.foldl (fun b tri => rasterPixelEarlyZ pcfg tri q b) buf

/-- Helper: `rasterSceneAtPixel` at `q` depends only on `buf.fb q` and `buf.zb q`. -/
theorem rasterSceneAtPixel_depends_only_on_self (pcfg : FragPipelineCfg)
    (scene : List Triangle) (q : Pixel) (b₁ b₂ : RasterBuf)
    (hfb : b₁.fb q = b₂.fb q) (hzb : b₁.zb q = b₂.zb q) :
    (rasterSceneAtPixel pcfg scene q b₁).fb q = (rasterSceneAtPixel pcfg scene q b₂).fb q ∧
    (rasterSceneAtPixel pcfg scene q b₁).zb q = (rasterSceneAtPixel pcfg scene q b₂).zb q := by
  unfold rasterSceneAtPixel
  induction scene generalizing b₁ b₂ with
  | nil => exact ⟨hfb, hzb⟩
  | cons tri rest ih =>
    simp only [List.foldl_cons]
    have hstep := rasterPixelEarlyZ_depends_only_on_self pcfg tri q b₁ b₂ hfb hzb
    exact ih (rasterPixelEarlyZ pcfg tri q b₁) (rasterPixelEarlyZ pcfg tri q b₂) hstep.1 hstep.2

/-- **General Pixel-Fold Collapse Theorem**. -/
theorem foldl_rasterTriPixels_at_mem_nodup (pcfg : FragPipelineCfg)
    (tris : List Triangle) (ps : List Pixel) (q : Pixel)
    (hnd : ps.Nodup) (hmem : q ∈ ps) (buf : RasterBuf) :
    (tris.foldl (fun b tri => rasterTriPixels pcfg tri ps b) buf).fb q =
    (rasterSceneAtPixel pcfg tris q buf).fb q ∧
    (tris.foldl (fun b tri => rasterTriPixels pcfg tri ps b) buf).zb q =
    (rasterSceneAtPixel pcfg tris q buf).zb q := by
  unfold rasterSceneAtPixel
  induction tris generalizing buf with
  | nil => exact ⟨rfl, rfl⟩
  | cons tri rest ih =>
    simp only [List.foldl_cons]
    have hih := ih (rasterTriPixels pcfg tri ps buf)
    have hstep := rasterTriPixels_at_mem_nodup pcfg tri ps q hnd hmem buf
    have hdep := rasterSceneAtPixel_depends_only_on_self pcfg rest q
      (rasterTriPixels pcfg tri ps buf) (rasterPixelEarlyZ pcfg tri q buf)
      hstep.1 hstep.2
    exact ⟨hih.1.trans hdep.1, hih.2.trans hdep.2⟩

/-- **Conservative Filter Equivalence Theorem**. -/
theorem rasterSceneAtPixel_filter_complete (pcfg : FragPipelineCfg)
    (scene : List Triangle) (pred : Triangle → Bool) (q : Pixel)
    (hcomp : ∀ tri ∈ scene, triCovers pcfg.coverageRule tri q = true → pred tri = true)
    (buf : RasterBuf) :
    rasterSceneAtPixel pcfg (scene.filter pred) q buf =
    rasterSceneAtPixel pcfg scene q buf := by
  unfold rasterSceneAtPixel
  induction scene generalizing buf with
  | nil => rfl
  | cons tri rest ih =>
    have hrest : ∀ tri' ∈ rest, triCovers pcfg.coverageRule tri' q = true → pred tri' = true :=
      fun tri' hm hc => hcomp tri' (List.mem_cons_of_mem tri hm) hc
    simp only [List.filter_cons]
    cases hp : pred tri
    · have hnc : triCovers pcfg.coverageRule tri q = false := by
        cases hc : triCovers pcfg.coverageRule tri q
        · rfl
        · have ht := hcomp tri (List.mem_cons_self ..) hc
          rw [hp] at ht
          exact absurd ht Bool.false_ne_true
      simp only [Bool.false_eq_true, ↓reduceIte, List.foldl_cons]
      rw [rasterPixelEarlyZ_uncovered_id pcfg tri q buf hnc]
      exact ih hrest buf
    · simp only [List.foldl_cons]
      exact ih hrest (rasterPixelEarlyZ pcfg tri q buf)

/-- **Master Equivalence Theorem (Screen-Interior, Any Resolution)**. -/
theorem tiled_raster_eq_global_raster_inScreen (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (hpos : ∀ tri ∈ scene, 0 < tri.geom.area2)
    (schedule : List TileId) (hcomp : CompleteTileSchedule cfg schedule)
    (initBuf : RasterBuf) (q : Pixel) (hsc : inScreen cfg q) :
    (rasterSceneTiled cfg pcfg scene schedule initBuf).fb q =
      (rasterSceneGlobal cfg pcfg scene initBuf).fb q ∧
    (rasterSceneTiled cfg pcfg scene schedule initBuf).zb q =
      (rasterSceneGlobal cfg pcfg scene initBuf).zb q := by
  obtain ⟨hnd_s, hiff_s⟩ := hcomp
  have htgrid : inTileGrid cfg (tileOf cfg q) := tileOf_inTileGrid cfg hvalid q hsc
  have hmem_t : tileOf cfg q ∈ schedule := (hiff_s _).mpr htgrid
  have hin_t : inTile cfg (tileOf cfg q) q :=
    (inTile_iff_tileOf_eq cfg hvalid (tileOf cfg q) q).mpr rfl
  have h1 := rasterSceneTiled_at_covered_pixel cfg hvalid pcfg scene schedule (tileOf cfg q) q
    hnd_s hmem_t hin_t initBuf
  have hmem_tp : q ∈ tilePixels cfg (tileOf cfg q) := (mem_tilePixels_iff cfg (tileOf cfg q) q).mpr hin_t
  have h2 := foldl_rasterTriPixels_at_mem_nodup pcfg (buildTileBin cfg scene (tileOf cfg q))
    (tilePixels cfg (tileOf cfg q)) q (tilePixels_nodup cfg (tileOf cfg q)) hmem_tp initBuf
  have hfilt := rasterSceneAtPixel_filter_complete pcfg scene
    (fun tri => binPredicate cfg tri.geom (tileOf cfg q)) q
    (fun tri hm hc => binPredicate_complete cfg pcfg.coverageRule tri (tileOf cfg q) q
      (hpos tri hm) hin_t hc) initBuf
  have hmem_sp : q ∈ screenPixels cfg := (mem_screenPixels_iff cfg q).mpr hsc
  have h3 := foldl_rasterTriPixels_at_mem_nodup pcfg scene (screenPixels cfg) q
    (screenPixels_nodup cfg) hmem_sp initBuf
  constructor
  · rw [h1.1]; unfold rasterTile; rw [h2.1]; unfold buildTileBin; rw [hfilt]; unfold rasterSceneGlobal; exact h3.1.symm
  · rw [h1.2]; unfold rasterTile; rw [h2.2]; unfold buildTileBin; rw [hfilt]; unfold rasterSceneGlobal; exact h3.2.symm

/-- **Master Equivalence Theorem (Tile-Binned Early-Z == Global Early-Z, Full Buffer)**. -/
theorem tiled_raster_eq_global_raster (cfg : ScreenConfig) (halign : TileAlignedConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (hpos : ∀ tri ∈ scene, 0 < tri.geom.area2)
    (schedule : List TileId) (hcomp : CompleteTileSchedule cfg schedule)
    (initBuf : RasterBuf) :
    rasterSceneTiled cfg pcfg scene schedule initBuf =
    rasterSceneGlobal cfg pcfg scene initBuf := by
  obtain ⟨hnd_s, hiff_s⟩ := hcomp
  ext q
  · by_cases hsc : inScreen cfg q
    · exact (tiled_raster_eq_global_raster_inScreen cfg halign.valid pcfg scene hpos schedule ⟨hnd_s, hiff_s⟩ initBuf q hsc).1
    · have hnone : ∀ t ∈ schedule, ¬ inTile cfg t q := fun t htm hin =>
        hsc (inTile_implies_inScreen_aligned cfg halign t q ((hiff_s t).mp htm) hin)
      have h1 := (rasterSceneTiled_preserves_if_no_covering_tile cfg pcfg scene schedule q hnone initBuf).1
      have hnot_sp : q ∉ screenPixels cfg := fun hm => hsc ((mem_screenPixels_iff cfg q).mp hm)
      have h2 := (foldl_rasterTriPixels_preserves_not_mem pcfg scene (screenPixels cfg) q hnot_sp initBuf).1
      rw [h1]; exact h2.symm
  · by_cases hsc : inScreen cfg q
    · exact (tiled_raster_eq_global_raster_inScreen cfg halign.valid pcfg scene hpos schedule ⟨hnd_s, hiff_s⟩ initBuf q hsc).2
    · have hnone : ∀ t ∈ schedule, ¬ inTile cfg t q := fun t htm hin =>
        hsc (inTile_implies_inScreen_aligned cfg halign t q ((hiff_s t).mp htm) hin)
      have h1 := (rasterSceneTiled_preserves_if_no_covering_tile cfg pcfg scene schedule q hnone initBuf).2
      have hnot_sp : q ∉ screenPixels cfg := fun hm => hsc ((mem_screenPixels_iff cfg q).mp hm)
      have h2 := (foldl_rasterTriPixels_preserves_not_mem pcfg scene (screenPixels cfg) q hnot_sp initBuf).2
      rw [h1]; exact h2.symm

/-- **Master End-to-End Vulkan 1.4 Theorem (Tiled Early-Z == Global Late-Z)**. -/
theorem tiled_earlyZ_eq_global_lateZ (cfg : ScreenConfig) (halign : TileAlignedConfig cfg)
    (pcfg : FragPipelineCfg) (hpure : EarlyZSoundPrecond pcfg)
    (scene : List Triangle) (hpos : ∀ tri ∈ scene, 0 < tri.geom.area2)
    (schedule : List TileId) (hcomp : CompleteTileSchedule cfg schedule)
    (initBuf : RasterBuf) :
    rasterSceneTiled cfg pcfg scene schedule initBuf =
    rasterSceneGlobalLateZ cfg pcfg scene initBuf :=
  (tiled_raster_eq_global_raster cfg halign pcfg scene hpos schedule hcomp initBuf).trans
    (rasterSceneGlobal_eq_lateZ cfg pcfg hpure scene initBuf)

/-- **Schedule Determinism Across Any Two Complete Tile Schedules**. -/
theorem tiled_raster_deterministic_across_schedules (cfg : ScreenConfig) (halign : TileAlignedConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (s₁ s₂ : List TileId)
    (h1 : CompleteTileSchedule cfg s₁) (h2 : CompleteTileSchedule cfg s₂)
    (initBuf : RasterBuf) :
    rasterSceneTiled cfg pcfg scene s₁ initBuf =
    rasterSceneTiled cfg pcfg scene s₂ initBuf :=
  (parallel_tile_merge_eq_sequential cfg halign pcfg scene s₁ h1 initBuf).symm.trans
    (parallel_tile_merge_eq_sequential cfg halign pcfg scene s₂ h2 initBuf)

/-!
===============================================================================
  PART 7: INTRA-TILE TRIANGLE ORDER INDEPENDENCE & DEPTH-BUFFER COMMUTATIVITY
===============================================================================
-/

/-- Solid Early-Z pipeline configuration (matches `vulkan_sw_rast.zed` defaults). -/
structure SolidEarlyZCfg (pcfg : FragPipelineCfg) : Prop where
  blendSolid  : pcfg.blendMode = .solid
  depthTest   : pcfg.depthTestEnable = true
  depthWrite  : pcfg.depthWriteEnable = true
  depthOpLess : pcfg.depthOp = .vkLess
  noDiscard   : pcfg.shaderDiscards = false

/-- Two triangles are strictly depth-separated iff they never evaluate to the same depth. -/
def StrictDepthSeparated (tri₁ tri₂ : Triangle) : Prop :=
  ∀ p : Pixel, tri₁.evalDepth p ≠ tri₂.evalDepth p

/-- Simplified single-pixel Early-Z step formula under `SolidEarlyZCfg`. -/
theorem rasterPixelEarlyZ_solid_eq (pcfg : FragPipelineCfg) (hop : SolidEarlyZCfg pcfg)
    (tri : Triangle) (p : Pixel) (buf : RasterBuf) :
    rasterPixelEarlyZ pcfg tri p buf =
    if triCovers pcfg.coverageRule tri p = true ∧
       depthInRange pcfg (tri.evalDepth p) = true ∧
       tri.evalDepth p < buf.zb p then
      buf.setPixel p (tri.evalColor p) (tri.evalDepth p)
    else
      buf := by
  unfold rasterPixelEarlyZ passesDepthTest
  rw [hop.blendSolid, hop.depthTest, hop.depthWrite, hop.depthOpLess, hop.noDiscard]
  simp only [Bool.false_and, Bool.false_eq_true, ↓reduceIte, depthCompare, blendColor]
  cases hcov : triCovers pcfg.coverageRule tri p
  · simp
  · cases hr : depthInRange pcfg (tri.evalDepth p)
    · simp
    · by_cases hlt : tri.evalDepth p < buf.zb p
      · simp only [hlt, decide_true, Bool.and_self, ↓reduceIte, true_and]
        exact setDepthOnly_setColorOnly_eq_setPixel buf p (tri.evalColor p) (tri.evalDepth p)
      · simp [hlt]

/-- **Intra-Pixel Strict-Depth Commutativity Theorem**. -/
theorem rasterPixelEarlyZ_commute_strict_depth (pcfg : FragPipelineCfg)
    (hop : SolidEarlyZCfg pcfg) (tri₁ tri₂ : Triangle) (p : Pixel)
    (hsep : tri₁.evalDepth p ≠ tri₂.evalDepth p) (buf : RasterBuf) :
    rasterPixelEarlyZ pcfg tri₁ p (rasterPixelEarlyZ pcfg tri₂ p buf) =
    rasterPixelEarlyZ pcfg tri₂ p (rasterPixelEarlyZ pcfg tri₁ p buf) := by
  rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ p buf]
  rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ p buf]
  by_cases h1 : triCovers pcfg.coverageRule tri₁ p = true ∧ depthInRange pcfg (tri₁.evalDepth p) = true
  · by_cases h2 : triCovers pcfg.coverageRule tri₂ p = true ∧ depthInRange pcfg (tri₂.evalDepth p) = true
    · rcases Nat.lt_trichotomy (tri₁.evalDepth p) (tri₂.evalDepth p) with hlt12 | heq12 | hlt21
      · by_cases hz2 : tri₂.evalDepth p < buf.zb p
        · have hz1 : tri₁.evalDepth p < buf.zb p := Nat.lt_trans hlt12 hz2
          simp only [h1.1, h1.2, h2.1, h2.2, hz1, hz2, and_self, ↓reduceIte]
          rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ p]
          rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ p]
          simp only [RasterBuf.setPixel, ↓reduceIte, h1.1, h1.2, h2.1, h2.2, hlt12, and_self]
          have hnot21 : ¬ (tri₂.evalDepth p < tri₁.evalDepth p) := Nat.not_lt_of_gt hlt12
          simp only [hnot21, and_false, ↓reduceIte]
          ext q <;> by_cases hqp : q = p <;> simp [hqp]
        · by_cases hz1 : tri₁.evalDepth p < buf.zb p
          · simp only [h1.1, h1.2, h2.1, h2.2, hz1, hz2, and_self, and_false, ↓reduceIte]
            rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ p]
            rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ p]
            have hnot21 : ¬ (tri₂.evalDepth p < tri₁.evalDepth p) := Nat.not_lt_of_gt hlt12
            simp [RasterBuf.setPixel, h1.1, h1.2, hz1, hnot21]
          · simp only [h1.1, h1.2, h2.1, h2.2, hz1, hz2, and_false, ↓reduceIte]
            rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ p]
            rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ p]
            simp [hz1, hz2]
      · exact absurd heq12 hsep
      · by_cases hz1 : tri₁.evalDepth p < buf.zb p
        · have hz2 : tri₂.evalDepth p < buf.zb p := Nat.lt_trans hlt21 hz1
          simp only [h1.1, h1.2, h2.1, h2.2, hz1, hz2, and_self, ↓reduceIte]
          rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ p]
          rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ p]
          simp only [RasterBuf.setPixel, ↓reduceIte, h1.1, h1.2, h2.1, h2.2, hlt21, and_self]
          have hnot12 : ¬ (tri₁.evalDepth p < tri₂.evalDepth p) := Nat.not_lt_of_gt hlt21
          simp only [hnot12, and_false, ↓reduceIte]
          ext q <;> by_cases hqp : q = p <;> simp [hqp]
        · by_cases hz2 : tri₂.evalDepth p < buf.zb p
          · simp only [h1.1, h1.2, h2.1, h2.2, hz1, hz2, and_self, and_false, ↓reduceIte]
            rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ p]
            rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ p]
            have hnot12 : ¬ (tri₁.evalDepth p < tri₂.evalDepth p) := Nat.not_lt_of_gt hlt21
            simp [RasterBuf.setPixel, h2.1, h2.2, hz2, hnot12]
          · simp only [h1.1, h1.2, h2.1, h2.2, hz1, hz2, and_false, ↓reduceIte]
            rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ p]
            rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ p]
            simp [hz1, hz2]
    · have h2f : ¬ (triCovers pcfg.coverageRule tri₂ p = true ∧
          depthInRange pcfg (tri₂.evalDepth p) = true ∧ tri₂.evalDepth p < buf.zb p) :=
        fun ⟨hc, hr, _⟩ => h2 ⟨hc, hr⟩
      simp only [h2f, ↓reduceIte]
      rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ p buf]
      rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ p]
      have h2f' : ∀ (b : RasterBuf), ¬ (triCovers pcfg.coverageRule tri₂ p = true ∧
          depthInRange pcfg (tri₂.evalDepth p) = true ∧ tri₂.evalDepth p < b.zb p) :=
        fun _ ⟨hc, hr, _⟩ => h2 ⟨hc, hr⟩
      simp [h2f']
  · have h1f : ¬ (triCovers pcfg.coverageRule tri₁ p = true ∧
        depthInRange pcfg (tri₁.evalDepth p) = true ∧ tri₁.evalDepth p < buf.zb p) :=
      fun ⟨hc, hr, _⟩ => h1 ⟨hc, hr⟩
    simp only [h1f, ↓reduceIte]
    rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ p buf]
    rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ p]
    have h1f' : ∀ (b : RasterBuf), ¬ (triCovers pcfg.coverageRule tri₁ p = true ∧
        depthInRange pcfg (tri₁.evalDepth p) = true ∧ tri₁.evalDepth p < b.zb p) :=
      fun _ ⟨hc, hr, _⟩ => h1 ⟨hc, hr⟩
    simp [h1f']

/-- **Depth-Buffer Commutativity EVEN WITH EQUAL-DEPTH TIES**. -/
theorem depth_buffer_commute_with_ties (pcfg : FragPipelineCfg)
    (hop : SolidEarlyZCfg pcfg) (tri₁ tri₂ : Triangle) (p q : Pixel) (buf : RasterBuf) :
    (rasterPixelEarlyZ pcfg tri₁ p (rasterPixelEarlyZ pcfg tri₂ p buf)).zb q =
    (rasterPixelEarlyZ pcfg tri₂ p (rasterPixelEarlyZ pcfg tri₁ p buf)).zb q := by
  by_cases hqp : q = p
  · subst hqp
    by_cases hsep : tri₁.evalDepth q ≠ tri₂.evalDepth q
    · rw [rasterPixelEarlyZ_commute_strict_depth pcfg hop tri₁ tri₂ q hsep buf]
    · have heq : tri₁.evalDepth q = tri₂.evalDepth q := by
        cases Nat.decEq (tri₁.evalDepth q) (tri₂.evalDepth q) with
        | isTrue h => exact h
        | isFalse h => exact absurd h hsep
      rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ q buf]
      rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ q buf]
      rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₁ q]
      rw [rasterPixelEarlyZ_solid_eq pcfg hop tri₂ q]
      rw [heq]
      cases h1 : triCovers pcfg.coverageRule tri₁ q <;>
      cases h2 : triCovers pcfg.coverageRule tri₂ q <;>
      cases hr : depthInRange pcfg (tri₂.evalDepth q) <;>
      by_cases hlt : tri₂.evalDepth q < buf.zb q <;>
      simp [RasterBuf.setPixel, hlt]
  · have h1 := (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p q hqp (rasterPixelEarlyZ pcfg tri₂ p buf)).2
    have h2 := (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p q hqp buf).2
    have h3 := (rasterPixelEarlyZ_other_unchanged pcfg tri₂ p q hqp (rasterPixelEarlyZ pcfg tri₁ p buf)).2
    have h4 := (rasterPixelEarlyZ_other_unchanged pcfg tri₁ p q hqp buf).2
    rw [h1, h2, h3, h4]

/-- Depth-buffer dependence on `zb` alone under `SolidEarlyZCfg`. -/
theorem rasterPixelEarlyZ_zb_depends_only_on_zb (pcfg : FragPipelineCfg)
    (hop : SolidEarlyZCfg pcfg) (tri : Triangle) (p : Pixel) (b₁ b₂ : RasterBuf)
    (hzb : b₁.zb p = b₂.zb p) :
    (rasterPixelEarlyZ pcfg tri p b₁).zb p = (rasterPixelEarlyZ pcfg tri p b₂).zb p := by
  rw [rasterPixelEarlyZ_solid_eq pcfg hop tri p b₁]
  rw [rasterPixelEarlyZ_solid_eq pcfg hop tri p b₂]
  rw [hzb]
  by_cases h : triCovers pcfg.coverageRule tri p = true ∧ depthInRange pcfg (tri.evalDepth p) = true ∧ tri.evalDepth p < b₂.zb p
  · simp [h, RasterBuf.setPixel]
  · simp [h, hzb]

/-- **Scene-Wide Depth-Buffer Order Independence (Even With Ties!)**. -/
theorem depth_buffer_order_independent_with_ties (pcfg : FragPipelineCfg)
    (hop : SolidEarlyZCfg pcfg) (s₁ s₂ : List Triangle)
    (hperm : ListPerm s₁ s₂) (q : Pixel) (buf : RasterBuf) :
    (rasterSceneAtPixel pcfg s₁ q buf).zb q =
    (rasterSceneAtPixel pcfg s₂ q buf).zb q := by
  have hdep : ∀ (tris : List Triangle) (b₁ b₂ : RasterBuf),
      b₁.zb q = b₂.zb q →
      (rasterSceneAtPixel pcfg tris q b₁).zb q = (rasterSceneAtPixel pcfg tris q b₂).zb q := by
    intro tris
    unfold rasterSceneAtPixel
    induction tris with
    | nil => intro _ _ hz; exact hz
    | cons tri rest ih =>
      intro b₁ b₂ hz
      simp only [List.foldl_cons]
      exact ih _ _ (rasterPixelEarlyZ_zb_depends_only_on_zb pcfg hop tri q b₁ b₂ hz)
  unfold rasterSceneAtPixel
  induction hperm generalizing buf with
  | nil => rfl
  | cons tri _ ih =>
    simp only [List.foldl_cons]
    exact ih (rasterPixelEarlyZ pcfg tri q buf)
  | swap tri₁ tri₂ rest =>
    simp only [List.foldl_cons]
    have hcomm := depth_buffer_commute_with_ties pcfg hop tri₂ tri₁ q q buf
    exact hdep rest _ _ hcomm.symm
  | trans _ _ ih1 ih2 =>
    exact (ih1 buf).trans (ih2 buf)

/-- Pairwise strict depth separation across all distinct triangles in a scene. -/
def PairwiseStrictDepthSeparated (scene : List Triangle) : Prop :=
  ∀ t₁ ∈ scene, ∀ t₂ ∈ scene, t₁ ≠ t₂ → StrictDepthSeparated t₁ t₂

theorem ListPerm.mem_iff {α : Type} {l₁ l₂ : List α} (h : ListPerm l₁ l₂) (x : α) :
    x ∈ l₁ ↔ x ∈ l₂ := by
  induction h with
  | nil => exact Iff.rfl
  | cons y _ ih => simp only [List.mem_cons, ih]
  | swap y z l =>
    simp only [List.mem_cons]
    constructor <;> intro hm <;> rcases hm with h | h | h
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
    · exact Or.inr (Or.inl h)
    · exact Or.inl h
    · exact Or.inr (Or.inr h)
  | trans _ _ ih1 ih2 => exact ih1.trans ih2

/-- **Intra-Tile Full Color + Depth Order Independence Under Strict Depth Separation**. -/
theorem intraTile_order_independent_strict_depth (pcfg : FragPipelineCfg)
    (hop : SolidEarlyZCfg pcfg) (s₁ s₂ : List Triangle)
    (hperm : ListPerm s₁ s₂) (hsep : PairwiseStrictDepthSeparated s₁)
    (q : Pixel) (buf : RasterBuf) :
    rasterSceneAtPixel pcfg s₁ q buf = rasterSceneAtPixel pcfg s₂ q buf := by
  unfold rasterSceneAtPixel
  induction hperm generalizing buf with
  | nil => rfl
  | cons tri _ ih =>
    simp only [List.foldl_cons]
    have hsep' : PairwiseStrictDepthSeparated _ := fun t₁ h1 t₂ h2 hne =>
      hsep t₁ (List.mem_cons_of_mem tri h1) t₂ (List.mem_cons_of_mem tri h2) hne
    exact ih hsep' (rasterPixelEarlyZ pcfg tri q buf)
  | swap tri₁ tri₂ rest =>
    simp only [List.foldl_cons]
    by_cases heq : tri₁ = tri₂
    · subst heq; rfl
    · have h12 : StrictDepthSeparated tri₂ tri₁ :=
        hsep tri₂ (List.mem_cons_self ..) tri₁ (List.mem_cons_of_mem _ (List.mem_cons_self ..)) (Ne.symm heq)
      rw [rasterPixelEarlyZ_commute_strict_depth pcfg hop tri₂ tri₁ q (h12 q) buf]
  | trans h12 _ ih1 ih2 =>
    have hsep2 : PairwiseStrictDepthSeparated _ := fun t₁ hm1 t₂ hm2 hne =>
      hsep t₁ ((h12.mem_iff t₁).mpr hm1) t₂ ((h12.mem_iff t₂).mpr hm2) hne
    exact (ih1 hsep buf).trans (ih2 hsep2 buf)

/-!
===============================================================================
  PART 8: BOUNDED TILE-BIN CAPACITY & DETERMINISTIC FRAMEBUFFER CHECKSUMS
===============================================================================
-/

/-- Bounded per-tile triangle bin with capacity `cap`
    (mirrors `if !rej && cnt < 256` in `vulkan_sw_rast.zed`). -/
def buildTileBinBounded (cfg : ScreenConfig) (cap : Nat)
    (scene : List Triangle) (t : TileId) : List Triangle :=
  (buildTileBin cfg scene t).take cap

/-- No-overflow capacity guard: every in-grid tile's bin fits within `cap` entries. -/
def BinNoOverflow (cfg : ScreenConfig) (cap : Nat) (scene : List Triangle) : Prop :=
  ∀ t : TileId, inTileGrid cfg t → (buildTileBin cfg scene t).length ≤ cap

/-- Bounded-bin per-tile rasterizer. -/
def rasterTileBounded (cfg : ScreenConfig) (pcfg : FragPipelineCfg) (cap : Nat)
    (scene : List Triangle) (t : TileId) (buf : RasterBuf) : RasterBuf :=
  (buildTileBinBounded cfg cap scene t).foldl
    (fun b tri => rasterTriPixels pcfg tri (tilePixels cfg t) b) buf

/-- Bounded-bin tiled scene rasterizer over an arbitrary tile schedule. -/
def rasterSceneTiledBounded (cfg : ScreenConfig) (pcfg : FragPipelineCfg) (cap : Nat)
    (scene : List Triangle) (schedule : List TileId) (buf : RasterBuf) : RasterBuf :=
  schedule.foldl (fun b t => rasterTileBounded cfg pcfg cap scene t b) buf

/-- **Bounded Bin Equivalence (Single Tile)**. -/
theorem bounded_bin_eq_unbounded (cfg : ScreenConfig) (cap : Nat)
    (scene : List Triangle) (t : TileId)
    (hno : BinNoOverflow cfg cap scene) (hgrid : inTileGrid cfg t) :
    buildTileBinBounded cfg cap scene t = buildTileBin cfg scene t := by
  unfold buildTileBinBounded
  exact List.take_of_length_le (hno t hgrid)

/-- **Bounded Tile Rasterizer Equivalence (Single Tile)**. -/
theorem rasterTileBounded_eq_unbounded (cfg : ScreenConfig) (pcfg : FragPipelineCfg) (cap : Nat)
    (scene : List Triangle) (t : TileId)
    (hno : BinNoOverflow cfg cap scene) (hgrid : inTileGrid cfg t) (buf : RasterBuf) :
    rasterTileBounded cfg pcfg cap scene t buf = rasterTile cfg pcfg scene t buf := by
  unfold rasterTileBounded rasterTile
  rw [bounded_bin_eq_unbounded cfg cap scene t hno hgrid]

/-- **Bounded Tiled Scene Equivalence**. -/
theorem bounded_tiled_eq_unbounded_tiled (cfg : ScreenConfig) (pcfg : FragPipelineCfg) (cap : Nat)
    (scene : List Triangle) (hno : BinNoOverflow cfg cap scene)
    (schedule : List TileId) (hgrid : ∀ t ∈ schedule, inTileGrid cfg t)
    (buf : RasterBuf) :
    rasterSceneTiledBounded cfg pcfg cap scene schedule buf =
    rasterSceneTiled cfg pcfg scene schedule buf := by
  unfold rasterSceneTiledBounded rasterSceneTiled
  induction schedule generalizing buf with
  | nil => rfl
  | cons t rest ih =>
    simp only [List.foldl_cons]
    have ht : inTileGrid cfg t := hgrid t (List.mem_cons_self ..)
    have hrest : ∀ t' ∈ rest, inTileGrid cfg t' := fun t' hm => hgrid t' (List.mem_cons_of_mem t hm)
    rw [rasterTileBounded_eq_unbounded cfg pcfg cap scene t hno ht buf]
    exact ih hrest (rasterTile cfg pcfg scene t buf)

/-- **Master End-to-End Bounded Vulkan 1.4 Theorem**. -/
theorem bounded_tiled_earlyZ_eq_global_lateZ (cfg : ScreenConfig) (halign : TileAlignedConfig cfg)
    (pcfg : FragPipelineCfg) (hpure : EarlyZSoundPrecond pcfg) (cap : Nat)
    (scene : List Triangle) (hpos : ∀ tri ∈ scene, 0 < tri.geom.area2)
    (hno : BinNoOverflow cfg cap scene)
    (schedule : List TileId) (hcomp : CompleteTileSchedule cfg schedule)
    (initBuf : RasterBuf) :
    rasterSceneTiledBounded cfg pcfg cap scene schedule initBuf =
    rasterSceneGlobalLateZ cfg pcfg scene initBuf := by
  have hgrid : ∀ t ∈ schedule, inTileGrid cfg t := fun t hm => (hcomp.2 t).mp hm
  rw [bounded_tiled_eq_unbounded_tiled cfg pcfg cap scene hno schedule hgrid initBuf]
  exact tiled_earlyZ_eq_global_lateZ cfg halign pcfg hpure scene hpos schedule hcomp initBuf

/-- Deterministic 64-bit FNV-style mixing step (mirrors `fnv_u24` in `vulkan_sw_rast.zed`). -/
def hashMix (acc x : Nat) : Nat :=
  ((acc * 16777619) + x) % 18446744073709551616

/-- Deterministic FNV-1a 64-bit offset basis (`0xcbf29ce484222325`). -/
def hashInit : Nat := 14695981039346656037

/-- Deterministic color framebuffer checksum over all in-screen pixels (`fb_fnv64`). -/
def hashColorBuf (cfg : ScreenConfig) (buf : RasterBuf) : Nat :=
  (screenPixels cfg).foldl (fun h p => hashMix h (buf.fb p)) hashInit

/-- Deterministic depth-buffer checksum over all in-screen pixels (`depth_fnv64`). -/
def hashDepthBuf (cfg : ScreenConfig) (buf : RasterBuf) : Nat :=
  (screenPixels cfg).foldl (fun h p => hashMix h (buf.zb p)) hashInit

/-- Helper: folding any mixer `mix : Nat → Nat → Nat` over a pixel list depends only on
    values at pixels in the list. -/
theorem foldl_mix_congr (mix : Nat → Nat → Nat) (ps : List Pixel) (f g : Pixel → Nat)
    (heq : ∀ p ∈ ps, f p = g p) (acc : Nat) :
    ps.foldl (fun h p => mix h (f p)) acc =
    ps.foldl (fun h p => mix h (g p)) acc := by
  induction ps generalizing acc with
  | nil => rfl
  | cons p rest ih =>
    simp only [List.foldl_cons]
    have hp : f p = g p := heq p (List.mem_cons_self ..)
    rw [hp]
    exact ih (fun q hm => heq q (List.mem_cons_of_mem p hm)) (mix acc (g p))

/-- Color-hash extensionality on in-screen pixels. -/
theorem hashColorBuf_congr (cfg : ScreenConfig) (b₁ b₂ : RasterBuf)
    (heq : ∀ p, inScreen cfg p → b₁.fb p = b₂.fb p) :
    hashColorBuf cfg b₁ = hashColorBuf cfg b₂ :=
  foldl_mix_congr hashMix (screenPixels cfg) b₁.fb b₂.fb
    (fun p hm => heq p ((mem_screenPixels_iff cfg p).mp hm)) hashInit

/-- Depth-hash extensionality on in-screen pixels. -/
theorem hashDepthBuf_congr (cfg : ScreenConfig) (b₁ b₂ : RasterBuf)
    (heq : ∀ p, inScreen cfg p → b₁.zb p = b₂.zb p) :
    hashDepthBuf cfg b₁ = hashDepthBuf cfg b₂ :=
  foldl_mix_congr hashMix (screenPixels cfg) b₁.zb b₂.zb
    (fun p hm => heq p ((mem_screenPixels_iff cfg p).mp hm)) hashInit

/-- **Deterministic Frame & Depth Checksum Across Arbitrary Tile Schedules (Any Resolution)**. -/
theorem hashFrame_invariant_across_tile_schedules (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (pcfg : FragPipelineCfg) (scene : List Triangle)
    (s₁ s₂ : List TileId)
    (h1 : CompleteTileSchedule cfg s₁) (h2 : CompleteTileSchedule cfg s₂)
    (initBuf : RasterBuf) :
    hashColorBuf cfg (rasterSceneTiled cfg pcfg scene s₁ initBuf) =
      hashColorBuf cfg (rasterSceneTiled cfg pcfg scene s₂ initBuf) ∧
    hashDepthBuf cfg (rasterSceneTiled cfg pcfg scene s₁ initBuf) =
      hashDepthBuf cfg (rasterSceneTiled cfg pcfg scene s₂ initBuf) := by
  constructor
  · apply hashColorBuf_congr
    intro p hsc
    have hm1 := (parallel_tile_merge_eq_sequential_inScreen cfg hvalid pcfg scene s₁ h1 initBuf p hsc).1
    have hm2 := (parallel_tile_merge_eq_sequential_inScreen cfg hvalid pcfg scene s₂ h2 initBuf p hsc).1
    exact hm1.symm.trans hm2
  · apply hashDepthBuf_congr
    intro p hsc
    have hm1 := (parallel_tile_merge_eq_sequential_inScreen cfg hvalid pcfg scene s₁ h1 initBuf p hsc).2
    have hm2 := (parallel_tile_merge_eq_sequential_inScreen cfg hvalid pcfg scene s₂ h2 initBuf p hsc).2
    exact hm1.symm.trans hm2

/-- **Bounded Tiled Early-Z Checksum == Global Late-Z Checksum (Any Resolution)**. -/
theorem hashFrame_bounded_tiled_eq_global_lateZ (cfg : ScreenConfig) (hvalid : ValidScreenConfig cfg)
    (pcfg : FragPipelineCfg) (hpure : EarlyZSoundPrecond pcfg) (cap : Nat)
    (scene : List Triangle) (hpos : ∀ tri ∈ scene, 0 < tri.geom.area2)
    (hno : BinNoOverflow cfg cap scene)
    (schedule : List TileId) (hcomp : CompleteTileSchedule cfg schedule)
    (initBuf : RasterBuf) :
    hashColorBuf cfg (rasterSceneTiledBounded cfg pcfg cap scene schedule initBuf) =
      hashColorBuf cfg (rasterSceneGlobalLateZ cfg pcfg scene initBuf) ∧
    hashDepthBuf cfg (rasterSceneTiledBounded cfg pcfg cap scene schedule initBuf) =
      hashDepthBuf cfg (rasterSceneGlobalLateZ cfg pcfg scene initBuf) := by
  have hgrid : ∀ t ∈ schedule, inTileGrid cfg t := fun t hm => (hcomp.2 t).mp hm
  rw [bounded_tiled_eq_unbounded_tiled cfg pcfg cap scene hno schedule hgrid initBuf]
  rw [← rasterSceneGlobal_eq_lateZ cfg pcfg hpure scene initBuf]
  constructor
  · apply hashColorBuf_congr
    intro p hsc
    exact (tiled_raster_eq_global_raster_inScreen cfg hvalid pcfg scene hpos schedule hcomp initBuf p hsc).1
  · apply hashDepthBuf_congr
    intro p hsc
    exact (tiled_raster_eq_global_raster_inScreen cfg hvalid pcfg scene hpos schedule hcomp initBuf p hsc).2

/-!
===============================================================================
  PART 9: 9 CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES
  (Proving Strict Necessity of Every Precondition and Guard!)
===============================================================================
-/

/-- Helper: small `2×2` screen with `1×1` tiles (`2×2 = 4` tiles) for crisp counterexamples. -/
def cfg2x2 : ScreenConfig := { width := 2, height := 2, tileW := 1, tileH := 1 }

/-- Standard pure Early-Z solid Vulkan 1.4 pipeline configuration (with `depthMax = 10`). -/
def pureSolidCfg : FragPipelineCfg :=
  { coverageRule         := .inclusive
    depthTestEnable      := true
    depthWriteEnable     := true
    depthOp              := .vkLess
    depthMax             := 10
    blendMode            := .solid
    shaderSideEffectFree := true
    shaderModifiesDepth  := false
    shaderDiscards       := false }

/-- Standard cleared framebuffer (`fb = 0`, `zb = 10`). -/
def clearBuf10 : RasterBuf :=
  { fb := fun _ => 0, zb := fun _ => 10 }

/-- Large CCW triangle covering the entire `4×4` screen (in 2× integer coordinates:
    `(0,0) → (10,0) → (0,10)`, `area2 = 100 > 0`). -/
def fullCoverGeom : TriGeom :=
  { v0 := { x := 0, y := 0 }, v1 := { x := 10, y := 0 }, v2 := { x := 0, y := 10 },
    minTx := 0, maxTx := 10, minTy := 0, maxTy := 10 }

/-- Construct a constant-color, constant-depth triangle with optional discard/depth override. -/
def mkConstTri (tid : Nat) (g : TriGeom) (col : Color) (z : Depth)
    (disc : Bool := false) (zOver : Depth := z) : Triangle :=
  { triId             := tid
    geom              := g
    evalDepth         := fun _ => z
    evalColor         := fun _ => col
    fragDiscard       := fun _ => disc
    fragDepthOverride := fun _ => zOver }

/-- **Negative Control 1 — Non-Disjoint Overlapping Tiles Break Commutativity**. -/
theorem neg_ctrl_1_non_disjoint_tile_overlap_breaks_commutativity :
    ∃ (pcfg : FragPipelineCfg) (t1 t2 : Triangle) (psA psB : List Pixel) (buf : RasterBuf),
      rasterTriPixels pcfg t2 psB (rasterTriPixels pcfg t1 psA buf) ≠
      rasterTriPixels pcfg t1 psA (rasterTriPixels pcfg t2 psB buf) := by
  refine ⟨pureSolidCfg, mkConstTri 1 fullCoverGeom 11 2, mkConstTri 2 fullCoverGeom 22 2,
          [{ px := 0, py := 0 }], [{ px := 0, py := 0 }], clearBuf10, ?_⟩
  intro heq
  have hfb := congrArg (fun b => b.fb { px := 0, py := 0 }) heq
  have hl : (rasterTriPixels pureSolidCfg (mkConstTri 2 fullCoverGeom 22 2) [{ px := 0, py := 0 }]
      (rasterTriPixels pureSolidCfg (mkConstTri 1 fullCoverGeom 11 2) [{ px := 0, py := 0 }] clearBuf10)).fb
      { px := 0, py := 0 } = 11 := rfl
  have hr : (rasterTriPixels pureSolidCfg (mkConstTri 1 fullCoverGeom 11 2) [{ px := 0, py := 0 }]
      (rasterTriPixels pureSolidCfg (mkConstTri 2 fullCoverGeom 22 2) [{ px := 0, py := 0 }] clearBuf10)).fb
      { px := 0, py := 0 } = 22 := rfl
  rw [hl, hr] at hfb
  exact absurd hfb (by decide)

/-- **Negative Control 2 — Tile-Bin Capacity Overflow Drops Visible Closer Triangle**. -/
theorem neg_ctrl_2_bin_overflow_drops_visible_triangle :
    ∃ (cfg : ScreenConfig) (pcfg : FragPipelineCfg) (cap : Nat) (scene : List Triangle)
      (buf : RasterBuf),
      rasterSceneTiledBounded cfg pcfg cap scene (allTiles cfg) buf ≠
      rasterSceneGlobal cfg pcfg scene buf := by
  let scene := [mkConstTri 1 fullCoverGeom 11 5, mkConstTri 2 fullCoverGeom 22 2]
  refine ⟨cfg2x2, pureSolidCfg, 1, scene, clearBuf10, ?_⟩
  intro heq
  have hfb := congrArg (fun b => b.fb { px := 0, py := 0 }) heq
  have hl : (rasterSceneTiledBounded cfg2x2 pureSolidCfg 1 scene (allTiles cfg2x2) clearBuf10).fb
      { px := 0, py := 0 } = 11 := rfl
  have hr : (rasterSceneGlobal cfg2x2 pureSolidCfg scene clearBuf10).fb
      { px := 0, py := 0 } = 22 := rfl
  rw [hl, hr] at hfb
  exact absurd hfb (by decide)

/-- **Negative Control 3 — Missing/Unsound Binning Guard Drops Covered Pixel**. -/
theorem neg_ctrl_3_missing_bbox_guard_misses_covered_pixel :
    ∃ (pcfg : FragPipelineCfg) (scene : List Triangle) (badPred : Triangle → Bool)
      (q : Pixel) (buf : RasterBuf),
      rasterSceneAtPixel pcfg (scene.filter badPred) q buf ≠
      rasterSceneAtPixel pcfg scene q buf := by
  refine ⟨pureSolidCfg, [mkConstTri 1 fullCoverGeom 33 2], (fun _ => false),
          { px := 0, py := 0 }, clearBuf10, ?_⟩
  intro heq
  have hfb := congrArg (fun b => b.fb { px := 0, py := 0 }) heq
  have hl : (rasterSceneAtPixel pureSolidCfg ([mkConstTri 1 fullCoverGeom 33 2].filter (fun _ => false))
      { px := 0, py := 0 } clearBuf10).fb { px := 0, py := 0 } = 0 := rfl
  have hr : (rasterSceneAtPixel pureSolidCfg [mkConstTri 1 fullCoverGeom 33 2]
      { px := 0, py := 0 } clearBuf10).fb { px := 0, py := 0 } = 33 := rfl
  rw [hl, hr] at hfb
  exact absurd hfb (by decide)

/-- **Negative Control 4 — Early-Z With Fragment Discard Breaks Late-Z Equivalence**. -/
theorem neg_ctrl_4_earlyZ_with_shader_discard_breaks_lateZ_equiv :
    ∃ (pcfg : FragPipelineCfg) (tri : Triangle) (p : Pixel) (buf : RasterBuf),
      rasterPixelEarlyZ pcfg tri p buf ≠ rasterPixelLateZ pcfg tri p buf := by
  let discCfg : FragPipelineCfg := { pureSolidCfg with shaderDiscards := true }
  let tDisc := mkConstTri 1 fullCoverGeom 44 2 true 2
  refine ⟨discCfg, tDisc, { px := 0, py := 0 }, clearBuf10, ?_⟩
  intro heq
  have hzb := congrArg (fun b => b.zb { px := 0, py := 0 }) heq
  have hl : (rasterPixelEarlyZ discCfg tDisc { px := 0, py := 0 } clearBuf10).zb
      { px := 0, py := 0 } = 2 := rfl
  have hr : (rasterPixelLateZ discCfg tDisc { px := 0, py := 0 } clearBuf10).zb
      { px := 0, py := 0 } = 10 := rfl
  rw [hl, hr] at hzb
  exact absurd hzb (by decide)

/-- **Negative Control 5 — Early-Z With `gl_FragDepth` Override Breaks Late-Z Equivalence**. -/
theorem neg_ctrl_5_earlyZ_with_depth_modify_breaks_lateZ_equiv :
    ∃ (pcfg : FragPipelineCfg) (tri : Triangle) (p : Pixel) (buf : RasterBuf),
      rasterPixelEarlyZ pcfg tri p buf ≠ rasterPixelLateZ pcfg tri p buf := by
  let modCfg : FragPipelineCfg := { pureSolidCfg with shaderModifiesDepth := true }
  let tMod := mkConstTri 1 fullCoverGeom 55 15 false 2
  refine ⟨modCfg, tMod, { px := 0, py := 0 }, clearBuf10, ?_⟩
  intro heq
  have hfb := congrArg (fun b => b.fb { px := 0, py := 0 }) heq
  have hl : (rasterPixelEarlyZ modCfg tMod { px := 0, py := 0 } clearBuf10).fb
      { px := 0, py := 0 } = 0 := rfl
  have hr : (rasterPixelLateZ modCfg tMod { px := 0, py := 0 } clearBuf10).fb
      { px := 0, py := 0 } = 55 := rfl
  rw [hl, hr] at hfb
  exact absurd hfb (by decide)

/-- **Negative Control 6 — Alpha Blending Breaks Intra-Tile Draw-Order Independence**. -/
theorem neg_ctrl_6_alpha_blend_breaks_intra_tile_draw_order_indep :
    ∃ (pcfg : FragPipelineCfg) (t1 t2 : Triangle) (p : Pixel) (buf : RasterBuf),
      StrictDepthSeparated t1 t2 ∧
      rasterPixelEarlyZ pcfg t1 p (rasterPixelEarlyZ pcfg t2 p buf) ≠
      rasterPixelEarlyZ pcfg t2 p (rasterPixelEarlyZ pcfg t1 p buf) := by
  let alphaCfg : FragPipelineCfg :=
    { pureSolidCfg with blendMode := .alphaOver 1 2, depthTestEnable := false, depthWriteEnable := false }
  let t1 := mkConstTri 1 fullCoverGeom 10 2
  let t2 := mkConstTri 2 fullCoverGeom 20 4
  refine ⟨alphaCfg, t1, t2, { px := 0, py := 0 }, clearBuf10, ?_, ?_⟩
  · intro _ h; dsimp [t1, t2, mkConstTri] at h; exact absurd h (by decide)
  · intro heq
    have hfb := congrArg (fun b => b.fb { px := 0, py := 0 }) heq
    have hl : (rasterPixelEarlyZ alphaCfg t1 { px := 0, py := 0 }
        (rasterPixelEarlyZ alphaCfg t2 { px := 0, py := 0 } clearBuf10)).fb
        { px := 0, py := 0 } = 10 := by decide
    have hr : (rasterPixelEarlyZ alphaCfg t2 { px := 0, py := 0 }
        (rasterPixelEarlyZ alphaCfg t1 { px := 0, py := 0 } clearBuf10)).fb
        { px := 0, py := 0 } = 12 := by decide
    rw [hl, hr] at hfb
    exact absurd hfb (by decide)

/-- **Negative Control 7 — Equal-Depth Tie Breaks Color Order Independence**. -/
theorem neg_ctrl_7_equal_depth_tie_breaks_color_order_indep :
    ∃ (pcfg : FragPipelineCfg) (t1 t2 : Triangle) (p : Pixel) (buf : RasterBuf),
      SolidEarlyZCfg pcfg ∧
      rasterPixelEarlyZ pcfg t1 p (rasterPixelEarlyZ pcfg t2 p buf) ≠
      rasterPixelEarlyZ pcfg t2 p (rasterPixelEarlyZ pcfg t1 p buf) := by
  let t1 := mkConstTri 1 fullCoverGeom 66 2
  let t2 := mkConstTri 2 fullCoverGeom 77 2
  refine ⟨pureSolidCfg, t1, t2, { px := 0, py := 0 }, clearBuf10, ⟨rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
  intro heq
  have hfb := congrArg (fun b => b.fb { px := 0, py := 0 }) heq
  have hl : (rasterPixelEarlyZ pureSolidCfg t1 { px := 0, py := 0 }
      (rasterPixelEarlyZ pureSolidCfg t2 { px := 0, py := 0 } clearBuf10)).fb
      { px := 0, py := 0 } = 77 := rfl
  have hr : (rasterPixelEarlyZ pureSolidCfg t2 { px := 0, py := 0 }
      (rasterPixelEarlyZ pureSolidCfg t1 { px := 0, py := 0 } clearBuf10)).fb
      { px := 0, py := 0 } = 66 := rfl
  rw [hl, hr] at hfb
  exact absurd hfb (by decide)

/-- **Negative Control 8 — Incomplete Tile Schedule Drops Unscheduled Tile's Pixels**. -/
theorem neg_ctrl_8_incomplete_tile_schedule_drops_pixels :
    ∃ (cfg : ScreenConfig) (pcfg : FragPipelineCfg) (scene : List Triangle)
      (incompleteSched : List TileId) (buf : RasterBuf),
      rasterSceneTiled cfg pcfg scene incompleteSched buf ≠
      rasterSceneGlobal cfg pcfg scene buf := by
  let t1 := mkConstTri 1 fullCoverGeom 88 2
  let incomplete : List TileId := [{ tx := 1, ty := 0 }, { tx := 0, ty := 1 }, { tx := 1, ty := 1 }]
  refine ⟨cfg2x2, pureSolidCfg, [t1], incomplete, clearBuf10, ?_⟩
  intro heq
  have hfb := congrArg (fun b => b.fb { px := 0, py := 0 }) heq
  have hl : (rasterSceneTiled cfg2x2 pureSolidCfg [t1] incomplete clearBuf10).fb
      { px := 0, py := 0 } = 0 := rfl
  have hr : (rasterSceneGlobal cfg2x2 pureSolidCfg [t1] clearBuf10).fb
      { px := 0, py := 0 } = 88 := rfl
  rw [hl, hr] at hfb
  exact absurd hfb (by decide)

/-- **Negative Control 9 — Inclusive Edge Rule Double-Shades Shared Interior Edge**. -/
theorem neg_ctrl_9_inclusive_edge_double_shades_shared_edge :
    ∃ (g1 g2 : TriGeom) (p : Pixel),
      triCoversIncl g1 (pixelCenter p) = true ∧
      triCoversIncl g2 (pixelCenter p) = true ∧
      ¬ (triCoversTopLeft g1 (pixelCenter p) = true ∧ triCoversTopLeft g2 (pixelCenter p) = true) := by
  let g1 : TriGeom := { v0 := { x := 1, y := 0 }, v1 := { x := 1, y := 4 }, v2 := { x := -3, y := 2 },
                        minTx := 0, maxTx := 2, minTy := 0, maxTy := 2 }
  let g2 : TriGeom := { v0 := { x := 1, y := 4 }, v1 := { x := 1, y := 0 }, v2 := { x := 5, y := 2 },
                        minTx := 0, maxTx := 2, minTy := 0, maxTy := 2 }
  refine ⟨g1, g2, { px := 0, py := 0 }, rfl, rfl, ?_⟩
  intro ⟨_, h2⟩
  have h2f : triCoversTopLeft g2 (pixelCenter { px := 0, py := 0 }) = false := rfl
  rw [h2f] at h2
  exact Bool.false_ne_true h2

/-!
===============================================================================
  PART 10: CONCRETE MULTI-TILE END-TO-END WITNESS & KERNEL DEPENDENCY AUDITS
===============================================================================
-/

/-- Concrete `4×4` screen with `2×2` tiles (`2×2 = 4` tiles). -/
def witnessCfg : ScreenConfig := { width := 4, height := 4, tileW := 2, tileH := 2 }

theorem witnessCfg_aligned : TileAlignedConfig witnessCfg :=
  ⟨⟨by decide, by decide, by decide, by decide⟩, rfl, rfl⟩

/-- Two overlapping non-degenerate CCW triangles spanning all 4 tiles of `witnessCfg`. -/
def witnessTriA : Triangle :=
  mkConstTri 0
    { v0 := { x := 0, y := 0 }, v1 := { x := 10, y := 0 }, v2 := { x := 0, y := 10 },
      minTx := 0, maxTx := 10, minTy := 0, maxTy := 10 }
    101 5

def witnessTriB : Triangle :=
  mkConstTri 1
    { v0 := { x := 2, y := 2 }, v1 := { x := 10, y := 2 }, v2 := { x := 2, y := 10 },
      minTx := 0, maxTx := 10, minTy := 0, maxTy := 10 }
    202 2

def witnessScene : List Triangle := [witnessTriA, witnessTriB]

/-- Reversed tile schedule (bottom-right to top-left). -/
def witnessRevSchedule : List TileId :=
  [{ tx := 1, ty := 1 }, { tx := 0, ty := 1 }, { tx := 1, ty := 0 }, { tx := 0, ty := 0 }]

/-- Morton/Z-order alternative schedule. -/
def witnessAltSchedule : List TileId :=
  [{ tx := 0, ty := 0 }, { tx := 1, ty := 1 }, { tx := 1, ty := 0 }, { tx := 0, ty := 1 }]

theorem witness_pure_precond : EarlyZSoundPrecond pureSolidCfg :=
  ⟨rfl, rfl, rfl⟩

theorem witness_scene_pos_area : ∀ tri ∈ witnessScene, 0 < tri.geom.area2 := by
  intro tri hmem
  simp only [witnessScene, List.mem_cons, List.not_mem_nil, or_false] at hmem
  rcases hmem with rfl | rfl <;> decide

theorem witness_no_overflow : BinNoOverflow witnessCfg 256 witnessScene := by
  intro t _
  have hle : (buildTileBin witnessCfg witnessScene t).length ≤ witnessScene.length :=
    List.length_filter_le _ _
  have hlen : witnessScene.length = 2 := rfl
  omega

theorem witness_rev_complete : CompleteTileSchedule witnessCfg witnessRevSchedule := by
  constructor
  · decide
  · intro t
    constructor
    · intro hm
      simp only [witnessRevSchedule, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    · intro hg
      unfold inTileGrid witnessCfg ScreenConfig.numTilesX ScreenConfig.numTilesY at hg
      simp only at hg
      have htx : t.tx = 0 ∨ t.tx = 1 := by omega
      have hty : t.ty = 0 ∨ t.ty = 1 := by omega
      cases t with
      | mk tx ty =>
        simp only at htx hty
        rcases htx with rfl | rfl <;> rcases hty with rfl | rfl <;> decide

theorem witness_alt_complete : CompleteTileSchedule witnessCfg witnessAltSchedule := by
  constructor
  · decide
  · intro t
    constructor
    · intro hm
      simp only [witnessAltSchedule, List.mem_cons, List.not_mem_nil, or_false] at hm
      rcases hm with rfl | rfl | rfl | rfl <;> decide
    · intro hg
      unfold inTileGrid witnessCfg ScreenConfig.numTilesX ScreenConfig.numTilesY at hg
      simp only at hg
      have htx : t.tx = 0 ∨ t.tx = 1 := by omega
      have hty : t.ty = 0 ∨ t.ty = 1 := by omega
      cases t with
      | mk tx ty =>
        simp only at htx hty
        rcases htx with rfl | rfl <;> rcases hty with rfl | rfl <;> decide

/-- **End-to-End Concrete Witness Theorem**. -/
theorem witness_end_to_end_exact :
    rasterSceneTiledBounded witnessCfg pureSolidCfg 256 witnessScene witnessRevSchedule clearBuf10 =
      rasterSceneGlobalLateZ witnessCfg pureSolidCfg witnessScene clearBuf10 ∧
    hashColorBuf witnessCfg
      (rasterSceneTiledBounded witnessCfg pureSolidCfg 256 witnessScene witnessRevSchedule clearBuf10) =
    hashColorBuf witnessCfg
      (rasterSceneGlobalLateZ witnessCfg pureSolidCfg witnessScene clearBuf10) ∧
    hashDepthBuf witnessCfg
      (rasterSceneTiledBounded witnessCfg pureSolidCfg 256 witnessScene witnessRevSchedule clearBuf10) =
    hashDepthBuf witnessCfg
      (rasterSceneGlobalLateZ witnessCfg pureSolidCfg witnessScene clearBuf10) := by
  have heq := bounded_tiled_earlyZ_eq_global_lateZ witnessCfg witnessCfg_aligned pureSolidCfg
    witness_pure_precond 256 witnessScene witness_scene_pos_area witness_no_overflow
    witnessRevSchedule witness_rev_complete clearBuf10
  exact ⟨heq, congrArg (hashColorBuf witnessCfg) heq, congrArg (hashDepthBuf witnessCfg) heq⟩

/-- Concrete checksum equality across row-major vs reversed vs Z-order tile schedules. -/
theorem witness_three_schedules_same_hash :
    hashColorBuf witnessCfg (rasterSceneTiled witnessCfg pureSolidCfg witnessScene (allTiles witnessCfg) clearBuf10) =
      hashColorBuf witnessCfg (rasterSceneTiled witnessCfg pureSolidCfg witnessScene witnessRevSchedule clearBuf10) ∧
    hashColorBuf witnessCfg (rasterSceneTiled witnessCfg pureSolidCfg witnessScene (allTiles witnessCfg) clearBuf10) =
      hashColorBuf witnessCfg (rasterSceneTiled witnessCfg pureSolidCfg witnessScene witnessAltSchedule clearBuf10) ∧
    hashDepthBuf witnessCfg (rasterSceneTiled witnessCfg pureSolidCfg witnessScene (allTiles witnessCfg) clearBuf10) =
      hashDepthBuf witnessCfg (rasterSceneTiled witnessCfg pureSolidCfg witnessScene witnessRevSchedule clearBuf10) ∧
    hashDepthBuf witnessCfg (rasterSceneTiled witnessCfg pureSolidCfg witnessScene (allTiles witnessCfg) clearBuf10) =
      hashDepthBuf witnessCfg (rasterSceneTiled witnessCfg pureSolidCfg witnessScene witnessAltSchedule clearBuf10) := by
  have h1 := hashFrame_invariant_across_tile_schedules witnessCfg witnessCfg_aligned.valid pureSolidCfg
    witnessScene (allTiles witnessCfg) witnessRevSchedule
    (allTiles_complete_schedule witnessCfg) witness_rev_complete clearBuf10
  have h2 := hashFrame_invariant_across_tile_schedules witnessCfg witnessCfg_aligned.valid pureSolidCfg
    witnessScene (allTiles witnessCfg) witnessAltSchedule
    (allTiles_complete_schedule witnessCfg) witness_alt_complete clearBuf10
  exact ⟨h1.1, h2.1, h1.2, h2.2⟩

/-! ### Zero-Trust Kernel Dependency Audits (`#print axioms`) -/

/-- info: 'ZedVerify.VrooomTileRasterizerOrderSound.bounded_tiled_earlyZ_eq_global_lateZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms bounded_tiled_earlyZ_eq_global_lateZ

/-- info: 'ZedVerify.VrooomTileRasterizerOrderSound.rasterSceneTiled_perm_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms rasterSceneTiled_perm_invariant

/-- info: 'ZedVerify.VrooomTileRasterizerOrderSound.parallel_tile_merge_eq_sequential' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms parallel_tile_merge_eq_sequential

/-- info: 'ZedVerify.VrooomTileRasterizerOrderSound.tiled_earlyZ_eq_global_lateZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tiled_earlyZ_eq_global_lateZ

/-- info: 'ZedVerify.VrooomTileRasterizerOrderSound.intraTile_order_independent_strict_depth' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms intraTile_order_independent_strict_depth

/-- info: 'ZedVerify.VrooomTileRasterizerOrderSound.depth_buffer_order_independent_with_ties' depends on axioms: [propext,
 Quot.sound] -/
#guard_msgs in
#print axioms depth_buffer_order_independent_with_ties

/-- info: 'ZedVerify.VrooomTileRasterizerOrderSound.hashFrame_bounded_tiled_eq_global_lateZ' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms hashFrame_bounded_tiled_eq_global_lateZ

/-- info: 'ZedVerify.VrooomTileRasterizerOrderSound.shared_edge_topLeft_exclusive' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms shared_edge_topLeft_exclusive

end ZedVerify.VrooomTileRasterizerOrderSound
