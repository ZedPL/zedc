/-!
===============================================================================
  VROOOM Wave O26 — Zero-Trust Standalone Lean 4.36.0 Formalization
  File: `verify/lean/VrooomVulkanRasterCoverageSound.lean`
  Repository: `ZedPL/zedc`

  SUBJECT:
  Formal verification of Vulkan 1.4 software ICD (VROOOM) half-space triangle
  rasterization top-left fill rule (watertight zero-crack zero-double-hit
  shared edges) and early-Z depth-stencil soundness, mirroring VROOOM's
  `zed/lib/gfx/tile_rasterizer.zed`, `benchmarks/c_vs_zed/vulkan_sw_rast/`,
  and `benchmarks/c_vs_zed/vulkan_depth_hiz_occlusion/`.

  ZERO-TRUST GUARANTEE:
  - Completely standalone Lean 4.36.0 (zero external imports, zero Mathlib).
  - Verified with `lean --trust=0 -DwarningAsError=true`.
  - Zero forbidden tokens (`sorry`, `admit`, `axiom`, `unsafe`, `partial`,
    `implemented_by`, `extern`, `native_decide`, `Lean.ofReduceBool`,
    `Lean.trustCompiler`).

  CONTENTS:
    Part 1 — Subpixel Fixed-Point Geometry, Half-Space Edge Functions & Exact Barycentrics
    Part 2 — Top-Left Fill Rule, Anti-Complementarity & Orientation Normalization
    Part 3 — Watertight Shared-Edge Coverage (Zero-Crack & Zero-Double-Hit)
    Part 4 — Conservative Bounding-Box, Tile Accept-Corner Rejection & Incremental Stepping
    Part 5 — Vulkan 1.4 Depth-Stencil Operational Semantics (CompareOp & StencilOp)
    Part 6 — Early-Z vs. Late-Z Equivalence, Shader Invocation Savings & Monotonicity
    Part 7 — Hierarchical-Z (Hi-Z) Conservative Tile Occlusion Soundness
    Part 8 — Constructive Negative-Control Counterexamples (Tightness of Every Hypothesis)
    Part 9 — Concrete Executable End-to-End Witnesses & Kernel Dependency Audits
===============================================================================
-/

namespace ZedVerify.VrooomVulkanRasterCoverageSound

/-!
===============================================================================
  PART 1: SUBPIXEL FIXED-POINT GEOMETRY, HALF-SPACE EDGE FUNCTIONS & BARYCENTRICS
===============================================================================
-/

/-- Subpixel units per pixel (`16`, i.e., 28.4 fixed-point screen coordinates,
    matching `SUBPIXEL_SCALE = 16` in `zed/lib/gfx/tile_rasterizer.zed`). -/
def SUBPIXEL_SCALE : Int := 16

/-- Half-pixel center offset in subpixel units (`8`, sampling pixel center
    `(x + 0.5, y + 0.5)`, matching `SUBPIXEL_HALF = 8` in `tile_rasterizer.zed`). -/
def SUBPIXEL_HALF : Int := 8

/-- Exact integer 28.4 subpixel point `(sx, sy)` in Y-down screen space. -/
@[ext]
structure SubPt where
  sx : Int
  sy : Int
  deriving DecidableEq, Repr

/-- Exact pixel center `(px * 16 + 8, py * 16 + 8)` in subpixel coordinates. -/
def pixelCenter (px py : Int) : SubPt :=
  { sx := px * SUBPIXEL_SCALE + SUBPIXEL_HALF
  , sy := py * SUBPIXEL_SCALE + SUBPIXEL_HALF }

/-- Subpixel point translation by `(dx, dy)`. -/
def SubPt.translate (p : SubPt) (dx dy : Int) : SubPt :=
  { sx := p.sx + dx, sy := p.sy + dy }

/-- Screen-space triangle with three ordered subpixel vertices `(v0, v1, v2)`. -/
structure SubTri where
  v0 : SubPt
  v1 : SubPt
  v2 : SubPt
  deriving DecidableEq, Repr

/-- Exact integer Pineda half-space edge function for directed edge `a -> b`
    evaluated at sample point `p`, matching `edge_fn` in `tile_rasterizer.zed`:
    `E(a, b; p) = (p.sx - a.sx) * (b.sy - a.sy) - (p.sy - a.sy) * (b.sx - a.sx)`.
    In Y-down screen coordinates, a positively oriented (clockwise on screen)
    triangle has `E(v0, v1; v2) > 0` and interior points satisfy `E ≥ 0` on
    all three directed edges `v1 -> v2`, `v2 -> v0`, `v0 -> v1`. -/
def edgeFn (a b p : SubPt) : Int :=
  (p.sx - a.sx) * (b.sy - a.sy) - (p.sy - a.sy) * (b.sx - a.sx)

/-- Twice the signed subpixel area of triangle `t`, equal to `edgeFn v0 v1 v2`. -/
def area2 (t : SubTri) : Int :=
  edgeFn t.v0 t.v1 t.v2

/-- Cyclic vertex rotation `(v0, v1, v2) ↦ (v1, v2, v0)`. -/
def SubTri.rotate (t : SubTri) : SubTri :=
  { v0 := t.v1, v1 := t.v2, v2 := t.v0 }

/-- Winding reversal `(v0, v1, v2) ↦ (v0, v2, v1)`. -/
def SubTri.flip (t : SubTri) : SubTri :=
  { v0 := t.v0, v1 := t.v2, v2 := t.v1 }

/-- The three unnormalized barycentric coordinates `(w0, w1, w2)` of `p` with
    respect to triangle `t`, where `w0` is opposite `v0` (edge `v1 -> v2`),
    `w1` is opposite `v1` (edge `v2 -> v0`), and `w2` is opposite `v2` (edge `v0 -> v1`). -/
def bary0 (t : SubTri) (p : SubPt) : Int := edgeFn t.v1 t.v2 p
def bary1 (t : SubTri) (p : SubPt) : Int := edgeFn t.v2 t.v0 p
def bary2 (t : SubTri) (p : SubPt) : Int := edgeFn t.v0 t.v1 p

/-! ### Algebraic Laws of `edgeFn` and `area2` -/

/-- Antisymmetry: reversing a directed edge negates its edge function everywhere. -/
theorem edgeFn_swap (a b p : SubPt) :
    edgeFn b a p = -edgeFn a b p := by
  simp only [edgeFn]
  have h1 : (p.sx - b.sx) * (a.sy - b.sy) - (p.sy - b.sy) * (a.sx - b.sx)
          = -((p.sx - a.sx) * (b.sy - a.sy) - (p.sy - a.sy) * (b.sx - a.sx)) := by
    have hmul1 : (p.sx - b.sx) * (a.sy - b.sy) =
        p.sx * a.sy - p.sx * b.sy - b.sx * a.sy + b.sx * b.sy := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hmul2 : (p.sy - b.sy) * (a.sx - b.sx) =
        p.sy * a.sx - p.sy * b.sx - b.sy * a.sx + b.sy * b.sx := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hmul3 : (p.sx - a.sx) * (b.sy - a.sy) =
        p.sx * b.sy - p.sx * a.sy - a.sx * b.sy + a.sx * a.sy := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hmul4 : (p.sy - a.sy) * (b.sx - a.sx) =
        p.sy * b.sx - p.sy * a.sx - a.sy * b.sx + a.sy * a.sx := by
      rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
    have hc1 : b.sx * a.sy = a.sy * b.sx := Int.mul_comm _ _
    have hc2 : b.sx * b.sy = b.sy * b.sx := Int.mul_comm _ _
    have hc3 : b.sy * a.sx = a.sx * b.sy := Int.mul_comm _ _
    have hc4 : a.sx * a.sy = a.sy * a.sx := Int.mul_comm _ _
    omega
  exact h1

/-- An edge function vanishes identically at its start vertex `a`. -/
theorem edgeFn_self_left (a b : SubPt) : edgeFn a b a = 0 := by
  simp [edgeFn]

/-- An edge function vanishes identically at its end vertex `b`. -/
theorem edgeFn_self_right (a b : SubPt) : edgeFn a b b = 0 := by
  simp only [edgeFn]
  have hc : (b.sx - a.sx) * (b.sy - a.sy) = (b.sy - a.sy) * (b.sx - a.sx) := Int.mul_comm _ _
  omega

/-- A degenerate zero-length edge `a -> a` evaluates to `0` everywhere. -/
theorem edgeFn_degenerate (a p : SubPt) : edgeFn a a p = 0 := by
  simp [edgeFn]

/-- Translation invariance of `edgeFn`: shifting all three points by `(dx, dy)`
    leaves the edge function unchanged. -/
theorem edgeFn_translate (a b p : SubPt) (dx dy : Int) :
    edgeFn (a.translate dx dy) (b.translate dx dy) (p.translate dx dy) = edgeFn a b p := by
  simp only [edgeFn, SubPt.translate]
  have hx1 : p.sx + dx - (a.sx + dx) = p.sx - a.sx := by omega
  have hy1 : b.sy + dy - (a.sy + dy) = b.sy - a.sy := by omega
  have hy2 : p.sy + dy - (a.sy + dy) = p.sy - a.sy := by omega
  have hx2 : b.sx + dx - (a.sx + dx) = b.sx - a.sx := by omega
  rw [hx1, hy1, hy2, hx2]

/-- Horizontal stepping recurrence for `edgeFn`: advancing `p.sx` by `dx`
    adds `dx * (b.sy - a.sy)`. -/
theorem edgeFn_step_x (a b p : SubPt) (dx : Int) :
    edgeFn a b { sx := p.sx + dx, sy := p.sy } = edgeFn a b p + dx * (b.sy - a.sy) := by
  simp only [edgeFn]
  have h : p.sx + dx - a.sx = (p.sx - a.sx) + dx := by omega
  rw [h, Int.add_mul]
  omega

/-- Vertical stepping recurrence for `edgeFn`: advancing `p.sy` by `dy`
    subtracts `dy * (b.sx - a.sx)`. -/
theorem edgeFn_step_y (a b p : SubPt) (dy : Int) :
    edgeFn a b { sx := p.sx, sy := p.sy + dy } = edgeFn a b p - dy * (b.sx - a.sx) := by
  simp only [edgeFn]
  have h : p.sy + dy - a.sy = (p.sy - a.sy) + dy := by omega
  rw [h, Int.add_mul]
  omega

/-- Combined 2D stepping recurrence for `edgeFn`. -/
theorem edgeFn_step_xy (a b p : SubPt) (dx dy : Int) :
    edgeFn a b (p.translate dx dy) =
      edgeFn a b p + dx * (b.sy - a.sy) - dy * (b.sx - a.sx) := by
  have h1 := edgeFn_step_x a b p dx
  have h2 := edgeFn_step_y a b { sx := p.sx + dx, sy := p.sy } dy
  simp only [SubPt.translate] at *
  omega

/-- Pixel-center horizontal step recurrence (`+SUBPIXEL_SCALE` in `sx`). -/
theorem edgeFn_pixelCenter_step_x (a b : SubPt) (px py k : Int) :
    edgeFn a b (pixelCenter (px + k) py) =
      edgeFn a b (pixelCenter px py) + (k * SUBPIXEL_SCALE) * (b.sy - a.sy) := by
  have hpt : pixelCenter (px + k) py =
      { sx := (pixelCenter px py).sx + k * SUBPIXEL_SCALE
      , sy := (pixelCenter px py).sy } := by
    simp only [pixelCenter, SUBPIXEL_SCALE, SUBPIXEL_HALF]
    have hmul : (px + k) * 16 = px * 16 + k * 16 := Int.add_mul px k 16
    ext <;> dsimp <;> omega
  rw [hpt]
  exact edgeFn_step_x a b (pixelCenter px py) (k * SUBPIXEL_SCALE)

/-- Pixel-center vertical step recurrence (`+SUBPIXEL_SCALE` in `sy`). -/
theorem edgeFn_pixelCenter_step_y (a b : SubPt) (px py k : Int) :
    edgeFn a b (pixelCenter px (py + k)) =
      edgeFn a b (pixelCenter px py) - (k * SUBPIXEL_SCALE) * (b.sx - a.sx) := by
  have hpt : pixelCenter px (py + k) =
      { sx := (pixelCenter px py).sx
      , sy := (pixelCenter px py).sy + k * SUBPIXEL_SCALE } := by
    simp only [pixelCenter, SUBPIXEL_SCALE, SUBPIXEL_HALF]
    have hmul : (py + k) * 16 = py * 16 + k * 16 := Int.add_mul py k 16
    ext <;> dsimp <;> omega
  rw [hpt]
  exact edgeFn_step_y a b (pixelCenter px py) (k * SUBPIXEL_SCALE)

/-- Cyclic invariance of `edgeFn` on the three vertices of a triangle:
    `edgeFn a b c = edgeFn b c a`. -/
theorem edgeFn_cyclic (a b c : SubPt) :
    edgeFn a b c = edgeFn b c a := by
  simp only [edgeFn]
  have h1 : (c.sx - a.sx) * (b.sy - a.sy) =
      c.sx * b.sy - c.sx * a.sy - a.sx * b.sy + a.sx * a.sy := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (c.sy - a.sy) * (b.sx - a.sx) =
      c.sy * b.sx - c.sy * a.sx - a.sy * b.sx + a.sy * a.sx := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h3 : (a.sx - b.sx) * (c.sy - b.sy) =
      a.sx * c.sy - a.sx * b.sy - b.sx * c.sy + b.sx * b.sy := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h4 : (a.sy - b.sy) * (c.sx - b.sx) =
      a.sy * c.sx - a.sy * b.sx - b.sy * c.sx + b.sy * b.sx := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have hc1 : c.sx * b.sy = b.sy * c.sx := Int.mul_comm _ _
  have hc2 : c.sx * a.sy = a.sy * c.sx := Int.mul_comm _ _
  have hc3 : a.sx * a.sy = a.sy * a.sx := Int.mul_comm _ _
  have hc4 : c.sy * b.sx = b.sx * c.sy := Int.mul_comm _ _
  have hc5 : c.sy * a.sx = a.sx * c.sy := Int.mul_comm _ _
  have hc6 : b.sx * b.sy = b.sy * b.sx := Int.mul_comm _ _
  omega

/-- Cyclic rotation preserves signed triangle area. -/
theorem area2_rotate (t : SubTri) : area2 t.rotate = area2 t := by
  simp only [area2, SubTri.rotate]
  exact (edgeFn_cyclic t.v0 t.v1 t.v2).symm

/-- Reversing winding negates signed triangle area. -/
theorem area2_flip (t : SubTri) : area2 t.flip = -area2 t := by
  simp only [area2, SubTri.flip]
  have h1 := edgeFn_cyclic t.v0 t.v2 t.v1
  have h2 := edgeFn_swap t.v2 t.v1 t.v0
  have h3 := edgeFn_cyclic t.v1 t.v2 t.v0
  have h4 := edgeFn_cyclic t.v0 t.v1 t.v2
  omega

/-- Exact Barycentric Partition-of-Unity Identity:
    For ANY triangle `t` and ANY sample point `p` in the plane, the sum of the
    three unnormalized barycentric edge functions equals `area2 t`:
    `E(v1, v2; p) + E(v2, v0; p) + E(v0, v1; p) = E(v0, v1; v2)`. -/
theorem bary_sum_eq_area2 (t : SubTri) (p : SubPt) :
    bary0 t p + bary1 t p + bary2 t p = area2 t := by
  simp only [bary0, bary1, bary2, area2, edgeFn]
  have e0a : (p.sx - t.v1.sx) * (t.v2.sy - t.v1.sy) =
      p.sx * t.v2.sy - p.sx * t.v1.sy - t.v1.sx * t.v2.sy + t.v1.sx * t.v1.sy := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e0b : (p.sy - t.v1.sy) * (t.v2.sx - t.v1.sx) =
      p.sy * t.v2.sx - p.sy * t.v1.sx - t.v1.sy * t.v2.sx + t.v1.sy * t.v1.sx := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e1a : (p.sx - t.v2.sx) * (t.v0.sy - t.v2.sy) =
      p.sx * t.v0.sy - p.sx * t.v2.sy - t.v2.sx * t.v0.sy + t.v2.sx * t.v2.sy := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e1b : (p.sy - t.v2.sy) * (t.v0.sx - t.v2.sx) =
      p.sy * t.v0.sx - p.sy * t.v2.sx - t.v2.sy * t.v0.sx + t.v2.sy * t.v2.sx := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2a : (p.sx - t.v0.sx) * (t.v1.sy - t.v0.sy) =
      p.sx * t.v1.sy - p.sx * t.v0.sy - t.v0.sx * t.v1.sy + t.v0.sx * t.v0.sy := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have e2b : (p.sy - t.v0.sy) * (t.v1.sx - t.v0.sx) =
      p.sy * t.v1.sx - p.sy * t.v0.sx - t.v0.sy * t.v1.sx + t.v0.sy * t.v0.sx := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have ea : (t.v2.sx - t.v0.sx) * (t.v1.sy - t.v0.sy) =
      t.v2.sx * t.v1.sy - t.v2.sx * t.v0.sy - t.v0.sx * t.v1.sy + t.v0.sx * t.v0.sy := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have eb : (t.v2.sy - t.v0.sy) * (t.v1.sx - t.v0.sx) =
      t.v2.sy * t.v1.sx - t.v2.sy * t.v0.sx - t.v0.sy * t.v1.sx + t.v0.sy * t.v0.sx := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have c1 : t.v1.sx * t.v1.sy = t.v1.sy * t.v1.sx := Int.mul_comm _ _
  have c2 : t.v2.sx * t.v2.sy = t.v2.sy * t.v2.sx := Int.mul_comm _ _
  have c3 : t.v0.sx * t.v0.sy = t.v0.sy * t.v0.sx := Int.mul_comm _ _
  have c4 : t.v1.sx * t.v2.sy = t.v2.sy * t.v1.sx := Int.mul_comm _ _
  have c5 : t.v1.sy * t.v2.sx = t.v2.sx * t.v1.sy := Int.mul_comm _ _
  omega

/-- Barycentric bounds: if all three edge functions are non-negative at `p`,
    each barycentric coordinate lies in `[0, area2 t]`. -/
theorem bary_bounds_of_nonneg (t : SubTri) (p : SubPt)
    (h0 : 0 ≤ bary0 t p) (h1 : 0 ≤ bary1 t p) (h2 : 0 ≤ bary2 t p) :
    bary0 t p ≤ area2 t ∧ bary1 t p ≤ area2 t ∧ bary2 t p ≤ area2 t := by
  have hsum := bary_sum_eq_area2 t p
  omega

/-- A positively-oriented triangle has pairwise distinct vertices. -/
theorem distinct_vertices_of_pos_area (t : SubTri) (hpos : 0 < area2 t) :
    t.v0 ≠ t.v1 ∧ t.v1 ≠ t.v2 ∧ t.v2 ≠ t.v0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro heq
    have h0 : area2 t = 0 := by simp [area2, heq, edgeFn_degenerate]
    omega
  · intro heq
    have h0 : area2 t = 0 := by
      rw [← area2_rotate t]
      simp [area2, SubTri.rotate, heq, edgeFn_degenerate]
    omega
  · intro heq
    have h0 : area2 t = 0 := by
      rw [← area2_rotate t, ← area2_rotate t.rotate]
      simp [area2, SubTri.rotate, heq, edgeFn_degenerate]
    omega

/-- A degenerate (zero-area) triangle has no strictly interior point. -/
theorem degenerate_no_strict_interior (t : SubTri) (h0 : area2 t = 0) (p : SubPt) :
    ¬ (0 < bary0 t p ∧ 0 < bary1 t p ∧ 0 < bary2 t p) := by
  have hsum := bary_sum_eq_area2 t p
  omega

/-- Convexity of half-spaces: if `edgeFn a b p ≥ 0` and `edgeFn a b q ≥ 0`,
    then for any non-negative weights `α, β ≥ 0` with `α + β = s > 0`,
    the scaled point `(α * p + β * q)` lies in the scaled half-space. -/
theorem edgeFn_linear_comb (a b p q : SubPt) (α β : Int) :
    (α * p.sx + β * q.sx - (α + β) * a.sx) * (b.sy - a.sy) -
    (α * p.sy + β * q.sy - (α + β) * a.sy) * (b.sx - a.sx) =
      α * edgeFn a b p + β * edgeFn a b q := by
  simp only [edgeFn]
  have hx : α * p.sx + β * q.sx - (α + β) * a.sx = α * (p.sx - a.sx) + β * (q.sx - a.sx) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  have hy : α * p.sy + β * q.sy - (α + β) * a.sy = α * (p.sy - a.sy) + β * (q.sy - a.sy) := by
    rw [Int.add_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [hx, hy, Int.add_mul, Int.add_mul]
  rw [Int.mul_assoc, Int.mul_assoc, Int.mul_assoc, Int.mul_assoc]
  have ha := Int.mul_sub α ((p.sx - a.sx) * (b.sy - a.sy)) ((p.sy - a.sy) * (b.sx - a.sx))
  have hb := Int.mul_sub β ((q.sx - a.sx) * (b.sy - a.sy)) ((q.sy - a.sy) * (b.sx - a.sx))
  omega

/-!
===============================================================================
  PART 2: TOP-LEFT FILL RULE, ANTI-COMPLEMENTARITY & ORIENTATION NORMALIZATION
===============================================================================
-/

/-- Vulkan 1.4 / VROOOM Y-down top-left edge predicate, matching `is_top_left_edge`
    in `zed/lib/gfx/tile_rasterizer.zed`:
    - A **top** edge is horizontal (`a.sy = b.sy`) going right-to-left (`b.sx < a.sx`).
    - A **left** edge goes downward (`b.sy > a.sy`) in Y-down screen space.
    For a positively-oriented (`area2 > 0`) triangle in Y-down coordinates, these
    are precisely the edges on the top or left side of the triangle interior. -/
def isTopLeftEdge (a b : SubPt) : Bool :=
  (decide (a.sy = b.sy) && decide (b.sx < a.sx)) || decide (b.sy > a.sy)

/-- Integer fill bias for directed edge `a -> b`, matching `bias` in
    `tile_rasterizer.zed`: `0` for top-left edges (include boundary `E = 0`),
    `-1` for bottom-right edges (exclude boundary `E = 0`, requiring `E ≥ 1`). -/
def edgeBias (a b : SubPt) : Int :=
  if isTopLeftEdge a b then 0 else -1

/-- Characterization of `isTopLeftEdge` as a `Prop`. -/
theorem isTopLeftEdge_iff (a b : SubPt) :
    isTopLeftEdge a b = true ↔ (a.sy = b.sy ∧ b.sx < a.sx) ∨ b.sy > a.sy := by
  simp only [isTopLeftEdge, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]

/-- Fundamental Top-Left Anti-Complementarity Theorem:
    For ANY non-degenerate directed edge (`a ≠ b`), reversing the edge flips
    the top-left predicate! Exactly one of `(a -> b)` and `(b -> a)` is a
    top-left edge. -/
theorem isTopLeftEdge_swap_complement (a b : SubPt) (hne : a ≠ b) :
    isTopLeftEdge b a = !(isTopLeftEdge a b) := by
  have hcoord : a.sx ≠ b.sx ∨ a.sy ≠ b.sy := by
    by_cases hx : a.sx = b.sx
    · by_cases hy : a.sy = b.sy
      · exfalso; apply hne; cases a; cases b; simp_all
      · exact Or.inr hy
    · exact Or.inl hx
  cases htl : isTopLeftEdge a b
  · -- `isTopLeftEdge a b = false` -> prove `isTopLeftEdge b a = true`
    rw [Bool.not_false]
    rw [isTopLeftEdge_iff]
    have hnot : ¬ ((a.sy = b.sy ∧ b.sx < a.sx) ∨ b.sy > a.sy) := by
      intro h
      have ht := (isTopLeftEdge_iff a b).mpr h
      rw [ht] at htl
      cases htl
    omega
  · -- `isTopLeftEdge a b = true` -> prove `isTopLeftEdge b a = false`
    rw [Bool.not_true]
    have hpos := (isTopLeftEdge_iff a b).mp htl
    cases hba : isTopLeftEdge b a
    · rfl
    · have hrev := (isTopLeftEdge_iff b a).mp hba
      omega

/-- Corollary: `isTopLeftEdge a b` and `isTopLeftEdge b a` can never both be `true`. -/
theorem isTopLeftEdge_not_both (a b : SubPt) :
    ¬ (isTopLeftEdge a b = true ∧ isTopLeftEdge b a = true) := by
  rintro ⟨h1, h2⟩
  rw [isTopLeftEdge_iff] at h1 h2
  omega

/-- Corollary: for any distinct endpoints `a ≠ b`, at least one of `(a -> b)` or
    `(b -> a)` is a top-left edge. -/
theorem isTopLeftEdge_either (a b : SubPt) (hne : a ≠ b) :
    isTopLeftEdge a b = true ∨ isTopLeftEdge b a = true := by
  have h := isTopLeftEdge_swap_complement a b hne
  cases htl : isTopLeftEdge a b
  · rw [htl] at h; exact Or.inr h
  · exact Or.inl rfl

/-- Bias Complementarity Law: for any distinct endpoints `a ≠ b`,
    `edgeBias a b + edgeBias b a = -1`. -/
theorem edgeBias_swap_sum (a b : SubPt) (hne : a ≠ b) :
    edgeBias a b + edgeBias b a = -1 := by
  simp only [edgeBias]
  rw [isTopLeftEdge_swap_complement a b hne]
  cases isTopLeftEdge a b <;> rfl

/-- Biased half-space inclusion for directed edge `a -> b` at sample `p`:
    `edgeFn a b p + edgeBias a b ≥ 0`. -/
def inHalfSpace (a b p : SubPt) : Prop :=
  edgeFn a b p + edgeBias a b ≥ 0

instance (a b p : SubPt) : Decidable (inHalfSpace a b p) :=
  inferInstanceAs (Decidable (edgeFn a b p + edgeBias a b ≥ 0))

/-- Equivalent characterization of `inHalfSpace`: strictly positive edge value,
    or on the edge (`edgeFn = 0`) with `isTopLeftEdge = true`. -/
theorem inHalfSpace_iff (a b p : SubPt) :
    inHalfSpace a b p ↔
      edgeFn a b p > 0 ∨ (edgeFn a b p = 0 ∧ isTopLeftEdge a b = true) := by
  simp only [inHalfSpace, edgeBias]
  cases h : isTopLeftEdge a b <;> simp <;> omega

/-- Exact Half-Space Partition Theorem (Part A — Mutual Exclusion / Zero-Double-Hit):
    For any `a ≠ b` and ANY point `p` in the plane, `p` cannot belong to both
    the biased half-space of `a -> b` and the biased half-space of `b -> a`. -/
theorem inHalfSpace_exclusive (a b p : SubPt) (hne : a ≠ b) :
    ¬ (inHalfSpace a b p ∧ inHalfSpace b a p) := by
  rintro ⟨h1, h2⟩
  simp only [inHalfSpace] at h1 h2
  have hswap := edgeFn_swap a b p
  have hbias := edgeBias_swap_sum a b hne
  omega

/-- Exact Half-Space Partition Theorem (Part B — Totality / Zero-Crack):
    For any `a ≠ b` and ANY point `p` in the plane, `p` belongs to at least one
    of the biased half-spaces `a -> b` or `b -> a`. -/
theorem inHalfSpace_exhaustive (a b p : SubPt) (hne : a ≠ b) :
    inHalfSpace a b p ∨ inHalfSpace b a p := by
  simp only [inHalfSpace]
  have hswap := edgeFn_swap a b p
  have hbias := edgeBias_swap_sum a b hne
  omega

/-- Combined Half-Space Partition Equivalence:
    For any `a ≠ b`, `inHalfSpace a b p` is the exact logical negation of
    `inHalfSpace b a p`. -/
theorem inHalfSpace_iff_not_swap (a b p : SubPt) (hne : a ≠ b) :
    inHalfSpace a b p ↔ ¬ inHalfSpace b a p := by
  constructor
  · intro h1 h2
    exact inHalfSpace_exclusive a b p hne ⟨h1, h2⟩
  · intro hnot
    rcases inHalfSpace_exhaustive a b p hne with h1 | h2
    · exact h1
    · exact False.elim (hnot h2)

/-- Top-left edge predicate is invariant under translation. -/
theorem isTopLeftEdge_translate (a b : SubPt) (dx dy : Int) :
    isTopLeftEdge (a.translate dx dy) (b.translate dx dy) = isTopLeftEdge a b := by
  apply Bool.eq_iff_iff.mpr
  simp only [isTopLeftEdge_iff, SubPt.translate]
  omega

/-- Biased half-space inclusion is invariant under translation. -/
theorem inHalfSpace_translate (a b p : SubPt) (dx dy : Int) :
    inHalfSpace (a.translate dx dy) (b.translate dx dy) (p.translate dx dy) ↔
      inHalfSpace a b p := by
  simp only [inHalfSpace, edgeBias, edgeFn_translate, isTopLeftEdge_translate]

/-! ### Triangle Coverage Predicate & Face Culling -/

/-- Exact Vulkan 1.4 / VROOOM top-left triangle coverage predicate:
    Triangle `t` covers sample point `p` iff `t` has strictly positive signed
    area (`area2 t > 0`) and `p` lies in all three biased half-spaces. -/
def covers (t : SubTri) (p : SubPt) : Prop :=
  area2 t > 0 ∧
  inHalfSpace t.v1 t.v2 p ∧
  inHalfSpace t.v2 t.v0 p ∧
  inHalfSpace t.v0 t.v1 p

instance (t : SubTri) (p : SubPt) : Decidable (covers t p) :=
  inferInstanceAs (Decidable (
    area2 t > 0 ∧
    inHalfSpace t.v1 t.v2 p ∧
    inHalfSpace t.v2 t.v0 p ∧
    inHalfSpace t.v0 t.v1 p))

/-- Executable boolean version of `covers`. -/
def coversBool (t : SubTri) (p : SubPt) : Bool :=
  decide (covers t p)

theorem coversBool_iff (t : SubTri) (p : SubPt) :
    coversBool t p = true ↔ covers t p := by
  simp [coversBool]

/-- Cyclic vertex rotation invariance: `t.rotate` covers the exact same set of
    sample points as `t`. -/
theorem covers_rotate (t : SubTri) (p : SubPt) :
    covers t.rotate p ↔ covers t p := by
  simp only [covers, area2_rotate]
  simp only [SubTri.rotate]
  constructor
  · rintro ⟨ha, h1, h2, h3⟩; exact ⟨ha, h3, h1, h2⟩
  · rintro ⟨ha, h1, h2, h3⟩; exact ⟨ha, h2, h3, h1⟩

/-- Translation invariance of triangle coverage. -/
theorem covers_translate (t : SubTri) (p : SubPt) (dx dy : Int) :
    covers { v0 := t.v0.translate dx dy
           , v1 := t.v1.translate dx dy
           , v2 := t.v2.translate dx dy } (p.translate dx dy) ↔ covers t p := by
  simp only [covers, area2, edgeFn_translate, inHalfSpace_translate]

/-- Every covered sample point has non-negative unnormalized barycentric
    coordinates bounded by `area2 t`. -/
theorem covers_bary_nonneg (t : SubTri) (p : SubPt) (hc : covers t p) :
    0 ≤ bary0 t p ∧ 0 ≤ bary1 t p ∧ 0 ≤ bary2 t p ∧
    bary0 t p ≤ area2 t ∧ bary1 t p ≤ area2 t ∧ bary2 t p ≤ area2 t := by
  rcases hc with ⟨_, h0, h1, h2⟩
  rw [inHalfSpace_iff] at h0 h1 h2
  have hb0 : 0 ≤ bary0 t p := by simp only [bary0]; omega
  have hb1 : 0 ≤ bary1 t p := by simp only [bary1]; omega
  have hb2 : 0 ≤ bary2 t p := by simp only [bary2]; omega
  have hbd := bary_bounds_of_nonneg t p hb0 hb1 hb2
  exact ⟨hb0, hb1, hb2, hbd.1, hbd.2.1, hbd.2.2⟩

/-- Vulkan 1.4 face culling mode, matching `CullMode` in `tile_rasterizer.zed`. -/
inductive CullMode where
  | cullNone
  | cullBack
  | cullFront
  deriving DecidableEq, Repr

/-- Triangle setup culling & orientation normalization (matching `setup_triangle`
    in `tile_rasterizer.zed`):
    - Zero-area triangles are always culled (`none`).
    - Back-facing (`area2 < 0`) triangles are culled under `cullBack`, and
      flipped to positive orientation under `cullNone` / `cullFront`.
    - Front-facing (`area2 > 0`) triangles are culled under `cullFront`, and
      kept as-is under `cullNone` / `cullBack`. -/
def setupNormalize (cull : CullMode) (t : SubTri) : Option SubTri :=
  let a := area2 t
  if a == 0 then none
  else
    let drop := match cull with
      | .cullBack  => decide (a < 0)
      | .cullFront => decide (a > 0)
      | .cullNone  => false
    if drop then none
    else if a < 0 then some t.flip
    else some t

/-- Every triangle surviving `setupNormalize` has strictly positive signed area. -/
theorem setupNormalize_pos_area (cull : CullMode) (t t' : SubTri)
    (h : setupNormalize cull t = some t') :
    area2 t' > 0 := by
  simp only [setupNormalize] at h
  by_cases ha0 : area2 t = 0
  · simp [ha0] at h
  · have hbeq : (area2 t == 0) = false := by
      cases hb : (area2 t == 0)
      · rfl
      · exact False.elim (ha0 (eq_of_beq hb))
    rw [hbeq] at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    by_cases hneg : area2 t < 0
    · have hnotpos : ¬ (area2 t > 0) := by omega
      cases cull <;> simp [hneg, hnotpos] at h
      · subst h; rw [area2_flip]; omega
      · subst h; rw [area2_flip]; omega
    · have hpos : area2 t > 0 := by omega
      cases cull <;> simp [hneg, hpos] at h
      · subst h; omega
      · subst h; omega

/-- A degenerate (zero-area) triangle is always culled regardless of `CullMode`. -/
theorem setupNormalize_zero_area_culled (cull : CullMode) (t : SubTri)
    (h0 : area2 t = 0) :
    setupNormalize cull t = none := by
  simp [setupNormalize, h0]

/-!
===============================================================================
  PART 3: WATERTIGHT SHARED-EDGE COVERAGE (ZERO-CRACK & ZERO-DOUBLE-HIT)
===============================================================================
-/

/-- Two positively-oriented triangles `t1` and `t2` share a common directed
    edge `a -> b` in opposite winding directions: `t1` has edge `a -> b`
    (its `v0 -> v1` edge) and `t2` has edge `b -> a` (its `v0 -> v1` edge).
    By `covers_rotate`, any pair of adjacent triangles sharing an edge in any
    slot can be rotated into this canonical form without changing coverage. -/
structure SharedEdgePair where
  a : SubPt
  b : SubPt
  c : SubPt
  d : SubPt
  pos1 : area2 { v0 := a, v1 := b, v2 := c } > 0
  pos2 : area2 { v0 := b, v1 := a, v2 := d } > 0

/-- First triangle `(a, b, c)` of a shared-edge pair. -/
def SharedEdgePair.tri1 (pair : SharedEdgePair) : SubTri :=
  { v0 := pair.a, v1 := pair.b, v2 := pair.c }

/-- Second triangle `(b, a, d)` of a shared-edge pair. -/
def SharedEdgePair.tri2 (pair : SharedEdgePair) : SubTri :=
  { v0 := pair.b, v1 := pair.a, v2 := pair.d }

/-- The shared edge endpoints of a `SharedEdgePair` are necessarily distinct. -/
theorem SharedEdgePair.ab_ne (pair : SharedEdgePair) : pair.a ≠ pair.b :=
  (distinct_vertices_of_pos_area pair.tri1 pair.pos1).1

/-- MASTER COVERAGE THEOREM 1 (Zero-Double-Hit Across the Entire Plane):
    Two triangles sharing an edge in opposite orientations can NEVER both cover
    the same sample point `p` — whether `p` is on the shared edge, at a shared
    vertex, or anywhere else in $\mathbb{Z}^2$. -/
theorem shared_edge_zero_double_hit (pair : SharedEdgePair) (p : SubPt) :
    ¬ (covers pair.tri1 p ∧ covers pair.tri2 p) := by
  rintro ⟨hc1, hc2⟩
  have h1 : inHalfSpace pair.a pair.b p := hc1.2.2.2
  have h2 : inHalfSpace pair.b pair.a p := hc2.2.2.2
  exact inHalfSpace_exclusive pair.a pair.b p pair.ab_ne ⟨h1, h2⟩

/-- MASTER COVERAGE THEOREM 2 (Zero-Crack on Shared Edge):
    For any sample point `p` on the shared edge (`edgeFn a b p = 0`) that lies
    inside the non-shared half-spaces of both triangles (i.e., on the open
    shared edge segment between `a` and `b`), at least one of `tri1` or `tri2`
    MUST cover `p`. -/
theorem shared_edge_zero_crack (pair : SharedEdgePair) (p : SubPt)
    (h1_other : inHalfSpace pair.b pair.c p ∧ inHalfSpace pair.c pair.a p)
    (h2_other : inHalfSpace pair.a pair.d p ∧ inHalfSpace pair.d pair.b p) :
    covers pair.tri1 p ∨ covers pair.tri2 p := by
  rcases inHalfSpace_exhaustive pair.a pair.b p pair.ab_ne with hab | hba
  · exact Or.inl ⟨pair.pos1, h1_other.1, h1_other.2, hab⟩
  · exact Or.inr ⟨pair.pos2, h2_other.1, h2_other.2, hba⟩

/-- MASTER COVERAGE THEOREM 3 (Exact Unique Ownership / Watertightness):
    Any sample point `p` satisfying the non-shared half-spaces of a shared-edge
    pair is covered by **uniquely one** of `tri1` or `tri2` — coverage count
    is identically `1` (zero cracks, zero double-hits). -/
theorem shared_edge_unique_ownership (pair : SharedEdgePair) (p : SubPt)
    (h1_other : inHalfSpace pair.b pair.c p ∧ inHalfSpace pair.c pair.a p)
    (h2_other : inHalfSpace pair.a pair.d p ∧ inHalfSpace pair.d pair.b p) :
    (covers pair.tri1 p ∧ ¬ covers pair.tri2 p) ∨
    (¬ covers pair.tri1 p ∧ covers pair.tri2 p) := by
  have hno := shared_edge_zero_double_hit pair p
  rcases shared_edge_zero_crack pair p h1_other h2_other with h1 | h2
  · exact Or.inl ⟨h1, fun h2 => hno ⟨h1, h2⟩⟩
  · exact Or.inr ⟨fun h1 => hno ⟨h1, h2⟩, h2⟩

/-- Counting form of watertightness: the number of triangles in `{tri1, tri2}`
    covering `p` is identically `1`. -/
def coverageCount (tris : List SubTri) (p : SubPt) : Nat :=
  (tris.filter (fun t => coversBool t p)).length

theorem shared_edge_coverage_count_eq_one (pair : SharedEdgePair) (p : SubPt)
    (h1_other : inHalfSpace pair.b pair.c p ∧ inHalfSpace pair.c pair.a p)
    (h2_other : inHalfSpace pair.a pair.d p ∧ inHalfSpace pair.d pair.b p) :
    coverageCount [pair.tri1, pair.tri2] p = 1 := by
  simp only [coverageCount, List.filter]
  rcases shared_edge_unique_ownership pair p h1_other h2_other with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hb1 : coversBool pair.tri1 p = true := (coversBool_iff _ _).mpr h1
    have hb2 : coversBool pair.tri2 p = false := by
      cases hb : coversBool pair.tri2 p
      · rfl
      · exact False.elim (h2 ((coversBool_iff _ _).mp hb))
    simp [hb1, hb2]
  · have hb1 : coversBool pair.tri1 p = false := by
      cases hb : coversBool pair.tri1 p
      · rfl
      · exact False.elim (h1 ((coversBool_iff _ _).mp hb))
    have hb2 : coversBool pair.tri2 p = true := (coversBool_iff _ _).mpr h2
    simp [hb1, hb2]

/-- General Shared-Edge Zero-Double-Hit regardless of vertex slot order:
    if `t1` has directed edge `a -> b` (in any of its 3 edge slots) and `t2`
    has directed edge `b -> a` (in any of its 3 edge slots) with `a ≠ b`,
    then `t1` and `t2` never double-hit any sample point. -/
def hasDirectedEdge (t : SubTri) (a b : SubPt) : Prop :=
  (t.v0 = a ∧ t.v1 = b) ∨ (t.v1 = a ∧ t.v2 = b) ∨ (t.v2 = a ∧ t.v0 = b)

theorem covers_implies_edge_inHalfSpace (t : SubTri) (a b p : SubPt)
    (hc : covers t p) (he : hasDirectedEdge t a b) :
    inHalfSpace a b p := by
  rcases hc with ⟨_, h12, h20, h01⟩
  rcases he with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h01
  · exact h12
  · exact h20

theorem any_shared_edge_zero_double_hit (t1 t2 : SubTri) (a b p : SubPt)
    (hne : a ≠ b)
    (he1 : hasDirectedEdge t1 a b)
    (he2 : hasDirectedEdge t2 b a) :
    ¬ (covers t1 p ∧ covers t2 p) := by
  rintro ⟨hc1, hc2⟩
  have h1 := covers_implies_edge_inHalfSpace t1 a b p hc1 he1
  have h2 := covers_implies_edge_inHalfSpace t2 b a p hc2 he2
  exact inHalfSpace_exclusive a b p hne ⟨h1, h2⟩

/-! ### Convex Quad Triangulation Watertightness -/

/-- A strictly convex quadrilateral `(v0, v1, v2, v3)` in positive (Y-down CW)
    winding order, split along diagonal `v0 <-> v2` into two positively-oriented
    triangles `triA = (v0, v1, v2)` and `triB = (v0, v2, v3)`. -/
structure ConvexQuad where
  v0 : SubPt
  v1 : SubPt
  v2 : SubPt
  v3 : SubPt
  posA : area2 { v0 := v0, v1 := v1, v2 := v2 } > 0
  posB : area2 { v0 := v0, v1 := v2, v2 := v3 } > 0

def ConvexQuad.triA (q : ConvexQuad) : SubTri :=
  { v0 := q.v0, v1 := q.v1, v2 := q.v2 }

def ConvexQuad.triB (q : ConvexQuad) : SubTri :=
  { v0 := q.v0, v1 := q.v2, v2 := q.v3 }

/-- Coverage of a convex quad defined directly by its four outer boundary
    biased half-spaces. -/
def ConvexQuad.coversDirect (q : ConvexQuad) (p : SubPt) : Prop :=
  inHalfSpace q.v0 q.v1 p ∧
  inHalfSpace q.v1 q.v2 p ∧
  inHalfSpace q.v2 q.v3 p ∧
  inHalfSpace q.v3 q.v0 p

/-- A convex quad's two triangles NEVER double-hit any sample point in $\mathbb{Z}^2$. -/
theorem ConvexQuad.zero_double_hit (q : ConvexQuad) (p : SubPt) :
    ¬ (covers q.triA p ∧ covers q.triB p) := by
  have hne : q.v2 ≠ q.v0 := (distinct_vertices_of_pos_area q.triA q.posA).2.2
  exact any_shared_edge_zero_double_hit q.triA q.triB q.v2 q.v0 p hne
    (Or.inr (Or.inr ⟨rfl, rfl⟩))
    (Or.inl ⟨rfl, rfl⟩)

/-- Every sample point covered by the quad's four outer half-spaces is covered
    by at least one of its two diagonal-split triangles (zero cracks on the
    entire interior, all 4 open outer edges, AND the diagonal). -/
theorem ConvexQuad.direct_implies_union (q : ConvexQuad) (p : SubPt)
    (hq : q.coversDirect p) :
    covers q.triA p ∨ covers q.triB p := by
  rcases hq with ⟨h01, h12, h23, h30⟩
  have hne : q.v2 ≠ q.v0 := (distinct_vertices_of_pos_area q.triA q.posA).2.2
  rcases inHalfSpace_exhaustive q.v2 q.v0 p hne with h20 | h02
  · exact Or.inl ⟨q.posA, h12, h20, h01⟩
  · exact Or.inr ⟨q.posB, h23, h30, h02⟩

/-- Combined convex quad watertightness: every point in `q.coversDirect` has
    exact coverage count `1` across `[q.triA, q.triB]`. -/
theorem ConvexQuad.direct_coverage_count_eq_one (q : ConvexQuad) (p : SubPt)
    (hq : q.coversDirect p) :
    coverageCount [q.triA, q.triB] p = 1 := by
  have hno := q.zero_double_hit p
  rcases q.direct_implies_union p hq with hA | hB
  · have hbA : coversBool q.triA p = true := (coversBool_iff _ _).mpr hA
    have hbB : coversBool q.triB p = false := by
      cases hb : coversBool q.triB p
      · rfl
      · exact False.elim (hno ⟨hA, (coversBool_iff _ _).mp hb⟩)
    simp [coverageCount, hbA, hbB]
  · have hbA : coversBool q.triA p = false := by
      cases hb : coversBool q.triA p
      · rfl
      · exact False.elim (hno ⟨(coversBool_iff _ _).mp hb, hB⟩)
    have hbB : coversBool q.triB p = true := (coversBool_iff _ _).mpr hB
    simp [coverageCount, hbA, hbB]

/-- Every mesh of pairwise edge-sharing triangles (where any two distinct
    triangles in the mesh share a directed edge in opposite orientations)
    has coverage count `≤ 1` everywhere. -/
def PairwiseOppositeEdge (tris : List SubTri) : Prop :=
  ∀ i j (hi : i < tris.length) (hj : j < tris.length), i ≠ j →
    ∃ a b : SubPt, a ≠ b ∧
      hasDirectedEdge tris[i] a b ∧ hasDirectedEdge tris[j] b a

theorem pairwise_opposite_coverage_le_one_two (t1 t2 : SubTri) (p : SubPt)
    (h : ∃ a b, a ≠ b ∧ hasDirectedEdge t1 a b ∧ hasDirectedEdge t2 b a) :
    coverageCount [t1, t2] p ≤ 1 := by
  rcases h with ⟨a, b, hne, he1, he2⟩
  have hno := any_shared_edge_zero_double_hit t1 t2 a b p hne he1 he2
  simp only [coverageCount, List.filter]
  cases hb1 : coversBool t1 p <;> cases hb2 : coversBool t2 p
  · simp
  · simp
  · simp
  · exfalso
    exact hno ⟨(coversBool_iff _ _).mp hb1, (coversBool_iff _ _).mp hb2⟩


/-!
===============================================================================
  PART 4: CONSERVATIVE BOUNDING-BOX, TILE ACCEPT-CORNER & INCREMENTAL STEPPING
===============================================================================
-/

/-- Algebraic helper: 3-factor integer multiplication cyclic swap. -/
private theorem mul3_acb (a b c : Int) : a * b * c = a * c * b := by
  rw [Int.mul_assoc, Int.mul_comm b c, ← Int.mul_assoc]

private theorem mul3_bac (a b c : Int) : a * b * c = b * a * c := by
  rw [Int.mul_comm a b]

private theorem mul3_bca (a b c : Int) : a * b * c = b * c * a := by
  rw [Int.mul_assoc, Int.mul_comm a (b * c)]

private theorem mul3_cab (a b c : Int) : a * b * c = c * a * b := by
  rw [Int.mul_comm (a * b) c, ← Int.mul_assoc]

private theorem mul3_cba (a b c : Int) : a * b * c = c * b * a := by
  rw [mul3_cab, mul3_acb]

private theorem edge_mul_expand (px ax bx py ay by_ z : Int) :
    ((px - ax) * (by_ - ay) - (py - ay) * (bx - ax)) * z =
      px * by_ * z - px * ay * z - ax * by_ * z + ax * ay * z
      - (py * bx * z - py * ax * z - ay * bx * z + ay * ax * z) := by
  have h1 : (px - ax) * (by_ - ay) = px * by_ - px * ay - ax * by_ + ax * ay := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  have h2 : (py - ay) * (bx - ax) = py * bx - py * ax - ay * bx + ay * ax := by
    rw [Int.sub_mul, Int.mul_sub, Int.mul_sub]; omega
  rw [h1, h2]
  rw [Int.sub_mul, Int.add_mul, Int.sub_mul, Int.sub_mul, Int.add_mul, Int.sub_mul, Int.sub_mul]

/-- Exact barycentric coordinate reconstruction identity for `x`:
    `area2 t * p.sx = bary0 t p * v0.sx + bary1 t p * v1.sx + bary2 t p * v2.sx`. -/
theorem bary_reconstruct_x (t : SubTri) (p : SubPt) :
    area2 t * p.sx =
      bary0 t p * t.v0.sx + bary1 t p * t.v1.sx + bary2 t p * t.v2.sx := by
  simp only [area2, bary0, bary1, bary2, edgeFn]
  rw [edge_mul_expand, edge_mul_expand, edge_mul_expand, edge_mul_expand]
  have c1 := mul3_cba t.v2.sx t.v1.sy p.sx
  have c2 := mul3_cba t.v2.sx t.v0.sy p.sx
  have c3 := mul3_cba t.v0.sx t.v1.sy p.sx
  have c4 := mul3_bac t.v0.sx t.v0.sy p.sx
  have c5 := mul3_cab t.v2.sy t.v1.sx p.sx
  have c6 := mul3_cab t.v2.sy t.v0.sx p.sx
  have c7 := mul3_cab t.v0.sy t.v1.sx p.sx
  have c8 := mul3_bca t.v1.sx t.v2.sy t.v0.sx
  have c9 := mul3_bac t.v1.sx t.v1.sy t.v0.sx
  have c10 := mul3_acb p.sy t.v2.sx t.v0.sx
  have c11 := mul3_acb p.sy t.v1.sx t.v0.sx
  have c12 := mul3_cab t.v1.sy t.v2.sx t.v0.sx
  have c13 := mul3_bca t.v2.sx t.v0.sy t.v1.sx
  have c14 := mul3_bac t.v2.sx t.v2.sy t.v1.sx
  have c15 := mul3_acb p.sy t.v2.sx t.v1.sx
  have c16 := mul3_bac t.v0.sx t.v0.sy t.v2.sx
  omega

/-- Exact barycentric coordinate reconstruction identity for `y`:
    `area2 t * p.sy = bary0 t p * v0.sy + bary1 t p * v1.sy + bary2 t p * v2.sy`. -/
theorem bary_reconstruct_y (t : SubTri) (p : SubPt) :
    area2 t * p.sy =
      bary0 t p * t.v0.sy + bary1 t p * t.v1.sy + bary2 t p * t.v2.sy := by
  simp only [area2, bary0, bary1, bary2, edgeFn]
  rw [edge_mul_expand, edge_mul_expand, edge_mul_expand, edge_mul_expand]
  have c1 := mul3_cab t.v2.sx t.v1.sy p.sy
  have c2 := mul3_cab t.v2.sx t.v0.sy p.sy
  have c3 := mul3_cab t.v0.sx t.v1.sy p.sy
  have c4 := mul3_bac t.v0.sx t.v0.sy p.sy
  have c5 := mul3_cba t.v2.sy t.v1.sx p.sy
  have c6 := mul3_cba t.v2.sy t.v0.sx p.sy
  have c7 := mul3_cba t.v0.sy t.v1.sx p.sy
  have c8 := mul3_acb p.sx t.v2.sy t.v0.sy
  have c9 := mul3_acb p.sx t.v1.sy t.v0.sy
  have c10 := mul3_cab t.v1.sx t.v2.sy t.v0.sy
  have c11 := mul3_bac t.v1.sx t.v1.sy t.v0.sy
  have c12 := mul3_bca t.v1.sy t.v2.sx t.v0.sy
  have c13 := mul3_acb p.sx t.v2.sy t.v1.sy
  have c14 := mul3_bac t.v2.sx t.v2.sy t.v1.sy
  have c15 := mul3_bca t.v2.sy t.v0.sx t.v1.sy
  have c16 := mul3_bac t.v0.sx t.v0.sy t.v2.sy
  omega

/-- Subpixel axis-aligned bounding box of triangle `t`. -/
def triMinX (t : SubTri) : Int := min t.v0.sx (min t.v1.sx t.v2.sx)
def triMaxX (t : SubTri) : Int := max t.v0.sx (max t.v1.sx t.v2.sx)
def triMinY (t : SubTri) : Int := min t.v0.sy (min t.v1.sy t.v2.sy)
def triMaxY (t : SubTri) : Int := max t.v0.sy (max t.v1.sy t.v2.sy)

/-- Helper: integer multiplication preserves `≤` when multiplier is non-negative. -/
theorem int_mul_le_mul_of_nonneg_left {a b c : Int} (hc : 0 ≤ c) (hab : a ≤ b) :
    c * a ≤ c * b := by
  have h1 : 0 ≤ b - a := by omega
  have h2 : 0 ≤ c * (b - a) := Int.mul_nonneg hc h1
  rw [Int.mul_sub] at h2
  omega

/-- Helper: canceling a strictly positive left multiplier from `c * a ≤ c * b`. -/
theorem int_le_of_mul_le_mul_left {a b c : Int} (hc : 0 < c) (h : c * a ≤ c * b) :
    a ≤ b := by
  by_cases hle : a ≤ b
  · exact hle
  · have h1 : 0 < a - b := by omega
    have h2 : 0 < c * (a - b) := Int.mul_pos hc h1
    rw [Int.mul_sub] at h2
    omega

/-- MASTER BBOX COMPLETENESS THEOREM:
    Every sample point `p` covered by triangle `t` lies inside `t`'s exact
    subpixel axis-aligned bounding box `[triMinX t, triMaxX t] × [triMinY t, triMaxY t]`. -/
theorem covers_in_subpixel_bbox (t : SubTri) (p : SubPt) (hc : covers t p) :
    triMinX t ≤ p.sx ∧ p.sx ≤ triMaxX t ∧
    triMinY t ≤ p.sy ∧ p.sy ≤ triMaxY t := by
  have ha : 0 < area2 t := hc.1
  have hb := covers_bary_nonneg t p hc
  have hsum := bary_sum_eq_area2 t p
  have hrx := bary_reconstruct_x t p
  have hry := bary_reconstruct_y t p
  have hminX0 : triMinX t ≤ t.v0.sx := by simp only [triMinX]; omega
  have hminX1 : triMinX t ≤ t.v1.sx := by simp only [triMinX]; omega
  have hminX2 : triMinX t ≤ t.v2.sx := by simp only [triMinX]; omega
  have hmaxX0 : t.v0.sx ≤ triMaxX t := by simp only [triMaxX]; omega
  have hmaxX1 : t.v1.sx ≤ triMaxX t := by simp only [triMaxX]; omega
  have hmaxX2 : t.v2.sx ≤ triMaxX t := by simp only [triMaxX]; omega
  have hminY0 : triMinY t ≤ t.v0.sy := by simp only [triMinY]; omega
  have hminY1 : triMinY t ≤ t.v1.sy := by simp only [triMinY]; omega
  have hminY2 : triMinY t ≤ t.v2.sy := by simp only [triMinY]; omega
  have hmaxY0 : t.v0.sy ≤ triMaxY t := by simp only [triMaxY]; omega
  have hmaxY1 : t.v1.sy ≤ triMaxY t := by simp only [triMaxY]; omega
  have hmaxY2 : t.v2.sy ≤ triMaxY t := by simp only [triMaxY]; omega
  have hx_lo : area2 t * triMinX t ≤ area2 t * p.sx := by
    have m0 := int_mul_le_mul_of_nonneg_left hb.1 hminX0
    have m1 := int_mul_le_mul_of_nonneg_left hb.2.1 hminX1
    have m2 := int_mul_le_mul_of_nonneg_left hb.2.2.1 hminX2
    have hdist : area2 t * triMinX t =
        bary0 t p * triMinX t + bary1 t p * triMinX t + bary2 t p * triMinX t := by
      rw [← hsum, Int.add_mul, Int.add_mul]
    omega
  have hx_hi : area2 t * p.sx ≤ area2 t * triMaxX t := by
    have m0 := int_mul_le_mul_of_nonneg_left hb.1 hmaxX0
    have m1 := int_mul_le_mul_of_nonneg_left hb.2.1 hmaxX1
    have m2 := int_mul_le_mul_of_nonneg_left hb.2.2.1 hmaxX2
    have hdist : area2 t * triMaxX t =
        bary0 t p * triMaxX t + bary1 t p * triMaxX t + bary2 t p * triMaxX t := by
      rw [← hsum, Int.add_mul, Int.add_mul]
    omega
  have hy_lo : area2 t * triMinY t ≤ area2 t * p.sy := by
    have m0 := int_mul_le_mul_of_nonneg_left hb.1 hminY0
    have m1 := int_mul_le_mul_of_nonneg_left hb.2.1 hminY1
    have m2 := int_mul_le_mul_of_nonneg_left hb.2.2.1 hminY2
    have hdist : area2 t * triMinY t =
        bary0 t p * triMinY t + bary1 t p * triMinY t + bary2 t p * triMinY t := by
      rw [← hsum, Int.add_mul, Int.add_mul]
    omega
  have hy_hi : area2 t * p.sy ≤ area2 t * triMaxY t := by
    have m0 := int_mul_le_mul_of_nonneg_left hb.1 hmaxY0
    have m1 := int_mul_le_mul_of_nonneg_left hb.2.1 hmaxY1
    have m2 := int_mul_le_mul_of_nonneg_left hb.2.2.1 hmaxY2
    have hdist : area2 t * triMaxY t =
        bary0 t p * triMaxY t + bary1 t p * triMaxY t + bary2 t p * triMaxY t := by
      rw [← hsum, Int.add_mul, Int.add_mul]
    omega
  exact ⟨int_le_of_mul_le_mul_left ha hx_lo,
         int_le_of_mul_le_mul_left ha hx_hi,
         int_le_of_mul_le_mul_left ha hy_lo,
         int_le_of_mul_le_mul_left ha hy_hi⟩

/-! ### Conservative Tile Accept-Corner Test (`tile_overlaps_tri` in `tile_rasterizer.zed`) -/

/-- Exact VROOOM tile accept corner for directed edge `a -> b` over subpixel box
    `[sx0, sx1] × [sy0, sy1]`, matching `tile_overlaps_tri` in `tile_rasterizer.zed`:
    - `x` maximizes `(p.sx - a.sx) * (b.sy - a.sy)` by picking `sx1` if `b.sy - a.sy ≥ 0` else `sx0`.
    - `y` maximizes `-(p.sy - a.sy) * (b.sx - a.sx)` by picking `sy1` if `b.sx - a.sx ≤ 0` else `sy0`. -/
def acceptCorner (a b : SubPt) (sx0 sx1 sy0 sy1 : Int) : SubPt :=
  { sx := if b.sy - a.sy ≥ 0 then sx1 else sx0
  , sy := if b.sx - a.sx ≤ 0 then sy1 else sy0 }

/-- Accept-Corner Maximality Lemma:
    For any sample point `p` inside `[sx0, sx1] × [sy0, sy1]`,
    `edgeFn a b p ≤ edgeFn a b (acceptCorner a b sx0 sx1 sy0 sy1)`. -/
theorem edgeFn_le_acceptCorner (a b p : SubPt) (sx0 sx1 sy0 sy1 : Int)
    (hx0 : sx0 ≤ p.sx) (hx1 : p.sx ≤ sx1)
    (hy0 : sy0 ≤ p.sy) (hy1 : p.sy ≤ sy1) :
    edgeFn a b p ≤ edgeFn a b (acceptCorner a b sx0 sx1 sy0 sy1) := by
  simp only [edgeFn, acceptCorner]
  have hx_term : (p.sx - a.sx) * (b.sy - a.sy) ≤
      ((if b.sy - a.sy ≥ 0 then sx1 else sx0) - a.sx) * (b.sy - a.sy) := by
    by_cases hdy : b.sy - a.sy ≥ 0
    · simp only [hdy, ↓reduceIte]
      have hsub : 0 ≤ (sx1 - p.sx) * (b.sy - a.sy) :=
        Int.mul_nonneg (by omega) hdy
      rw [Int.sub_mul] at hsub
      rw [Int.sub_mul, Int.sub_mul]
      omega
    · simp only [hdy, ↓reduceIte]
      have hneg : 0 ≤ -(b.sy - a.sy) := by omega
      have hsub : 0 ≤ (p.sx - sx0) * -(b.sy - a.sy) :=
        Int.mul_nonneg (by omega) hneg
      rw [Int.mul_neg, Int.sub_mul] at hsub
      rw [Int.sub_mul, Int.sub_mul]
      omega
  have hy_term : -((p.sy - a.sy) * (b.sx - a.sx)) ≤
      -(((if b.sx - a.sx ≤ 0 then sy1 else sy0) - a.sy) * (b.sx - a.sx)) := by
    by_cases hdx : b.sx - a.sx ≤ 0
    · simp only [hdx, ↓reduceIte]
      have hneg : 0 ≤ -(b.sx - a.sx) := by omega
      have hsub : 0 ≤ (sy1 - p.sy) * -(b.sx - a.sx) :=
        Int.mul_nonneg (by omega) hneg
      rw [Int.mul_neg, Int.sub_mul] at hsub
      rw [Int.sub_mul, Int.sub_mul]
      omega
    · simp only [hdx, ↓reduceIte]
      have hpos : 0 ≤ b.sx - a.sx := by omega
      have hsub : 0 ≤ (p.sy - sy0) * (b.sx - a.sx) :=
        Int.mul_nonneg (by omega) hpos
      rw [Int.sub_mul] at hsub
      rw [Int.sub_mul, Int.sub_mul]
      omega
  omega

/-- VROOOM conservative tile-triangle overlap test over pixel box `[px0, px1] × [py0, py1]`,
    matching `tile_overlaps_tri` in `zed/lib/gfx/tile_rasterizer.zed`. -/
def tileOverlapsTri (t : SubTri) (px0 px1 py0 py1 : Int) : Bool :=
  let sx0 := px0 * SUBPIXEL_SCALE + SUBPIXEL_HALF
  let sx1 := px1 * SUBPIXEL_SCALE + SUBPIXEL_HALF
  let sy0 := py0 * SUBPIXEL_SCALE + SUBPIXEL_HALF
  let sy1 := py1 * SUBPIXEL_SCALE + SUBPIXEL_HALF
  let e0 := edgeFn t.v1 t.v2 (acceptCorner t.v1 t.v2 sx0 sx1 sy0 sy1) + edgeBias t.v1 t.v2
  let e1 := edgeFn t.v2 t.v0 (acceptCorner t.v2 t.v0 sx0 sx1 sy0 sy1) + edgeBias t.v2 t.v0
  let e2 := edgeFn t.v0 t.v1 (acceptCorner t.v0 t.v1 sx0 sx1 sy0 sy1) + edgeBias t.v0 t.v1
  decide (e0 ≥ 0) && decide (e1 ≥ 0) && decide (e2 ≥ 0)

/-- MASTER TILE REJECTION SOUNDNESS THEOREM:
    If `tileOverlapsTri t px0 px1 py0 py1 = false`, then NO pixel `(px, py)` in
    the tile `[px0, px1] × [py0, py1]` is covered by triangle `t`.
    (Equivalently, any tile containing a covered pixel is guaranteed to pass
    `tileOverlapsTri = true`, so conservative tile binning NEVER drops a pixel.) -/
theorem tileOverlapsTri_conservative (t : SubTri) (px0 px1 py0 py1 px py : Int)
    (hpx0 : px0 ≤ px) (hpx1 : px ≤ px1)
    (hpy0 : py0 ≤ py) (hpy1 : py ≤ py1)
    (hc : covers t (pixelCenter px py)) :
    tileOverlapsTri t px0 px1 py0 py1 = true := by
  have hsx0 : px0 * SUBPIXEL_SCALE + SUBPIXEL_HALF ≤ (pixelCenter px py).sx := by
    simp only [pixelCenter, SUBPIXEL_SCALE, SUBPIXEL_HALF]; omega
  have hsx1 : (pixelCenter px py).sx ≤ px1 * SUBPIXEL_SCALE + SUBPIXEL_HALF := by
    simp only [pixelCenter, SUBPIXEL_SCALE, SUBPIXEL_HALF]; omega
  have hsy0 : py0 * SUBPIXEL_SCALE + SUBPIXEL_HALF ≤ (pixelCenter px py).sy := by
    simp only [pixelCenter, SUBPIXEL_SCALE, SUBPIXEL_HALF]; omega
  have hsy1 : (pixelCenter px py).sy ≤ py1 * SUBPIXEL_SCALE + SUBPIXEL_HALF := by
    simp only [pixelCenter, SUBPIXEL_SCALE, SUBPIXEL_HALF]; omega
  rcases hc with ⟨_, h0, h1, h2⟩
  simp only [inHalfSpace] at h0 h1 h2
  have hm0 := edgeFn_le_acceptCorner t.v1 t.v2 (pixelCenter px py)
    (px0 * SUBPIXEL_SCALE + SUBPIXEL_HALF) (px1 * SUBPIXEL_SCALE + SUBPIXEL_HALF)
    (py0 * SUBPIXEL_SCALE + SUBPIXEL_HALF) (py1 * SUBPIXEL_SCALE + SUBPIXEL_HALF)
    hsx0 hsx1 hsy0 hsy1
  have hm1 := edgeFn_le_acceptCorner t.v2 t.v0 (pixelCenter px py)
    (px0 * SUBPIXEL_SCALE + SUBPIXEL_HALF) (px1 * SUBPIXEL_SCALE + SUBPIXEL_HALF)
    (py0 * SUBPIXEL_SCALE + SUBPIXEL_HALF) (py1 * SUBPIXEL_SCALE + SUBPIXEL_HALF)
    hsx0 hsx1 hsy0 hsy1
  have hm2 := edgeFn_le_acceptCorner t.v0 t.v1 (pixelCenter px py)
    (px0 * SUBPIXEL_SCALE + SUBPIXEL_HALF) (px1 * SUBPIXEL_SCALE + SUBPIXEL_HALF)
    (py0 * SUBPIXEL_SCALE + SUBPIXEL_HALF) (py1 * SUBPIXEL_SCALE + SUBPIXEL_HALF)
    hsx0 hsx1 hsy0 hsy1
  simp only [tileOverlapsTri, Bool.and_eq_true, decide_eq_true_eq]
  omega

theorem tileOverlapsTri_false_no_coverage (t : SubTri) (px0 px1 py0 py1 : Int)
    (hfalse : tileOverlapsTri t px0 px1 py0 py1 = false)
    (px py : Int) (hpx0 : px0 ≤ px) (hpx1 : px ≤ px1)
    (hpy0 : py0 ≤ py) (hpy1 : py ≤ py1) :
    ¬ covers t (pixelCenter px py) := by
  intro hc
  have htrue := tileOverlapsTri_conservative t px0 px1 py0 py1 px py hpx0 hpx1 hpy0 hpy1 hc
  rw [htrue] at hfalse
  cases hfalse

/-! ### Incremental Edge-Step Loop Equivalence -/

/-- Incremental horizontal/vertical step deltas per pixel for edge `a -> b`. -/
def edgeStepX (a b : SubPt) : Int := SUBPIXEL_SCALE * (b.sy - a.sy)
def edgeStepY (a b : SubPt) : Int := -(SUBPIXEL_SCALE * (b.sx - a.sx))

/-- Incremental evaluation of edge `a -> b` starting from `e0` after `dx`
    horizontal pixel steps and `dy` vertical pixel steps. -/
def evalIncremental (e0 stepX stepY : Int) (dx dy : Nat) : Int :=
  e0 + (dx : Int) * stepX + (dy : Int) * stepY

/-- Exact Incremental Rasterizer Loop Equivalence:
    Initializing `e0 = edgeFn a b (pixelCenter px0 py0)` and stepping by
    `edgeStepX` per column and `edgeStepY` per row computes the EXACT same
    integer edge value as direct `edgeFn` evaluation at `(px0 + dx, py0 + dy)`. -/
theorem evalIncremental_eq_direct (a b : SubPt) (px0 py0 : Int) (dx dy : Nat) :
    evalIncremental (edgeFn a b (pixelCenter px0 py0)) (edgeStepX a b) (edgeStepY a b) dx dy =
      edgeFn a b (pixelCenter (px0 + (dx : Int)) (py0 + (dy : Int))) := by
  simp only [evalIncremental, edgeStepX, edgeStepY]
  rw [edgeFn_pixelCenter_step_y a b (px0 + (dx : Int)) py0 (dy : Int)]
  rw [edgeFn_pixelCenter_step_x a b px0 py0 (dx : Int)]
  have h1 : (dx : Int) * (SUBPIXEL_SCALE * (b.sy - a.sy)) =
      ((dx : Int) * SUBPIXEL_SCALE) * (b.sy - a.sy) := (Int.mul_assoc _ _ _).symm
  have h2 : (dy : Int) * -(SUBPIXEL_SCALE * (b.sx - a.sx)) =
      -(((dy : Int) * SUBPIXEL_SCALE) * (b.sx - a.sx)) := by
    rw [Int.mul_neg, Int.mul_assoc]
  omega

/-!
===============================================================================
  PART 5: VULKAN 1.4 DEPTH-STENCIL OPERATIONAL SEMANTICS
===============================================================================
-/

/-- Vulkan 1.4 `VkCompareOp` (§28.7 Depth Test & §28.8 Stencil Test). -/
inductive CompareOp where
  | never
  | less
  | equal
  | lessOrEqual
  | greater
  | notEqual
  | greaterOrEqual
  | always
  deriving DecidableEq, Repr

/-- Exact evaluation of `VkCompareOp` on `(lhs, rhs)`:
    - For Depth Test: `lhs = fragDepth`, `rhs = storedDepth`.
    - For Stencil Test: `lhs = reference & compareMask`, `rhs = storedStencil & compareMask`. -/
def evalCompareOp (op : CompareOp) (lhs rhs : Int) : Bool :=
  match op with
  | .never          => false
  | .less           => decide (lhs < rhs)
  | .equal          => decide (lhs = rhs)
  | .lessOrEqual    => decide (lhs ≤ rhs)
  | .greater        => decide (lhs > rhs)
  | .notEqual       => decide (lhs ≠ rhs)
  | .greaterOrEqual => decide (lhs ≥ rhs)
  | .always         => true

theorem evalCompareOp_never (lhs rhs : Int) : evalCompareOp .never lhs rhs = false := rfl
theorem evalCompareOp_always (lhs rhs : Int) : evalCompareOp .always lhs rhs = true := rfl

theorem evalCompareOp_notEqual (lhs rhs : Int) :
    evalCompareOp .notEqual lhs rhs = !(evalCompareOp .equal lhs rhs) := by
  simp only [evalCompareOp]
  by_cases h : lhs = rhs <;> simp [h]

theorem evalCompareOp_greaterOrEqual (lhs rhs : Int) :
    evalCompareOp .greaterOrEqual lhs rhs = !(evalCompareOp .less lhs rhs) := by
  simp only [evalCompareOp]
  by_cases h : lhs < rhs
  · have hge : ¬ (lhs ≥ rhs) := by omega
    simp [h, hge]
  · have hge : lhs ≥ rhs := by omega
    simp [h, hge]

theorem evalCompareOp_lessOrEqual (lhs rhs : Int) :
    evalCompareOp .lessOrEqual lhs rhs = !(evalCompareOp .greater lhs rhs) := by
  simp only [evalCompareOp]
  by_cases h : lhs > rhs
  · have hle : ¬ (lhs ≤ rhs) := by omega
    simp [h, hle]
  · have hle : lhs ≤ rhs := by omega
    simp [h, hle]

/-- Vulkan 1.4 `VkStencilOp` (§28.8 Stencil Test), operating on 8-bit unsigned
    stencil buffer values in `[0, 255]`. -/
inductive StencilOp where
  | keep
  | zero
  | replace
  | incrementAndClamp
  | decrementAndClamp
  | invert
  | incrementAndWrap
  | decrementAndWrap
  deriving DecidableEq, Repr

/-- Exact 8-bit Vulkan 1.4 stencil operation semantics. -/
def evalStencilOp (op : StencilOp) (stored ref : Nat) : Nat :=
  let s := stored % 256
  let r := ref % 256
  match op with
  | .keep              => s
  | .zero              => 0
  | .replace           => r
  | .incrementAndClamp => if s < 255 then s + 1 else 255
  | .decrementAndClamp => if s > 0 then s - 1 else 0
  | .invert            => 255 - s
  | .incrementAndWrap  => (s + 1) % 256
  | .decrementAndWrap  => (s + 255) % 256

/-- Every `evalStencilOp` output is strictly `< 256` (8-bit stencil invariant). -/
theorem evalStencilOp_lt_256 (op : StencilOp) (stored ref : Nat) :
    evalStencilOp op stored ref < 256 := by
  cases op <;> simp only [evalStencilOp]
  · exact Nat.mod_lt stored (by decide)
  · decide
  · exact Nat.mod_lt ref (by decide)
  · split <;> omega
  · split <;> omega
  · have h := Nat.mod_lt stored (by decide : 0 < 256); omega
  · exact Nat.mod_lt _ (by decide)
  · exact Nat.mod_lt _ (by decide)

/-- Apply Vulkan 1.4 8-bit stencil `writeMask`:
    `newStencil = (stored & ~mask) | (updated & mask)` masked to 8 bits. -/
def applyStencilWriteMask (stored updated writeMask : Nat) : Nat :=
  let s := stored % 256
  let u := updated % 256
  let m := writeMask % 256
  let keepMask := 255 ^^^ m
  ((s &&& keepMask) ||| (u &&& m)) % 256

theorem applyStencilWriteMask_lt_256 (stored updated writeMask : Nat) :
    applyStencilWriteMask stored updated writeMask < 256 := by
  simp only [applyStencilWriteMask]
  exact Nat.mod_lt _ (by decide)

/-- Helper: when `writeMask = 0` and `stored < 256`, `applyStencilWriteMask`
    leaves `stored` completely unchanged. -/
theorem applyStencilWriteMask_zero (stored updated : Nat) (hs : stored < 256) :
    applyStencilWriteMask stored updated 0 = stored := by
  simp only [applyStencilWriteMask]
  have hm : 0 % 256 = 0 := rfl
  have hsm : stored % 256 = stored := Nat.mod_eq_of_lt hs
  have hx : (255 : Nat) ^^^ 0 = 255 := rfl
  rw [hm, hsm, hx]
  simp only [Nat.and_zero, Nat.or_zero]
  have h255 : stored &&& 255 = stored := by
    have hpow : (255 : Nat) = 2 ^ 8 - 1 := rfl
    rw [hpow, Nat.and_two_pow_sub_one_eq_mod]
    exact Nat.mod_eq_of_lt hs
  rw [h255]
  exact Nat.mod_eq_of_lt hs

/-- Helper: when `updated = stored` and `stored < 256`, `applyStencilWriteMask`
    leaves `stored` unchanged for EVERY `writeMask` (because `keep` writes back
    the exact same bits). -/
theorem applyStencilWriteMask_self (stored writeMask : Nat) (hs : stored < 256) :
    applyStencilWriteMask stored stored writeMask = stored := by
  simp only [applyStencilWriteMask]
  have hsm : stored % 256 = stored := Nat.mod_eq_of_lt hs
  rw [hsm]
  apply Nat.eq_of_testBit_eq
  intro i
  have hpow : (256 : Nat) = 2 ^ 8 := rfl
  rw [hpow, Nat.testBit_mod_two_pow]
  by_cases hi : i < 8
  · simp only [hi, decide_true, Bool.true_and, Nat.testBit_or, Nat.testBit_and, Nat.testBit_xor]
    have h255i : Nat.testBit 255 i = true := by
      have : (255 : Nat) = 2 ^ 8 - 1 := rfl
      rw [this, Nat.testBit_two_pow_sub_one]
      exact decide_eq_true hi
    rw [h255i]
    cases Nat.testBit stored i <;> cases Nat.testBit (writeMask % 256) i <;> rfl
  · simp only [hi, decide_false, Bool.false_and]
    have hpowle : (256 : Nat) ≤ 2 ^ i := by
      have h8 : (8 : Nat) ≤ i := by omega
      exact Nat.pow_le_pow_right (by decide : 0 < 2) h8
    have hlt : stored < 2 ^ i := Nat.lt_of_lt_of_le hs hpowle
    rw [Nat.testBit_lt_two_pow hlt]

/-- Vulkan 1.4 `VkStencilOpState` (one per face: front or back). -/
structure StencilOpState where
  failOp      : StencilOp
  passOp      : StencilOp
  depthFailOp : StencilOp
  compareOp   : CompareOp
  compareMask : Nat
  writeMask   : Nat
  reference   : Nat
  deriving DecidableEq, Repr

/-- Vulkan 1.4 `VkPipelineDepthStencilStateCreateInfo`. -/
structure DepthStencilState where
  depthTestEnable       : Bool
  depthWriteEnable      : Bool
  depthCompareOp        : CompareOp
  depthBoundsTestEnable : Bool
  minDepthBounds        : Int
  maxDepthBounds        : Int
  stencilTestEnable     : Bool
  front                 : StencilOpState
  back                  : StencilOpState
  deriving DecidableEq, Repr

/-- Select active `StencilOpState` based on fragment facing (`frontFacing`). -/
def DepthStencilState.activeStencil (cfg : DepthStencilState) (frontFacing : Bool) : StencilOpState :=
  if frontFacing then cfg.front else cfg.back

/-- Evaluate Vulkan 1.4 Depth Bounds Test against the **stored** depth buffer value. -/
def evalDepthBoundsTest (cfg : DepthStencilState) (storedDepth : Int) : Bool :=
  if cfg.depthBoundsTestEnable then
    decide (cfg.minDepthBounds ≤ storedDepth) && decide (storedDepth ≤ cfg.maxDepthBounds)
  else
    true

/-- Evaluate Vulkan 1.4 Stencil Test (`(reference & compareMask) op (stored & compareMask)`). -/
def evalStencilTest (cfg : DepthStencilState) (frontFacing : Bool) (storedStencil : Nat) : Bool :=
  if cfg.stencilTestEnable then
    let st := cfg.activeStencil frontFacing
    let mask := st.compareMask % 256
    let lhs : Int := ((st.reference % 256) &&& mask : Nat)
    let rhs : Int := ((storedStencil % 256) &&& mask : Nat)
    evalCompareOp st.compareOp lhs rhs
  else
    true

/-- Evaluate Vulkan 1.4 Depth Test (`fragDepth op storedDepth`). -/
def evalDepthTest (cfg : DepthStencilState) (fragDepth storedDepth : Int) : Bool :=
  if cfg.depthTestEnable then
    evalCompareOp cfg.depthCompareOp fragDepth storedDepth
  else
    true

/-- Apply a stencil operation (if `stencilTestEnable = true`) using the active
    face's `writeMask` and `reference`. -/
def updateStencil (cfg : DepthStencilState) (frontFacing : Bool) (storedStencil : Nat)
    (which : StencilOpState → StencilOp) : Nat :=
  if cfg.stencilTestEnable then
    let st := cfg.activeStencil frontFacing
    let updated := evalStencilOp (which st) storedStencil st.reference
    applyStencilWriteMask storedStencil updated st.writeMask
  else
    storedStencil

theorem updateStencil_lt_256 (cfg : DepthStencilState) (ff : Bool) (s : Nat)
    (hs : s < 256) (which : StencilOpState → StencilOp) :
    updateStencil cfg ff s which < 256 := by
  simp only [updateStencil]
  split
  · exact applyStencilWriteMask_lt_256 _ _ _
  · exact hs

/-- Fragment shader output record (modeling color, optional `FragDepth` write,
    `OpKill` / `discard`, and optional observable SSBO/image side-effect token). -/
structure FragShaderOut where
  outColor   : Int
  outDepth   : Int
  discarded  : Bool
  sideEffect : Option Int
  deriving DecidableEq, Repr

/-- Pure mathematical model of a fragment shader function taking `(pixelColor, fragZ)`
    and producing `FragShaderOut`. -/
abbrev FragShader := Int → Int → FragShaderOut

/-- A rasterized fragment arriving at a single pixel. -/
structure Fragment where
  z           : Int
  frontFacing : Bool
  shader      : FragShader

/-- Per-pixel framebuffer + telemetry state (color, depth, 8-bit stencil,
    side-effect log, and fragment shader invocation counter). -/
structure PixelState where
  color       : Int
  depth       : Int
  stencil     : Nat
  sideEffects : List Int
  invocations : Nat
  deriving DecidableEq, Repr

/-- Observable framebuffer + side-effect projection (ignoring `invocations`,
    which Early-Z is specifically designed to reduce!). -/
structure ObservableState where
  color       : Int
  depth       : Int
  stencil     : Nat
  sideEffects : List Int
  deriving DecidableEq, Repr

def PixelState.obs (s : PixelState) : ObservableState :=
  { color := s.color, depth := s.depth, stencil := s.stencil, sideEffects := s.sideEffects }

/-- Append an optional shader side effect to the side-effect log. -/
def recordSideEffect (log : List Int) (eff : Option Int) : List Int :=
  match eff with
  | none   => log
  | some v => log ++ [v]

/-- Canonical Vulkan 1.4 **Late-Z** per-fragment pipeline (§28 Per-Fragment Operations):
    1. Execute fragment shader -> `(outColor, outDepth, discarded, sideEffect)`
    2. Record shader invocation & any side effect
    3. If `discarded`, kill fragment (no depth/stencil/color writes)
    4. Depth Bounds Test (on stored depth) -> if fail, kill fragment
    5. Stencil Test -> if fail, apply `failOp` to stencil and kill fragment
    6. Depth Test (using `outDepth`) -> if fail, apply `depthFailOp` to stencil and kill fragment
    7. Both pass -> apply `passOp` to stencil, conditionally write `outDepth`, write `outColor`. -/
def stepLateZ (cfg : DepthStencilState) (st : PixelState) (frag : Fragment) : PixelState :=
  let out := frag.shader st.color frag.z
  let st1 : PixelState :=
    { st with
      sideEffects := recordSideEffect st.sideEffects out.sideEffect
    , invocations := st.invocations + 1 }
  if out.discarded then
    st1
  else if !evalDepthBoundsTest cfg st.depth then
    st1
  else if !evalStencilTest cfg frag.frontFacing st.stencil then
    { st1 with stencil := updateStencil cfg frag.frontFacing st.stencil (·.failOp) }
  else if !evalDepthTest cfg out.outDepth st.depth then
    { st1 with stencil := updateStencil cfg frag.frontFacing st.stencil (·.depthFailOp) }
  else
    { st1 with
      color   := out.outColor
    , depth   := if cfg.depthWriteEnable then out.outDepth else st.depth
    , stencil := updateStencil cfg frag.frontFacing st.stencil (·.passOp) }

/-- Vulkan 1.4 **Early-Z** (`EarlyFragmentTests`) per-fragment pipeline:
    1. Depth Bounds Test (on stored depth) -> if fail, skip shader & kill fragment
    2. Stencil Test -> if fail, apply `failOp` to stencil, skip shader & kill fragment
    3. Depth Test (using interpolated `frag.z`) -> if fail, apply `depthFailOp` to stencil, skip shader & kill fragment
    4. All tests pass -> update stencil (`passOp`) & depth (`frag.z` if `depthWriteEnable`),
       execute fragment shader, and if not discarded write `outColor`. -/
def stepEarlyZ (cfg : DepthStencilState) (st : PixelState) (frag : Fragment) : PixelState :=
  if !evalDepthBoundsTest cfg st.depth then
    st
  else if !evalStencilTest cfg frag.frontFacing st.stencil then
    { st with stencil := updateStencil cfg frag.frontFacing st.stencil (·.failOp) }
  else if !evalDepthTest cfg frag.z st.depth then
    { st with stencil := updateStencil cfg frag.frontFacing st.stencil (·.depthFailOp) }
  else
    let out := frag.shader st.color frag.z
    let stDS : PixelState :=
      { st with
        depth       := if cfg.depthWriteEnable then frag.z else st.depth
      , stencil     := updateStencil cfg frag.frontFacing st.stencil (·.passOp)
      , sideEffects := recordSideEffect st.sideEffects out.sideEffect
      , invocations := st.invocations + 1 }
    if out.discarded then stDS
    else { stDS with color := out.outColor }

/-- Multi-fragment stream execution under Late-Z. -/
def runLateZ (cfg : DepthStencilState) (init : PixelState) (frags : List Fragment) : PixelState :=
  frags.foldl (stepLateZ cfg) init

/-- Multi-fragment stream execution under Early-Z. -/
def runEarlyZ (cfg : DepthStencilState) (init : PixelState) (frags : List Fragment) : PixelState :=
  frags.foldl (stepEarlyZ cfg) init

/-!
===============================================================================
  PART 6: EARLY-Z VS. LATE-Z SOUNDNESS, INVOCATION SAVINGS & MONOTONICITY
===============================================================================
-/

/-- Exact Vulkan 1.4 / SPIR-V Early-Z eligibility contract for a fragment shader:
    1. `noDiscard`: shader never executes `OpKill` / `discard`.
    2. `noDepthReplace`: shader does not write `FragDepth` (`outDepth = fragZ`).
    3. `noSideEffects`: shader has no observable SSBO/image/atomic side effects. -/
structure EarlyZEligible (shader : FragShader) : Prop where
  noDiscard      : ∀ c z, (shader c z).discarded = false
  noDepthReplace : ∀ c z, (shader c z).outDepth = z
  noSideEffects  : ∀ c z, (shader c z).sideEffect = none

/-- Stream-level eligibility: every fragment in the stream has an Early-Z-eligible shader. -/
def AllEarlyZEligible (frags : List Fragment) : Prop :=
  ∀ f ∈ frags, EarlyZEligible f.shader

/-- MASTER EARLY-Z SOUNDNESS THEOREM 1 (Single-Fragment Exact Observable Equivalence):
    For ANY Vulkan 1.4 `DepthStencilState` (any combination of all 8 `CompareOp`s,
    all 8 `StencilOp`s, front/back face states, compare/write masks, depth bounds,
    depth write enable, stencil test enable) and ANY `EarlyZEligible` fragment:
    `stepEarlyZ` and `stepLateZ` produce the EXACT SAME observable state
    `(color, depth, stencil, sideEffects)`. -/
theorem earlyZ_eq_lateZ_pixel (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (helig : EarlyZEligible frag.shader) :
    (stepEarlyZ cfg st frag).obs = (stepLateZ cfg st frag).obs := by
  have hdisc := helig.noDiscard st.color frag.z
  have hdep  := helig.noDepthReplace st.color frag.z
  have heff  := helig.noSideEffects st.color frag.z
  simp only [stepEarlyZ, stepLateZ, PixelState.obs, hdisc, hdep, heff,
             recordSideEffect, Bool.false_eq_true, ↓reduceIte]
  by_cases hdb : evalDepthBoundsTest cfg st.depth = true
  · simp only [hdb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hst : evalStencilTest cfg frag.frontFacing st.stencil = true
    · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hdt : evalDepthTest cfg frag.z st.depth = true
      · simp [hdt]
      · simp [hdt]
    · simp [hst]
  · simp [hdb]

/-- Congruence: `stepLateZ` depends only on the observable projection of `PixelState`
    (never on the `invocations` counter). -/
theorem stepLateZ_obs_congr (cfg : DepthStencilState) (s1 s2 : PixelState) (frag : Fragment)
    (hobs : s1.obs = s2.obs) :
    (stepLateZ cfg s1 frag).obs = (stepLateZ cfg s2 frag).obs := by
  cases s1; cases s2
  simp only [PixelState.obs, ObservableState.mk.injEq] at hobs
  rcases hobs with ⟨rfl, rfl, rfl, rfl⟩
  simp only [stepLateZ, PixelState.obs]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- Congruence: `stepEarlyZ` depends only on the observable projection of `PixelState`. -/
theorem stepEarlyZ_obs_congr (cfg : DepthStencilState) (s1 s2 : PixelState) (frag : Fragment)
    (hobs : s1.obs = s2.obs) :
    (stepEarlyZ cfg s1 frag).obs = (stepEarlyZ cfg s2 frag).obs := by
  cases s1; cases s2
  simp only [PixelState.obs, ObservableState.mk.injEq] at hobs
  rcases hobs with ⟨rfl, rfl, rfl, rfl⟩
  simp only [stepEarlyZ, PixelState.obs]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- MASTER EARLY-Z SOUNDNESS THEOREM 2 (Arbitrary Fragment-Stream Equivalence):
    Across any sequence of Early-Z-eligible fragments (multi-pass draws, stencil
    shadow volumes, overlapping meshes), Early-Z and Late-Z produce the EXACT
    same final `(color, depth, stencil, sideEffects)` state. -/
theorem earlyZ_eq_lateZ_stream (cfg : DepthStencilState) (frags : List Fragment)
    (helig : AllEarlyZEligible frags) :
    ∀ s1 s2 : PixelState, s1.obs = s2.obs →
      (runEarlyZ cfg s1 frags).obs = (runLateZ cfg s2 frags).obs := by
  induction frags with
  | nil =>
    intro s1 s2 hobs
    exact hobs
  | cons f fs ih =>
    intro s1 s2 hobs
    have hf : EarlyZEligible f.shader := helig f (List.mem_cons_self ..)
    have hfs : AllEarlyZEligible fs := fun g hg => helig g (List.mem_cons_of_mem f hg)
    simp only [runEarlyZ, runLateZ, List.foldl_cons]
    apply ih hfs
    have h1 := earlyZ_eq_lateZ_pixel cfg s1 f hf
    have h2 := stepLateZ_obs_congr cfg s1 s2 f hobs
    exact h1.trans h2

/-- Corollary for identical initial pixel states. -/
theorem earlyZ_eq_lateZ_stream_same_init (cfg : DepthStencilState) (init : PixelState)
    (frags : List Fragment) (helig : AllEarlyZEligible frags) :
    (runEarlyZ cfg init frags).obs = (runLateZ cfg init frags).obs :=
  earlyZ_eq_lateZ_stream cfg frags helig init init rfl

/-! ### Fragment Shader Invocation Savings Under Early-Z -/

/-- Single-fragment Late-Z invocation count: Late-Z ALWAYS adds exactly `1`. -/
theorem stepLateZ_invocations_eq (cfg : DepthStencilState) (st : PixelState) (frag : Fragment) :
    (stepLateZ cfg st frag).invocations = st.invocations + 1 := by
  simp only [stepLateZ]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- Helper: `stepEarlyZ` adds at most `1` to `invocations`. -/
theorem stepEarlyZ_invocations_le_succ (cfg : DepthStencilState) (st : PixelState) (frag : Fragment) :
    (stepEarlyZ cfg st frag).invocations ≤ st.invocations + 1 := by
  simp only [stepEarlyZ]
  split
  · omega
  · split
    · dsimp; omega
    · split
      · dsimp; omega
      · split <;> dsimp <;> omega

/-- Single-fragment invocation bound: Early-Z invokes the fragment shader at most
    once (0 times if rejected, 1 time if accepted), whereas Late-Z ALWAYS invokes
    it once. -/
theorem earlyZ_invocations_le_lateZ_step (cfg : DepthStencilState) (st : PixelState) (frag : Fragment) :
    (stepEarlyZ cfg st frag).invocations ≤ (stepLateZ cfg st frag).invocations := by
  rw [stepLateZ_invocations_eq]
  exact stepEarlyZ_invocations_le_succ cfg st frag

/-- Exact Late-Z invocation count: Late-Z executes the fragment shader on EVERY
    fragment in the stream (`init.invocations + frags.length`). -/
theorem lateZ_invocations_exact (cfg : DepthStencilState) (frags : List Fragment) :
    ∀ init : PixelState, (runLateZ cfg init frags).invocations = init.invocations + frags.length := by
  induction frags with
  | nil => intro init; simp [runLateZ]
  | cons f fs ih =>
    intro init
    change (runLateZ cfg (stepLateZ cfg init f) fs).invocations = init.invocations + (fs.length + 1)
    rw [ih, stepLateZ_invocations_eq]
    omega

/-- Stream-level Early-Z invocation bound: across any fragment stream, Early-Z
    executes `≤` as many shader invocations as Late-Z. -/
theorem earlyZ_invocations_le_lateZ_stream (cfg : DepthStencilState) (frags : List Fragment) :
    ∀ init : PixelState,
      (runEarlyZ cfg init frags).invocations ≤ (runLateZ cfg init frags).invocations := by
  induction frags with
  | nil => intro init; simp [runEarlyZ, runLateZ]
  | cons f fs ih =>
    intro init
    rw [lateZ_invocations_exact]
    change (runEarlyZ cfg (stepEarlyZ cfg init f) fs).invocations ≤ init.invocations + (fs.length + 1)
    have h1 := ih (stepEarlyZ cfg init f)
    rw [lateZ_invocations_exact] at h1
    have h2 := stepEarlyZ_invocations_le_succ cfg init f
    omega

/-- Strict Invocation Savings: whenever a fragment fails depth-bounds, stencil,
    or depth test, Early-Z executes 0 shader invocations on that step (strictly
    fewer than Late-Z's 1 invocation). -/
theorem earlyZ_zero_invocations_on_reject (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (hrej : evalDepthBoundsTest cfg st.depth = false ∨
            evalStencilTest cfg frag.frontFacing st.stencil = false ∨
            evalDepthTest cfg frag.z st.depth = false) :
    (stepEarlyZ cfg st frag).invocations = st.invocations := by
  simp only [stepEarlyZ]
  rcases hrej with hdb | hst | hdt
  · simp [hdb]
  · by_cases hdb : evalDepthBoundsTest cfg st.depth = true
    · simp [hdb, hst]
    · simp [hdb]
  · by_cases hdb : evalDepthBoundsTest cfg st.depth = true
    · by_cases hst : evalStencilTest cfg frag.frontFacing st.stencil = true
      · simp [hdb, hst, hdt]
      · simp [hdb, hst]
    · simp [hdb]

/-! ### Stencil 8-Bit Invariant & Depth-Buffer Monotonicity -/

/-- `stepLateZ` preserves the 8-bit stencil invariant `stencil < 256`. -/
theorem stepLateZ_stencil_lt_256 (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (hs : st.stencil < 256) :
    (stepLateZ cfg st frag).stencil < 256 := by
  simp only [stepLateZ]
  split
  · exact hs
  · split
    · exact hs
    · split
      · exact updateStencil_lt_256 cfg frag.frontFacing st.stencil hs (·.failOp)
      · split
        · exact updateStencil_lt_256 cfg frag.frontFacing st.stencil hs (·.depthFailOp)
        · exact updateStencil_lt_256 cfg frag.frontFacing st.stencil hs (·.passOp)

/-- `stepEarlyZ` preserves the 8-bit stencil invariant `stencil < 256`. -/
theorem stepEarlyZ_stencil_lt_256 (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (hs : st.stencil < 256) :
    (stepEarlyZ cfg st frag).stencil < 256 := by
  simp only [stepEarlyZ]
  split
  · exact hs
  · split
    · exact updateStencil_lt_256 cfg frag.frontFacing st.stencil hs (·.failOp)
    · split
      · exact updateStencil_lt_256 cfg frag.frontFacing st.stencil hs (·.depthFailOp)
      · split
        · exact updateStencil_lt_256 cfg frag.frontFacing st.stencil hs (·.passOp)
        · exact updateStencil_lt_256 cfg frag.frontFacing st.stencil hs (·.passOp)

/-- When `depthWriteEnable = false`, `stepEarlyZ` never modifies the depth buffer. -/
theorem stepEarlyZ_depth_write_disabled (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (hno : cfg.depthWriteEnable = false) :
    (stepEarlyZ cfg st frag).depth = st.depth := by
  simp only [stepEarlyZ, hno, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- When `stencilTestEnable = false`, `stepEarlyZ` never modifies the stencil buffer. -/
theorem stepEarlyZ_stencil_disabled (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (hno : cfg.stencilTestEnable = false) :
    (stepEarlyZ cfg st frag).stencil = st.stencil := by
  simp only [stepEarlyZ, updateStencil, hno, Bool.false_eq_true, ↓reduceIte]
  split
  · rfl
  · split
    · rfl
    · split
      · rfl
      · split <;> rfl

/-- When the active stencil face has `writeMask = 0` and `st.stencil < 256`,
    `stepEarlyZ` preserves the stencil buffer identically. -/
theorem stepEarlyZ_stencil_writeMask_zero (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (hs : st.stencil < 256)
    (hm : (cfg.activeStencil frag.frontFacing).writeMask = 0) :
    (stepEarlyZ cfg st frag).stencil = st.stencil := by
  have hupd : ∀ w, updateStencil cfg frag.frontFacing st.stencil w = st.stencil := by
    intro w
    simp only [updateStencil, hm]
    split
    · exact applyStencilWriteMask_zero st.stencil _ hs
    · rfl
  simp only [stepEarlyZ]
  split
  · rfl
  · split
    · exact hupd _
    · split
      · exact hupd _
      · split <;> exact hupd _

/-- When the active stencil face has all three ops (`failOp`, `depthFailOp`, `passOp`)
    equal to `.keep` and `st.stencil < 256`, `stepEarlyZ` preserves the stencil buffer. -/
theorem stepEarlyZ_stencil_all_keep (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (hs : st.stencil < 256)
    (hf : (cfg.activeStencil frag.frontFacing).failOp = .keep)
    (hd : (cfg.activeStencil frag.frontFacing).depthFailOp = .keep)
    (hp : (cfg.activeStencil frag.frontFacing).passOp = .keep) :
    (stepEarlyZ cfg st frag).stencil = st.stencil := by
  have hkeep : ∀ w : StencilOpState → StencilOp,
      w (cfg.activeStencil frag.frontFacing) = .keep →
      updateStencil cfg frag.frontFacing st.stencil w = st.stencil := by
    intro w hw
    simp only [updateStencil]
    split
    · rw [hw]
      simp only [evalStencilOp, Nat.mod_eq_of_lt hs]
      exact applyStencilWriteMask_self st.stencil _ hs
    · rfl
  simp only [stepEarlyZ]
  split
  · rfl
  · split
    · exact hkeep _ hf
    · split
      · exact hkeep _ hd
      · split <;> exact hkeep _ hp

/-- Standard-Z Depth Monotonicity (`less` or `lessOrEqual`):
    Under `depthTestEnable = true` and `depthCompareOp ∈ {.less, .lessOrEqual}`,
    every `stepEarlyZ` step is monotonically non-increasing in depth (`newDepth ≤ oldDepth`). -/
theorem stepEarlyZ_depth_monotone_stdZ (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (hen : cfg.depthTestEnable = true)
    (hop : cfg.depthCompareOp = .less ∨ cfg.depthCompareOp = .lessOrEqual) :
    (stepEarlyZ cfg st frag).depth ≤ st.depth := by
  simp only [stepEarlyZ]
  by_cases hdb : evalDepthBoundsTest cfg st.depth = true
  · simp only [hdb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hst : evalStencilTest cfg frag.frontFacing st.stencil = true
    · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hdt : evalDepthTest cfg frag.z st.depth = true
      · simp only [hdt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hle : frag.z ≤ st.depth := by
          simp only [evalDepthTest, hen, ↓reduceIte] at hdt
          rcases hop with h | h <;> rw [h] at hdt <;> simp only [evalCompareOp, decide_eq_true_eq] at hdt <;> omega
        split <;> dsimp <;> split <;> omega
      · simp [hdt]
    · simp [hst]
  · simp [hdb]

/-- Stream-level Standard-Z Depth Monotonicity across any fragment stream. -/
theorem runEarlyZ_depth_monotone_stdZ (cfg : DepthStencilState) (frags : List Fragment)
    (hen : cfg.depthTestEnable = true)
    (hop : cfg.depthCompareOp = .less ∨ cfg.depthCompareOp = .lessOrEqual) :
    ∀ init : PixelState, (runEarlyZ cfg init frags).depth ≤ init.depth := by
  induction frags with
  | nil => intro init; simp [runEarlyZ]
  | cons f fs ih =>
    intro init
    change (runEarlyZ cfg (stepEarlyZ cfg init f) fs).depth ≤ init.depth
    have h1 := ih (stepEarlyZ cfg init f)
    have h2 := stepEarlyZ_depth_monotone_stdZ cfg init f hen hop
    omega

/-- Reverse-Z Depth Monotonicity (`greater` or `greaterOrEqual`, standard in modern Vulkan):
    Under `depthTestEnable = true` and `depthCompareOp ∈ {.greater, .greaterOrEqual}`,
    every `stepEarlyZ` step is monotonically non-decreasing in depth (`oldDepth ≤ newDepth`). -/
theorem stepEarlyZ_depth_monotone_revZ (cfg : DepthStencilState) (st : PixelState) (frag : Fragment)
    (hen : cfg.depthTestEnable = true)
    (hop : cfg.depthCompareOp = .greater ∨ cfg.depthCompareOp = .greaterOrEqual) :
    st.depth ≤ (stepEarlyZ cfg st frag).depth := by
  simp only [stepEarlyZ]
  by_cases hdb : evalDepthBoundsTest cfg st.depth = true
  · simp only [hdb, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
    by_cases hst : evalStencilTest cfg frag.frontFacing st.stencil = true
    · simp only [hst, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
      by_cases hdt : evalDepthTest cfg frag.z st.depth = true
      · simp only [hdt, Bool.not_true, Bool.false_eq_true, ↓reduceIte]
        have hge : st.depth ≤ frag.z := by
          simp only [evalDepthTest, hen, ↓reduceIte] at hdt
          rcases hop with h | h <;> rw [h] at hdt <;> simp only [evalCompareOp, decide_eq_true_eq] at hdt <;> omega
        split <;> dsimp <;> split <;> omega
      · simp [hdt]
    · simp [hst]
  · simp [hdb]

/-- Stream-level Reverse-Z Depth Monotonicity across any fragment stream. -/
theorem runEarlyZ_depth_monotone_revZ (cfg : DepthStencilState) (frags : List Fragment)
    (hen : cfg.depthTestEnable = true)
    (hop : cfg.depthCompareOp = .greater ∨ cfg.depthCompareOp = .greaterOrEqual) :
    ∀ init : PixelState, init.depth ≤ (runEarlyZ cfg init frags).depth := by
  induction frags with
  | nil => intro init; simp [runEarlyZ]
  | cons f fs ih =>
    intro init
    change init.depth ≤ (runEarlyZ cfg (stepEarlyZ cfg init f) fs).depth
    have h1 := ih (stepEarlyZ cfg init f)
    have h2 := stepEarlyZ_depth_monotone_revZ cfg init f hen hop
    omega


/-!
===============================================================================
  PART 7: HIERARCHICAL-Z (Hi-Z) CONSERVATIVE TILE OCCLUSION SOUNDNESS
===============================================================================
-/

/-- 2D framebuffer mapping integer pixel coordinates `(px, py)` to `PixelState`. -/
abbrev TileBuf := Int → Int → PixelState

/-- Conservative Hi-Z upper bound for Standard-Z (`less` / `lessOrEqual`):
    every pixel `(px, py)` in tile `[px0, px1] × [py0, py1]` has stored depth `≤ hizMax`. -/
def TileHiZUpperBound (buf : TileBuf) (px0 px1 py0 py1 hizMax : Int) : Prop :=
  ∀ px py, px0 ≤ px → px ≤ px1 → py0 ≤ py → py ≤ py1 → (buf px py).depth ≤ hizMax

/-- Conservative Hi-Z lower bound for Reverse-Z (`greater` / `greaterOrEqual`):
    every pixel `(px, py)` in tile `[px0, px1] × [py0, py1]` has stored depth `≥ hizMin`. -/
def TileHiZLowerBound (buf : TileBuf) (px0 px1 py0 py1 hizMin : Int) : Prop :=
  ∀ px py, px0 ≤ px → px ≤ px1 → py0 ≤ py → py ≤ py1 → hizMin ≤ (buf px py).depth

/-- Predicate: fragment depth `fz` is guaranteed to fail the Standard-Z depth test
    against any stored depth `≤ hizMax`. -/
def hiZRejectsStdZ (op : CompareOp) (fz hizMax : Int) : Prop :=
  (op = .less ∧ hizMax ≤ fz) ∨ (op = .lessOrEqual ∧ hizMax < fz)

/-- Predicate: fragment depth `fz` is guaranteed to fail the Reverse-Z depth test
    against any stored depth `≥ hizMin`. -/
def hiZRejectsRevZ (op : CompareOp) (fz hizMin : Int) : Prop :=
  (op = .greater ∧ fz ≤ hizMin) ∨ (op = .greaterOrEqual ∧ fz < hizMin)

/-- Lemma: if `hiZRejectsStdZ` holds and `storedDepth ≤ hizMax`, then
    `evalDepthTest` is guaranteed to return `false`. -/
theorem evalDepthTest_false_of_hiZStdZ (cfg : DepthStencilState)
    (hen : cfg.depthTestEnable = true)
    (fz storedDepth hizMax : Int)
    (hbound : storedDepth ≤ hizMax)
    (hrej : hiZRejectsStdZ cfg.depthCompareOp fz hizMax) :
    evalDepthTest cfg fz storedDepth = false := by
  simp only [evalDepthTest, hen, ↓reduceIte]
  rcases hrej with ⟨hop, hle⟩ | ⟨hop, hlt⟩
  · rw [hop]; simp only [evalCompareOp, decide_eq_false_iff_not]; omega
  · rw [hop]; simp only [evalCompareOp, decide_eq_false_iff_not]; omega

/-- Lemma: if `hiZRejectsRevZ` holds and `hizMin ≤ storedDepth`, then
    `evalDepthTest` is guaranteed to return `false`. -/
theorem evalDepthTest_false_of_hiZRevZ (cfg : DepthStencilState)
    (hen : cfg.depthTestEnable = true)
    (fz storedDepth hizMin : Int)
    (hbound : hizMin ≤ storedDepth)
    (hrej : hiZRejectsRevZ cfg.depthCompareOp fz hizMin) :
    evalDepthTest cfg fz storedDepth = false := by
  simp only [evalDepthTest, hen, ↓reduceIte]
  rcases hrej with ⟨hop, hle⟩ | ⟨hop, hlt⟩
  · rw [hop]; simp only [evalCompareOp, decide_eq_false_iff_not]; omega
  · rw [hop]; simp only [evalCompareOp, decide_eq_false_iff_not]; omega

/-- MASTER Hi-Z OCCLUSION SOUNDNESS THEOREM (Standard-Z):
    When `depthTestEnable = true`, `stencilTestEnable = false` (so `depthFailOp`
    cannot mutate stencil), `TileHiZUpperBound` holds across the tile, and
    `hiZRejectsStdZ` holds for `frag.z`, then `stepEarlyZ` is an exact no-op
    at EVERY pixel `(px, py)` in the tile! Skipping the entire tile produces the
    exact same framebuffer state as rasterizing it. -/
theorem hiz_stdZ_reject_tile_noop (cfg : DepthStencilState) (buf : TileBuf)
    (px0 px1 py0 py1 hizMax : Int) (frag : Fragment)
    (hden : cfg.depthTestEnable = true)
    (hsten : cfg.stencilTestEnable = false)
    (hbound : TileHiZUpperBound buf px0 px1 py0 py1 hizMax)
    (hrej : hiZRejectsStdZ cfg.depthCompareOp frag.z hizMax) :
    ∀ px py, px0 ≤ px → px ≤ px1 → py0 ≤ py → py ≤ py1 →
      stepEarlyZ cfg (buf px py) frag = buf px py := by
  intro px py hx0 hx1 hy0 hy1
  have hdt := evalDepthTest_false_of_hiZStdZ cfg hden frag.z (buf px py).depth hizMax
    (hbound px py hx0 hx1 hy0 hy1) hrej
  simp only [stepEarlyZ, evalStencilTest, updateStencil, hsten, hdt,
             Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- MASTER Hi-Z OCCLUSION SOUNDNESS THEOREM (Reverse-Z):
    Dual theorem for Reverse-Z (`greater` / `greaterOrEqual`) with `TileHiZLowerBound`. -/
theorem hiz_revZ_reject_tile_noop (cfg : DepthStencilState) (buf : TileBuf)
    (px0 px1 py0 py1 hizMin : Int) (frag : Fragment)
    (hden : cfg.depthTestEnable = true)
    (hsten : cfg.stencilTestEnable = false)
    (hbound : TileHiZLowerBound buf px0 px1 py0 py1 hizMin)
    (hrej : hiZRejectsRevZ cfg.depthCompareOp frag.z hizMin) :
    ∀ px py, px0 ≤ px → px ≤ px1 → py0 ≤ py → py ≤ py1 →
      stepEarlyZ cfg (buf px py) frag = buf px py := by
  intro px py hx0 hx1 hy0 hy1
  have hdt := evalDepthTest_false_of_hiZRevZ cfg hden frag.z (buf px py).depth hizMin
    (hbound px py hx0 hx1 hy0 hy1) hrej
  simp only [stepEarlyZ, evalStencilTest, updateStencil, hsten, hdt,
             Bool.not_true, Bool.not_false, Bool.false_eq_true, ↓reduceIte]
  split <;> rfl

/-- End-to-End Hi-Z vs. Late-Z Soundness (Standard-Z):
    For any `EarlyZEligible` shader, skipping a Hi-Z-rejected tile produces the
    EXACT same observable state `(color, depth, stencil, sideEffects)` at every
    pixel as executing the full Vulkan 1.4 Late-Z pipeline! -/
theorem hiz_stdZ_reject_eq_lateZ (cfg : DepthStencilState) (buf : TileBuf)
    (px0 px1 py0 py1 hizMax : Int) (frag : Fragment)
    (hden : cfg.depthTestEnable = true)
    (hsten : cfg.stencilTestEnable = false)
    (hbound : TileHiZUpperBound buf px0 px1 py0 py1 hizMax)
    (hrej : hiZRejectsStdZ cfg.depthCompareOp frag.z hizMax)
    (helig : EarlyZEligible frag.shader) :
    ∀ px py, px0 ≤ px → px ≤ px1 → py0 ≤ py → py ≤ py1 →
      (buf px py).obs = (stepLateZ cfg (buf px py) frag).obs := by
  intro px py hx0 hx1 hy0 hy1
  have hnoop := hiz_stdZ_reject_tile_noop cfg buf px0 px1 py0 py1 hizMax frag
    hden hsten hbound hrej px py hx0 hx1 hy0 hy1
  have heq := earlyZ_eq_lateZ_pixel cfg (buf px py) frag helig
  rw [hnoop] at heq
  exact heq

/-- Hi-Z Upper-Bound Preservation Under Standard-Z:
    Rasterizing any fragment at `(qx, qy)` under Standard-Z (`less` / `lessOrEqual`)
    NEVER invalidates an existing conservative `TileHiZUpperBound`. -/
theorem hiz_upper_bound_preserved_stdZ (cfg : DepthStencilState) (buf : TileBuf)
    (px0 px1 py0 py1 hizMax qx qy : Int) (frag : Fragment)
    (hden : cfg.depthTestEnable = true)
    (hop : cfg.depthCompareOp = .less ∨ cfg.depthCompareOp = .lessOrEqual)
    (hbound : TileHiZUpperBound buf px0 px1 py0 py1 hizMax) :
    TileHiZUpperBound
      (fun px py => if px = qx ∧ py = qy then stepEarlyZ cfg (buf px py) frag else buf px py)
      px0 px1 py0 py1 hizMax := by
  intro px py hx0 hx1 hy0 hy1
  have hcur := hbound px py hx0 hx1 hy0 hy1
  dsimp only
  split
  · have hmono := stepEarlyZ_depth_monotone_stdZ cfg (buf px py) frag hden hop
    omega
  · exact hcur

/-- Hi-Z Lower-Bound Preservation Under Reverse-Z:
    Rasterizing any fragment at `(qx, qy)` under Reverse-Z (`greater` / `greaterOrEqual`)
    NEVER invalidates an existing conservative `TileHiZLowerBound`. -/
theorem hiz_lower_bound_preserved_revZ (cfg : DepthStencilState) (buf : TileBuf)
    (px0 px1 py0 py1 hizMin qx qy : Int) (frag : Fragment)
    (hden : cfg.depthTestEnable = true)
    (hop : cfg.depthCompareOp = .greater ∨ cfg.depthCompareOp = .greaterOrEqual)
    (hbound : TileHiZLowerBound buf px0 px1 py0 py1 hizMin) :
    TileHiZLowerBound
      (fun px py => if px = qx ∧ py = qy then stepEarlyZ cfg (buf px py) frag else buf px py)
      px0 px1 py0 py1 hizMin := by
  intro px py hx0 hx1 hy0 hy1
  have hcur := hbound px py hx0 hx1 hy0 hy1
  dsimp only
  split
  · have hmono := stepEarlyZ_depth_monotone_revZ cfg (buf px py) frag hden hop
    omega
  · exact hcur

/-!
===============================================================================
  PART 8: CONSTRUCTIVE NEGATIVE-CONTROL COUNTEREXAMPLES
          (PROVING EVERY HYPOTHESIS IN PARTS 2–7 IS TIGHT)
===============================================================================
-/

/-- Naive coverage WITHOUT top-left bias (uses `≥ 0` on all three edges). -/
def coversNaiveGe (t : SubTri) (p : SubPt) : Bool :=
  decide (area2 t > 0) &&
  decide (edgeFn t.v1 t.v2 p ≥ 0) &&
  decide (edgeFn t.v2 t.v0 p ≥ 0) &&
  decide (edgeFn t.v0 t.v1 p ≥ 0)

/-- Naive coverage using strict `> 0` on all three edges. -/
def coversNaiveGt (t : SubTri) (p : SubPt) : Bool :=
  decide (area2 t > 0) &&
  decide (edgeFn t.v1 t.v2 p > 0) &&
  decide (edgeFn t.v2 t.v0 p > 0) &&
  decide (edgeFn t.v0 t.v1 p > 0)

/-- Concrete 4×4 pixel quad in 28.4 subpixel coordinates `(0,0) -> (64,0) -> (64,64) -> (0,64)`
    split along diagonal `(0,0) <-> (64,64)`. -/
def cexQuadV0 : SubPt := { sx := 0,  sy := 0  }
def cexQuadV1 : SubPt := { sx := 64, sy := 0  }
def cexQuadV2 : SubPt := { sx := 64, sy := 64 }
def cexQuadV3 : SubPt := { sx := 0,  sy := 64 }

-- Note: in Y-down coordinates with `edgeFn (a,b,p) = (p.sx - a.sx)*(b.sy - a.sy) - (p.sy - a.sy)*(b.sx - a.sx)`:
-- `edgeFn (0,0) (0,64) (64,64) = 64 * 64 - 64 * 0 = 4096 > 0` (CCW in Y-down = positive `area2`).
def cexTriA : SubTri := { v0 := cexQuadV0, v1 := cexQuadV3, v2 := cexQuadV2 }
def cexTriB : SubTri := { v0 := cexQuadV0, v1 := cexQuadV2, v2 := cexQuadV1 }

/-- COUNTEREXAMPLE 1 (No Top-Left Bias -> Double-Hit on Shared Diagonal):
    At pixel center `(1, 1) = (24, 24)` lying directly on the shared diagonal
    `(0,0) <-> (64,64)`, `coversNaiveGe` marks BOTH `cexTriA` and `cexTriB` as
    covering `(24, 24)` (causing alpha-blending seams and double-shading). -/
theorem cex_no_bias_double_hit :
    coversNaiveGe cexTriA (pixelCenter 1 1) = true ∧
    coversNaiveGe cexTriB (pixelCenter 1 1) = true := by
  decide

/-- COUNTEREXAMPLE 2 (Strict `> 0` -> Crack on Shared Diagonal):
    At the exact same diagonal pixel center `(1, 1) = (24, 24)`, `coversNaiveGt`
    marks NEITHER `cexTriA` nor `cexTriB` as covering `(24, 24)` (visible crack!). -/
theorem cex_strict_ineq_crack :
    coversNaiveGt cexTriA (pixelCenter 1 1) = false ∧
    coversNaiveGt cexTriB (pixelCenter 1 1) = false := by
  decide

/-- Default no-op `StencilOpState` for counterexample construction. -/
def keepStencilState : StencilOpState :=
  { failOp      := .keep
  , passOp      := .keep
  , depthFailOp := .keep
  , compareOp   := .always
  , compareMask := 255
  , writeMask   := 255
  , reference   := 1 }

/-- Standard-Z depth-enabled, stencil-disabled configuration. -/
def stdZConfig : DepthStencilState :=
  { depthTestEnable       := true
  , depthWriteEnable      := true
  , depthCompareOp        := .less
  , depthBoundsTestEnable := false
  , minDepthBounds        := 0
  , maxDepthBounds        := 1000
  , stencilTestEnable     := false
  , front                 := keepStencilState
  , back                  := keepStencilState }

def initPixel100 : PixelState :=
  { color := 0, depth := 100, stencil := 0, sideEffects := [], invocations := 0 }

/-- COUNTEREXAMPLE 3 (Fragment `discard` Breaks Early-Z):
    A shader that executes `discard = true` leaves depth at `100` under Late-Z,
    but Early-Z already wrote `depth = 50` before running the shader! -/
theorem cex_discard_breaks_earlyZ :
    let frag : Fragment :=
      { z := 50, frontFacing := true
      , shader := fun _ z => { outColor := 999, outDepth := z, discarded := true, sideEffect := none } }
    (stepEarlyZ stdZConfig initPixel100 frag).depth = 50 ∧
    (stepLateZ  stdZConfig initPixel100 frag).depth = 100 ∧
    (stepEarlyZ stdZConfig initPixel100 frag).obs ≠ (stepLateZ stdZConfig initPixel100 frag).obs := by
  decide

/-- COUNTEREXAMPLE 4 (Shader `FragDepth` Replacement Breaks Early-Z):
    Interpolated `frag.z = 50 < 100` passes Early-Z (writing color `777` and
    depth `50`), whereas the shader writes `outDepth = 200 ≥ 100` which FAILS
    Late-Z (leaving color `0` and depth `100`)! -/
theorem cex_fragDepth_breaks_earlyZ :
    let frag : Fragment :=
      { z := 50, frontFacing := true
      , shader := fun _ _ => { outColor := 777, outDepth := 200, discarded := false, sideEffect := none } }
    (stepEarlyZ stdZConfig initPixel100 frag).color = 777 ∧
    (stepLateZ  stdZConfig initPixel100 frag).color = 0 ∧
    (stepEarlyZ stdZConfig initPixel100 frag).obs ≠ (stepLateZ stdZConfig initPixel100 frag).obs := by
  decide

/-- COUNTEREXAMPLE 5 (Shader Side Effects Break Early-Z):
    A fragment at `z = 150 ≥ 100` fails the depth test, so Early-Z skips the
    shader (`sideEffects = []`), whereas Late-Z runs the shader first and
    records its SSBO/atomic side effect (`sideEffects = [42]`)! -/
theorem cex_sideEffect_breaks_earlyZ :
    let frag : Fragment :=
      { z := 150, frontFacing := true
      , shader := fun _ z => { outColor := 555, outDepth := z, discarded := false, sideEffect := some 42 } }
    (stepEarlyZ stdZConfig initPixel100 frag).sideEffects = [] ∧
    (stepLateZ  stdZConfig initPixel100 frag).sideEffects = [42] ∧
    (stepEarlyZ stdZConfig initPixel100 frag).obs ≠ (stepLateZ stdZConfig initPixel100 frag).obs := by
  decide

/-- COUNTEREXAMPLE 6 (Hi-Z Rejection Is Unsound When Stencil `depthFailOp ≠ keep`):
    Even though `frag.z = 150 > hizMax = 100` guarantees depth-test failure,
    with `stencilTestEnable = true` and `depthFailOp = .incrementAndClamp`,
    `stepEarlyZ` MUST increment stencil from `0` to `1` — skipping the tile
    via Hi-Z would leave stencil at `0` (unsound!). -/
theorem cex_hiz_unsound_with_stencil_depthFailOp :
    let stOp : StencilOpState :=
      { failOp := .keep, passOp := .keep, depthFailOp := .incrementAndClamp
      , compareOp := .always, compareMask := 255, writeMask := 255, reference := 0 }
    let cfg : DepthStencilState :=
      { stdZConfig with stencilTestEnable := true, front := stOp, back := stOp }
    let frag : Fragment :=
      { z := 150, frontFacing := true
      , shader := fun _ z => { outColor := 1, outDepth := z, discarded := false, sideEffect := none } }
    (stepEarlyZ cfg initPixel100 frag).stencil = 1 ∧
    (stepEarlyZ cfg initPixel100 frag).obs ≠ initPixel100.obs := by
  decide

/-- COUNTEREXAMPLE 7 (Degenerate Zero-Area Collinear Triangle):
    Collinear vertices `(0,0), (32,32), (64,64)` have `area2 = 0`, are culled
    by `setupNormalize` under every `CullMode`, and cover no sample points. -/
theorem cex_degenerate_zero_area :
    let deg : SubTri := { v0 := { sx := 0, sy := 0 }, v1 := { sx := 32, sy := 32 }, v2 := { sx := 64, sy := 64 } }
    area2 deg = 0 ∧
    setupNormalize .cullNone deg = none ∧
    setupNormalize .cullBack deg = none ∧
    setupNormalize .cullFront deg = none ∧
    coversBool deg (pixelCenter 1 1) = false := by
  decide

/-- COUNTEREXAMPLE 8 (Back-Facing Winding Requires `setupNormalize` Flip):
    `cexTriA.flip` has negative `area2 = -4096` and fails `coversBool` directly,
    while `setupNormalize .cullNone cexTriA.flip` recovers `some cexTriA` with
    positive area and covers pixel `(1, 2)`. -/
theorem cex_negative_winding_needs_flip :
    area2 cexTriA.flip = -4096 ∧
    coversBool cexTriA.flip (pixelCenter 1 2) = false ∧
    setupNormalize .cullNone cexTriA.flip = some cexTriA ∧
    coversBool cexTriA (pixelCenter 1 2) = true := by
  decide

/-!
===============================================================================
  PART 9: CONCRETE EXECUTABLE END-TO-END WITNESSES & KERNEL DEPENDENCY AUDITS
===============================================================================
-/

/-- Concrete verified `ConvexQuad` for our 4×4 pixel quad `(0,0) -> (0,64) -> (64,64) -> (64,0)`. -/
def witnessQuad : ConvexQuad :=
  { v0 := cexQuadV0
  , v1 := cexQuadV3
  , v2 := cexQuadV2
  , v3 := cexQuadV1
  , posA := by decide
  , posB := by decide }

/-- Concrete Watertightness Witness: at EVERY pixel center `(0,0), (1,1), (2,2), (3,3)`
    along the shared diagonal of `witnessQuad`, the coverage count across
    `[witnessQuad.triA, witnessQuad.triB]` is identically `1` (zero cracks,
    zero double-hits), and `triB` owns the diagonal because `(0,0) -> (64,64)`
    has `b.sy > a.sy` (a left edge in Y-down coordinates!). -/
theorem witness_quad_diagonal_watertight :
    coverageCount [witnessQuad.triA, witnessQuad.triB] (pixelCenter 0 0) = 1 ∧
    coverageCount [witnessQuad.triA, witnessQuad.triB] (pixelCenter 1 1) = 1 ∧
    coverageCount [witnessQuad.triA, witnessQuad.triB] (pixelCenter 2 2) = 1 ∧
    coverageCount [witnessQuad.triA, witnessQuad.triB] (pixelCenter 3 3) = 1 ∧
    coversBool witnessQuad.triA (pixelCenter 1 1) = false ∧
    coversBool witnessQuad.triB (pixelCenter 1 1) = true := by
  decide

/-- Concrete Tile Accept-Corner & Rejection Witness:
    - Tile `[0, 3] × [0, 3]` overlaps `witnessQuad.triA` (`true`).
    - Tile `[4, 7] × [0, 3]` (strictly to the right of the 4×4 quad) is cleanly
      rejected by `tileOverlapsTri` (`false`). -/
theorem witness_tile_accept_and_reject :
    tileOverlapsTri witnessQuad.triA 0 3 0 3 = true ∧
    tileOverlapsTri witnessQuad.triA 4 7 0 3 = false ∧
    tileOverlapsTri witnessQuad.triB 0 3 0 3 = true ∧
    tileOverlapsTri witnessQuad.triB 0 3 4 7 = false := by
  decide

/-- Concrete Incremental vs. Direct Edge-Function Witness across a 4×4 tile. -/
theorem witness_incremental_matches_direct :
    let a := witnessQuad.triA.v0
    let b := witnessQuad.triA.v1
    let e0 := edgeFn a b (pixelCenter 0 0)
    evalIncremental e0 (edgeStepX a b) (edgeStepY a b) 0 0 = edgeFn a b (pixelCenter 0 0) ∧
    evalIncremental e0 (edgeStepX a b) (edgeStepY a b) 2 1 = edgeFn a b (pixelCenter 2 1) ∧
    evalIncremental e0 (edgeStepX a b) (edgeStepY a b) 3 3 = edgeFn a b (pixelCenter 3 3) := by
  decide

/-- Pure Early-Z-eligible constant-color fragment shader constructor. -/
def pureColorShader (rgb : Int) : FragShader :=
  fun _ z => { outColor := rgb, outDepth := z, discarded := false, sideEffect := none }

theorem pureColorShader_eligible (rgb : Int) : EarlyZEligible (pureColorShader rgb) :=
  { noDiscard      := fun _ _ => rfl
  , noDepthReplace := fun _ _ => rfl
  , noSideEffects  := fun _ _ => rfl }

/-- Concrete Complex Vulkan 1.4 Depth-Stencil + Depth-Bounds Configuration:
    - Standard-Z (`less`), `depthWriteEnable = true`,
    - Depth Bounds Test enabled on `[10, 900]`,
    - Stencil Test enabled: `compareOp = .lessOrEqual`, `reference = 3`,
      `compareMask = 0xFF`, `writeMask = 0x0F`,
      `failOp = .keep`, `depthFailOp = .incrementAndClamp`, `passOp = .replace`. -/
def witnessDSConfig : DepthStencilState :=
  let st : StencilOpState :=
    { failOp      := .keep
    , passOp      := .replace
    , depthFailOp := .incrementAndClamp
    , compareOp   := .lessOrEqual
    , compareMask := 255
    , writeMask   := 15
    , reference   := 3 }
  { depthTestEnable       := true
  , depthWriteEnable      := true
  , depthCompareOp        := .less
  , depthBoundsTestEnable := true
  , minDepthBounds        := 10
  , maxDepthBounds        := 900
  , stencilTestEnable     := true
  , front                 := st
  , back                  := st }

/-- Concrete 4-fragment stream exercising all 4 Early-Z/Late-Z branches:
    1. `z = 200` (depth bounds `10 ≤ 500 ≤ 900` pass, stencil `3 ≤ 5` pass, depth `200 < 500` pass)
       -> writes color `0x111111`, depth `200`, stencil `replace` with `ref=3` & `writeMask=0x0F` -> `3`.
    2. `z = 300` (depth bounds pass, stencil `3 ≤ 3` pass, depth `300 < 200` FAILS)
       -> `depthFailOp = incrementAndClamp` updates stencil `3 -> 4`; Early-Z SKIPS shader!
    3. `z = 100` (depth bounds pass, stencil `3 ≤ 4` pass, depth `100 < 200` pass)
       -> writes color `0x333333`, depth `100`, stencil `replace` -> `3`.
    4. `z = 50` (depth bounds pass, stencil `3 ≤ 3` pass, depth `50 < 100` pass) -> wait: let's
       test a depth-fail + stencil-fail! Change frag 3's stencil reference check by using
       initial stencil `5` and a fragment whose `z = 400` fails depth twice, pushing stencil,
       or start at `depth = 500, stencil = 5` and test:
       - Frag 1 (`z = 200`): passes all -> `color = 10`, `depth = 200`, `stencil = 3`.
       - Frag 2 (`z = 300`): fails depth -> `stencil = 4` (shader skipped!).
       - Frag 3 (`z = 250`): fails depth -> `stencil = 5` (shader skipped!).
       - Frag 4 (`z = 5`): passes all -> `color = 40`, `depth = 5`, `stencil = 3` (now `depth = 5 < minDepthBounds = 10`!).
       - Frag 5 (`z = 1`): fails depth bounds (`5 < 10`) -> no-op (shader skipped!). -/
def witnessFragStream : List Fragment :=
  [ { z := 200, frontFacing := true, shader := pureColorShader 10 }
  , { z := 300, frontFacing := true, shader := pureColorShader 20 }
  , { z := 250, frontFacing := true, shader := pureColorShader 30 }
  , { z := 5,   frontFacing := true, shader := pureColorShader 40 }
  , { z := 1,   frontFacing := true, shader := pureColorShader 50 } ]

def witnessInitPixel : PixelState :=
  { color := 0, depth := 500, stencil := 5, sideEffects := [], invocations := 0 }

/-- Concrete End-to-End Vulkan 1.4 Early-Z vs. Late-Z Witness:
    - Observable states `(color, depth, stencil, sideEffects)` match bit-for-bit:
      `color = 40`, `depth = 5`, `stencil = 3`, `sideEffects = []`.
    - Early-Z executes ONLY `2` fragment shader invocations vs. Late-Z's `5` (60% savings!). -/
theorem witness_earlyZ_vs_lateZ_end_to_end :
    let rEarly := runEarlyZ witnessDSConfig witnessInitPixel witnessFragStream
    let rLate  := runLateZ  witnessDSConfig witnessInitPixel witnessFragStream
    rEarly.obs = rLate.obs ∧
    rEarly.color = 40 ∧
    rEarly.depth = 5 ∧
    rEarly.stencil = 3 ∧
    rEarly.invocations = 2 ∧
    rLate.invocations = 5 := by
  decide

/-! ### Zero-Trust Kernel Dependency Audits (`#print axioms`) -/

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.inHalfSpace_iff_not_swap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms inHalfSpace_iff_not_swap

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.shared_edge_zero_double_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms shared_edge_zero_double_hit

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.shared_edge_unique_ownership' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms shared_edge_unique_ownership

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.shared_edge_coverage_count_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms shared_edge_coverage_count_eq_one

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.ConvexQuad.direct_coverage_count_eq_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms ConvexQuad.direct_coverage_count_eq_one

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.covers_in_subpixel_bbox' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms covers_in_subpixel_bbox

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.tileOverlapsTri_conservative' depends on axioms: [propext,
 Classical.choice,
 Quot.sound] -/
#guard_msgs in
#print axioms tileOverlapsTri_conservative

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.evalIncremental_eq_direct' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms evalIncremental_eq_direct

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.earlyZ_eq_lateZ_pixel' depends on axioms: [propext] -/
#guard_msgs in
#print axioms earlyZ_eq_lateZ_pixel

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.earlyZ_eq_lateZ_stream' depends on axioms: [propext] -/
#guard_msgs in
#print axioms earlyZ_eq_lateZ_stream

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.earlyZ_invocations_le_lateZ_stream' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms earlyZ_invocations_le_lateZ_stream

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.hiz_stdZ_reject_tile_noop' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hiz_stdZ_reject_tile_noop

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.hiz_stdZ_reject_eq_lateZ' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms hiz_stdZ_reject_eq_lateZ

/-- info: 'ZedVerify.VrooomVulkanRasterCoverageSound.witness_earlyZ_vs_lateZ_end_to_end' depends on axioms: [propext] -/
#guard_msgs in
#print axioms witness_earlyZ_vs_lateZ_end_to_end

end ZedVerify.VrooomVulkanRasterCoverageSound
