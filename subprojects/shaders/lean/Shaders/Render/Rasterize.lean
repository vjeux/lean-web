import Shaders.Render.Vertex

/-!
# Rasterization

WebGPU §23.2.4 and §23.2.5: which pixels and samples a primitive covers, and what its values are there.

A primitive is not cut into new ones here. A place is in the clipped primitive exactly if it is in the primitive and in the clip volume, and both are asked of the place by planes over the framebuffer, whose
coefficients are exact for exact positions. So no vertex is made that has to be rounded, and a vertex behind the eye needs nothing special.
-/

namespace Shaders.Render

open Raster.Real Shaders.Wgsl

/-- What the texts leave to a rasterizer. -/
structure Latitude where
  /-- How far a vertex can be off, in pixels. “Note: this becomes a subject of precision for the rasterizer.” (§23.2.5.4) WebGPU has no number for it; four binary digits are the fewest that OpenGL ES 3.0 lets an
  implementation have. -/
  subpixel : Dyadic := twoTo (-4)
  /-- Whether a depth is only written where the stencil test passes too. By the words of §23.2.7 it is written where the depth test passes; Chromium and Firefox ask for both, and WebGPU's suite does
  (`docs/spec-issues/webgpu-rasterization.md`, row 5). -/
  depthNeedsStencil : Bool := true
deriving Repr, Inhabited

/-- `state.[[viewport]]` (§17): where the normalized device coordinates go in the framebuffer, and the range of depths. -/
structure Viewport where
  x : Dyadic := 0
  y : Dyadic := 0
  width : Dyadic
  height : Dyadic
  minDepth : Dyadic := 0
  maxDepth : Dyadic := 1
deriving Repr, Inhabited

/-! ## Places -/

/-- “The standard sample patterns are as follows, with positions in framebuffer coordinates relative to the top-left corner of the pixel, such that the pixel ranges from (0, 0) to (1, 1)”. Reading
(`docs/spec-issues/webgpu-rasterization.md`): §23.2.5.4 calls them implementation-defined, and “Implementations must use the standard sample pattern for the given multisample.count when performing
rasterization” is what holds. -/
def samplePositions (count : Nat) : List (Dyadic × Dyadic) :=
  let eighths (x y : Int) : Dyadic × Dyadic := (scaled x (-3), scaled y (-3))
  -- “Sample 0: (0.5, 0.5)”. “Sample 0: (0.375, 0.125). Sample 1: (0.875, 0.375). Sample 2: (0.125, 0.625). Sample 3: (0.625, 0.875).”
  if count = 4 then [eighths 3 1, eighths 7 3, eighths 1 5, eighths 5 7] else [eighths 4 4]

/-- A number that changes evenly over the framebuffer: `a * x + b * y + c` at the place (x, y). -/
structure Plane where
  a : Number
  b : Number
  c : Number
deriving Repr, Inhabited

namespace Plane

def at_ (p : Plane) (x y : Dyadic) : Number := (p.a.times x).add ((p.b.times y).add p.c)

/-- The same with the bounds of all that the plane has as far around the place as a vertex can be off: each coefficient goes with its own side of that square (`around_has`). -/
def around (p : Plane) (l : Latitude) (x y : Dyadic) : Number :=
  let s := l.subpixel
  { value := (p.at_ x y).value, range := (p.a.range.mul ⟨x - s, x + s⟩).add ((p.b.range.mul ⟨y - s, y + s⟩).add p.c.range) }

/-- spec 067 FR6: whatever the coefficients are between their bounds, the plane is between those of `around` at every place that a vertex can be off to. -/
theorem around_has (p : Plane) (l : Latitude) (x y : Dyadic) {a b c u v : Rat} (ha : p.a.range.Has a) (hb : p.b.range.Has b) (hc : p.c.range.Has c)
    (hu : Interval.Has ⟨x - l.subpixel, x + l.subpixel⟩ u) (hv : Interval.Has ⟨y - l.subpixel, y + l.subpixel⟩ v) : (p.around l x y).range.Has (a * u + (b * v + c)) :=
  (ha.mul hu).add ((hb.mul hv).add hc)

/-- Whether the plane is the same everywhere. -/
def isLevel (p : Plane) : Bool := p.a.range = .point 0 ∧ p.b.range = .point 0

def scale (p : Plane) (k : Number) : Plane := ⟨p.a.mul k, p.b.mul k, p.c.mul k⟩

/-- Some planes, each with a factor. -/
def blend (planes : List Plane) (factors : List Number) : Plane :=
  let all := (planes.zip factors).map fun (p, k) => p.scale k
  ⟨.sum (all.map (·.a)), .sum (all.map (·.b)), .sum (all.map (·.c))⟩

/-- How much the plane changes on the way that a vertex can be off. -/
def error (p : Plane) (l : Latitude) : Dyadic := (p.a.range.abs.high + p.b.range.abs.high) * l.subpixel

/-- Whether a place is on the inner side of an edge. “If a pixel center is on the edge of the polygon, whether or not it's included is not defined.” It is here if the edge is a left or an upper one, so that of
two triangles with an edge in common one has it; but either is allowed. -/
def isInside (p : Plane) (l : Latitude) (x y : Dyadic) : Decision :=
  let v := p.at_ x y
  let isTopOrLeft : Bool := 0 < p.a.value ∨ (p.a.value = 0 ∧ 0 < p.b.value)
  { holds := 0 < v.value ∨ (v.value = 0 ∧ isTopOrLeft), isSure := p.error l < v.range.low ∨ v.range.high < -p.error l }

/-- Whether a number that has to be 0 or more is so at a place. -/
def isPositive (p : Plane) (l : Latitude) (x y : Dyadic) : Decision :=
  let v := p.at_ x y
  let error := p.error l
  { holds := 0 ≤ v.value, isSure := if error = 0 then 0 ≤ v.range.low ∨ v.range.high < 0 else error < v.range.low ∨ v.range.high < -error }

end Plane

/-- A quotient of two planes near a place: with the bounds of those at the four corners that a vertex can be off to. It has no greater and no less one between them, for it goes evenly along each line. -/
def near (l : Latitude) (x y : Dyadic) (f : Dyadic → Dyadic → Option Number) : Option Number :=
  (f x y).map fun own =>
    let s := l.subpixel
    [(x - s, y - s), (x + s, y - s), (x - s, y + s), (x + s, y + s)].foldl (fun n (x, y) => match f x y with
      | some other => n.hull other.range
      | none => n) own

/-! ## Primitives -/

/-- A vertex of a primitive in clip space. “Clip space coordinates have four dimensions: (x, y, z, w)” (§3.3). -/
structure Corner where
  x : Number
  y : Number
  z : Number
  w : Number
  distances : List Number
deriving Repr, Inhabited

/-- A vertex whose position and clip distances are known. -/
def Vertex.corner? (v : Vertex) : Option Corner := do
  let [x, y, z, w] ← v.position.mapM Number.of? | none
  return { x, y, z, w, distances := ← v.clipDistances.mapM Number.of? }

/-- What a primitive is for the framebuffer. -/
structure Shape where
  /-- The pixels that it can touch: the least x and y, and those behind the greatest. -/
  box : (Int × Int) × (Int × Int)
  /-- “frontFacing: is true if it's a point on the front face of a primitive”. -/
  isFront : Decision := { holds := true }
  isPolygon : Bool := false
  /-- Whether a sample of a pixel is covered; the place is that of the sample. -/
  covers : (pixel : Int × Int) → Dyadic → Dyadic → Decision
  /-- The depth at a place, before the viewport's range. -/
  depth : Dyadic → Dyadic → Option Number
  /-- “perspectiveDivisor: refers to interpolated 1.0 ÷ W across the primitive”. -/
  divisor : Dyadic → Dyadic → Option Number
  /-- The interpolation of a number that each vertex has, perspective-correct or linear. -/
  interpolate : (isLinear : Bool) → List Number → Dyadic → Dyadic → Option Number
  /-- “the maximum of the horizontal and vertical slopes of the fragment's depth value” (§10.3.6), of a polygon. -/
  slope : Number := .exact 0
  /-- The greatest depth of a polygon, before the viewport's range. -/
  greatestDepth : Number := .exact 0

/-- The whole numbers from the floor of the least of some numbers to behind the ceiling of the greatest, with one more on each side. -/
private def around (all : List Dyadic) : Int × Int := match all with
  | [] => (0, 0)
  | first :: rest => (floor (rest.foldl least first) - 1, ceil (rest.foldl greatest first) + 1)

/-- The place of a corner in the framebuffer, for §23.2.5: “ndc(p) = vector(p.x ÷ p.w, p.y ÷ p.w, p.z ÷ p.w)”, “framebufferCoords(n) = vector(vp.x + 0.5 × (n.x + 1) × vp.width, vp.y + 0.5 × (−n.y + 1) × vp.height)”. -/
def Corner.place? (c : Corner) (vp : Viewport) : Option (Dyadic × Dyadic) := do
  let half := twoTo (-1)
  let x ← c.x.div? c.w
  let y ← c.y.div? c.w
  return (vp.x + half * (x.value + 1) * vp.width, vp.y + half * (1 - y.value) * vp.height)

/-- The place of a corner in front of the eye, to 8 binary digits of a pixel. “Note: this becomes a subject of precision for the rasterizer.” (§23.2.5.4) The corners of an edge are numbers that a
shader has rounded. On a grid an edge that is meant to go through the middle of pixels goes through them. -/
def Corner.onTheGrid? (c : Corner) (vp : Viewport) : Option (Number × Number) := do
  if c.w.range.low ≤ 0 then none
  let half := twoTo (-1)
  let x ← c.x.div? c.w
  let y ← c.y.div? c.w
  let rounded (n : Number) : Number :=
    let v := scaled (roundEven (n.value * 256)) (-8)
    ⟨v, n.range.hull (.point v)⟩
  return (rounded ((x.times (half * vp.width)).add (.exact (vp.x + half * vp.width))), rounded ((y.times (-(half * vp.height))).add (.exact (vp.y + half * vp.height))))

/-- The line through two corners, times the width and the height of the viewport, so that nothing is divided. It is above 0 on the inner side of a triangle whose corners are seen counter-clockwise. -/
def edgeOf (vp : Viewport) (j k : Corner) : Plane :=
  let a := (j.y.mul k.w).sub (k.y.mul j.w)
  let b := (k.x.mul j.w).sub (j.x.mul k.w)
  let c := (j.x.mul k.y).sub (k.x.mul j.y)
  { a := a.times (2 * vp.height)
    b := b.times (-2 * vp.width)
    c := .sum [a.times (-(vp.height * (2 * vp.x + vp.width))), b.times (vp.width * (vp.height + 2 * vp.y)), c.times (vp.width * vp.height)] }

/-- The same line as it is rasterized: that through the places which the two corners have on the grid, if both are in front of the eye. It depends on nothing else, so that the two triangles beside an edge have the same line. -/
def sideOf (vp : Viewport) (j k : Corner) : Plane := match j.onTheGrid? vp, k.onTheGrid? vp with
  | some j, some k => ⟨k.2.sub j.2, j.1.sub k.1, (k.1.mul j.2).sub (j.1.mul k.2)⟩
  | _, _ => edgeOf vp j k

/-- A number that is above 0 where a triangle is seen counter-clockwise: “area > 0” by the formula of the text (§23.2.5.4), whose y goes down, with the places of the corners as they are rasterized. A thin triangle can turn
over on the grid. It is seen from behind then, and where two triangles beside it both have a sample, it has that one too: there is still one more in front than behind. A triangle that has no area there covers
nothing, and one with a corner behind the eye is asked in clip space, by `determinant`. -/
def orientationOf (vp : Viewport) (p q r : Corner) (determinant : Number) : Number := match p.onTheGrid? vp, q.onTheGrid? vp, r.onTheGrid? vp with
  | some a, some b, some c => ((c.2.sub b.2).mul a.1).add (((b.1.sub c.1).mul a.2).add ((c.1.mul b.2).sub (b.1.mul c.2)))
  | _, _, _ => determinant

/-- The pixels of a primitive: all of the viewport if a corner is not in front of the eye. -/
private def boxOf (all : List Corner) (vp : Viewport) : (Int × Int) × (Int × Int) :=
  let whole := ((floor vp.x, floor vp.y), (ceil (vp.x + vp.width), ceil (vp.y + vp.height)))
  if all.any fun c => c.w.range.low ≤ 0 then whole
  else match all.mapM (·.place? vp) with
    | none => whole
    | some places =>
      let (x, x') := around (places.map (·.1))
      let (y, y') := around (places.map (·.2))
      ((max x whole.1.1, max y whole.1.2), (min x' whole.2.1, min y' whole.2.2))

/-- Whether a place is in the part of the framebuffer where −p.w ≤ p.x ≤ p.w and −p.w ≤ p.y ≤ p.w (§23.2.4), which is the viewport. -/
private def isInViewport (vp : Viewport) (l : Latitude) (x y : Dyadic) : Decision :=
  let isBeyond (n : Dyadic) : Decision := { holds := 0 ≤ n, isSure := l.subpixel < n ∨ n < -l.subpixel }
  .all [isBeyond (x - vp.x), isBeyond (vp.x + vp.width - x), isBeyond (y - vp.y), isBeyond (vp.y + vp.height - y)]

/-- §23.2.5.4: a triangle. With the corners p₁, p₂, p₃ in clip space and a place whose normalized device coordinates are (x, y), the numbers bᵢ = Xⱼ·Yₖ − Xₖ·Yⱼ with Xᵢ = pᵢ.x − x·pᵢ.w and Yᵢ = pᵢ.y − y·pᵢ.w are to each
other as the parts of the corners in the point of the triangle that is seen there; they are planes over the framebuffer. Their sum is D, and w of the point is the determinant of the corners by D. -/
def triangle (corners : List Corner) (vp : Viewport) (l : Latitude) (unclippedDepth : Bool) : Option Shape := do
  let [p, q, r] := corners | none
  let w := vp.width
  let h := vp.height
  let edges := [edgeOf vp q r, edgeOf vp r p, edgeOf vp p q]
  let determinant : Number := (Number.sum [p.w.mul ((q.x.mul r.y).sub (r.x.mul q.y)), q.w.mul ((r.x.mul p.y).sub (p.x.mul r.y)), r.w.mul ((p.x.mul q.y).sub (q.x.mul p.y))]).times (w * h)
  let area := orientationOf vp p q r determinant
  let isCounter : Decision := { holds := 0 < area.value, isSure := 0 < area.range.low ∨ area.range.high < 0 }
  let sign : Number := .exact (if determinant.value < 0 then -1 else 1)
  let side : Number := .exact (if area.value < 0 then -1 else 1)
  let edges := edges.map (·.scale sign)
  let determinant := determinant.mul sign
  let sum := Plane.blend edges [.exact 1, .exact 1, .exact 1]
  let depths := Plane.blend edges [p.z, q.z, r.z]
  -- “0 ≤ p.z ≤ p.w (depth clipping)”. “If descriptor.primitive.unclippedDepth is true, depth clipping is not applied: the clip volume is not bounded in the z dimension.”
  let bounds := if unclippedDepth then [] else [depths, Plane.blend edges [p.w.sub p.z, q.w.sub q.z, r.w.sub r.z]]
  -- “Each value in the clip_distances array will be linearly interpolated across the primitive, and the portion of the primitive with interpolated distances less than 0 will be clipped.”
  let distances := (List.range p.distances.length).map fun i => Plane.blend edges (corners.map fun c => c.distances.getD i (.exact 0))
  let sides := [sideOf vp q r, sideOf vp r p, sideOf vp p q].map (·.scale side)
  let slope := (depths.a.div? determinant).bind fun a => (depths.b.div? determinant).map fun b =>
    let x := a.range.abs
    let y := b.range.abs
    ({ value := greatest (abs a.value) (abs b.value), range := ⟨greatest x.low y.low, greatest x.high y.high⟩ } : Number)
  -- What is rasterized is what clipping leaves (§23.2.4): no point of it is deeper than the deepest corner, nor than 1 if depth is clipped. Near the eye the depth can be any.
  let whole : Number := ⟨1, ⟨0, twoTo 128⟩⟩
  let corner (c : Corner) : Number := if 0 < c.w.range.low then (c.z.div? c.w).getD whole else whole
  let greatestDepth := [corner q, corner r].foldl (fun (m : Number) n => ⟨greatest m.value n.value, ⟨greatest m.range.low n.range.low, greatest m.range.high n.range.high⟩⟩) (corner p)
  return {
    box := boxOf corners vp
    isFront := isCounter
    isPolygon := true
    covers := fun _ x y => .all (isInViewport vp l x y :: sides.map (·.isInside l x y) ++ (bounds ++ distances).map (·.isPositive l x y))
    -- “depth = ∑ (b_i × d_i)” with the coordinates bᵢ·wᵢ/w of the place in the framebuffer: the wᵢ go out.
    depth := fun x y => (depths.around l x y).div? determinant
    divisor := fun x y => (sum.around l x y).div? determinant
    interpolate := fun isLinear values x y =>
      -- A number that all vertices have in common is what it is.
      match values with
      | first :: rest => if first.range.isPoint ∧ rest.all fun v => v.range = first.range then some first
        -- “The interpolation ratio gets adjusted against the perspective coordinates of the clip positions, so that the result of interpolation is linear in screen space.”
        else if isLinear then
          let plane := Plane.blend edges ((values.zip corners).map fun (v, c) => v.mul c.w)
          (plane.around l x y).div? determinant
        -- “The value is linearly interpolated in clip space, producing perspective-correct values.”
        else
          let plane := Plane.blend edges values
          -- Where all corners are as far from the eye, the divisor is one number.
          if sum.isLevel then (plane.around l x y).div? sum.c else near l x y fun x y => (plane.at_ x y).div? (sum.at_ x y)
      | [] => none
    slope := slope.getD (.exact 0)
    greatestDepth := if unclippedDepth then greatestDepth else ⟨least 1 greatestDepth.value, greatestDepth.range.rising (least 1)⟩ }

/-- §23.2.5.1, a point: “A single FragmentDestination is selected within the pixel containing the framebuffer coordinates of the point.” -/
def point (c : Corner) (vp : Viewport) (l : Latitude) (unclippedDepth : Bool) : Option Shape := do
  let (x, y) ← c.place? vp
  let one ← c.z.div? c.w
  let divisor ← (Number.exact 1).div? c.w
  let isWithin := Decision.all ([c.w.isPositive, isInViewport vp { l with subpixel := 0 } x y] ++ (if unclippedDepth then [] else [c.z.isPositive, (c.w.sub c.z).isPositive]) ++ c.distances.map (·.isPositive))
  let s := l.subpixel
  return {
    box := ((floor (x - s), floor (y - s)), (floor (x + s) + 1, floor (y + s) + 1))
    -- “no multi-sampling: coverageMask = 1”, and with more samples a pixel that has the point is covered whole.
    covers := fun (i, j) _ _ => isWithin.and { holds := floor x = i ∧ floor y = j, isSure := floor (x - s) = floor (x + s) ∧ floor (y - s) = floor (y + s) }
    depth := fun _ _ => some one
    divisor := fun _ _ => some divisor
    interpolate := fun _ values _ _ => values.head? }

/-- How OpenGL ES rasterizes a line, where WebGPU leaves it open. -/
structure LineRule where
  samples : Nat := 1
deriving Repr, Inhabited

/-- OpenGL ES 3.0, §3.5.1: whether a line from one place to another goes out of the diamond around the middle of a pixel. Both ends are moved by less than anything else can tell, which decides what lies on a border. -/
def leavesDiamond (a b : Dyadic × Dyadic) (isWide : Bool) (x y : Dyadic) : Bool :=
  let moved (p : Dyadic × Dyadic) : Dyadic × Dyadic := (p.1 - twoTo (-30), p.2 - twoTo (-60))
  -- The way that the line mostly goes comes first.
  let turned (p : Dyadic × Dyadic) : Dyadic × Dyadic := if isWide then p else (p.2, p.1)
  let (p, q, c) := (turned (moved a), turned (moved b), turned (x, y))
  let isInside (r : Dyadic × Dyadic) : Bool := abs (r.1 - c.1) + abs (r.2 - c.2) < twoTo (-1)
  let length := q.1 - p.1
  -- The point of the line that is nearest to the middle is beside it, or an end.
  let isBeside : Bool := least p.1 q.1 ≤ c.1 ∧ c.1 ≤ greatest p.1 q.1 ∧ length ≠ 0
  let isReached := if isBeside then abs ((p.2 - c.2) * length + (c.1 - p.1) * (q.2 - p.2)) < abs length * twoTo (-1) else isInside p || isInside q
  isReached && !isInside q

/-- §3.5.4: whether a sample is in the rectangle around a line that is one pixel wide. -/
def isInRectangle (a b : Dyadic × Dyadic) (x y : Dyadic) : Bool :=
  let (dx, dy) := (b.1 - a.1, b.2 - a.2)
  let along := (x - a.1) * dx + (y - a.2) * dy
  let beside := (x - a.1) * dy - (y - a.2) * dx
  let length := dx * dx + dy * dy
  0 ≤ along ∧ along < length ∧ beside * beside * 4 ≤ length

/-- §23.2.5.2, a line: “The exact algorithm used for line rasterization is not defined, and may differ between implementations.” Taken are the pixels whose middle is not further than half a pixel from the line across the
way that it mostly goes, as “using Bresenham's line algorithm”; of two whose middles are as near it is the upper or the left one, as those edges of a “1px-width rectangle around the line segment” would have it. Every
pixel that has a part of a line that is up to two pixels wide can be another one. -/
def line (a b : Corner) (vp : Viewport) (unclippedDepth : Bool) (rule : Option LineRule := none) : Option Shape := do
  -- The part of the line in the clip volume, from `first` to `last` of its way from `a` to `b`: “c.p = t × a.p + (1 − t) × b.p”.
  let sides (c : Corner) : List Dyadic :=
    (if rule.isSome then [] else [c.w.value + c.x.value, c.w.value - c.x.value, c.w.value + c.y.value, c.w.value - c.y.value]) ++ (if unclippedDepth then [] else [c.z.value, c.w.value - c.z.value]) ++ c.distances.map (·.value)
  let (first, last) ← ((sides a).zip (sides b)).foldlM (init := ((0 : Dyadic), (1 : Dyadic))) fun (first, last) (u, v) =>
    if u < 0 ∧ v < 0 then none
    else if 0 ≤ u ∧ 0 ≤ v then some (first, last)
    else
      let t := (quotient 64 u (u - v)).middle
      some (if u < 0 then (greatest first t, last) else (first, least last t))
  if last < first then none
  let between (u v : Number) (t : Dyadic) : Number := ⟨u.value + t * (v.value - u.value), u.range.hull v.range⟩
  let cut (t : Dyadic) : Corner := { x := between a.x b.x t, y := between a.y b.y t, z := between a.z b.z t, w := between a.w b.w t, distances := [] }
  let point (c : Corner) : Corner := { c with x := .exact c.x.value, y := .exact c.y.value, z := .exact c.z.value, w := .exact c.w.value }
  let (p, q) := (point (cut first), point (cut last))
  let (x0, y0) ← p.place? vp
  let (x1, y1) ← q.place? vp
  let half := twoTo (-1)
  let isWide : Bool := abs (y1 - y0) ≤ abs (x1 - x0)
  -- How far a place is along the line, from 0 to 1, and how far beside it.
  let along (x y : Dyadic) : Dyadic := if isWide then (if x1 = x0 then 0 else (quotient 64 (x - x0) (x1 - x0)).middle) else (quotient 64 (y - y0) (y1 - y0)).middle
  let beside (x y : Dyadic) : Dyadic := let t := along x y; if isWide then y - (y0 + t * (y1 - y0)) else x - (x0 + t * (x1 - x0))
  let ends (x y : Dyadic) (more : Dyadic) : Bool :=
    let (n, u, v) := if isWide then (x, x0, x1) else (y, y0, y1)
    least u v - more ≤ n ∧ n < greatest u v + more
  let held (t : Dyadic) : Dyadic := greatest 0 (least 1 t)
  -- The part of the way in clip space for a place in the framebuffer: “producing perspective-correct values”.
  let way (x y : Dyadic) : Dyadic :=
    let s := held (along x y)
    let below := (1 - s) * q.w.value + s * p.w.value
    if below = 0 then first else first + (quotient 64 (s * p.w.value) below).middle * (last - first)
  let depths ← p.z.div? p.w >>= fun u => (q.z.div? q.w).map (u, ·)
  let divisors ← (Number.exact 1).div? p.w >>= fun u => ((Number.exact 1).div? q.w).map (u, ·)
  let (x, x') := around [x0, x1]
  let (y, y') := around [y0, y1]
  return {
    box := ((x, y), (x', y'))
    covers := fun _ x y =>
      let holds : Bool := match rule with
        | none => ends x y 0 ∧ -half ≤ beside x y ∧ beside x y < half
        | some r => if r.samples > 1 then isInRectangle (x0, y0) (x1, y1) x y else leavesDiamond (x0, y0) (x1, y1) isWide x y
      { holds, isSure := !(ends x y 1 ∧ abs (beside x y) ≤ 1 + half) }
    depth := fun x y => some (between depths.1 depths.2 (held (along x y)))
    divisor := fun x y => some (between divisors.1 divisors.2 (held (along x y)))
    interpolate := fun isLinear values x y => match values with
      | [u, v] => if u.range = v.range ∧ u.range.isPoint then some u else some (between u v (if isLinear then first + held (along x y) * (last - first) else way x y))
      | _ => none }

/-- The shape of an assembled primitive. -/
def shapeOf (corners : List Corner) (vp : Viewport) (l : Latitude) (unclippedDepth : Bool) : Option Shape := match corners with
  | [c] => point c vp l unclippedDepth
  | [a, b] => line a b vp unclippedDepth
  | _ => triangle corners vp l unclippedDepth

/-! ## The pixels of a primitive -/

/-- “Rasterization produces a list of RasterizationPoints”: the part of a primitive that is in a pixel, with what is known of each sample. -/
structure Covered where
  pixel : Int × Int
  /-- “coverageMask: refers to multisample coverage mask”. -/
  samples : List Decision
deriving Repr, Inhabited

/-- Whether a pixel has a part of the primitive. -/
def Covered.isCovered (c : Covered) : Decision := { holds := c.samples.any (·.holds), isSure := c.samples.any (fun d => d.holds && d.isSure) || c.samples.all (·.isSure) }

/-- The part of a primitive in a pixel. -/
def coverOf (s : Shape) (samples : Nat) (pixel : Int × Int) : Covered :=
  { pixel, samples := (samplePositions samples).map fun (x, y) => s.covers pixel ((pixel.1 : Dyadic) + x) ((pixel.2 : Dyadic) + y) }

/-- `rasterize`: the pixels that a primitive can have a part of, of those from the first to behind the last one that can be drawn to: “Remove all the points rp from rasterizationPoints that have rp.destination.position outside
of state.[[scissorRect]].” -/
def rasterize (s : Shape) (samples : Nat) (first last : Int × Int) : List Covered :=
  let ((x, y), (x', y')) := s.box
  let numbers (a b : Int) : List Int := (List.range (b - a).toNat).map fun i => a + Int.ofNat i
  (numbers (max y first.2) (min y' last.2)).flatMap fun j => (numbers (max x first.1) (min x' last.1)).filterMap fun i =>
    let c := coverOf s samples (i, j)
    if c.samples.any (·.isPossible) then some c else none

end Shaders.Render
