import Shaders.Wgsl.Texture

/-!
# Sampling

What the functions of WGSL §17.7 that take a sampler make of a texture. The text and WebGPU's §7.1.1 say which texels are near a coordinate and that they are interpolated. They do not say how exactly, nor
how a level of detail is found from derivatives. So the value here is that of exact numbers, and its bounds are those of all texels that can have been selected, for a blend of them is never outside.
-/

namespace Shaders.Wgsl

open Raster.Real

namespace Sampling

/-- A texel that is selected, with its share in the result if everything is exact. -/
structure Pick where
  address : Address
  weight : Dyadic
deriving Repr, Inhabited

/-- What a blend is made of: the texels that are taken with their weights, and all that can be selected, for a coordinate is not known better. -/
structure Selection where
  picks : List Pick
  others : List Address
  /-- Nothing is known of a coordinate, so any texel can be selected. They are not gone through: what one can be is said by the format, as for `TextureCall.load`. -/
  isAnywhere : Bool := false
deriving Repr, Inhabited

/-- How far a coordinate can be off, in texels, and a level of detail in levels: no text says how many digits either has. -/
def looseness : Dyadic := twoTo (-8)

/-! ## One dimension -/

/-- The texels in one dimension: those that are taken with their weights, and the least and the greatest number of one that can be selected, before they are wrapped. -/
structure Row where
  picks : List (Int × Dyadic)
  low : Int
  high : Int
deriving Repr, Inhabited

/-- Where the texels for a coordinate are in a grid of `size` texels. The coordinate is normalized, from 0 to 1 over the whole grid, and the middle of texel `i` is at `i + 1/2`. “The optional texel
offset applied to the unnormalized texture coordinate before sampling the texture. This offset is applied before applying any texture wrapping modes.” `value` is the coordinate that is taken, and
`range` has all that it can be. -/
def rowOf (filter : FilterMode) (size : Nat) (value : Dyadic) (range : Interval) (offset : Int) : Row :=
  let shift (x : Dyadic) : Dyadic := x * (size : Dyadic) + (offset : Dyadic)
  let i := shift value
  -- What the product loses in `f32`, and the digits that a coordinate may not have.
  let error := greatest (abs (shift range.low)) (abs (shift range.high)) * twoTo (-23) + looseness
  let low := shift range.low - error
  let high := shift range.high + error
  match filter with
  -- “Return the value of the texel nearest to the texture coordinates.” On the border of two both are as near.
  | .nearest => { picks := [(floor i, 1)], low := ceil low - 1, high := floor high }
  -- “Select two texels in each dimension and return a linear interpolation between their values.”
  | .linear =>
    let half : Dyadic := twoTo (-1)
    let first := floor (i - half)
    let part := i - half - (first : Dyadic)
    { picks := [(first, 1 - part), (first + 1, part)], low := ceil (low - half) - 1, high := floor (high - half) + 1 }

/-- So many whole numbers from one on. -/
def numbersFrom (first : Int) (count : Nat) : List Int := (List.range count).map fun k => first + Int.ofNat k

/-- All numbers of a grid. -/
def grid (size : Nat) : List Int := numbersFrom 0 size

/-- All texels of a row, wrapped. -/
def Row.all (r : Row) (wrap : Int → Int) (size : Nat) : List Int :=
  let count := (r.high - r.low + 1).toNat
  if count ≥ 2 * size then grid size else ((numbersFrom r.low count).map wrap).eraseDups

/-! ## Coordinates -/

/-- A coordinate: the number that is taken, and all that it can be, if that is known. -/
abbrev Coordinate := Dyadic × Option Interval

/-- The coordinates of a vector or of a scalar. A number that is not finite is any one. -/
def coordinatesOf : Value → List Coordinate
  | .scalar _ x => [one x]
  | .vec _ all => all.map one
  | _ => []
where
  one : Approx → Coordinate
    | .float (.finite x) range _ => (x, range)
    | .int n low high => ((n : Dyadic), some ⟨(low : Dyadic), (high : Dyadic)⟩)
    | _ => (0, none)

/-- Whether nothing is known of one of some coordinates. -/
def isUnknown (coordinates : List Coordinate) : Bool := coordinates.any (·.2.isNone)

/-- The texels of a grid of one, two or three dimensions for a coordinate. -/
def select (filter : FilterMode) (modes : AddressMode × AddressMode × AddressMode) (size : Nat × Nat × Nat) (coordinates : List Coordinate) (offset : List Int) (level layer : Int) : Selection :=
  let sizes := [size.1, size.2.1, size.2.2]
  let modes := [modes.1, modes.2.1, modes.2.2]
  let rows : List (List (Int × Dyadic) × List Int) := (coordinates.zip (sizes.zip modes)).zipIdx.map fun ((c, n, mode), i) =>
    let wrap := AddressMode.wrap mode n
    let r := rowOf filter n c.1 (c.2.getD (.point c.1)) (offset.getD i 0)
    (r.picks.map fun (k, w) => (wrap k, w), if c.2.isNone then [] else r.all wrap n)
  let start : Address := { level, layer }
  let picks : List Pick := rows.zipIdx.foldl (init := [⟨start, 1⟩]) fun (all : List Pick) (row, i) =>
    all.flatMap fun p => row.1.map fun (k, w) => ⟨p.address.set i k, p.weight * w⟩
  { picks, others := rows.zipIdx.foldl (init := [start]) (fun (all : List Address) (row, i) => all.flatMap fun a => row.2.map (a.set i)), isAnywhere := isUnknown coordinates }

/-! ## Cubes -/

/-- A face of a cube: the axis that it is on, and those along which its coordinates go, each one of x, y and z, with minus as `true`. The six are as in the picture of WebGPU §6.2.1, “[+X, -X, +Y, -Y, +Z,
-Z] and the following orientations”, where +X and -X are right and left of +Z, +Y is above and -Y below it, -Z is right of +X, and u goes right and v down on each: “When viewed from the inside, this
results in a left-handed coordinate system where +X is right, +Y is up, and +Z is forward.” -/
structure Face where
  major : Nat × Bool
  u : Nat × Bool
  v : Nat × Bool
deriving DecidableEq, Repr, Inhabited

/-- The six faces in their order. -/
def faces : List Face := [
    { major := (0, false), u := (2, true), v := (1, true) },
    { major := (0, true), u := (2, false), v := (1, true) },
    { major := (1, false), u := (0, false), v := (2, false) },
    { major := (1, true), u := (0, false), v := (2, true) },
    { major := (2, false), u := (0, false), v := (1, true) },
    { major := (2, true), u := (0, true), v := (1, true) }
  ]

private def signed (axis : Nat × Bool) (v : List Interval) : Interval :=
  let i := v.getD axis.1 (.point 0)
  if axis.2 then i.neg else i

/-- Where a direction goes through a face, as two coordinates from 0 to 1, if it does: the axis of the face is then the longest of the three, and the others are divided by it. -/
def Face.through (f : Face) (direction : List Interval) : Option (Interval × Interval) :=
  let major := signed f.major direction
  let u := signed f.u direction
  let v := signed f.v direction
  let others := greatest u.abs.low v.abs.low
  if major.high ≤ 0 ∨ others > major.high then none
  else
    let half : Dyadic := twoTo (-1)
    let least := greatest major.low (greatest others (major.high * twoTo (-64)))
    let on (i : Interval) : Interval :=
      let q := i.div 64 ⟨least, major.high⟩
      ⟨greatest 0 ((q.low + 1) * half), Raster.Real.least 1 ((q.high + 1) * half)⟩
    some (on u, on v)

/-- The faces that a direction can go through, with the place on each. No text says which it is where two axes are as long; the first here is on z, or on y. A direction without a length can be any. -/
def throughFaces (direction : List Interval) : List (Nat × Interval × Interval) :=
  let anywhere : Interval := ⟨0, 1⟩
  let order := [4, 5, 2, 3, 0, 1]
  if direction.all fun i => i.has 0 then order.map (·, anywhere, anywhere)
  else order.filterMap fun i => ((faces.getD i default).through direction).map (i, ·)

/-- A place on a face in texels, which can be beside the face, as a direction from the middle of the cube, where the axis of the face is as long as half of an edge. -/
private def Face.direction (f : Face) (size : Nat) (x y : Int) : List Dyadic :=
  let half : Dyadic := twoTo (-1)
  let place (i : Int) : Dyadic := (i : Dyadic) + half - (size : Dyadic) * half
  let sign (axis : Nat × Bool) (d : Dyadic) : Dyadic := if axis.2 then -d else d
  (List.range 3).map fun i =>
    if f.major.1 = i then sign f.major ((size : Dyadic) * half) else if f.u.1 = i then sign f.u (place x) else sign f.v (place y)

/-- The face and the texel for a place that is on a face or one step beside it: “Sampling is done seamlessly across the faces of the cubemap.” (WebGPU §6.2.1) What is beyond an edge is on the next face, as
far from the edge. Beyond a corner there is nothing, for only three faces meet there. -/
def across (size : Nat) (face : Nat) (x y : Int) : Option (Nat × Int × Int) :=
  let isInside (i : Int) : Bool := 0 ≤ i ∧ i < size
  if isInside x ∧ isInside y then some (face, x, y)
  else if !isInside x ∧ !isInside y then none
  else
    let f := faces.getD face default
    let half : Dyadic := (size : Dyadic) * twoTo (-1)
    let d := f.direction size x y
    let axis := if isInside x then f.v.1 else f.u.1
    let beyond := d.getD axis 0
    let depth := abs beyond - half
    -- The place is on the edge now, and what was beyond it is how much shorter the old axis is.
    let old := d.getD f.major.1 0
    let d := (d.set axis (if beyond < 0 then -half else half)).set f.major.1 (if old < 0 then old + depth else old - depth)
    let next := faces.findIdx? fun g => g.major = (axis, decide (beyond < 0))
    next.map fun g =>
      let own := faces.getD g default
      let on (a : Nat × Bool) : Int := let c := d.getD a.1 0; floor ((if a.2 then -c else c) + half)
      (g, on own.u, on own.v)

/-- The texels of the faces of a cube for a direction. -/
def selectOnCube (filter : FilterMode) (size : Nat) (direction : List Coordinate) (level cube : Int) : Selection :=
  let on (face : Nat) (x y : Int) : Option Address := (across size face x y).map fun (g, x, y) => { level, x, y, layer := cube * 6 + g }
  let rows (u v : Interval) : Row × Row := (rowOf filter size u.middle u 0, rowOf filter size v.middle v 0)
  -- The first face that the direction itself goes through is taken.
  let (face, u, v) := (throughFaces (direction.map fun c => .point c.1)).headD default
  let (ru, rv) := rows (.point u.middle) (.point v.middle)
  let picks := ru.picks.flatMap fun (x, a) => rv.picks.map fun (y, b) => (on face x y, a * b)
  let ranges : List (Nat × Interval × Interval) := if isUnknown direction then [] else throughFaces (direction.map fun c => c.2.getD (.point c.1))
  let others := ranges.flatMap fun (i, u, v) =>
    let (ru, rv) := rows u v
    (numbersFrom ru.low (ru.high - ru.low + 1).toNat).flatMap fun x => (numbersFrom rv.low (rv.high - rv.low + 1).toNat).filterMap (on i x)
  -- No text says what the texel beyond a corner is. Its weight goes to the other three here, whose hull has every blend of them.
  let there := picks.filterMap fun (a, w) => a.map (·, w)
  let lost := (picks.map fun (a, w) => if a.isNone then w else 0).foldl (· + ·) 0
  let share := (quotient 64 lost ((max there.length 1 : Nat) : Dyadic)).middle
  { picks := there.map fun (a, w) => ⟨a, w + share⟩, others := others.eraseDups, isAnywhere := isUnknown direction }

/-! ## Blending -/

/-- The number that is taken for a scalar. -/
private def number : Approx → Dyadic
  | .float (.finite x) _ _ => x
  | .int n _ _ => (n : Dyadic)
  | _ => 0

/-- What a selection gives, from the numbers that `read` has for each texel, and those that any texel can have: the exact blend of those that are taken, with the bounds of all that can be selected. One texel
alone is what it is. -/
def Selection.blend (s : Selection) (count : Nat) (read : Address → List Approx) (anywhere : List Approx) : List Approx :=
  let part (all : List Approx) (i : Nat) : Approx := all.getD i (.any .f32)
  let others := (s.others.filter fun a => !(s.picks.any (·.address = a))).map read ++ if s.isAnywhere then [anywhere] else []
  match s.picks with
  | [p] =>
    let own := read p.address
    (List.range count).map fun i => others.foldl (fun x other => x.join .f32 (part other i)) (part own i)
  | picks =>
    let own := picks.map fun p => (read p.address, p.weight)
    (List.range count).map fun i =>
      let value := own.foldl (fun sum (all, w) => sum + number (part all i) * w) 0
      let ranges := (own.map (·.1) ++ others).mapM fun all => match part all i with
        | .float _ range _ => range
        | _ => none
      .float (.finite (binary32.nearest value)) (ranges.bind fun
        | first :: rest => some (rest.foldl Interval.hull first)
        | [] => none) none

/-! ## Levels of detail -/

/-- A level of detail: the one that is taken, and all that it can be. WebGPU §7.1.1: “Level of detail (LOD) describes which mip level(s) are selected when sampling a texture. It may be specified
explicitly through shader methods like textureSampleLevel or implicitly determined from the texture coordinate derivatives.” -/
structure Detail where
  value : Dyadic
  range : Interval
deriving Repr, Inhabited

/-- The level of detail for how far a coordinate goes from one invocation of a quad to the next. WebGPU §7.1.1 only names the rules of Vulkan as “an example of how implicit LODs may be calculated”: the
base-2 logarithm of the greater of the two lengths, in texels of level 0. So any other level is allowed. -/
def Detail.ofDerivatives (size : List Nat) (dx dy : List Dyadic) (bias : Dyadic := 0) : Detail :=
  let square (d : List Dyadic) : Dyadic := ((d.zip size).map fun (x, n) => x * (n : Dyadic) * (x * (n : Dyadic))).foldl (· + ·) 0
  let value := match log2 40 (greatest (square dx) (square dy)) with
    | some i => (i.middle * twoTo (-1)).roundDown 20
    | none => -1000
  { value := value + bias, range := ⟨-1000, 1000⟩ }

/-- How a pixel lies in a texture, for a filter that is anisotropic: how many samples are taken along its longer side, and how far that goes in the coordinates of the texture. WebGPU §7.1.1 leaves it open: “The
precise filtering behavior is implementation-dependent.” Taken is what `EXT_texture_filter_anisotropic` has in its change of OpenGL's §3.8.5, which WebGL offers: a pixel whose longer side has `long` texels and
whose shorter one has `short` gets the mean of N samples, N the least whole number that is not below `long / short`, and the sampler's limit at most. Their level is the logarithm of `long / N`, and the i-th of them
is i / (N + 1) of the way along the longer side. -/
structure Footprint where
  samples : Nat := 1
  way : List Dyadic := []
deriving Repr, Inhabited

/-- The level of detail and the footprint for the derivatives of a coordinate, with at most so many samples. -/
def Footprint.ofDerivatives (size : List Nat) (dx dy : List Dyadic) (most : Nat) (bias : Dyadic := 0) : Detail × Footprint :=
  let square (d : List Dyadic) : Dyadic := ((d.zip size).map fun (x, n) => x * (n : Dyadic) * (x * (n : Dyadic))).foldl (· + ·) 0
  let (x, y) := (square dx, square dy)
  let (long, short, way) := if y < x then (x, y, dx) else (y, x, dy)
  -- The least N whose square times the shorter side's is not below the longer one's.
  let samples := ((List.range most).find? fun n => long ≤ short * (((n + 1) * (n + 1) : Nat) : Dyadic)).elim most (· + 1)
  if long = 0 then (.ofDerivatives size dx dy bias, {})
  else
    let detail := Detail.ofDerivatives size dx dy bias
    let less := match log2 40 (samples : Dyadic) with
      | some i => i.middle.roundDown 20
      | none => 0
    ({ detail with value := detail.value - less }, { samples, way })

/-- A level of detail between the limits of a sampler: “Specifies the minimum and maximum levels of detail, respectively, used internally when sampling a texture.” (WebGPU §7.1.1) -/
def Detail.limited (d : Detail) (s : SamplerState) : Detail :=
  let of (x : Dyadic) : Dyadic := greatest s.leastLevel (least s.greatestLevel x)
  { value := of d.value, range := d.range.rising of }

/-- One among the levels that are there, too. -/
def Detail.held (d : Detail) (s : SamplerState) (count : Nat) : Detail :=
  let d := d.limited s
  let of (x : Dyadic) : Dyadic := greatest 0 (least ((count - 1 : Nat) : Dyadic) x)
  { value := of d.value, range := d.range.rising of }

/-- The mip levels that are read for a level of detail, each with its share, and all that can be: the nearest one, or the two that it is between. -/
def levels (mipmap : FilterMode) (count : Nat) (d : Detail) : List (Nat × Dyadic) × List Nat :=
  let last := count - 1
  let half : Dyadic := twoTo (-1)
  let between (a b : Int) : List Nat := (numbersFrom a (b - a + 1).toNat).map fun i => min last i.toNat
  match mipmap with
  | .nearest => ([(min last (floor (d.value + half)).toNat, 1)], (between (max 0 (ceil (d.range.low - looseness + half) - 1)) (floor (d.range.high + looseness + half))).eraseDups)
  | .linear =>
    let first := floor d.value
    let part := d.value - (first : Dyadic)
    ((if part = 0 then [(first.toNat, 1)] else [(first.toNat, 1 - part), (min last (first.toNat + 1), part)]), (between (floor d.range.low) (ceil d.range.high)).eraseDups)

/-! ## The whole -/

/-- Sample a texture at a coordinate. `read` is what each texel gives, `anywhere` what any texel can give, `count` how many numbers that is, and `layer` the grid, or the cube. Without a level of detail it is
mip level 0, whatever the limits of the sampler are. With a footprint of several samples the result is their mean. -/
def run (t : Image) (s : SamplerState) (coordinates : List Coordinate) (layer : Int) (offset : List Int) (detail : Option Detail) (count : Nat) (read : Address → List Approx) (anywhere : List Approx)
    (footprint : Footprint := {}) : List Approx :=
  let held := detail.map (·.held s t.levels.size)
  let (own, all) := (held.map (levels s.mipmap t.levels.size)).getD ([(0, 1)], [0])
  -- “Specifies the sampling behavior when the sampled area is smaller than or equal to one texel.” “Specifies the sampling behavior when the sampled area is larger than one texel.” Whether that is
  -- asked before or after the limits of the sampler is not said. How many levels there are has nothing to do with it: a texture with one level can be sampled where it's small.
  let limited := detail.map (·.limited s)
  let filter := if limited.all (·.value ≤ 0) then s.magnify else s.minify
  let isSmall := [detail, limited].any (·.all (·.range.low ≤ 0))
  let isLarge := [detail, limited].any (·.all (0 < ·.range.high))
  let filters := ((if isSmall then [s.magnify] else []) ++ if isLarge then [s.minify] else []).eraseDups
  let at_ (filter : FilterMode) (level : Nat) (coordinates : List Coordinate := coordinates) : Selection :=
    let size := t.size level
    if t.dimension = .cube then selectOnCube filter size.1 coordinates level layer else select filter s.addressModes size coordinates offset level layer
  -- The middle of the pixel is half of the way.
  let places : List (List Coordinate) :=
    if footprint.samples ≤ 1 then [coordinates]
    else (List.range footprint.samples).map fun i =>
      let part := (quotient 40 ((2 * (i + 1) : Nat) - (footprint.samples + 1 : Nat) : Int) ((2 * (footprint.samples + 1) : Nat) : Dyadic)).middle
      (coordinates.zip footprint.way).map fun (c, d) => (c.1 + d * part, c.2)
  let share : Dyadic := (quotient 60 1 (places.length : Dyadic)).middle
  let everywhere (level : Nat) : List Address :=
    let (w, h, d) := t.size level
    let layers := if t.dimension = .cube then numbersFrom (layer * 6) 6 else [layer]
    layers.flatMap fun layer => (grid d).flatMap fun z => (grid h).flatMap fun y => (grid w).map fun x => { level, x, y, z, layer }
  let picks := places.flatMap fun place => own.flatMap fun (level, w) => (at_ filter level place).picks.map fun p => { p with weight := p.weight * w * share }
  -- “Anisotropic filtering is enabled when maxAnisotropy is > 1 and the implementation supports it.” “The precise filtering behavior is implementation-dependent.” So any texel can be among them.
  let others := all.flatMap fun level => if s.mostAnisotropy > 1 then everywhere level else filters.flatMap fun f => (at_ f level).others
  { picks := match picks.filter (·.weight ≠ 0) with
      | [] => picks.take 1
      | shares => shares
    -- Two filters select some texels twice, and one none.
    others := if filters.length > 1 then others.eraseDups else others
    isAnywhere := isUnknown coordinates : Selection }.blend count read anywhere

/-- The four texels of a gather, in the order of the components of its result: “Find the four texels that would be used in a sampling operation with linear filtering, from mip level 0”, and “arranging scalars
produced by the previous step into components according to the relative coordinates of the texels”: “x: (u_min, v_max)”, “y: (u_max, v_max)”, “z: (u_max, v_min)”, “w: (u_min, v_min)”. “The texels are
adjacent, forming a square, when considering their texture space coordinates (u,v).” Each has the bounds of all texels that it can be. “Selected texels at the texture edge, cube face edge, or cube corners
are handled as in ordinary texture sampling.” `anywhere` is what any texel can give, for a coordinate of which nothing is known. -/
def gather (t : Image) (s : SamplerState) (coordinates : List Coordinate) (layer : Int) (offset : List Int) (read : Address → Approx) (anywhere : Approx) : List Approx :=
  let type := t.layout.value.1
  let size := t.size 0
  let one (own : Option Address) (others : List Address) : Approx :=
    let first := (own.orElse fun _ => others.head?).elim (.any type) read
    let known := (others.filter (some · ≠ own)).foldl (fun x a => x.join type (read a)) first
    if isUnknown coordinates then known.join type anywhere else known
  let corners {α : Type} (u v : α × α) : List (α × α) := [(u.1, v.2), (u.2, v.2), (u.2, v.1), (u.1, v.1)]
  if t.dimension = .cube then
    let (face, u, v) := (throughFaces (coordinates.map fun c => .point c.1)).headD default
    let all := (selectOnCube .linear size.1 coordinates 0 layer).others
    let faces := if isUnknown coordinates then [] else throughFaces (coordinates.map fun c => c.2.getD (.point c.1))
    let rows := faces.map fun (_, u, v) => (rowOf .linear size.1 u.middle u 0, rowOf .linear size.1 v.middle v 0)
    let isSure : Bool := match rows with
      | [(ru, rv)] => ru.high - ru.low = 1 ∧ rv.high - rv.low = 1
      | _ => false
    let first (i : Interval) : Int := floor (i.middle * (size.1 : Dyadic) - twoTo (-1))
    (corners (first u, first u + 1) (first v, first v + 1)).map fun (x, y) =>
      let own : Option Address := (across size.1 face x y).map fun (g, x, y) => { x, y, layer := layer * 6 + g }
      one own (if isSure ∧ own.isSome then [] else all)
  else
    let rows := (coordinates.zip ([size.1, size.2.1].zip [s.addressModes.1, s.addressModes.2.1])).zipIdx.map fun ((c, n, mode), i) =>
      let r := rowOf .linear n c.1 (c.2.getD (.point c.1)) (offset.getD i 0)
      let wrap := AddressMode.wrap mode n
      let first := ((r.picks.head?).map (·.1)).getD 0
      -- The lower of the two can be any but the last, and the higher any but the first.
      let line (r : Row) : List Int := if c.2.isNone then [] else r.all wrap n
      ((wrap first, line { r with high := r.high - 1 }), (wrap (first + 1), line { r with low := r.low + 1 }))
    match rows with
    | [u, v] => (corners u v).map fun ((x, xs), (y, ys)) => one (some { x, y, layer }) (ys.flatMap fun y => xs.map fun x => { x, y, layer })
    | _ => List.replicate 4 (.any type)

end Sampling

end Shaders.Wgsl
