import Pdf.Graphics.Color
import Pdf.Graphics.Geometry
import Pdf.Profile

/-!
# Shadings (ISO 32000-2, 8.7.4)

A shading says for each point of an area which color it has (0x17db18d8, 0x20872db2). All of its places are in its target space: the current
user space for `sh`, and the space of the pattern for a pattern (table 76: 0x215bb8f1, 0x5b2ab8d2). A color is interpolated in the space of
the shading, and becomes one of the device after that (8.7.4.4: 0xd974b805, 0x930487b7, 0xeaad2980, 0x96de6946, 0x47685bfe, 0x86c975b8).
-/

namespace Pdf

open Raster (Point Transform)

/-- A corner of a triangle: where it is, and its color or the value that a function makes one of. -/
structure Vertex where
  point : Point
  values : List Rat
deriving Inhabited

/-- A patch (8.7.4.5.7, 8.7.4.5.8): 16 points of a surface, by column and row as in Figure 47, and the values at its four corners. -/
structure Patch where
  point : Fin 4 → Fin 4 → Point
  /-- At `p₀₀`, `p₀₃`, `p₃₃` and `p₃₀`: the points 1, 4, 7 and 10 of Figure 45. -/
  corners : List (List Rat)

instance : Inhabited Patch := ⟨⟨fun _ _ => default, []⟩⟩

/-- What each type of a shading has (table 77, 0xa2b9e711). -/
inductive ShadingShape where
  /-- Type 1: a function of the place in a rectangle (8.7.4.5.2, 0xa54d96db). -/
  | function (x y : Range) (matrix : Transform)
  /-- Type 2: along the line between two points (8.7.4.5.3). -/
  | axial (start stop : Point) (domain : Range) (isExtended : Bool × Bool)
  /-- Type 3: from one circle to another (8.7.4.5.4). -/
  | radial (start : Point) (radius : Rat) (stop : Point) (radius' : Rat) (domain : Range) (isExtended : Bool × Bool)
  /-- Types 4 and 5. -/
  | triangles (triangles : List (Vertex × Vertex × Vertex))
  /-- Types 6 and 7. -/
  | patches (patches : List Patch)

structure Shading where
  /-- Table 77, 0x2bbff02f. -/
  space : ColorSpace
  /-- The color of what the shading leaves out, for a pattern alone (table 77: 0x7d96bd90, 0xd9a3df85; table 76, 0x58206dda). -/
  background : Option (List Rat)
  /-- Nothing is painted outside of it (table 77: 0x8cd104e7, 0xe201d1ea). -/
  box : Option Rectangle
  /-- One for all components, or one for each. Without any the shape has the colors itself. -/
  functions : List Function
  shape : ShadingShape

namespace Shading

/-- What the functions make of some numbers: a color, each component moved into its range (tables 78 to 83, 0xde4ea202). -/
def colorOf (shading : Shading) (inputs : List Rat) : Except FunctionFailure (List Rat) :=
  if shading.functions.isEmpty then .ok (shading.space.nearest inputs)
  else do return shading.space.nearest (← shading.functions.mapM (·.values inputs)).flatten

/-! ## The place on an axis or in a cone -/

/-- The value of the parameter for a part `s` of the way, if there is one: before the beginning and behind the end only where the shading
goes on there, with the value of the end (8.7.4.5.3: 0xec36b12e, 0xad5003b6; 8.7.4.5.4: 0x8711f632, 0x663064f5, 0xf64c8355). -/
def parameter? (domain : Range) (isExtended : Bool × Bool) (s : Rat) : Option Rat :=
  if s < 0 then if isExtended.1 then some domain.1 else none
  else if 1 < s then if isExtended.2 then some domain.2 else none
  else some (domain.1 + s * (domain.2 - domain.1))

/-- How far along the axis a point is (8.7.4.5.3, 0xfa6b1082): all points across it have the same place. An axis without a length paints
nothing (table 79, 0xa32c2bb7). -/
def axialPlace? (start stop p : Point) : Option Rat :=
  let (dx, dy) := (stop.x - start.x, stop.y - start.y)
  let length := dx * dx + dy * dy
  if length = 0 then none else some ((dx * (p.x - start.x) + dy * (p.y - start.y)) / length)

/-- The circles that go through a point, the last painted first (8.7.4.5.4: 0x9272b250, 0xf413304d, 0xfdf2a03c): the solutions of
`(x - xc(s))² + (y - yc(s))² = r(s)²`. -/
def circlesThrough (start : Point) (r₀ : Rat) (stop : Point) (r₁ : Rat) (p : Point) : List Rat :=
  let (dx, dy, dr) := (stop.x - start.x, stop.y - start.y, r₁ - r₀)
  let (x, y) := (p.x - start.x, p.y - start.y)
  -- a s² - 2 b s + c = 0
  let (a, b, c) := (dx * dx + dy * dy - dr * dr, x * dx + y * dy + r₀ * dr, x * x + y * y - r₀ * r₀)
  -- Where all circles touch each other in one point, all of them go through that, and the last one is that at the end.
  if a = 0 then if b = 0 then if c = 0 then [1] else [] else [c / (2 * b)]
  else
    let root := b * b - a * c
    if root < 0 then []
    else let (s, t) := ((b + Function.root root) / a, (b - Function.root root) / a); if s < t then [t, s] else [s, t]

/-- The parameter at a point between two circles: that of the last circle through it (0x8c67ed6c, 0x05fc0ea0). A radius of 0 is a point, and
with two of them nothing is painted (table 80: 0xd59d7c29, 0x9819807f). -/
def radialParameter? (start : Point) (r₀ : Rat) (stop : Point) (r₁ : Rat) (domain : Range) (isExtended : Bool × Bool) (p : Point)
    : Option Rat :=
  if r₀ = 0 && r₁ = 0 then none
  else (circlesThrough start r₀ stop r₁ p).findSome? fun s => if r₀ + s * (r₁ - r₀) < 0 then none else parameter? domain isExtended s

/-! ## Triangles -/

/-- The values at a point of a triangle, between those of its corners (8.7.4.5.5, 0x1a8ac1fe), or nothing outside of it. -/
def inTriangle? (a b c : Vertex) (p : Point) : Option (List Rat) :=
  let cross (p q r : Point) : Rat := (q.x - p.x) * (r.y - p.y) - (q.y - p.y) * (r.x - p.x)
  let area := cross a.point b.point c.point
  if area = 0 then none
  else
    let (α, β) := (cross p b.point c.point / area, cross a.point p c.point / area)
    let γ := 1 - α - β
    if α < 0 || β < 0 || γ < 0 then none
    else some (((a.values.zip b.values).zip c.values).map fun ((a, b), c) => α * a + β * b + γ * c)

/-! ## Patches -/

/-- The polynomials of Bernstein (8.7.4.5.8). -/
def bernstein (i : Fin 4) (t : Rat) : Rat :=
  let s := 1 - t
  match i with
  | 0 => s * s * s
  | 1 => 3 * t * (s * s)
  | 2 => 3 * (t * t) * s
  | 3 => t * t * t

/-- The point of the surface for two parameters (8.7.4.5.8): the sum of `pᵢⱼ Bᵢ(u) Bⱼ(v)`. -/
def _root_.Pdf.Patch.at (patch : Patch) (u v : Rat) : Point :=
  let sum (f : Point → Rat) : Rat :=
    ([0, 1, 2, 3] : List (Fin 4)).foldl (init := 0) fun sum i => ([0, 1, 2, 3] : List (Fin 4)).foldl (init := sum) fun sum j =>
      sum + f (patch.point i j) * bernstein i u * bernstein j v
  ⟨sum (·.x), sum (·.y)⟩

/-- The values at a place of the square, between those of the corners along both axes (8.7.4.5.7). -/
def _root_.Pdf.Patch.valuesAt (patch : Patch) (u v : Rat) : List Rat :=
  match patch.corners with
  | [c₀₀, c₀₃, c₃₃, c₃₀] =>
    (((c₀₀.zip c₀₃).zip c₃₃).zip c₃₀).map fun (((a, b), c), d) => (1 - u) * ((1 - v) * a + v * b) + u * (v * c + (1 - v) * d)
  | _ => []

/-- The four points inside of a patch that a file gives without them (8.7.4.5.8). -/
def innerPoint (p : Fin 4 → Fin 4 → Point) (i j : Fin 4) : Point :=
  -- The corner next to it is `pₐᵦ`, and `a'` and `b'` are the other sides.
  let (a, b) : Fin 4 × Fin 4 := (if i.val = 1 then 0 else 3, if j.val = 1 then 0 else 3)
  let (a', b') : Fin 4 × Fin 4 := (3 - a, 3 - b)
  let sum (f : Point → Rat) : Rat :=
    (-4 * f (p a b) + 6 * (f (p a j) + f (p i b)) - 2 * (f (p a b') + f (p a' b)) + 3 * (f (p a' j) + f (p i b')) - f (p a' b')) / 9
  ⟨sum (·.x), sum (·.y)⟩

/-- A surface between four curves (8.7.4.5.7; Figure 43): `S = S_C + S_D - S_B`, for one of both coordinates. -/
def coons (p : Fin 4 → Fin 4 → Rat) (u v : Rat) : Rat :=
  let curve (a b c d t : Rat) := a * bernstein 0 t + b * bernstein 1 t + c * bernstein 2 t + d * bernstein 3 t
  let c₁ := curve (p 0 0) (p 1 0) (p 2 0) (p 3 0)
  let c₂ := curve (p 0 3) (p 1 3) (p 2 3) (p 3 3)
  let d₁ := curve (p 0 0) (p 0 1) (p 0 2) (p 0 3)
  let d₂ := curve (p 3 0) (p 3 1) (p 3 2) (p 3 3)
  (1 - v) * c₁ u + v * c₂ u + ((1 - u) * d₁ v + u * d₂ v)
    - ((1 - v) * ((1 - u) * c₁ 0 + u * c₁ 1) + v * ((1 - u) * c₂ 0 + u * c₂ 1))

/-- The values at a point of a patch: those of the pair of parameters that leads there with the greatest `v`, and of these the one with the
greatest `u` (0xff9bc835, 0xaef91d86). The square is cut into so many cells along each axis, and two triangles stand for each. -/
def _root_.Pdf.Patch.valuesOf? (patch : Patch) (cells : Nat) (p : Point) : Option (List Rat) :=
  let place (i : Nat) : Rat := (i : Rat) / cells
  let vertex (i j : Nat) : Vertex := ⟨patch.at (place i) (place j), patch.valuesAt (place i) (place j)⟩
  let rows := (List.range cells).reverse
  rows.findSome? fun j => rows.findSome? fun i =>
    let (a, b, c, d) := (vertex i j, vertex (i + 1) j, vertex (i + 1) (j + 1), vertex i (j + 1))
    inTriangle? b c d p <|> inTriangle? a b d p

/-- How many cells a patch is cut into along each axis. -/
def cells : Nat := 16

/-! ## The color at a point -/

/-- The color at a point of the target space, or nothing where the shading leaves it as it is. Of triangles and patches the last one that
has the point counts (8.7.4.5.7, 0x22d91898). -/
def colorAt? (shading : Shading) (p : Point) : Except FunctionFailure (Option (List Rat)) :=
  if shading.box.any (!·.has p) then .ok none
  else
    let color (inputs : Option (List Rat)) := match inputs with
      | some inputs => (shading.colorOf inputs).map some
      | none => .ok none
    match shading.shape with
    -- 0x9213d73a
    | .function x y matrix => match (Matrix.inverse? matrix).map (·.apply p) with
      | some q => color (if x.1 ≤ q.x && q.x ≤ x.2 && y.1 ≤ q.y && q.y ≤ y.2 then some [q.x, q.y] else none)
      | none => .ok none
    -- 0xf29cabfe; table 79, 0x0483dae1
    | .axial start stop domain isExtended => color (((axialPlace? start stop p).bind (parameter? domain isExtended)).map ([·]))
    -- Table 80, 0x4ecab244; 0xe5a5e3d2
    | .radial start r₀ stop r₁ domain isExtended => color ((radialParameter? start r₀ stop r₁ domain isExtended p).map ([·]))
    -- 0x72df9d60; table 81, 0x5ec9d137
    | .triangles all => color (all.reverse.findSome? fun (a, b, c) => inTriangle? a b c p)
    | .patches all => color (all.reverse.findSome? (·.valuesOf? cells p))

/-! ## The color behind a shading -/

/-- The least rectangle with whole numbers around all places of a shading, or nothing for one along an axis or between circles. -/
def extent? (shading : Shading) : Option Rectangle :=
  let points : List Point := match shading.shape with
    | .function x y matrix => (Rectangle.mk x.1 y.1 x.2 y.2).corners.map matrix.apply
    | .axial .. | .radial .. => []
    | .triangles all => all.flatMap fun (a, b, c) => [a.point, b.point, c.point]
    | .patches all => all.flatMap fun patch => ([0, 1, 2, 3] : List (Fin 4)).flatMap fun i => ([0, 1, 2, 3] : List (Fin 4)).map (patch.point i)
  (Rectangle.around points).map fun r => ⟨r.left.floor, r.bottom.floor, r.right.ceil, r.top.ceil⟩

/-- Whether Chromium's viewer hands a shading to Skia as one of its gradients (`CFX_SkiaDeviceDriver::DrawShading` of PDFium): along an axis or
between circles, in red, green and blue, with one function that is a table which it takes as it is, or whose parts are all straight. -/
def isGradient (shading : Shading) : Bool :=
  let isStraight : Function → Bool
    | .exponential _ _ first _ n => n = 1 && first.length = 3
    | _ => false
  (shading.shape matches .axial .. | .radial ..) && (shading.space matches .rgb | .gray) && match shading.functions with
    | [.sampled domain range cells encode _ bits _] =>
      domain.length = 1 && range.length = 3 && cells = [2 ^ bits] && encode = [((0 : Rat), (2 : Rat) ^ bits - 1)]
    | [.stitching _ _ functions _ _] => functions.all isStraight
    | [own] => isStraight own
    | _ => false

/-- The color at a place that a shading pattern leaves out (table 77, 0x7d96bd90; 11.6.7, 0x09918fa8): everywhere by the text. On a screen the box of the shading cuts it
as well, as in both viewers (`docs/spec-issues/pdf-background-of-a-shading.md`). Beside that Firefox's viewer has it only around the places of the
shading, and Chromium's leaves it out for a gradient of Skia. -/
def behind? (shading : Shading) (isScreen : Bool) (profile : Profile) (p : Point) : Option (List Rat) :=
  let isThere := !isScreen || !shading.box.any (!·.has p) && match profile with
    | .standard => true
    | .chromium => !shading.isGradient
    | .firefox => !shading.extent?.any (!·.has p)
  if isThere then shading.background else none

/-! ## Reading -/

def wrong : Stop := .wrong ⟨0, .shading⟩

/-- So many bits of some bytes from a place on, the high one first. -/
def bitsAt (data : ByteArray) (offset count : Nat) : Nat :=
  ((data.extract (offset / 8) ((offset + count + 7) / 8)).toList.foldl (fun n c =>
    256 * n + c.toNat) 0 >>> ((8 - (offset + count) % 8) % 8)) % 2 ^ count

/-- How the data of a mesh stand (tables 81 to 83; 8.7.4.5.5: 0x20be7903, 0x95b5afb0; table 81: 0xe4276b02, 0x8dcb4293). -/
structure MeshData where
  data : ByteArray
  flagBits : Nat
  coordinateBits : Nat
  componentBits : Nat
  x : Range
  y : Range
  components : List Range

namespace MeshData

/-- A set of values at a byte: a flag, points, and colors for some corners. It takes whole bytes, and what is left of the last one is
nothing (0xbc2e3828, 0x7e83c2c2). Of the flag the two low bits count (table 81, 0xec53480c). -/
def set? (mesh : MeshData) (pos points colors : Nat) : Option (List Point × List (List Rat) × Nat) :=
  let first := 8 * pos + mesh.flagBits
  let n := mesh.components.length
  let coordinate (i : Nat) (range : Range) :=
    Function.interpolate (bitsAt mesh.data (first + i * mesh.coordinateBits) mesh.coordinateBits) (0, 2 ^ mesh.coordinateBits - 1) range
  let behind := first + 2 * points * mesh.coordinateBits
  let stop := (behind + colors * n * mesh.componentBits + 7) / 8
  if stop ≤ mesh.data.size then
    some ((List.range points).map fun i => ⟨coordinate (2 * i) mesh.x, coordinate (2 * i + 1) mesh.y⟩,
      (List.range colors).map fun i => mesh.components.mapIdx fun j range =>
        Function.interpolate (bitsAt mesh.data (behind + (i * n + j) * mesh.componentBits) mesh.componentBits) (0,
            2 ^ mesh.componentBits - 1) range, stop)
  else none

def flag (mesh : MeshData) (pos : Nat) : Nat := bitsAt mesh.data (8 * pos) mesh.flagBits % 4

/-- Its place is in the space of the shading (8.7.4.5.5, 0xea5d332f; 8.7.4.5.6: 0x3f0ee429, 0xe9030d6d; 8.7.4.5.7, 0xf845cb26). -/
def vertex? (mesh : MeshData) (pos : Nat) : Option (Vertex × Nat) :=
  match mesh.set? pos 1 1 with
  | some ([point], [values], next) => some (⟨point, values⟩, next)
  | _ => none

/-- Type 4 (8.7.4.5.5; Figure 38 and Figure 39): a vertex with the flag 0 begins a triangle with the two after it, whose flags say nothing
(0xb43f5e79), and any other makes one with two vertices of the triangle before it (0x8895678a). The data end with a whole triangle
(0xca41006d). -/
def freeForm (mesh : MeshData) : (fuel pos : Nat) → (last : Option (Vertex × Vertex × Vertex)) →
    (before : List (Vertex × Vertex × Vertex)) →
    Except Stop (List (Vertex × Vertex × Vertex))
  | 0, _, _, _ => .error wrong
  | fuel + 1, pos, last, before =>
    if pos = mesh.data.size then .ok before.reverse
    else match mesh.flag pos, last, mesh.vertex? pos with
      | 0, _, some (a, next) =>
        match mesh.vertex? next with
        | some (b, next) => match mesh.vertex? next with
          | some (c, next) => freeForm mesh fuel next (some (a, b, c)) ((a, b, c) :: before)
          | none => .error wrong
        | none => .error wrong
      -- Table 81, 0x122f49ae
      | 1, some (_, b, c), some (d, next) => freeForm mesh fuel next (some (b, c, d)) ((b, c, d) :: before)
      | 2, some (a, _, c), some (d, next) => freeForm mesh fuel next (some (a, c, d)) ((a, c, d) :: before)
      | _, _, _ => .error wrong

/-- spec 070 FR13: the two meshes of Figure 40: vertices by their letters, and the triangles that their flags make. -/
theorem edge_flags_of_figure :
    let triangles (flags : List UInt8) : Option (List (List Rat)) :=
      let bytes := (flags.zipIdx.flatMap fun (flag, i) => [flag, i.toUInt8, 0, 0])
      let mesh : MeshData := ⟨⟨bytes.toArray⟩, 8, 8, 8, (0, 255), (0, 255), [(0, 1)]⟩
      (freeForm mesh 100 0 none []).toOption.map fun all => all.map fun (a, b, c) => [a.point.x, b.point.x, c.point.x]
    triangles [0, 0, 0, 1, 1, 1, 1, 1, 2, 2, 2, 1, 1] = some [[0, 1, 2], [1, 2, 3], [2, 3, 4], [3, 4, 5], [4, 5, 6], [5, 6, 7], [5, 7, 8],
        [5, 8, 9], [5, 9, 10], [9, 10, 11], [10, 11, 12]]
      ∧ triangles [0, 0, 0, 1, 2, 2, 2, 2] = some [[0, 1, 2], [1, 2, 3], [1, 3, 4], [1, 4, 5], [1, 5, 6], [1, 6, 7]]
          ∧ triangles [1, 0, 0] = none := by decide +kernel

def vertices (mesh : MeshData) : (fuel pos : Nat) → (before : List Vertex) → Except Stop (List Vertex)
  | 0, _, _ => .error wrong
  | fuel + 1, pos, before =>
    if pos = mesh.data.size then .ok before.reverse
    else match mesh.vertex? pos with
      | some (vertex, next) => vertices mesh fuel next (vertex :: before)
      | none => .error wrong

/-- Type 5 (8.7.4.5.6; Figure 41: 0x78599c79, 0x82424adc): the vertices row after row, and two triangles between each four neighbors, `(i,
j), (i, j+1), (i+1, j)` and `(i, j+1), (i+1, j), (i+1, j+1)`. -/
def lattice (all : List Vertex) (perRow : Nat) : List (Vertex × Vertex × Vertex) :=
  let all := all.toArray
  (List.range (all.size / perRow - 1)).flatMap fun i => (List.range (perRow - 1)).flatMap fun j =>
    let at' (i j : Nat) := all[i * perRow + j]?.getD default
    [(at' i j, at' i (j + 1), at' (i + 1) j), (at' i (j + 1), at' (i + 1) j, at' (i + 1) (j + 1))]

/-- The places of the points in the order of the data, by column and row, as table 85 has them (8.7.4.5.8, 0x534eb31e): around the patch
from `p₀₀` on, and then the inner ones. -/
def order : List (Fin 4 × Fin 4) :=
  ((Gen.tensorPatchData.head?.map (·.data)).getD []).filterMap fun name =>
    match name.toList with
    | ['x', i, j] => some (Fin.ofNat 4 (i.toNat - '0'.toNat), Fin.ofNat 4 (j.toNat - '0'.toNat))
    | _ => none

/-- spec 070 FR13: the 16 points of a tensor-product patch are there once each, and the first four are its left side. -/
theorem order_has_all : order.length = 16 ∧ order.eraseDups = order ∧ order.take 4 = [(0, 0), (0, 1), (0, 2), (0, 3)] := by decide +kernel

/-- Types 6 and 7: a patch has 12 or 16 points and then four colors (8.7.4.5.7: 0x4582bc9c, 0xc61f01a4, 0x4446d366; 8.7.4.5.8: 0x70310de2,
0x314f3c4f). With another flag than 0 it begins with a side of the patch before it, which the data don't have again (0xeca7d8ab; 0x09c77832;
tables 84 and 85, Figure 45 and Figure 46: 0xa733f19d, 0x71a51708, 0xfee9db16, 0x34dc4c85, 0x339eba53, 0x2521602f, 0x2b3ac84e, 0xc52caee4,
0x4c168e7e, 0x3c20895b): the first four points are those from the `3 f`-th on, around the twelve at its border, and the first two colors
those from the `f`-th on. -/
def patches (mesh : MeshData) (points : Nat) : (fuel pos : Nat) → (last : Option (List Point × List (List Rat))) → (before : List Patch)
    → Except Stop (List Patch)
  | 0, _, _, _ => .error wrong
  | fuel + 1, pos, last, before =>
    if pos = mesh.data.size then .ok before.reverse
    else
      let found := match mesh.flag pos, last with
        | 0, _ => mesh.set? pos points 4
        | f, some (own, colors) => (mesh.set? pos (points - 4) 2).map fun (new, newColors, next) =>
          let border := own.take 12
          (((border ++ border).drop (3 * f)).take 4 ++ new, ((colors ++ colors).drop f).take 2 ++ newColors, next)
        | _, none => none
      match found with
      | none => .error wrong
      | some (own, colors, next) =>
        let given (i j : Fin 4) : Point := (own[order.findIdx (· == (i, j))]?).getD default
        let isInner (i j : Fin 4) : Bool := (i.val == 1 || i.val == 2) && (j.val == 1 || j.val == 2)
        let point (i j : Fin 4) : Point := if points = 12 && isInner i j then innerPoint given i j else given i j
        patches mesh points fuel next (some (own, colors)) (⟨point, colors⟩ :: before)

end MeshData

/-- The functions of a shading: one with all components, or an array with one for each (tables 78 to 83). -/
def readFunctions (place : Place) (object : Option Object) (inputs size : Nat) (limits : Limits) : Except Stop (List Function) := do
  let all ← match object.map place.follow with
    | none => pure []
    | some (.array all) => all.mapM (Function.read place · limits)
    | some object => pure [← Function.read place object limits]
  let isRight := all.isEmpty || all.all (·.domain.length = inputs)
    && (all.length = 1 && (all.head?.bind Function.outputs?) = some size || all.length = size && all.all (·.outputs? = some 1))
  if isRight then return all else throw wrong

/-- Whether each function takes all values of a domain (0xbe38011a, 0x6009f176). -/
def takes (functions : List Function) (domain : List Range) : Bool :=
  functions.all fun one => (one.domain.zip domain).all fun (own, given) => own.1 ≤ given.1 && given.2 ≤ own.2

/-- A mesh (tables 81 to 83; 8.7.4.3: 0xd727c7ab, 0x6e01bec4). With a function each vertex has one value for it in the place of a color
(0xb23829a3, 0xb1ebabe7, 0x0a43637d, 0x99e408ae; table 81, 0x2104ba2e; table 83, 0xaf2c61b8), which is in the range that `Decode` has for it
(0x8c9be792). -/
def readMesh (place : Place) (entries : Dictionary) (data : ByteArray) (type size : Nat) (limits : Limits) : Except Stop
    (ShadingShape × List Function) := do
  let table := match type with
    | 4 => Gen.FreeFormShading
    | 5 => Gen.LatticeFormShading
    | _ => Gen.PatchMeshShading
  let number (key : String) : Nat := match table.value? place entries key with
    | some (.integer n) => n.toNat
    | _ => 0
  let functions ← readFunctions place (table.value? place entries "Function") 1 size limits
  let some ranges := (table.value? place entries "Decode").bind (Function.ranges? place) | throw wrong
  let x :: y :: components := ranges | throw wrong
  let mesh : MeshData := {
    data := ← decoded place entries data limits, flagBits := if type = 5 then 0 else number "BitsPerFlag"
    coordinateBits := number "BitsPerCoordinate", componentBits := number "BitsPerComponent", x, y, components }
  let isRight := [1, 2, 4, 8, 12, 16, 24, 32].contains mesh.coordinateBits && [1, 2, 4, 8, 12, 16].contains mesh.componentBits
    && (type = 5 || [2, 4, 8].contains mesh.flagBits) && components.length = (if functions.isEmpty then size else 1)
        && takes functions components
  if !isRight then throw wrong
  let fuel := mesh.data.size + 1
  match type with
  | 4 => return (.triangles (← mesh.freeForm fuel 0 none []), functions)
  | 5 =>
    -- Table 82, 0xfb023067
    let (all, perRow) := (← mesh.vertices fuel 0 [], number "VerticesPerRow")
    if 2 ≤ perRow && all.length % perRow = 0 && 2 * perRow ≤ all.length then return (.triangles (MeshData.lattice all perRow), functions)
    else throw wrong
  -- Table 83, 0x4bce386a; 0x7da3d8f9
  | _ =>
    let all ← mesh.patches (if type = 6 then 12 else 16) fuel 0 none []
    if all.isEmpty then throw wrong else return (.patches all, functions)

/-- The shading that a dictionary or a stream describes (table 77). A space with a table is no space to interpolate in (8.7.4.4: 0x5e8d612c,
0x498bf40a), so its colors become those of the space below it at once, and it can't be used where a function gives the colors (0xb5b08a9a,
0x748f9fc9, 0xa1902b51). Some types need a function and others can have one (8.7.4.3: 0xe867a077, 0x72e6aaf7). -/
def read (place : Place) (resources : Dictionary) (object : Object) (limits : Limits := {}) : Except Stop Shading := do
  let object := place.follow object
  let entries := object.entries
  let get := Gen.Shading.get place entries
  let some (.integer type) := get Gen.Shading.ShadingType | throw wrong
  let some space := get Gen.Shading.ColorSpace | throw wrong
  let space ← ColorSpace.read place resources space limits
  let size := space.size
  let background ← match get Gen.Shading.Background with
    | none => pure none
    | some object => match Function.numbers? place object with
      | some color => if color.length = size then pure (some (space.nearest color)) else throw wrong
      | none => throw wrong
  let box := (get Gen.Shading.BBox).bind place.rectangle?
  let numbers (table : Table) (entry : Entry) := (table.get place entries entry).bind (Function.numbers? place)
  let isExtended (table : Table) (entry : Entry) : Bool × Bool := match table.get place entries entry with
    | some (.array [a, b]) => (place.follow a == .boolean true, place.follow b == .boolean true)
    | _ => (false, false)
  let (shape, functions) ← match type, object with
    | 1, _ =>
      let functions ← readFunctions place (Gen.FunctionShading.get place entries Gen.FunctionShading.Function) 2 size limits
      match numbers Gen.FunctionShading Gen.FunctionShading.Domain,
          (Gen.FunctionShading.get place entries Gen.FunctionShading.Matrix).bind place.matrix? with
      | some [x₀, x₁, y₀, y₁], some matrix =>
        if functions.isEmpty || !takes functions [(x₀, x₁), (y₀, y₁)] then throw wrong
        pure (.function (x₀, x₁) (y₀, y₁) matrix, functions)
      | _, _ => throw wrong
    | 2, _ =>
      let functions ← readFunctions place (Gen.AxialShading.get place entries Gen.AxialShading.Function) 1 size limits
      match numbers Gen.AxialShading Gen.AxialShading.Coords, numbers Gen.AxialShading Gen.AxialShading.Domain with
      | some [x₀, y₀, x₁, y₁], some [t₀, t₁] =>
        if functions.isEmpty || !takes functions [(t₀, t₁)] then throw wrong
        pure (.axial ⟨x₀, y₀⟩ ⟨x₁, y₁⟩ (t₀, t₁) (isExtended Gen.AxialShading Gen.AxialShading.Extend), functions)
      | _, _ => throw wrong
    | 3, _ =>
      let functions ← readFunctions place (Gen.RadialShading.get place entries Gen.RadialShading.Function) 1 size limits
      match numbers Gen.RadialShading Gen.RadialShading.Coords, numbers Gen.RadialShading Gen.RadialShading.Domain with
      | some [x₀, y₀, r₀, x₁, y₁, r₁], some [t₀, t₁] =>
        if functions.isEmpty || !takes functions [(t₀, t₁)] || r₀ < 0 || r₁ < 0 then throw wrong
        pure (.radial ⟨x₀, y₀⟩ r₀ ⟨x₁, y₁⟩ r₁ (t₀, t₁) (isExtended Gen.RadialShading Gen.RadialShading.Extend), functions)
      | _, _ => throw wrong
    | type, .stream _ data => if 4 ≤ type && type ≤ 7 then readMesh place entries data type.toNat size limits else throw wrong
    | _, _ => throw wrong
  match space with
  | .pattern _ => throw wrong
  | .indexed base _ table =>
    if !functions.isEmpty then throw wrong
    let color (values : List Rat) := base.entryAt table ((space.nearest values).headD 0).floor.toNat
    let vertex (one : Vertex) : Vertex := { one with values := color one.values }
    let shape := match shape with
      | .triangles all => .triangles (all.map fun (a, b, c) => (vertex a, vertex b, vertex c))
      | .patches all => .patches (all.map fun patch => { patch with corners := patch.corners.map color })
      | shape => shape
    return { space := base, background := background.map color, box, functions, shape }
  | _ => return { space, background, box, functions, shape }

end Shading

/-! ## Patterns (8.7.1 to 8.7.3) -/

/-- The cell of a pattern of type 1 (8.7.3.1, table 74). -/
structure TilingPattern where
  /-- Its content has colors of its own (8.7.3.2; table 74: 0xfc6c1460, 0xa4d6ee20), or it is a stencil for the color that comes with the
  pattern (8.7.3.3: 0xe698ceec, 0xd6adc21a; table 74: 0x277579b4, 0x04be05b0). -/
  isColored : Bool
  /-- Whether the cells are a whole number of pixels from each other (table 74; `Layer.cellMatrix`). -/
  tilingType : Int
  /-- What of a cell is painted (table 74, 0x7e2889ca). -/
  box : Rectangle
  /-- From one cell to the next along both axes, never 0 (table 74, 0x094b77ad). -/
  xStep : Rat
  yStep : Rat
  /-- The names in its content are looked up here (table 74, 0x91656aa6). -/
  resources : Dictionary
  matrix : Transform
  content : ByteArray

/-- A pattern: a dictionary or a stream (8.7.1, 0x2e26e3d6) with its type (8.7.2, 0x1b2080c6) and a matrix from its own space to that of the
content stream whose resources have it, as that was in the beginning (8.3.2.4: 0x6299f261, 0xac78dce2; 8.7.2, 0x5fc56bf7). -/
inductive Pattern where
  /-- Type 1: a cell that is painted again and again (8.7.1, 0xd39f7b4e; 8.7.3.1: 0xb10d00ae, 0x959e2b45). -/
  | tiling (cell : TilingPattern)
  /-- Type 2: a shading (8.7.1, 0xee9e4a87; 8.7.4.1: 0x8c9782b0, 0xad736015; table 75, 0xdd9a3f35), with parameters of the graphics state
  (table 75, 0xdd3a19e4). -/
  | shading (shading : Shading) (matrix : Transform) (state : Dictionary)

namespace Pattern

def wrong : Stop := .wrong ⟨0, .pattern⟩

/-- The pattern that an object is. `resources` has the default color spaces of the content stream that uses it. -/
def read (place : Place) (resources : Dictionary) (object : Object) (limits : Limits := {}) : Except Stop Pattern := do
  let object := place.follow object
  let entries := object.entries
  match Gen.TilingPattern.get place entries Gen.TilingPattern.PatternType, object with
  | some (.integer 1), .stream _ data =>
    let get := Gen.TilingPattern.get place entries
    let number (entry : Entry) := (get entry).bind Object.number?
    let some (.integer paint) := get Gen.TilingPattern.PaintType | throw wrong
    let some (.integer tilingType) := get Gen.TilingPattern.TilingType | throw wrong
    let some box := (get Gen.TilingPattern.BBox).bind place.rectangle? | throw wrong
    let some matrix := (get Gen.TilingPattern.Matrix).bind place.matrix? | throw wrong
    match number Gen.TilingPattern.XStep, number Gen.TilingPattern.YStep with
    | some xStep, some yStep =>
      if xStep = 0 || yStep = 0 || !(paint == 1 || paint == 2) then throw wrong
      return .tiling {
        isColored := paint == 1, tilingType, box, xStep, yStep, matrix
        resources := ((get Gen.TilingPattern.Resources).map Object.entries).getD [], content := ← decoded place entries data limits }
    | _, _ => throw wrong
  | some (.integer 2), _ =>
    let get := Gen.ShadingPattern.get place entries
    let some own := get Gen.ShadingPattern.Shading | throw wrong
    let some matrix := (get Gen.ShadingPattern.Matrix).bind place.matrix? | throw wrong
    return .shading (← Shading.read place resources own limits) matrix (((get Gen.ShadingPattern.ExtGState).map Object.entries).getD [])
  | _, _ => throw wrong

/-- The places of the cells that can have something in an area of pattern space: the first one is at the origin, and all others are so many
steps from it (8.7.3.1: 0xfabe7825). In which order they are painted is open (0xca0aef60, `docs/open-points.md`): it is row after row
here. -/
def cellsIn (cell : TilingPattern) (area : Rectangle) : List Point :=
  let along (least greatest low high step : Rat) : List Rat :=
    let step := if step < 0 then -step else step
    -- The cell `i` reaches from `low + i step` to `high + i step`.
    let first := ((least - high) / step).ceil
    let last := ((greatest - low) / step).floor
    (List.range (last - first + 1).toNat).map fun (i : Nat) => ((first + i : Int) : Rat)
  let size (step : Rat) : Rat := if step < 0 then -step else step
  (along area.bottom area.top cell.box.bottom cell.box.top cell.yStep).flatMap fun j =>
    (along area.left area.right cell.box.left cell.box.right cell.xStep).map fun i => ⟨i * size cell.xStep, j * size cell.yStep⟩

end Pattern

end Pdf
