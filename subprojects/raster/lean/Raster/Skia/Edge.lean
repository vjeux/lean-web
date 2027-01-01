import Raster.Skia.Geometry

/-!
# Edges

What Skia's scan converter walks along (`src/core/SkAnalyticEdge.{h,cpp}`): the sides of a shape, each going down, with its
place at the current height, its slope, and the heights between which it runs. Heights are snapped to quarters of a pixel.

A curve is a row of such sides, made one after the other by forward differences in fixed point: `Edge.update` takes the next
one. So a curve's edge holds the state of its differences.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkAnalyticEdge.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkAnalyticEdge.cpp>
-/

namespace Raster.Skia

/-- What a quadratic edge has left to make (`SkAnalyticQuadraticEdge`). -/
structure QuadState where
  /-- How many of its sides are to come. -/
  left : Nat
  shift : Int32
  x : Fixed
  y : Fixed
  dx : Fixed
  dy : Fixed
  ddx : Fixed
  ddy : Fixed
  lastX : Fixed
  lastY : Fixed
  snappedX : Fixed
  snappedY : Fixed
deriving Inhabited, Repr

/-- What a cubic edge has left to make (`SkAnalyticCubicEdge`). -/
structure CubicState where
  left : Nat
  shift : Int32
  toFixed : Int32
  x : Fixed
  y : Fixed
  dx : Fixed
  dy : Fixed
  ddx : Fixed
  ddy : Fixed
  dddx : Fixed
  dddy : Fixed
  lastX : Fixed
  lastY : Fixed
  snappedY : Fixed
deriving Inhabited, Repr

/-- What kind of segment an edge comes from, with what is left of it. -/
inductive Kind where
  | line
  | quadratic (state : QuadState)
  | cubic (state : CubicState)
deriving Inhabited, Repr

/-- One side of a shape (`SkAnalyticEdge`). -/
structure Edge where
  /-- Where it is at the height `y`. -/
  x : Fixed
  /-- How far it goes to the right in one row. -/
  dx : Fixed
  upperX : Fixed
  y : Fixed
  upperY : Fixed
  lowerY : Fixed
  /-- How far it goes down in one column, without its sign. -/
  dy : Fixed
  /-- 1 if the path went down here, −1 if it went up. -/
  winding : Int32
  kind : Kind
deriving Inhabited, Repr

namespace Edge

/-- Whether all sides of the edge's curve are made. -/
def isLastSide (e : Edge) : Bool :=
  match e.kind with
  | .line => true
  | .quadratic q => q.left == 0
  | .cubic c => c.left == 0

/-- `setLine`: the edge between two points, or nothing if they are at the same height after snapping. -/
def ofLine (p₀ p₁ : FPoint) : Option Edge :=
  let place (v : Float32) : Fixed := ofDot6 (truncate (v * 4 * 64)) >>> 2
  let (x₀, y₀, x₁, y₁) := (place p₀.x, snapY (place p₀.y), place p₁.x, snapY (place p₁.y))
  let (x₀, y₀, x₁, y₁, winding) := if y₁ < y₀ then (x₁, y₁, x₀, y₀, -1) else (x₀, y₀, x₁, y₁, 1)
  let dy := toDot6 (y₁ - y₀)
  if dy == 0 then none
  else
    let dx := toDot6 (x₁ - x₀)
    let slope := quickDiv dx dy
    let size := abs slope
    some {
      x := x₀, dx := slope, upperX := x₀, y := y₀, upperY := y₀, lowerY := y₁
      dy := if dx == 0 || slope == 0 then maxInt else if size < 1024 then quickInverse size else abs (quickDiv dy dx)
      winding, kind := .line }

/-- `updateLine`: the edge along its curve's next side, and whether that side has any height. -/
def alongSide (e : Edge) (x₀ y₀ x₁ y₁ slope : Fixed) : Edge × Bool :=
  let (x₀, y₀, x₁, y₁, winding) := if y₁ < y₀ then (x₁, y₁, x₀, y₀, -e.winding) else (x₀, y₀, x₁, y₁, e.winding)
  let dx := toDot6 (x₁ - x₀)
  let dy := toDot6 (y₁ - y₀)
  if dy == 0 then ({ e with winding }, false)
  else
    let size := abs (toDot6 slope)
    ({ e with
        x := x₀, dx := slope, upperX := x₀, y := y₀, upperY := y₀, lowerY := y₁, winding
        dy := if dx == 0 || slope == 0 then maxInt else if size < 1024 then quickInverse size else abs (quickDiv dy dx) },
      true)

/-- One step of `updateQuadratic`: the next side that has a height, if any is left. `count` is how many sides are to come. -/
def nextQuadratic (e : Edge) (q : QuadState) : (count : Nat) → (x y dx dy : Fixed) → Edge × Bool
  | 0, _, _, _, _ => (e, false)
  | count + 1, x, y, dx, dy =>
    let slopeTo (x' y' : Fixed) : Fixed :=
      let height := toDot6 (y' - q.snappedY)
      if height == 0 then maxInt else quickDiv (toDot6 (x' - q.snappedX)) height
    let (newX, newY, snappedX, snappedY, slope, dx', dy') :=
      if count == 0 then (q.lastX, q.lastY, q.lastX, q.lastY, slopeTo q.lastX q.lastY, dx, dy)
      else
        let newX := x + (dx >>> q.shift)
        let newY := y + (dy >>> q.shift)
        -- heights go to whole rows where the curve is steep, and to quarters elsewhere
        if 131072 ≤ abs (dy >>> q.shift) && (abs dx).toInt64 < (abs dy).toInt64 <<< 6 then
          let slope := slopeTo newX newY
          let snappedY := min q.lastY (roundFixed newY)
          (newX, newY, newX - mul slope (newY - snappedY), snappedY, slope, dx + q.ddx, dy + q.ddy)
        else
          let snappedY := min q.lastY (snapY newY)
          (newX, newY, newX, snappedY, slopeTo newX snappedY, dx + q.ddx, dy + q.ddy)
    let (e, made) := if slope < maxInt then e.alongSide q.snappedX q.snappedY snappedX snappedY slope else (e, false)
    if made || count == 0 then
      let q := { q with left := count, x := newX, y := newY, dx := dx', dy := dy', snappedX, snappedY }
      ({ e with kind := .quadratic q }, made)
    else nextQuadratic e q count newX newY dx' dy'

/-- `updateCubic`. -/
def nextCubic (e : Edge) : (count : Nat) → CubicState → Edge × Bool
  | 0, c => ({ e with kind := .cubic { c with left := 0 } }, false)
  | count + 1, c =>
    let (newX, newY, next) :=
      if count == 0 then (c.lastX, c.lastY, c)
      else (c.x + (c.dx >>> c.toFixed), c.y + (c.dy >>> c.toFixed),
        { c with
          dx := c.dx + (c.ddx >>> c.shift), ddx := c.ddx + c.dddx
          dy := c.dy + (c.ddy >>> c.shift), ddy := c.ddy + c.dddy })
    -- fixed point does not always go down where the curve does
    let newY := if newY < c.y then c.y else newY
    let snappedY := snapY newY
    let (snappedY, left) := if c.lastY < snappedY then (c.lastY, 0) else (snappedY, count)
    let height := toDot6 (snappedY - c.snappedY)
    let slope := if height == 0 then maxInt else divDot6 (toDot6 (newX - c.x)) height
    let (e, made) := e.alongSide c.x c.snappedY newX snappedY slope
    let next := { next with x := newX, y := newY, snappedY, left }
    if made || left == 0 then ({ e with kind := .cubic next }, made) else nextCubic e count next

/-- `update`: the edge along its next side, and whether there is one. -/
def update (e : Edge) : Edge × Bool :=
  match e.kind with
  | .line => (e, false)
  | .quadratic q => if q.left == 0 then (e, false) else e.nextQuadratic q q.left q.x q.y q.dx q.dy
  | .cubic c => if c.left == 0 then (e, false) else e.nextCubic c.left c

/-- `keepContinuous`: the next side starts where this one ended up. -/
def keepContinuous (e : Edge) : Edge :=
  match e.kind with
  | .line => e
  | .quadratic q => { e with kind := .quadratic { q with snappedX := e.x, snappedY := e.y } }
  | .cubic c => { e with kind := .cubic { c with x := e.x, snappedY := e.y } }

/-- `cheap_distance`: an approximation of the length of a vector. -/
def distance (dx dy : Dot6) : Dot6 :=
  let dx := abs dx
  let dy := abs dy
  if dy < dx then dx + (dy >>> 1) else dy + (dx >>> 1)

/-- `diff_to_shift`: how often to halve a curve that is this far from its chord. -/
def halvings (dx dy : Dot6) (scale : Int32) : Int32 :=
  let far := (distance dx dy + ((1 : Int32) <<< (2 + scale))) >>> (3 + scale)
  (32 - leadingZeros far) >>> 1

/-- The largest number of halvings, `MAX_COEFF_SHIFT`: a curve has at most 64 sides. -/
def mostHalvings : Int32 := 6

/-- `setQuadratic`: the edge of a curve that only goes up or only down, along its first side with a height. -/
def ofQuad (c : Quad) : Option Edge :=
  let place (v : Float32) : Dot6 := truncate (v * 256)
  let (x₀, y₀, x₁, y₁, x₂, y₂) := (place c.p₀.x, place c.p₀.y, place c.p₁.x, place c.p₁.y, place c.p₂.x, place c.p₂.y)
  let (x₀, y₀, x₂, y₂, (winding : Int32)) := if y₂ < y₀ then (x₂, y₂, x₀, y₀, -1) else (x₀, y₀, x₂, y₂, 1)
  if roundDot6 y₀ == roundDot6 y₂ then none
  else
    let shift := halvings (((x₁ <<< 1) - x₀ - x₂) >>> 2) (((y₁ <<< 1) - y₀ - y₂) >>> 2) 2
    let shift := if shift == 0 then 1 else if mostHalvings < shift then mostHalvings else shift
    -- half of the second and of the first coefficient, so that they fit
    let ax := (x₀ - x₁ - x₁ + x₂) <<< 9
    let bx := ofDot6 (x₁ - x₀)
    let ay := (y₀ - y₁ - y₁ + y₂) <<< 9
    let b_y := ofDot6 (y₁ - y₀)
    let y := snapY (ofDot6 y₀ >>> 2)
    let q : QuadState := {
      left := 1 <<< shift.toInt.toNat
      shift := shift - 1
      x := ofDot6 x₀ >>> 2, y
      dx := (bx + (ax >>> shift)) >>> 2, dy := (b_y + (ay >>> shift)) >>> 2
      ddx := (ax >>> (shift - 1)) >>> 2, ddy := (ay >>> (shift - 1)) >>> 2
      lastX := ofDot6 x₂ >>> 2, lastY := snapY (ofDot6 y₂ >>> 2)
      snappedX := ofDot6 x₀ >>> 2, snappedY := y }
    let (e, made) := ({ (default : Edge) with winding, kind := .quadratic q } : Edge).update
    if made then some e else none

/-- `cubic_delta_from_line`: how far a cubic is from its chord at its thirds, about. -/
def fromChord (a b c d : Dot6) : Dot6 :=
  max (abs (((a * 8 - b * 15 + 6 * c + d) * 19) >>> 9)) (abs (((a + 6 * b - c * 15 + d * 8) * 19) >>> 9))

/-- The first differences of one coordinate of a cubic: the first, the second and the third. -/
def cubicDifferences (a b c d : Dot6) (shift up : Int32) : Fixed × Fixed × Fixed :=
  let B := (3 * (b - a)) <<< up
  let C := (3 * (a - b - b + c)) <<< up
  let D := (d + 3 * (b - c) - a) <<< up
  let third := (3 * D.toInt64) >>> (shift - 1).toInt64
  (B + (C >>> shift) + (D >>> (2 * shift)), (2 * C.toInt64 + third).toInt32, third.toInt32)

/-- `setCubic`. -/
def ofCubic (c : Cubic) : Option Edge :=
  let place (v : Float32) : Dot6 := truncate (v * 256)
  let (x₀, y₀, x₁, y₁) := (place c.p₀.x, place c.p₀.y, place c.p₁.x, place c.p₁.y)
  let (x₂, y₂, x₃, y₃) := (place c.p₂.x, place c.p₂.y, place c.p₃.x, place c.p₃.y)
  let (x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃, (winding : Int32)) :=
    if y₃ < y₀ then (x₃, y₃, x₂, y₂, x₁, y₁, x₀, y₀, -1) else (x₀, y₀, x₁, y₁, x₂, y₂, x₃, y₃, 1)
  if roundDot6 y₀ == roundDot6 y₃ then none
  else
    let shift := halvings (fromChord x₀ x₁ x₂ x₃) (fromChord y₀ y₁ y₂ y₃) 2 + 1
    let shift := if mostHalvings < shift then mostHalvings else shift
    let (up, down) := if shift + 6 - 10 < 0 then (10 - shift, 0) else ((6 : Int32), shift + 6 - 10)
    let (dx, ddx, dddx) := cubicDifferences x₀ x₁ x₂ x₃ shift up
    let (dy, ddy, dddy) := cubicDifferences y₀ y₁ y₂ y₃ shift up
    let y := snapY (ofDot6 y₀ >>> 2)
    let c : CubicState := {
      left := 1 <<< shift.toInt.toNat
      shift, toFixed := down
      x := ofDot6 x₀ >>> 2, y
      dx := dx >>> 2, dy := dy >>> 2, ddx := ddx >>> 2, ddy := ddy >>> 2, dddx := dddx >>> 2, dddy := dddy >>> 2
      lastX := ofDot6 x₃ >>> 2, lastY := snapY (ofDot6 y₃ >>> 2)
      snappedY := y }
    let (e, made) := ({ (default : Edge) with winding, kind := .cubic c } : Edge).update
    if made then some e else none

/-- `goY`: the edge at another height. -/
def goTo (e : Edge) (y : Fixed) : Edge :=
  if y == e.y + one then { e with x := satAdd e.x e.dx, y }
  else if y == e.y then e
  else { e with x := pin (e.upperX.toInt64 + ((e.dx.toInt64 * (y - e.upperY).toInt64) >>> 16)), y }

/-- `goY` with a shift: down by one row, a half (1) or a quarter (2) of it. -/
def goDown (e : Edge) (y : Fixed) (shift : Int32) : Edge :=
  { e with x := satAdd e.x (e.dx >>> shift), y }

end Edge

end Raster.Skia
