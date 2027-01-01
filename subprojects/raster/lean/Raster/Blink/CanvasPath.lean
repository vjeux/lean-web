import Raster.Blink.Geometry
import Raster.Skia.RoundRect

/-!
# The path of a canvas, in Chromium

What Blink makes of the calls that build a canvas's path (`CanvasPath` in
`third_party/blink/renderer/modules/canvas/canvas2d/canvas_path.cc`). All numbers are binary32 here: `number` makes them of those
that a script gives.

A path of one line or of one arc is kept as that, for Skia draws those by themselves. Any other call makes it a path like the
others. The steps of HTML that the calls follow are in the standard's section on building paths; where Chromium leaves them, the
functions say so.

Converted from Chromium 159.0.8154.112, from these files:

* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_path.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_path.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_2d_recorder_context.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_2d_recorder_context.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/geometry/path_builder.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/geometry/float_rounded_rect.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/geometry/skia_geometry_utils.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/base/numerics/angle_conversions.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/paint_op.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/paint_op_buffer.h>
-/

namespace Raster.Blink

open Skia

/-- An arc of a circle: from an angle on, in radians, clockwise if `sweep` is positive. -/
structure Arc where
  center : FPoint
  radius : Float32
  start : Float32
  sweep : Float32
  closed : Bool := false
deriving Inhabited, Repr

/-- What a path is, as long as it is one simple thing. -/
inductive Simple where
  | none
  /-- One call of `moveTo`. -/
  | point (p : FPoint)
  | line (p q : FPoint)
  | arc (a : Arc)
deriving Inhabited, Repr

/-- The path of a canvas. -/
structure CanvasPath where
  simple : Simple := .none
  /-- The steps of the path. If it is a simple thing, they are here only after something asked for them. -/
  builder : PathBuilder := {}
  /-- The canvas's matrix, if it has no inverse. Then the points of a line or a curve go through it when they are added, and
  arcs and rectangles are not added at all. -/
  flat : Option Transform := none
  /-- Whether the path is convex, if something has asked since it last changed: Skia remembers what it answers. -/
  convexity : Option Bool := none
  /-- Whether Skia is told that the path will not be drawn again. A new canvas says so, and what starts the steps anew
  forgets it. -/
  isVolatile : Bool := true
deriving Inhabited, Repr

/-- Why a call throws. -/
inductive Refusal where
  /-- An `IndexSizeError`: a radius of `arc`, `arcTo` or `ellipse` is below 0. -/
  | radius (r : Float32)
  /-- A `RangeError`: a radius of `roundRect` is below 0. -/
  | corner (r : Float32)
  /-- A `RangeError`: `roundRect` has less than one radius, or more than four. -/
  | corners (count : Nat)
deriving Inhabited, Repr

/-- What a call that can throw does. -/
abbrev Outcome := CanvasPath × Option Refusal

/-- `std::numbers::pi_v<float>`, `kTwoPiFloat` and `kPiOverTwoFloat` -/
def pi : Float32 := 3.1415927410125732422
def twoPi : Float32 := pi * 2
def halfPi : Float32 := pi / 2

/-- `RadToDeg` -/
def degrees (radians : Float32) : Float32 := radians * (180 / pi)

/-- `WebCoreFloatNearlyEqual` with 360, for a sweep of either sign. -/
def isWhole (sweep : Float32) : Bool := isNearZero ((if sweep.isFinite then sweep.abs else 0) - 360)

/-- The rectangle around an ellipse. -/
def around (center : FPoint) (rx ry : Float32) : FRect := ⟨center.x - rx, center.y - ry, center.x + rx, center.y + ry⟩

/-- `PathBuilder::AddEllipse`: an arc of an ellipse whose axes are horizontal and vertical. A whole one is two halves, for
Skia draws nothing for an arc of 360 degrees. -/
def addEllipse (b : PathBuilder) (center : FPoint) (rx ry start stop : Float32) : PathBuilder :=
  let oval := around center rx ry
  let (first, sweep) := (degrees start, degrees (stop - start))
  if isWhole sweep then
    let half : Float32 := if sweep < 0 then -180 else 180
    (b.arcTo oval first half false).arcTo oval (first + half) half false
  else b.arcTo oval first sweep false

namespace CanvasPath

def isEmpty (c : CanvasPath) : Bool :=
  c.builder.verbs.isEmpty && match c.simple with | .none => true | _ => false

/-- `UpdatePathFromLineOrArcIfNecessary`: the path with its steps, which is still the simple thing that it was. -/
def withSteps (c : CanvasPath) : CanvasPath :=
  if !c.builder.verbs.isEmpty then c
  else match c.simple with
    | .none => c
    | .point p => { c with builder := c.builder.moveTo p }
    | .line p q => { c with builder := (c.builder.moveTo p).lineTo q }
    | .arc a =>
      let b := addEllipse c.builder a.center a.radius a.radius a.start (a.start + a.sweep)
      { c with builder := if a.closed then b.close else b }

/-- `UpdatePathFromLineOrArcIfNecessaryForMutation`: the path as one that can become anything. -/
def general (c : CanvasPath) : CanvasPath := { c.withSteps with simple := .none }

/-- A call that makes the path a general one. What `f` holds must not hold the path, or its steps are copied. -/
def change (c : CanvasPath) (f : PathBuilder → PathBuilder) : CanvasPath :=
  let { builder, flat, isVolatile, .. } := c.general
  { builder := f builder, flat, isVolatile }

/-- `PathBuilder::Reset`: the path without steps. -/
def withoutSteps (c : CanvasPath) : CanvasPath := { c with builder := {}, convexity := none, isVolatile := false }

/-- `beginPath`: `Clear` -/
def clear (c : CanvasPath) : CanvasPath := { c.withoutSteps with simple := .none }

/-- What the canvas's matrix does to a point at once, if it does it at all. -/
def place (c : CanvasPath) (p : FPoint) : FPoint := (c.flat.map (·.map p)).getD p

def moveTo (c : CanvasPath) (p : FPoint) : CanvasPath :=
  if !p.isFinite then c
  else
    let p := c.place p
    if c.isEmpty then { c with simple := .point p } else c.change (·.moveTo p)

def lineTo (c : CanvasPath) (p : FPoint) : CanvasPath :=
  if !p.isFinite then c
  else
    let p := c.place p
    if c.isEmpty then { c.withoutSteps with simple := .line p p }
    else match c.simple with
      | .point q => { c.withoutSteps with simple := .line q p }
      | _ => c.change (·.lineTo p)

/-- A curve on an empty path begins at its first control point: here, where that is before the canvas's matrix. -/
def begun (b : PathBuilder) (p : FPoint) : PathBuilder := if b.verbs.isEmpty then b.moveTo p else b

def quadraticCurveTo (c : CanvasPath) (p q : FPoint) : CanvasPath :=
  if !(p.isFinite && q.isFinite) then c
  else
    let (p', q') := (c.place p, c.place q)
    c.change fun b => (begun b p).quadTo p' q'

def bezierCurveTo (c : CanvasPath) (p q r : FPoint) : CanvasPath :=
  if !(p.isFinite && q.isFinite && r.isFinite) then c
  else
    let (p', q', r') := (c.place p, c.place q, c.place r)
    c.change fun b => (begun b p).cubicTo p' q' r'

/-- `closePath`. A line from a point to itself goes away, and the point stays only if something has asked for the steps of the
path before. -/
def closePath (c : CanvasPath) : CanvasPath :=
  if c.isEmpty then c
  else match c.simple with
    | .line p q =>
      let line := Rect.between p q
      let steps := Rect.ofSkia (c.builder.path.bounds.getD ⟨0, 0, 0, 0⟩)
      if line.width == 0 && line.height == 0 && steps.width == 0 && steps.height == 0 then
        if c.builder.verbs.isEmpty then c.clear else c.clear.moveTo c.builder.last
      else c.change (·.close)
    | .arc a => if a.closed then c else { c.withoutSteps with simple := .arc { a with closed := true } }
    | _ => c.change (·.close)

/-- `CanonicalizeAngle`: both angles turned by whole circles, so that the first one is from 0 on and below 2π. -/
def fromZero (start stop : Float32) : Float32 × Float32 :=
  let first := fmod start twoPi
  let first :=
    if first < 0 then
      -- a tiny angle is lost in the sum
      let first := first + twoPi
      if twoPi ≤ first then first - twoPi else first
    else first
  (first, stop + (first - start))

/-- `AdjustEndAngle`: where an arc ends that goes one way and at most once around. HTML says so, but for an arc from 0 to 2π
that goes counterclockwise: it is a whole circle here. -/
def once (start stop : Float32) (counterclockwise : Bool) : Float32 :=
  if !counterclockwise && twoPi ≤ stop - start then start + twoPi
  else if counterclockwise && twoPi ≤ start - stop then start - twoPi
  else if !counterclockwise && stop < start then start + (twoPi - fmod (start - stop) twoPi)
  else if counterclockwise && start < stop then start - (twoPi - fmod (stop - start) twoPi)
  else stop

def arc (c : CanvasPath) (center : FPoint) (radius start stop : Float32) (counterclockwise : Bool) : Outcome :=
  if !(center.isFinite && radius.isFinite && start.isFinite && stop.isFinite) then (c, none)
  else if radius < 0 then (c, some (.radius radius))
  else if c.flat.isSome then (c, none)
  else if radius == 0 || start == stop then
    (c.general.lineTo ⟨center.x + radius * Libm.cos start, center.y + radius * Libm.sin start⟩, none)
  else
    let c := c.general
    let (start, stop) := fromZero start stop
    let stop := once start stop counterclockwise
    if c.isEmpty && 1 ≤ radius then ({ c with simple := .arc { center, radius, start, sweep := stop - start } }, none)
    else (c.change (addEllipse · center radius radius start stop), none)

/-- `DegenerateEllipse`: the lines that an ellipse without a width or a height is, to its start, each quarter and its end. -/
def thin (c : CanvasPath) (center : FPoint) (rx ry rotation start stop : Float32) (counterclockwise : Bool) : CanvasPath :=
  let turn := Transform.afterTurn {} (widen rotation)
  let to (c : CanvasPath) (angle : Float32) : CanvasPath :=
    let p := turn.map ⟨rx * Libm.cos angle, ry * Libm.sin angle⟩
    c.lineTo ⟨center.x + p.x, center.y + p.y⟩
  let c := to c start
  if (rx == 0 && ry == 0) || start == stop then c
  else
    -- an arc that goes around once has five quarters in it at most
    let rec quarters : (most : Nat) → (angle : Float32) → List Float32
      | 0, _ => []
      | most + 1, angle =>
        if counterclockwise && stop < angle then angle :: quarters most (angle - halfPi)
        else if !counterclockwise && angle < stop then angle :: quarters most (angle + halfPi)
        else []
    let first := start - fmod start halfPi
    to ((quarters 8 (if counterclockwise then first else first + halfPi)).foldl to c) stop

def ellipse (c : CanvasPath) (center : FPoint) (rx ry rotation start stop : Float32) (counterclockwise : Bool) : Outcome :=
  if !(center.isFinite && rx.isFinite && ry.isFinite && rotation.isFinite && start.isFinite && stop.isFinite) then (c, none)
  else if rx < 0 then (c, some (.radius rx))
  else if ry < 0 then (c, some (.radius ry))
  else if c.flat.isSome then (c, none)
  else
    let c := c.general
    let (start, stop) := fromZero start stop
    let stop := once start stop counterclockwise
    if rx == 0 || ry == 0 || start == stop then (c.thin center rx ry rotation start stop counterclockwise, none)
    else if rotation == 0 then (c.change (addEllipse · center rx ry start stop), none)
    else
      -- the path is turned back, so that the axes of the ellipse are straight, and then forth
      let turn := (Transform.shift (widen center.x) (widen center.y)).afterTurn (widen rotation)
      (c.change fun b => (addEllipse (b.transform turn.inverse.toSkia) ⟨0, 0⟩ rx ry start stop).transform turn.toSkia, none)

def arcTo (c : CanvasPath) (p q : FPoint) (radius : Float32) : Outcome :=
  if !(p.isFinite && q.isFinite && radius.isFinite) then (c, none)
  else if radius < 0 then (c, some (.radius radius))
  else
    let c := c.general
    let (p', q') := (c.place p, c.place q)
    let last := c.builder.last
    if c.builder.verbs.isEmpty then (c.change (·.moveTo p'), none)
    else if (p'.x == last.x && p'.y == last.y) || (p'.x == q'.x && p'.y == q'.y) || radius == 0 then (c.lineTo p, none)
    else (c.change (·.arcBetween p' q' radius), none)

def rect (c : CanvasPath) (x y width height : Float32) : CanvasPath :=
  if c.flat.isSome || !(x.isFinite && y.isFinite && width.isFinite && height.isFinite) then c
  else if width == 0 && height == 0 then c.moveTo ⟨x, y⟩
  else c.change (·.addRect ⟨x, y, x + width, y + height⟩)

/-- `roundRect`, with one radius to four, each by its x and y. A negative width or height turns the shape over. The new part
that follows begins at (x, y), after that was turned over. -/
def roundRect (c : CanvasPath) (x y width height : Float32) (radii : List FPoint) : Outcome :=
  if radii.length < 1 || 4 < radii.length then (c, some (.corners radii.length))
  else if c.flat.isSome || !(x.isFinite && y.isFinite && width.isFinite && height.isFinite) then (c, none)
  else
    let c := c.general
    match radii.find? fun r => !r.isFinite || r.x < 0 || r.y < 0 with
    | some r => (c, if !r.isFinite then none else some (.corner (if r.x < 0 then r.x else r.y)))
    | none =>
      if width == 0 || height == 0 then (c.change (·.addRect ⟨x, y, x + width, y + height⟩), none)
      else
        let radii := radii.map fun r => (⟨size r.x, size r.y⟩ : FPoint)
        let (ul, ur, lr, ll) := match radii with
          | [r] => (r, r, r, r)
          | [r, s] => (r, s, r, s)
          | [r, s, t] => (r, s, t, s)
          | r :: s :: t :: u :: _ => (r, s, t, u)
          | [] => (⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩)
        let (x, width, clockwise, ul, ur, lr, ll) :=
          if width < 0 then (x + width, -width, false, ur, ul, ll, lr) else (x, width, true, ul, ur, lr, ll)
        let (y, height, clockwise, ul, ur, lr, ll) :=
          if height < 0 then (y + height, -height, !clockwise, ll, lr, ur, ul) else (y, height, clockwise, ul, ur, lr, ll)
        let shape := RoundRect.of (Rect.of x y width height).toSkia ul ur lr ll
        (c.change fun b => (b.addRoundRect shape clockwise).moveTo ⟨x, y⟩, none)

/-- `BoundingRect` -/
def bounds (c : CanvasPath) : Rect :=
  match c.simple with
  | .point p => .between p p
  | .line p q => .between p q
  | .arc a => let r := around a.center a.radius a.radius; .between ⟨r.left, r.top⟩ ⟨r.right, r.bottom⟩
  | .none => .ofSkia (c.builder.path.bounds.getD ⟨0, 0, 0, 0⟩)

/-- `Path::Transform` on the path that is being made: a canvas whose matrix changes moves it the other way, so that it stays where
it is. -/
def transform (c : CanvasPath) (t : Transform) : CanvasPath := c.change (·.transform t.toSkia)

end CanvasPath

end Raster.Blink
