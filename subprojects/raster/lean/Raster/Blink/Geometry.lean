import Raster.Elementary
import Raster.Skia.Draw

/-!
# Numbers, rectangles and matrices, in Chromium

What Blink and Chromium's `gfx` compute between a script and Skia: `base/numerics/safe_conversions.h`,
`third_party/blink/renderer/platform/wtf/math_extras.h`, `ui/gfx/geometry/rect_f.cc` and
`third_party/blink/renderer/platform/transforms/affine_transform.cc`.

Converted from Chromium 159.0.8154.112, from these files:

* <https://github.com/chromium/chromium/blob/159.0.8154.112/base/numerics/safe_conversions.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/wtf/math_extras.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/transforms/affine_transform.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_2d_recorder_context.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/modules/canvas/canvas2d/canvas_2d_recorder_context.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/ui/gfx/geometry/rect_f.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/ui/gfx/geometry/size_f.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/ui/gfx/geometry/quad_f.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/ui/gfx/geometry/quad_f.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/ui/gfx/geometry/triangle_f.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/ui/gfx/geometry/skia_conversions.cc>
-/

namespace Raster.Blink

open Skia

/-- `base::saturated_cast<float>`: what the number of a script becomes. It is infinite beyond the largest binary32 number. -/
def number (x : Float) : Float32 :=
  if widen largest < x then .ofBits 0x7F800000 else if x < -widen largest then .ofBits 0xFF800000 else narrow x

/-- `ClampTo<float>`: the largest binary32 number stands for all beyond it. -/
def clamped (x : Float) : Float32 :=
  if widen largest ≤ x then largest else if x ≤ -widen largest then -largest else narrow x

/-! ## Rectangles -/

/-- `gfx::SizeF`: a side of a rectangle, which is none below 8/2²³. -/
def size (x : Float32) : Float32 := if x > 0.00000095367431640625 then x else 0

/-- `gfx::RectF`: a rectangle by its left upper corner and its sides. -/
structure Rect where
  x : Float32
  y : Float32
  width : Float32
  height : Float32
deriving Inhabited, Repr

namespace Rect

def of (x y width height : Float32) : Rect := ⟨x, y, size width, size height⟩

def right (r : Rect) : Float32 := r.x + r.width

def bottom (r : Rect) : Float32 := r.y + r.height

/-- `gfx::BoundingRect`: the rectangle between two points. A side that is rounded grows, for both points to be in it. -/
def between (p q : FPoint) : Rect :=
  let side (low high : Float32) : Float32 :=
    let side := high - low
    if low + side != high then least (nextUp side) largest else side
  let (left, top) := (least p.x q.x, least p.y q.y)
  .of left top (side left (greatest p.x q.x)) (side top (greatest p.y q.y))

/-- `SkRectToRectF` -/
def ofSkia (r : FRect) : Rect := between ⟨r.left, r.top⟩ ⟨r.right, r.bottom⟩

/-- `Outset`: a rectangle that is larger on each side. -/
def outset (r : Rect) (d : Float32) : Rect := ⟨r.x - d, r.y - d, size (r.width + (d + d)), size (r.height + (d + d))⟩

/-- `RectFToSkRect` -/
def toSkia (r : Rect) : FRect := ⟨r.x, r.y, r.right, r.bottom⟩

end Rect

/-! ## Matrices -/

/-- A matrix of binary64 numbers (`AffineTransform`): (x, y) goes to (a·x + c·y + e, b·x + d·y + f). -/
structure Transform where
  a : Float := 1
  b : Float := 0
  c : Float := 0
  d : Float := 1
  e : Float := 0
  f : Float := 0
deriving Inhabited, Repr

namespace Transform

/-- `IsIdentityOrTranslation` -/
def isShift (t : Transform) : Bool := t.a == 1 && t.b == 0 && t.c == 0 && t.d == 1

/-- `DoMultiply`: the matrix that does what `u` does and then what `t` does. -/
def mul (t u : Transform) : Transform :=
  if t.isShift then { u with e := t.e + u.e, f := t.f + u.f }
  else
    ⟨t.a * u.a + t.c * u.b, t.b * u.a + t.d * u.b, t.a * u.c + t.c * u.d, t.b * u.c + t.d * u.d,
      t.a * u.e + t.c * u.f + t.e, t.b * u.e + t.d * u.f + t.f⟩

/-- `setTransform`: the matrix of a canvas by the numbers of a script. One that is not finite changes nothing. -/
def ofScript (a b c d e f : Float) : Option Transform :=
  if [a, b, c, d, e, f].all Float.isFinite then
    let number (x : Float) : Float := widen (clamped x)
    some ⟨number a, number b, number c, number d, number e, number f⟩
  else none

/-- `Translation` -/
def shift (x y : Float) : Transform := { e := x, f := y }

/-- `RotateRadians`: what a turn by an angle and then `t` do. -/
def afterTurn (t : Transform) (angle : Float) : Transform :=
  let (c, s) := (Elementary.cos angle, Elementary.sin angle)
  t.mul ⟨c, s, -s, c, 0, 0⟩

/-- `Det` -/
def det (t : Transform) : Float := t.a * t.d - t.b * t.c

/-- `IsInvertible`: whether the determinant is neither too large nor too small a number. -/
def isInvertible (t : Transform) : Bool :=
  let exponent := (t.det.toBits >>> 52) &&& 0x7FF
  exponent != 0 && exponent != 0x7FF

/-- `Inverse` -/
def inverse (t : Transform) : Transform :=
  if t.isShift then .shift (-t.e) (-t.f)
  else if !t.isInvertible then {}
  else
    let det := t.det
    ⟨t.d / det, -t.b / det, -t.c / det, t.a / det, (t.c * t.f - t.d * t.e) / det, (t.b * t.e - t.a * t.f) / det⟩

/-- `operator==` -/
def isSame (t u : Transform) : Bool := t.a == u.a && t.b == u.b && t.c == u.c && t.d == u.d && t.e == u.e && t.f == u.f

/-- `IsIdentity` -/
def isIdentity (t : Transform) : Bool := t.isSame {}

/-- `Scale`: what a scale and then `t` do. -/
def afterScale (t : Transform) (x y : Float) : Transform := { t with a := t.a * x, b := t.b * x, c := t.c * y, d := t.d * y }

/-- `Translate`: what a move and then `t` do. -/
def afterShift (t : Transform) (x y : Float) : Transform := { t with e := t.e + (x * t.a + y * t.c), f := t.f + (x * t.b + y * t.d) }

/-- `ToSkMatrix` -/
def toSkia (t : Transform) : Matrix :=
  { sx := clamped t.a, kx := clamped t.c, tx := clamped t.e, ky := clamped t.b, sy := clamped t.d, ty := clamped t.f }

/-- `MapPoint` -/
def map (t : Transform) (p : FPoint) : FPoint :=
  let (x, y) := (widen p.x, widen p.y)
  ⟨clamped (t.a * x + t.c * y + t.e), clamped (t.b * x + t.d * y + t.f)⟩

/-- `MapRect`: the rectangle around where a rectangle goes. -/
def mapRect (t : Transform) (r : Rect) : Rect :=
  let r :=
    if t.isShift then let p := t.map ⟨r.x, r.y⟩; { r with x := p.x, y := p.y }
    else
      let corners := r.toSkia.corners.map t.map
      let side (pick : Float32 → Float32 → Float32) (of : FPoint → Float32) : Float32 :=
        match corners with
        | p :: rest => rest.foldl (fun x p => pick x (of p)) (of p)
        | [] => 0
      let (left, top) := (side least (·.x), side least (·.y))
      Rect.of left top (side greatest (·.x) - left) (side greatest (·.y) - top)
  -- the sides are finite too, however far the corners are from each other
  { r with width := least r.width largest, height := least r.height largest }

/-- `PointIsInTriangle`, by how much of each corner there is in the point. -/
def isInTriangle (p a b c : FPoint) : Bool :=
  let (ca, cb, cp) := (a - c, b - c, p - c)
  let (ax, ay, bx, by_, px, py) := (widen ca.x, widen ca.y, widen cb.x, widen cb.y, widen cp.x, widen cp.y)
  let whole := by_ * ax - bx * ay
  let u := (by_ * px - bx * py) / whole
  let v := (ax * py - ay * px) / whole
  0 ≤ u && 0 ≤ v && 0 ≤ 1.0 - u - v

/-- `RectContainsTransformedRect`: whether a rectangle that is moved covers a canvas of so many pixels. -/
def covers (t : Transform) (r : Rect) (width height : Nat) : Bool :=
  match r.toSkia.corners.map t.map with
  | [a, b, c, d] =>
    (Rect.of 0 0 (.ofNat width) (.ofNat height)).toSkia.corners.all fun p => isInTriangle p a b c || isInTriangle p a c d
  | _ => false

/-- `Canvas2DRecorderContext::ComputeDirtyRect`: whether a canvas of so many pixels draws what has these bounds at all. -/
def reaches (t : Transform) (bounds : Rect) (width height : Nat) : Bool :=
  !((t.mapRect bounds).toSkia.roundOut.inter ⟨0, 0, width, height⟩).isEmpty

end Transform

end Raster.Blink
