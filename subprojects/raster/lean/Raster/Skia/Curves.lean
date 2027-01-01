import Raster.Skia.PathBuilder

/-!
# Points, directions and bends of curves

What Skia's stroker and its dashes ask of a curve (`src/core/SkGeometry.cpp`): where it is at a part of the way, in which
direction it goes there, where it bends most, and its part between two places. All of it is in binary32, in Skia's order of
operations.

Converted from Skia at milestone 159, from this file:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkGeometry.cpp>
-/

namespace Raster.Skia

/-- `SkTPin`: a number between two others. What is no number becomes the lower one. -/
def pinned (x low high : Float32) : Float32 := greatest low (least x high)

/-- `SkPointPriv::DistanceToSqd` -/
def FPoint.squaredDistance (p q : FPoint) : Float32 := (p - q).dot (p - q)

/-- Whether a vector has no direction. -/
def FPoint.isZero (p : FPoint) : Bool := p.x == 0 && p.y == 0

/-- a t² + b t + c, for both coordinates (`SkQuadCoeff`). -/
structure Polynomial where
  a : FPoint
  b : FPoint
  c : FPoint

def Polynomial.eval (p : Polynomial) (t : Float32) : FPoint := (p.a * t + p.b) * t + p.c

namespace Quad

def polynomial (q : Quad) : Polynomial :=
  let b := q.p₁ - q.p₀
  ⟨q.p₂ - (q.p₁ + q.p₁) + q.p₀, b + b, q.p₀⟩

/-- `SkEvalQuadAt` -/
def eval (q : Quad) (t : Float32) : FPoint := q.polynomial.eval t

/-- `SkEvalQuadTangentAt`: the direction at a place, which is that from end to end where the control point is on this end. -/
def tangentAt (q : Quad) (t : Float32) : FPoint :=
  if (t == 0 && q.p₀ == q.p₁) || (t == 1 && q.p₁ == q.p₂) then q.p₂ - q.p₀
  else
    let b := q.p₁ - q.p₀
    let half := (q.p₂ - q.p₁ - b) * t + b
    half + half

/-- `SkFindQuadMaxCurvature`: where the curve bends most. -/
def sharpest (q : Quad) : Float32 :=
  let a := q.p₁ - q.p₀
  let b : FPoint := ⟨q.p₀.x - q.p₁.x - q.p₁.x + q.p₂.x, q.p₀.y - q.p₁.y - q.p₁.y + q.p₂.y⟩
  let (numer, denom) := (-a.dot b, b.dot b)
  if numer ≤ 0 then 0 else if denom ≤ numer then 1 else numer / denom

end Quad

namespace Conic

/-- `SkConicCoeff`: what the coordinates are divided by at a place, and those before that. -/
def parts (c : Conic) (t : Float32) : FPoint × Float32 :=
  let p := c.p₁ * c.w
  let b := p - c.p₀
  let above : Polynomial := ⟨c.p₂ - (p + p) + c.p₀, b + b, c.p₀⟩
  let d := (c.w - 1) + (c.w - 1)
  (above.eval t, ((0 - d) * t + d) * t + 1)

/-- `SkConic::evalAt` -/
def eval (c : Conic) (t : Float32) : FPoint :=
  let (p, w) := c.parts t
  ⟨p.x / w, p.y / w⟩

/-- `SkConic::evalTangentAt` -/
def tangentAt (c : Conic) (t : Float32) : FPoint :=
  if (t == 0 && c.p₀ == c.p₁) || (t == 1 && c.p₁ == c.p₂) then c.p₂ - c.p₀
  else
    let whole := c.p₂ - c.p₀
    let first := (c.p₁ - c.p₀) * c.w
    (⟨whole * c.w - whole, whole - first - first, first⟩ : Polynomial).eval t

/-- `SkConic::chopAt`: the parts before and after a place, if their numbers are finite. -/
def chop (c : Conic) (t : Float32) : Option (Conic × Conic) :=
  let interpolate (a b : Float32) : Float32 := a + (b - a) * t
  let cut (a b c : Float32) : Float32 × Float32 × Float32 :=
    let (ab, bc) := (interpolate a b, interpolate b c)
    (ab, interpolate ab bc, bc)
  let (x, y) := (cut c.p₀.x (c.p₁.x * c.w) c.p₂.x, cut c.p₀.y (c.p₁.y * c.w) c.p₂.y)
  let z := cut 1 c.w 1
  let middle : FPoint := ⟨x.2.1 / z.2.1, y.2.1 / z.2.1⟩
  let root := z.2.1.sqrt
  let first : Conic := ⟨c.p₀, ⟨x.1 / z.1, y.1 / z.1⟩, middle, z.1 / root⟩
  let second : Conic := ⟨middle, ⟨x.2.2 / z.2.2, y.2.2 / z.2.2⟩, c.p₂, z.2.2 / root⟩
  let isFinite (c : Conic) : Bool := c.p₀.isFinite && c.p₁.isFinite && c.p₂.isFinite && c.w.isFinite
  if isFinite first && isFinite second then some (first, second) else none

/-- `SkConic::chopAt` for two places: the part between them. -/
def between₂ (c : Conic) (t u : Float32) : Conic :=
  let general : Conic :=
    let ((p, pw), (q, qw), (r, rw)) := (c.parts t, c.parts ((t + u) / 2), c.parts u)
    let half : Float32 := 0.5
    let (m, mw) := (q + q - (p + r) * half, qw + qw - (pw + rw) * half)
    ⟨⟨p.x / pw, p.y / pw⟩, ⟨m.x / mw, m.y / mw⟩, ⟨r.x / rw, r.y / rw⟩, mw / (pw * rw).sqrt⟩
  if t == 0 && u == 1 then c
  else if t == 0 then ((c.chop u).map (·.1)).getD general
  else if u == 1 then ((c.chop t).map (·.2)).getD general
  else general

end Conic

/-! ## Cubic curves -/

/-- `solve_cubic_poly`: where a t³ + b t² + c t + d is 0, from the lowest place to the highest one, brought to between 0 and 1. -/
def cubicRoots (a b c d : Float32) (acos : Float32 → Float32) : List Float32 :=
  if isNearZero a then unitRoots b c d
  else
    let inverse := 1 / a
    let (a, b, c) := (b * inverse, c * inverse, d * inverse)
    let q := (a * a - b * 3) / 9
    let r := (2 * a * a * a - 9 * a * b + 27 * c) / 54
    let cube := q * q * q
    let rest := r * r - cube
    let third := a / 3
    if rest < 0 then
      let angle := acos (pinned (r / cube.sqrt) (-1) 1)
      let size := -2 * q.sqrt
      let turn : Float32 := 2 * 3.14159265
      let root (x : Float32) : Float32 := pinned (size * Libm.cos (x / 3) - third) 0 1
      let roots := [root angle, root (angle + turn), root (angle - turn)].mergeSort
      roots.foldr (fun r rest => if rest.head? == some r then rest else r :: rest) []
    else
      let size := Libm.pow (r.abs + rest.sqrt) 0.3333333
      let size := if 0 < r then -size else size
      let size := if size != 0 then size + q / size else size
      [pinned (size - third) 0 1]

namespace Cubic

/-- `SkEvalCubicAt` for a point. -/
def eval (c : Cubic) (t : Float32) : FPoint :=
  let three : Float32 := 3
  let a := c.p₃ + (c.p₁ - c.p₂) * three - c.p₀
  let b := (c.p₂ - (c.p₁ + c.p₁) + c.p₀) * three
  ((a * t + b) * t + (c.p₁ - c.p₀) * three) * t + c.p₀

/-- `eval_cubic_derivative`: a third of the derivative. -/
def derivativeAt (c : Cubic) (t : Float32) : FPoint :=
  let b := c.p₂ - (c.p₁ + c.p₁) + c.p₀
  (⟨c.p₃ + (c.p₁ - c.p₂) * (3 : Float32) - c.p₀, b + b, c.p₁ - c.p₀⟩ : Polynomial).eval t

/-- `SkEvalCubicAt` for a direction. -/
def tangentAt (c : Cubic) (t : Float32) : FPoint :=
  let orWhole (v : FPoint) : FPoint := if v.isZero then c.p₃ - c.p₀ else v
  if t == 0 && c.p₀ == c.p₁ then orWhole (c.p₂ - c.p₀)
  else if t == 1 && c.p₂ == c.p₃ then orWhole (c.p₃ - c.p₁)
  else c.derivativeAt t

/-- `SkFindCubicMaxCurvature`: the places where the curve bends most or least. -/
def sharpest (c : Cubic) (acos : Float32 → Float32) : List Float32 :=
  -- the product of the first and the second derivative
  let along (p q r s : Float32) : Float32 × Float32 × Float32 × Float32 :=
    let (a, b, c) := (q - p, r - 2 * q + p, s + 3 * (q - r) - p)
    (c * c, 3 * b * c, 2 * b * b + c * a, a * b)
  let (x, y) := (along c.p₀.x c.p₁.x c.p₂.x c.p₃.x, along c.p₀.y c.p₁.y c.p₂.y c.p₃.y)
  cubicRoots (x.1 + y.1) (x.2.1 + y.2.1) (x.2.2.1 + y.2.2.1) (x.2.2.2 + y.2.2.2) acos

/-- `SkFindCubicInflections`: where the curve goes over from bending to one side to the other side. -/
def inflections (c : Cubic) : List Float32 :=
  let two : Float32 := 2
  let a := c.p₁ - c.p₀
  let b := c.p₂ - c.p₁ * two + c.p₀
  let c := c.p₃ + (c.p₁ - c.p₂) * (3 : Float32) - c.p₀
  unitRoots (b.x * c.y - b.y * c.x) (a.x * c.y - a.y * c.x) (a.x * b.y - a.y * b.x)

/-- `SkFindCubicCusp`: where the curve comes to a point and turns around, if it does. -/
def cusp (c : Cubic) (acos : Float32 → Float32) : Option Float32 :=
  if c.p₀ == c.p₁ || c.p₂ == c.p₃ then none
  else
    -- whether two points are on one side of the line through two others
    let onOneSide (p q from_ to : FPoint) : Bool := 0 ≤ (to - from_).cross (p - from_) * (to - from_).cross (q - from_)
    if onOneSide c.p₀ c.p₁ c.p₂ c.p₃ || onOneSide c.p₂ c.p₃ c.p₀ c.p₁ then none
    else
      let size := (c.p₁.squaredDistance c.p₀ + c.p₂.squaredDistance c.p₁ + c.p₃.squaredDistance c.p₂) * 1e-8
      (c.sharpest acos).find? fun t => 0 < t && t < 1 && (let v := c.derivativeAt t; v.dot v < size)

/-- `SkChopCubicAt` for two places, of which the second one can be the end. -/
def chopTwoOrEnd (c : Cubic) (t u : Float32) : Cubic × Cubic × Cubic :=
  if u == 1 then
    let (first, second) := c.chop t
    (first, second, ⟨c.p₃, c.p₃, c.p₃, c.p₃⟩)
  else c.chopTwice t u

/-- `SkChopCubicAt`: the parts between some places. They are cut off two by two, each time from what is left. -/
def between (c : Cubic) (places : List Float32) : List Cubic :=
  go c 0 true places
where
  go (c : Cubic) (last : Float32) (isFirst : Bool) : List Float32 → List Cubic
    | [] => [c]
    | [t] =>
      let t := if isFirst then t else pinned ((t - last) / (1 - last)) 0 1
      let (a, b) := c.chop t
      [a, b]
    | t :: u :: rest =>
      let place (t : Float32) : Float32 := if isFirst then t else pinned ((t - last) / (1 - last)) 0 1
      let (a, b, d) := c.chopTwoOrEnd (place t) (place u)
      a :: b :: (if rest.isEmpty then [d] else go d u false rest)

end Cubic

end Raster.Skia
