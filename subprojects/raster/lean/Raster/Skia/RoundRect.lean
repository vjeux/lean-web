import Raster.Skia.PathBuilder

/-!
# Rounded rectangles

`SkRRect` (`src/core/SkRRect.cpp`, `src/core/SkScaleToSides.h`): a rectangle whose corners are quarters of ellipses. Radii that do
not fit beside each other are all made smaller by one factor, as CSS wants it, and then until their sum is no longer than the
side in floating point too.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkRRect.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScaleToSides.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathRawShapes.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathMakers.h>
-/

namespace Raster.Skia

/-- A rounded rectangle: the radii of its corners in both directions, clockwise from the left upper one. -/
structure RoundRect where
  rect : FRect
  upperLeft : FPoint := ⟨0, 0⟩
  upperRight : FPoint := ⟨0, 0⟩
  lowerRight : FPoint := ⟨0, 0⟩
  lowerLeft : FPoint := ⟨0, 0⟩
deriving Inhabited, Repr

/-- `flush_to_zero`: of two radii, the one that is nothing beside the other is none. -/
def flush (a b : Float32) : Float32 × Float32 := if a + b == a then (a, 0) else if a + b == b then (0, b) else (a, b)

/-- `AdjustRadii`: two radii on one side, after they were scaled, made to fit between its ends. -/
def fitRadii (scale : Float) (a b low high : Float32) : Float32 × Float32 :=
  let exact := widen high - widen low
  let limit := let rounded := widen (high - low); if rounded < exact then rounded else exact
  let (a, b) := if scale < 1 then (narrow (widen a * scale), narrow (widen b * scale)) else (a, b)
  let b := if high - b < low then nextDown (high - low) else b
  let a := if high < low + a then nextDown (high - low) else a
  if limit < widen (a + b) then
    -- the larger one gives way, one number at a time: numbers that are not negative are in the order of their bits
    let small := if b < a then b else a
    let rec shorten : (bits : Nat) → Float32
      | 0 => 0
      | bits + 1 =>
        let r := Float32.ofBits (bits + 1).toUInt32
        if limit < widen (r + small) then shorten bits else r
    let rest := narrow (limit - widen small)
    let large := if 0 < rest then shorten rest.toBits.toNat else rest
    if b < a then (large, small) else (small, large)
  else (a, b)

namespace RoundRect

/-- `clamp_to_zero`: a corner with one radius that is none has no other one either. -/
def square (p : FPoint) : FPoint := if p.x ≤ 0 || p.y ≤ 0 then ⟨0, 0⟩ else p

/-- `setRectRadii`: a rectangle with radii for its corners, as far as they fit. -/
def of (r : FRect) (upperLeft upperRight lowerRight lowerLeft : FPoint) : RoundRect :=
  let isFinite := r.left.isFinite && r.top.isFinite && r.right.isFinite && r.bottom.isFinite
  if !isFinite then ⟨⟨0, 0, 0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  else
    let rect := FRect.of ⟨r.left, r.top⟩ ⟨r.right, r.bottom⟩
    if !(rect.left < rect.right && rect.top < rect.bottom) then { rect }
    else if ![upperLeft, upperRight, lowerRight, lowerLeft].all (·.isFinite) then { rect }
    else
      let (a, b, c, d) := (square upperLeft, square upperRight, square lowerRight, square lowerLeft)
      let least (scale limit : Float) (p q : Float32) : Float :=
        let sum := widen p + widen q
        if limit < sum then (if limit / sum < scale then limit / sum else scale) else scale
      let (width, height) := (widen rect.right - widen rect.left, widen rect.bottom - widen rect.top)
      let scale := least (least (least (least 1 width a.x b.x) height b.y c.y) width c.x d.x) height d.y a.y
      let (ax, bx) := flush a.x b.x
      let (b_y, cy) := flush b.y c.y
      let (cx, dx) := flush c.x d.x
      let (dy, ay) := flush d.y a.y
      let (ax, bx) := fitRadii scale ax bx rect.left rect.right
      let (b_y, cy) := fitRadii scale b_y cy rect.top rect.bottom
      let (dx, cx) := fitRadii scale dx cx rect.left rect.right
      let (ay, dy) := fitRadii scale ay dy rect.top rect.bottom
      ⟨rect, square ⟨ax, ay⟩, square ⟨bx, b_y⟩, square ⟨cx, cy⟩, square ⟨dx, dy⟩⟩

/-- `setRectXY`: a rectangle whose corners all have the same radii, or as much of them as fits. -/
def ofRadii (r : FRect) (x y : Float32) : RoundRect :=
  if !(r.left.isFinite && r.top.isFinite && r.right.isFinite && r.bottom.isFinite) then ⟨⟨0, 0, 0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩, ⟨0, 0⟩⟩
  else
    let rect := FRect.of ⟨r.left, r.top⟩ ⟨r.right, r.bottom⟩
    let (width, height) := (rect.right - rect.left, rect.bottom - rect.top)
    let (x, y) := if x.isFinite && y.isFinite then (x, y) else (0, 0)
    let (x, y) :=
      if width < x + x || height < y + y then
        let scale := least (width / (x + x)) (height / (y + y))
        (least (x * scale) (middle (-rect.left) rect.right), least (y * scale) (middle (-rect.top) rect.bottom))
      else (x, y)
    if !(rect.left < rect.right && rect.top < rect.bottom) || x ≤ 0 || y ≤ 0 then { rect }
    else ⟨rect, ⟨x, y⟩, ⟨x, y⟩, ⟨x, y⟩, ⟨x, y⟩⟩

/-- `kRect_Type`, `kEmpty_Type`: whether no corner is round. -/
def isRect (r : RoundRect) : Bool :=
  [r.upperLeft, r.upperRight, r.lowerRight, r.lowerLeft].all fun p => p.x == 0 || p.y == 0

/-- `kOval_Type`: whether nothing is left of the sides. -/
def isOval (r : RoundRect) : Bool :=
  let isLike (p : FPoint) : Bool := p == r.upperLeft
  !r.isRect && isLike r.upperRight && isLike r.lowerRight && isLike r.lowerLeft &&
    middle (-r.rect.left) r.rect.right ≤ r.upperLeft.x && middle (-r.rect.top) r.rect.bottom ≤ r.upperLeft.y

end RoundRect

/-- `addRRect`, from one of the eight ends of the corners on: from where the left upper one ends, with 0. -/
def PathBuilder.addRoundRect (b : PathBuilder) (r : RoundRect) (clockwise : Bool := true) (first : Nat := 0) : PathBuilder :=
  let s := r.rect
  if r.isRect then b.addRect s clockwise ((first + 1) / 2)
  else if r.isOval then b.addOval s clockwise (first / 2)
  else
    let ends := around [⟨s.left + r.upperLeft.x, s.top⟩, ⟨s.right - r.upperRight.x, s.top⟩, ⟨s.right, s.top + r.upperRight.y⟩,
      ⟨s.right, s.bottom - r.lowerRight.y⟩, ⟨s.right - r.lowerRight.x, s.bottom⟩, ⟨s.left + r.lowerLeft.x, s.bottom⟩,
      ⟨s.left, s.bottom - r.lowerLeft.y⟩, ⟨s.left, s.top + r.upperLeft.y⟩] clockwise first 9
    let corners := (around s.corners clockwise (first / 2 + if clockwise then 0 else 1) 5).tail
    match ends with
    | [p₀, p₁, p₂, p₃, p₄, p₅, p₆, p₇, p₈] =>
      let turn (c p : Option FPoint) : Verb := .conic (c.getD ⟨0, 0⟩) (p.getD ⟨0, 0⟩) 0.707106781
      let corner (i : Nat) (p : FPoint) : Verb := turn corners[i]? (some p)
      if (first % 2 == 1) != clockwise then
        b.addShape [.move p₀, .line p₁, corner 0 p₂, .line p₃, corner 1 p₄, .line p₅, corner 2 p₆, .line p₇, corner 3 p₈, .close]
      else
        -- closing it is the last line
        b.addShape [.move p₀, corner 0 p₁, .line p₂, corner 1 p₃, .line p₄, corner 2 p₅, .line p₆, corner 3 p₇, .close]
    | _ => b

end Raster.Skia
