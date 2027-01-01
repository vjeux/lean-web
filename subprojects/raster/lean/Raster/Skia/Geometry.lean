import Raster.Skia.Fixed

/-!
# Points and curves

What Skia does to a path's curves before it makes edges of them (`src/core/SkGeometry.cpp`), in the binary32 numbers that it
keeps paths in: it cuts them where they turn, so that every part only goes up or only goes down, and puts quadratic curves in
the place of conics. Each part starts at the very point where the one before it ends.

Everything is rounded, and in which order the sums are made matters for the last bit. So the functions keep Skia's order.

Converted from Skia at milestone 159, from this file:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkGeometry.cpp>
-/

namespace Raster.Skia

/-- A point in the numbers that Skia keeps paths in. -/
structure FPoint where
  x : Float32
  y : Float32
deriving Inhabited, Repr, BEq

namespace FPoint

/-- The point with x and y exchanged. -/
def flip (p : FPoint) : FPoint := ⟨p.y, p.x⟩

def isFinite (p : FPoint) : Bool := p.x.isFinite && p.y.isFinite

instance : Add FPoint where add p q := ⟨p.x + q.x, p.y + q.y⟩
instance : Sub FPoint where sub p q := ⟨p.x - q.x, p.y - q.y⟩
instance : HMul FPoint Float32 FPoint where hMul p k := ⟨p.x * k, p.y * k⟩

/-- The point a part of the way from `p` to `q`. -/
def mix (p q : FPoint) (t : Float32) : FPoint := p + (q - p) * t

/-- `SkPoint::CrossProduct`. -/
def cross (p q : FPoint) : Float32 := p.x * q.y - p.y * q.x

/-- `SkPoint::DotProduct`. -/
def dot (p q : FPoint) : Float32 := p.x * q.x + p.y * q.y

/-- `SkPointPriv::EqualsWithinTolerance`. -/
def isNear (p q : FPoint) : Bool := (p.x - q.x).abs ≤ 1 / 4096 && (p.y - q.y).abs ≤ 1 / 4096

/-- `SkPoint::Length`, in binary64 where binary32 is too small. -/
def length (p : FPoint) : Float32 :=
  let square := p.dot p
  if square.isFinite then square.sqrt
  else
    let (x, y) := (widen p.x, widen p.y)
    narrow (x * x + y * y).sqrt

end FPoint

/-- A quadratic Bézier curve. -/
structure Quad where
  p₀ : FPoint
  p₁ : FPoint
  p₂ : FPoint
deriving Inhabited, Repr, BEq

/-- A cubic Bézier curve. -/
structure Cubic where
  p₀ : FPoint
  p₁ : FPoint
  p₂ : FPoint
  p₃ : FPoint
deriving Inhabited, Repr, BEq

/-- A quadratic curve with a weight, which can be an arc of an ellipse (`SkConic`). -/
structure Conic where
  p₀ : FPoint
  p₁ : FPoint
  p₂ : FPoint
  w : Float32
deriving Inhabited, Repr, BEq

/-! ## Where a polynomial is zero -/

/-- `valid_unit_divide`: a quotient, if it is between 0 and 1 and neither of them. -/
def unitDivide (numer denom : Float32) : Option Float32 :=
  let (numer, denom) := if numer < 0 then (-numer, -denom) else (numer, denom)
  if denom == 0 || numer == 0 || denom ≤ numer then none
  else
    let r := numer / denom
    if r.isNaN || r == 0 then none else some r

/-- `SkFindUnitQuadRoots`: where ax² + bx + c is 0 between 0 and 1, from the lower one to the higher one. -/
def unitRoots (a b c : Float32) : List Float32 :=
  if a == 0 then (unitDivide (-c) b).toList
  else
    -- in binary64, so that nothing overflows
    let d := widen b * widen b - 4 * widen a * widen c
    let r := narrow d.sqrt
    if d < 0 || !r.isFinite then []
    else
      let q := if b < 0 then -(b - r) / 2 else -(b + r) / 2
      match unitDivide q a, unitDivide c q with
      | some x, some y => if y < x then [y, x] else if x == y then [x] else [x, y]
      | some x, none | none, some x => [x]
      | none, none => []

/-- `is_not_monotonic`: whether b is not between a and c, or is a itself. -/
def turns (a b c : Float32) : Bool :=
  let ab := a - b
  let bc := if ab < 0 then -(b - c) else b - c
  ab == 0 || bc < 0

/-! ## Quadratic curves -/

namespace Quad

def flip (q : Quad) : Quad := ⟨q.p₀.flip, q.p₁.flip, q.p₂.flip⟩

/-- `SkChopQuadAt`: the parts before and after t. -/
def chop (q : Quad) (t : Float32) : Quad × Quad :=
  let p₀₁ := q.p₀.mix q.p₁ t
  let p₁₂ := q.p₁.mix q.p₂ t
  let middle := p₀₁.mix p₁₂ t
  (⟨q.p₀, p₀₁, middle⟩, ⟨middle, p₁₂, q.p₂⟩)

/-- `SkChopQuadAtYExtrema`: the curve, or its two parts, each of which only goes up or only goes down. -/
def monotone (q : Quad) : List Quad :=
  let (a, b, c) := (q.p₀.y, q.p₁.y, q.p₂.y)
  if turns a b c then
    match unitDivide (a - b) (a - b - b + c) with
    | some t =>
      let (q₁, q₂) := q.chop t
      let y := q₁.p₂.y
      [{ q₁ with p₁.y := y }, { q₂ with p₁.y := y }]
    | none => [{ q with p₁.y := if (a - b).abs < (b - c).abs then a else c }]
  else [q]

end Quad

/-! ## Cubic curves -/

namespace Cubic

def flip (c : Cubic) : Cubic := ⟨c.p₀.flip, c.p₁.flip, c.p₂.flip, c.p₃.flip⟩

/-- `SkChopCubicAt`: the parts before and after t. -/
def chop (c : Cubic) (t : Float32) : Cubic × Cubic :=
  if t == 1 then (c, ⟨c.p₃, c.p₃, c.p₃, c.p₃⟩)
  else
    let ab := c.p₀.mix c.p₁ t
    let bc := c.p₁.mix c.p₂ t
    let cd := c.p₂.mix c.p₃ t
    let abc := ab.mix bc t
    let bcd := bc.mix cd t
    let middle := abc.mix bcd t
    (⟨c.p₀, ab, abc, middle⟩, ⟨middle, bcd, cd, c.p₃⟩)

/-- `SkChopCubicAt` for two places: the parts before `t`, between `t` and `u`, and after `u`. -/
def chopTwice (c : Cubic) (t u : Float32) : Cubic × Cubic × Cubic :=
  let (first, _) := c.chop t
  let (_, third) := c.chop u
  let inside (t u : Float32) : FPoint :=
    let ab := c.p₀.mix c.p₁ t
    let bc := c.p₁.mix c.p₂ t
    let cd := c.p₂.mix c.p₃ t
    (ab.mix bc t).mix (bc.mix cd t) u
  (first, ⟨first.p₃, inside t u, inside u t, third.p₀⟩, third)

/-- `SkChopCubicAtYExtrema`: the curve or its parts, each of which only goes up or only goes down. -/
def monotone (c : Cubic) : List Cubic :=
  let (y₀, y₁, y₂, y₃) := (c.p₀.y, c.p₁.y, c.p₂.y, c.p₃.y)
  match unitRoots (y₃ - y₀ + 3 * (y₁ - y₂)) (2 * (y₀ - y₁ - y₁ + y₂)) (y₁ - y₀) with
  | [t] =>
    let (c₁, c₂) := c.chop t
    let y := c₁.p₃.y
    [{ c₁ with p₂.y := y }, { c₂ with p₁.y := y }]
  | [t, u] =>
    let (c₁, c₂, c₃) := c.chopTwice t u
    let (y, z) := (c₁.p₃.y, c₂.p₃.y)
    [{ c₁ with p₂.y := y }, { c₂ with p₁.y := y, p₂.y := z }, { c₃ with p₁.y := z }]
  | _ => [c]

end Cubic

/-! ## Conics -/

namespace Conic

/-- `SkConic::chop`: the two halves, as Skia has them with `SK_SUPPORT_LEGACY_CONIC_CHOP`, which Chromium builds it with. -/
def halve (c : Conic) : Conic × Conic :=
  let scale := 1 / (1 + c.w)
  let w := (0.5 + c.w * 0.5 : Float32).sqrt
  let wp₁ := c.p₁ * c.w
  let middle := (c.p₀ + (wp₁ + wp₁) + c.p₂) * scale * (0.5 : Float32)
  let middle := if middle.isFinite then middle
    else
      let w := widen c.w
      let coordinate (a b c : Float32) : Float32 :=
        narrow ((widen a + w * 2 * widen b + widen c) * (1 / (1 + w) * 0.5))
      ⟨coordinate c.p₀.x c.p₁.x c.p₂.x, coordinate c.p₀.y c.p₁.y c.p₂.y⟩
  (⟨c.p₀, (c.p₀ + wp₁) * scale, middle, w⟩, ⟨middle, (wp₁ + c.p₂) * scale, c.p₂, w⟩)

/-- Whether b is between a and c. -/
def between (a b c : Float32) : Bool := (a - b) * (c - b) ≤ 0

/-- `subdivide`: 2ⁿ parts, each of which has the weight 1 instead of its own. A curve that only goes up or only goes down stays
one. -/
def subdivide : (n : Nat) → Conic → List Quad
  | 0, c => [⟨c.p₀, c.p₁, c.p₂⟩]
  | n + 1, c =>
    let (a, b) := c.halve
    let (y₀, y₂) := (c.p₀.y, c.p₂.y)
    let (a, b) :=
      if between y₀ c.p₁.y y₂ then
        let y := a.p₂.y
        let y := if between y₀ y y₂ then y else if (y - y₀).abs < (y - y₂).abs then y₀ else y₂
        let a := { a with p₂.y := y, p₁.y := if between y₀ a.p₁.y y then a.p₁.y else y₀ }
        let b := { b with p₀.y := y, p₁.y := if between y b.p₁.y y₂ then b.p₁.y else y₂ }
        (a, b)
      else (a, b)
    subdivide n a ++ subdivide n b

/-- `computeQuadPOW2`: how often to halve the curve, so that quadratic curves are near enough; at most five times. -/
def halvings (c : Conic) (tolerance : Float32) : Nat :=
  if !(c.p₀.isFinite && c.p₁.isFinite && c.p₂.isFinite) then 0
  else
    let a := c.w - 1
    let k := a / (4 * (2 + a))
    let x := k * (c.p₀.x - 2 * c.p₁.x + c.p₂.x)
    let y := k * (c.p₀.y - 2 * c.p₁.y + c.p₂.y)
    let rec count : (left : Nat) → (error : Float32) → Nat
      | 0, _ => 0
      | left + 1, error => if error ≤ tolerance then 0 else count left (error * 0.25) + 1
    count 5 (x * x + y * y).sqrt

/-- `chopIntoQuadsPOW2`. -/
def intoQuads (c : Conic) (n : Nat) : List Quad :=
  let (a, b) := c.halve
  -- a very large weight makes a corner
  let quads := if n == 5 && a.p₁.isNear a.p₂ && b.p₀.isNear b.p₁ then [⟨a.p₀, a.p₁, a.p₁⟩, ⟨a.p₁, a.p₁, b.p₂⟩]
    else subdivide n c
  if quads.all fun q => q.p₀.isFinite && q.p₁.isFinite && q.p₂.isFinite then quads
  else
    quads.mapIdx fun i q => ⟨if i == 0 then q.p₀ else c.p₁, c.p₁, if i + 1 == quads.length then q.p₂ else c.p₁⟩

/-- `SkAutoConicToQuads::computeQuads`: the quadratic curves that Skia draws in the place of a conic. -/
def quads (c : Conic) : List Quad :=
  if c.w ≤ 0 then [⟨c.p₀, ⟨(c.p₀.x + c.p₂.x) * 0.5, (c.p₀.y + c.p₂.y) * 0.5⟩, c.p₂⟩]
  else
    let c := { c with w := if 0 < c.w && c.w.isFinite then c.w else 1 }
    c.intoQuads (c.halvings 0.25)

end Conic

end Raster.Skia
