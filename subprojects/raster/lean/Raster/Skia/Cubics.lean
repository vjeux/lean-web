import Raster.Elementary
import Raster.Skia.Geometry

/-!
# Where a cubic curve is at a height

Skia finds the place on a curve that has a given y in binary64 numbers (`src/core/SkCubics.cpp`, `src/core/SkQuads.cpp`), by the
formulas for the roots of a polynomial, and by bisection where those are not precise enough.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkCubics.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkQuads.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkBezierCurves.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkGeometry.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkFloatingPoint.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkEdgeClipper.cpp>
-/

namespace Raster.Skia

/-- `sk_double_nearly_zero`. -/
def nearZero (x : Float) : Bool := x == 0 || x.abs < 1 / 8388608

/-- `sk_doubles_nearly_equal_ulps`: whether two numbers are 16 units in the last place apart at most. -/
def nearlySame (a b : Float) : Bool :=
  let magnitude (x : Float) : Float := .ofBits (x.toBits &&& 0x7FF0000000000000)
  let least : Float := .ofBits 0x0010000000000000
  let most := if magnitude a < least then least else magnitude a
  let most := if most < magnitude b then magnitude b else most
  a == b || (b - a).abs < most * (17 / 4503599627370496)

namespace Roots

/-- `SkQuads::Discriminant` of ax² - 2bx + c. -/
def discriminant (a b c : Float) : Float :=
  let bb := b * b
  let ac := a * c
  let rough := bb - ac
  if bb + ac ≤ 3 * rough.abs then rough
  else rough + (Float.fma b b (-bb) - Float.fma a c (-ac))

/-- `SkQuads::RootsReal`: where ax² + bx + c is 0. -/
def quadratic (a b c : Float) : List Float :=
  if a == 0 || 1e16 ≤ (b / a).abs then
    if nearZero b then if nearZero c then [0] else []
    else
      let x := -c / b
      if x.isFinite then [x] else []
  else
    let b := -0.5 * b
    let d := discriminant a b c
    if !d.isFinite || d < 0 then []
    else
      let (x, y) :=
        if d == 0 then (b / a, b / a)
        else
          let r := if 0 < b then b + d.sqrt else b - d.sqrt
          (r / a, c / r)
      let tidy (x : Float) : List Float := if nearZero x then [0] else if x.isFinite then [x] else []
      match tidy x ++ tidy y with
      | [x, y] => if nearlySame x y then [x] else [x, y]
      | roots => roots

/-- `nearly_equal`. -/
def same (x y : Float) : Bool := if nearZero x then nearZero y else nearlySame x y

/-- `SkCubics::RootsReal`: where ax³ + bx² + cx + d is 0. -/
def cubic (a b c d : Float) : List Float :=
  if if nearZero b then nearZero a else (a / b).abs < 1e-7 then quadratic b c d
  else if nearZero d then
    let roots := quadratic a b c
    if roots.any nearZero then roots else roots ++ [0]
  else if nearZero (a + b + c + d) then
    let roots := quadratic a (a + b) (-d)
    if roots.any (nearlySame · 1) then roots else roots ++ [1]
  else
    let (a, b, c) := let inverse := 1 / a; (b * inverse, c * inverse, d * inverse)
    let aa := a * a
    let q := (aa - b * 3) / 9
    let r := (2 * aa * a - 9 * a * b + 27 * c) / 54
    let rr := r * r
    let qqq := q * q * q
    let d := rr - qqq
    let third := a / 3
    if !d.isFinite then []
    else if d < 0 then
      let ratio := r / qqq.sqrt
      let angle := Elementary.acos (if ratio < -1 then -1 else if 1 < ratio then 1 else ratio)
      let pi : Float := 3.14159265358979323846264338327950288
      let root (angle : Float) : Float := -2 * q.sqrt * Elementary.cos (angle / 3) - third
      let x := root angle
      let y := root (angle + 2 * pi)
      let z := root (angle - 2 * pi)
      let roots := if same x y then [x] else [x, y]
      if roots.any (same · z) then roots else roots ++ [z]
    else
      let s := Elementary.cbrt (r.abs + d.sqrt)
      let s := if 0 < r then -s else s
      let s := if nearZero s then s else s + q / s
      let x := s - third
      let y := -s / 2 - third
      if !nearZero rr && nearlySame rr qqq && !same x y then [x, y] else [x]

/-- `SkCubics::EvalAt`. -/
def eval (a b c d t : Float) : Float := Float.fma t (Float.fma t (Float.fma t a b) c) d

/-- `SkCubics::RootsValidT`: the roots from 0 to 1, where those that are almost 0 or 1 count as 0 and 1. -/
def inside (roots : List Float) : List Float :=
  roots.foldl (init := []) fun found t =>
    if t ≤ 1.00005 && (1 ≤ t || nearlySame t 1) then if found.any (nearlySame · 1) then found else found ++ [1]
    else if -0.00005 ≤ t && (t ≤ 0 || nearZero t) then if found.any nearZero then found else found ++ [0]
    else if 0 < t && t < 1 then found ++ [t]
    else found

/-- `binary_search`: a root between two places, if the polynomial changes its sign there. -/
def bisect (value : Float → Float) (start stop : Float) : Option Float :=
  let left := value start
  let right := value stop
  let isZero (x : Float) : Bool := x.abs < 0.00000001
  if isZero left then some start
  else if !left.isFinite || !right.isFinite || (0 < left && 0 < right) || (left < 0 && right < 0) then none
  else
    let rec go : (steps : Nat) → (start stop : Float) → Option Float
      | 0, _, _ => none
      | steps + 1, start, stop =>
        let middle := (start + stop) / 2
        let here := value middle
        if isZero here then some middle
        else if (here < 0 && left < 0) || (0 < here && 0 < left) then go steps middle stop
        else go steps start middle
    go 1000 start stop

/-- `SkCubics::BinarySearchRootsValidT`: the roots from 0 to 1, one between each two places where the curve turns. -/
def byBisection (a b c d : Float) : List Float :=
  let turns := (quadratic (3 * a) (2 * b) c).filter fun t => 0 ≤ t && t ≤ 1
  let places := match turns with
    | [x, y] => if y < x then [0, y, x, 1] else [0, x, y, 1]
    | turns => 0 :: turns ++ [1]
  (places.zip places.tail).foldl (init := []) fun found (start, stop) =>
    match bisect (eval a b c d) start stop with
    | some t => if 0 ≤ t && !found.any (fun u => (u - t).abs < 0.00000001) then found ++ [t] else found
    | none => found

end Roots

namespace Cubic

/-- `first_axis_intersection` for y: a place where the curve has this height. -/
def at? (c : Cubic) (y : Float32) : Option Float :=
  let (y₀, y₁, y₂, y₃) := (widen c.p₀.y, widen c.p₁.y, widen c.p₂.y, widen c.p₃.y)
  let a := -y₀ + 3 * y₁ - 3 * y₂ + y₃
  let b := 3 * y₀ - 6 * y₁ + 3 * y₂
  let k := -3 * y₀ + 3 * y₁
  let d := y₀ - widen y
  let isRoot (t : Float) : Bool := (Roots.eval a b k d t).abs < 0.00001
  match Roots.inside (Roots.cubic a b k d) with
  | [] => none
  | roots => match roots.find? isRoot with
    | some t => some t
    | none => (Roots.byBisection a b k d).find? isRoot

/-- `SkBezierCubic::Subdivide`: the parts before and after t, computed in binary64. -/
def subdivide (c : Cubic) (t : Float) : Cubic × Cubic :=
  let coordinate (a b c d : Float32) : Float32 × Float32 × Float32 × Float32 × Float32 :=
    let mix (a b : Float) : Float := a + (b - a) * t
    let (ab, bc, cd) := (mix (widen a) (widen b), mix (widen b) (widen c), mix (widen c) (widen d))
    let (abc, bcd) := (mix ab bc, mix bc cd)
    (narrow ab, narrow abc, narrow (mix abc bcd), narrow bcd, narrow cd)
  let (x₁, x₂, x₃, x₄, x₅) := coordinate c.p₀.x c.p₁.x c.p₂.x c.p₃.x
  let (y₁, y₂, y₃, y₄, y₅) := coordinate c.p₀.y c.p₁.y c.p₂.y c.p₃.y
  (⟨c.p₀, ⟨x₁, y₁⟩, ⟨x₂, y₂⟩, ⟨x₃, y₃⟩⟩, ⟨⟨x₃, y₃⟩, ⟨x₄, y₄⟩, ⟨x₅, y₅⟩, c.p₃⟩)

/-- `mono_cubic_closestT`: the place where the height is nearest to y, by bisection, until it is a quarter away. -/
def closest (c : Cubic) (y : Float32) : Float32 :=
  let d := c.p₀.y
  let a := c.p₃.y + 3 * (c.p₁.y - c.p₂.y) - d
  let b := 3 * (c.p₂.y - c.p₁.y - c.p₁.y + d)
  let k := 3 * (c.p₁.y - d)
  let y := y - d
  let rec go : (steps : Nat) → (t step best least : Float32) → Float32
    | 0, _, _, best, _ => best
    | steps + 1, t, step, best, least =>
      let here := ((a * t + b) * t + k) * t
      let far := (here - y).abs
      let (best, least) := if far < least then (t, far) else (best, least)
      let next := if here < y then t + step else t + -step
      if 0.25 < least && t != next then go steps next (step * 0.5) best least else best
  -- the step is nothing after this many halvings
  go 200 0.5 0.25 0.5 (.ofBits 0x7F7FFFFF)

/-- `chop_mono_cubic_at_y`: the parts of the curve before and after it has the height y. -/
def chopAt (c : Cubic) (y : Float32) : Cubic × Cubic :=
  match c.at? y with
  | some t => c.subdivide t
  | none => c.chop (c.closest y)

end Cubic

end Raster.Skia
