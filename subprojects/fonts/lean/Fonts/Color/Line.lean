import Fonts.Color.Blend

/-!
# Color lines and gradients

A color line has a color for every number (`colr#color-lines`), and a gradient has a number for every point: along a line, by circles between
two others, or by the angle around a center (`colr#linear-gradients`, `colr#radial-gradients`, `colr#sweep-gradients`).
-/

namespace Fonts.Colr

open Raster

/-- The colors at some offsets, and what is left and right of them.
[`colr#color-lines/1-4,6`, `colr#color-references-colorstop-and-colorline/12-14,20,26-28`, `colr#gradients/3`] -/
structure Line where
  extend_ : Nat := Extend.EXTEND_PAD
  /-- In the order of the font, with the offsets that they have in the instance. -/
  stops : List (Rat × Color) := []
deriving Repr, Inhabited

namespace Line

/-- The stops in the order of their offsets (`colr#color-lines/17,18`, `colr#color-references-colorstop-and-colorline/23,25`), and those with the
same offset as the font has them (`colr#color-lines/27`).
[`colr#color-lines/19`, `colr#color-references-colorstop-and-colorline/24`] -/
def sorted (l : Line) : List (Rat × Color) := l.stops.mergeSort fun a b => a.1 ≤ b.1

/-- Whether the line can be drawn (`colr#color-lines/43`): one that repeats needs a length. -/
def isWellFormed (l : Line) : Bool := match l.sorted.head?, l.sorted.getLast? with
  | some (first, _), some (last, _) => l.stops.length = 1 || first < last || !([Extend.EXTEND_REPEAT, Extend.EXTEND_REFLECT].contains l.extend_)
  | _, _ => true

/-- The place between the first and the last stop that has the color of an offset outside of them. In repetitions above the line the last stop
belongs to each of them, and in those below it the first one.
[`colr#color-lines/24,32,35,36`] -/
def inside (extend_ : Nat) (first last t : Rat) : Rat :=
  let w := last - first
  if w = 0 ∨ (first ≤ t ∧ t ≤ last) then t
  else
    let far := if t > last then t - last else first - t
    -- how many lines away it is, and how far into that one
    let k := (far / w).ceil
    let rest := far - (k - 1) * w
    if extend_ = Extend.EXTEND_REPEAT then if t > last then first + rest else last - rest
    else if extend_ = Extend.EXTEND_REFLECT then
      let isTurned := k % 2 = 1
      if t > last then if isTurned then last - rest else first + rest
      else if isTurned then first + rest else last - rest
    else t

/-- The color at a number. Between two stops it is between their colors. Of several stops at one offset the first counts below it, and the last
one at it and above (`colr#color-lines/25,26`). Without stops it is clear, one stop is the color of the whole line, and an extension that is
not known is the nearest stop (`colr#color-references-colorstop-and-colorline/31`).
[`colr#color-lines/5,10-12,14,15,20,21,28,30,42`, `colr/Extend enumeration/1`, `cpal#interpolation-of-colors/2,3`] -/
def color (l : Line) (t : Rat) : Color :=
  let stops := l.sorted
  let t := match stops.head?, stops.getLast? with
    | some (first, _), some (last, _) => inside l.extend_ first last t
    | _, _ => t
  -- the last stop that is not above the number, and the first one that is
  match (stops.filter (·.1 ≤ t)).getLast?, stops.find? (·.1 > t) with
  | some (a, before), some (b, after) => mix before after ((t - a) / (b - a))
  | some (_, only), none | none, some (_, only) => only
  | none, none => .clear

end Line

/-! ## Gradients: the number of a point, or nothing where nothing is painted -/

/-- Along the line from `p₀` to `p₁`, where all points on a line in the direction of `p₂` have the same number (`colr#linear-gradients`). With
two points that are the same, or all three on one line, there is no gradient (`colr#linear-gradients/12,13`).
[`colr#linear-gradients/1-9,11`] -/
def linear? (p₀ p₁ p₂ p : Point) : Option Rat :=
  let cross (a b : Point) : Rat := (a.x - p₀.x) * (b.y - p₀.y) - (a.y - p₀.y) * (b.x - p₀.x)
  let whole := cross p₁ p₂
  if whole = 0 then none else some (cross p p₂ / whole)

/-- By circles from one to another (`colr#radial-gradients`, `colr#radial-gradients/7`): the greatest number whose circle goes through the point
and has a radius above 0. The circle of `ω` has its center and its radius on the way from the first to the second, so `ω` solves an equation of
the second degree, `a ω² - 2 b ω + c = 0`. Two circles that are the same have `a` and `b` 0 and paint nothing; a radius can be below 0 in an instance.
[`colr#radial-gradients/1-3,6,9-11,13-16,18,19,21,31,38,41,42,45,46,63,64,66,68,70-72`] -/
def radial? (c₀ : Point) (r₀ : Rat) (c₁ : Point) (r₁ : Rat) (p : Point) : Option Rat :=
  let (dx, dy, dr) := (c₁.x - c₀.x, c₁.y - c₀.y, r₁ - r₀)
  let (px, py) := (p.x - c₀.x, p.y - c₀.y)
  let a := dx * dx + dy * dy - dr * dr
  let b := px * dx + py * dy + r₀ * dr
  let c := px * px + py * py - r₀ * r₀
  let hasRadius (w : Rat) : Bool := r₀ + w * dr > 0
  if a = 0 then if b = 0 then none else some (c / (2 * b)) |>.filter hasRadius
  else
    let d := b * b - a * c
    if d < 0 then none
    else
      let s := root d
      let (one, other) := ((b + s) / a, (b - s) / a)
      [max one other, min one other].find? hasRadius

/-- By the angle around a center, against the clock from the direction of x (`colr#sweep-gradients`): 0 at the start angle and 1 at the end
angle, whichever is larger, and only angles from 0° to before 360° are painted. Angles are in half turns. When both are the same,
everything before them is below all stops and the rest above; a line that repeats paints nothing then (`colr#sweep-gradients/18`).
[`colr#sweep-gradients/1,2,5,8-13,15-17,26,27,29-32,39-41`] -/
def sweep? (center : Point) (start stop : Rat) (extend_ : Nat) (p : Point) : Option (Except Bool Rat) :=
  let angle := angleOf (p.x - center.x) (p.y - center.y)
  if start = stop then
    if [Extend.EXTEND_REPEAT, Extend.EXTEND_REFLECT].contains extend_ then none else some (.error (angle ≥ start))
  else some (.ok ((angle - start) / (stop - start)))

/-- A place for the angles of a sweep in the font: 1 is added and it is in half turns (`colr#formats-8-and-9-paintsweepgradient-paintvarsweepgradient`).
[`colr#formats-8-and-9-paintsweepgradient-paintvarsweepgradient/12-14`] -/
def sweepAngle (value : Rat) : Rat := value + 1

/-- The color of a sweep at a point. -/
def Line.swept (l : Line) (center : Point) (start stop : Rat) (p : Point) : Color := match sweep? center start stop l.extend_ p with
  | none => .clear
  | some (.ok t) => l.color t
  | some (.error isAfter) => ((if isAfter then l.sorted.getLast? else l.sorted.head?).map (·.2)).getD .clear

end Fonts.Colr
