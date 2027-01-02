import Pdf.Graphics.Geometry
import Raster.Winding
import Raster.Curve

/-!
# Paths (ISO 32000-2, 8.5.1 and 8.5.2)

A path is made of straight and curved segments (0x3bf3b80d, 0x5bc512b8), by one operator after the other. It is no object of a file
(0x5882f0da, 0xa0511f51), and no part of the graphics state. Two segments connect only when one is made right behind the other, where that
one ends (0xeaff3175, 0x40a3aca6), so their order counts (0x00570e66). Its points are in device space here: each was moved there when it was
made.
-/

namespace Pdf

open Raster (Point Segment Contour)

/-- The last subpath of the path that is being made. -/
inductive Subpath where
  | nothing
  /-- It has a beginning and segments, the last first, and more can come. -/
  | going (start : Point) (segments : List Segment)
  /-- `h` has closed it, which leaves the current point at its beginning. -/
  | ended (start : Point)
deriving Repr, DecidableEq

/-- The current path (8.5.2.1): the subpaths that are done, the last first, and the one that segments go to. -/
structure CurrentPath where
  done : List Contour := []
  last : Subpath := .nothing
deriving Repr, DecidableEq, Inhabited

namespace CurrentPath

/-- Where the last segment ends. There is no such point in an empty path (0x7b03e6f2). -/
def point? (path : CurrentPath) : Option Point :=
  match path.last with
  | .nothing => none
  | .going start segments => some ((segments.head?.map Segment.stop).getD start)
  | .ended start => some start

/-- The path with all its points taken elsewhere. -/
def transformed (path : CurrentPath) (t : Raster.Transform) : CurrentPath where
  done := Raster.Path.transform t path.done
  last := match path.last with
    | .nothing => .nothing
    | .going start segments => .going (t.apply start) (segments.map (·.map t.apply))
    | .ended start => .ended (t.apply start)

/-- The subpaths with the last one, if it has a segment: a single point that `m` leaves behind is nothing (table 58, 0x294d21d5; 8.5.3.2,
0xc0c96780; 8.5.3.3.1, 0xad2cf474). -/
def contours (path : CurrentPath) : List Contour :=
  let all : List Contour := match path.last with
    | .going start (segment :: segments) => ⟨start, (segment :: segments).reverse, false⟩ :: path.done
    | _ => path.done
  all.reverse

/-- `m` begins a subpath (table 58, 0xbc501f61); one right behind another takes its place (0x294d21d5). -/
def move (path : CurrentPath) (p : Point) : CurrentPath := { done := path.contours.reverse, last := .going p [] }

/-- One more segment. Behind `h` it begins a subpath of its own (table 58, 0xe045024d, 0x086c4212). Without a current point there is none to
begin at (8.5.2.1: 0xa719a0dc, 0xf5500aa8). -/
def add (path : CurrentPath) (segment : Point → Segment) : Option CurrentPath :=
  path.point?.map fun p => { path with last := match path.last with
    | .going start segments => .going start (segment p :: segments)
    | _ => .going p [segment p] }

/-- `l`: a straight line, which ends at the new current point (table 58, 0x7c259db6, 0x3efc17c5). -/
def line (path : CurrentPath) (p : Point) : Option CurrentPath := path.add fun _ => .line p

/-- `c`: a Bézier curve with two control points (table 58: 0xbb021e6e, 0xc510b990, 0x768224ec; 8.5.2.2, 0x5f799d85, Figure 16). -/
def curve (path : CurrentPath) (p₁ p₂ p₃ : Point) : Option CurrentPath := path.add fun _ => .cubic p₁ p₂ p₃

/-- `v`: the first control point is where the curve begins (table 58, 0x915f9615; 8.5.2.2: 0x7268cf8e, 0x7aecd75b, Figure 17). -/
def curveFromCurrent (path : CurrentPath) (p₂ p₃ : Point) : Option CurrentPath := path.add fun p₀ => .cubic p₀ p₂ p₃

/-- `y`: the second one is where it ends (table 58, 0x7c321438; 8.5.2.2, 0x0555dbb3). -/
def curveToFinal (path : CurrentPath) (p₁ p₃ : Point) : Option CurrentPath := path.add fun _ => .cubic p₁ p₃ p₃

/-- `h`: a straight line back to the beginning, which connects both ends (table 58, 0x75765582; 8.5.1, 0xc03d9f6d). It does nothing to a
subpath that is closed (0x8064cc29), and there is none in an empty path. -/
def close (path : CurrentPath) : CurrentPath :=
  match path.last with
  | .going start segments => { done := { start, segments := segments.reverse, closed := true } :: path.done, last := .ended start }
  | _ => path

/-- `re`: a rectangle as a subpath of its own (table 58, 0x8fff0ce9), which is `m`, three times `l`, and `h` (0xabadc318, 0x5eb60dfb,
0x5fcba0c2). Its corners come here as they are in device space. -/
def rectangle (path : CurrentPath) (p₁ p₂ p₃ p₄ : Point) : CurrentPath :=
  { done := { start := p₁, segments := [.line p₂, .line p₃, .line p₄], closed := true } :: path.contours.reverse, last := .ended p₁ }

/-- spec 070 FR12: `re` is what the text says that it is equivalent to. -/
theorem rectangle_eq (path : CurrentPath) (p₁ p₂ p₃ p₄ : Point) :
    some (path.rectangle p₁ p₂ p₃ p₄) = ((((path.move p₁).line p₂).bind (·.line p₃)).bind (·.line p₄)).map close := rfl

end CurrentPath

/-- The place on a Bézier curve for a number between 0 and 1 (8.5.2.2, 0x5f799d85). -/
def cubicAt (p₀ p₁ p₂ p₃ : Point) (t : Rat) : Point :=
  let s := 1 - t
  let mix (a b c d : Rat) := s * s * s * a + 3 * t * (s * s) * b + 3 * (t * t) * s * c + t * t * t * d
  ⟨mix p₀.x p₁.x p₂.x p₃.x, mix p₀.y p₁.y p₂.y p₃.y⟩

/-- spec 070 FR12: a curve begins at its first point, and ends at its last (8.5.2.2). -/
theorem cubicAt_ends (p₀ p₁ p₂ p₃ : Point) : cubicAt p₀ p₁ p₂ p₃ 0 = p₀ ∧ cubicAt p₀ p₁ p₂ p₃ 1 = p₃ := by
  cases p₀; cases p₃; simp only [cubicAt, Point.mk.injEq]; constructor <;> constructor <;> grind

/-- How far the lines that stand for a curve can be from it, in pixels (10.7.2, 0x07a1b534). A viewer can be finer than the file asks
(0x727e231c). -/
def tolerance : Rat := 1 / 64

/-- The greater square of the two second differences of a curve. Three quarters of its root is the most that the curve can be away from the
line between its ends, and each halving makes it a sixteenth. -/
def sag (c : Raster.Cubic) : Rat :=
  let square (p q r : Point) : Rat := (p.x - 2 * q.x + r.x) ^ 2 + (p.y - 2 * q.y + r.y) ^ 2
  max (square c.p₀ c.p₁ c.p₂) (square c.p₁ c.p₂ c.p₃)

/-- How often a curve has to be halved until it is near its lines, and no more than `atMost` times. -/
def halvings : (atMost : Nat) → (sag : Rat) → Nat
  | 0, _ => 0
  | atMost + 1, sag => if 9 * sag ≤ 16 * tolerance ^ 2 then 0 else halvings atMost (sag / 16) + 1

/-- How often a curve is halved at most: 16,384 lines are near enough for one whose second differences are up to 5,592,405 pixels, which is
`4 ^ 14 / 48`. A greater one can be farther from its lines than `tolerance` (`docs/open-points.md`). -/
def mostHalvings : Nat := 14

/-- spec 070 FR12: `v` and `y` are `c` with one point twice (8.5.2.2, 0x7268cf8e). -/
theorem implied_control_points (path : CurrentPath) (p q start : Point) (segments : List Segment) (h : path.last = .going start segments) :
    path.curveFromCurrent p q = path.curve ((path.point?).getD p) p q ∧ path.curveToFinal p q = path.curve p q q := by
  constructor
  · simp [CurrentPath.curveFromCurrent, CurrentPath.curve, CurrentPath.add, CurrentPath.point?, h]
  · rfl

end Pdf
