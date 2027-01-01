import Fonts.Fixed

/-!
# Outlines

The outline of a glyph: closed contours of points. A point is on the curve, or a control point of a quadratic curve
(TrueType) or of a cubic one (CFF). `Fonts.Path` says what the points mean together.
-/

namespace Fonts

/-- Whose numbers an outline has. Engines round some of them on the way to a point, in units of the font and so long before there are pixels; no page asks for that, and for an instance no number is to be
rounded before the last one (`otvaroverview#algorithm-for-interpolation-of-instance-values`). HarfBuzz has every number as it comes, but for its floats. -/
inductive Rounding where
  | exact
  /-- The places of the components of a glyph and its phantom points are whole in an instance, and each number of a point of a charstring, without hints, is cut to a whole one. -/
  | freeType
  /-- The same. -/
  | skrifa
deriving Repr, BEq, DecidableEq, Inhabited

/-- A place that deltas moved. -/
def Rounding.place (r : Rounding) (p : Rat × Rat) : Rat × Rat := match r with
  | .exact => p
  | .freeType | .skrifa => ((p.1 + 1 / 2).floor, (p.2 + 1 / 2).floor)

/-- A number that a charstring has counted: it has 32 bits, 16 of them behind the point. So each product and each quotient is the nearest one, halves away from 0, and a sum that is too large loses its highest bits. -/
def Rounding.fixed (r : Rounding) (x : Rat) : Rat := match r with
  | .exact => x
  | .freeType | .skrifa => mkRat (wrap (nearestOf (x * 0x10000))) 0x10000

/-- A number of a point of a charstring: a 64th of it is rounded to a number of 16 bits behind the point, halves away from 0, and then cut. -/
def Rounding.coordinate (r : Rounding) (x : Rat) : Rat := match r with
  | .exact => x
  | .freeType | .skrifa => ((nearestOf (r.fixed x * 1024) / 1024 : Int) : Rat)

/-- What a point is to the curve. -/
inductive PointKind where
  /-- On the curve. -/
  | on
  /-- The control point of a quadratic curve. -/
  | quadratic
  /-- One of the two control points of a cubic curve. -/
  | cubic
deriving DecidableEq, Repr, Inhabited

/-- A point of an outline, with coordinates in `α`; y grows upwards. -/
structure OutlinePoint (α : Type) where
  x : α
  y : α
  kind : PointKind
deriving DecidableEq, Repr, Inhabited

/-- The outline of a glyph. -/
structure Outline (α : Type) where
  points : Array (OutlinePoint α) := #[]
  /-- For each contour the index of its last point. -/
  ends : Array Nat := #[]
deriving Repr, Inhabited, DecidableEq

namespace Outline

variable {α β : Type}

/-- Another outline's contours after those of this one, whose arrays grow in place if nothing else holds them. -/
def append (a b : Outline α) : Outline α :=
  let { points, ends } := a
  let n := points.size
  { points := points ++ b.points, ends := ends ++ b.ends.map (· + n) }

/-- Every point moved by `f`. -/
def map (f : α → α → β × β) (o : Outline α) : Outline β where
  points := o.points.map fun p => let (x, y) := f p.x p.y; { x, y, kind := p.kind }
  ends := o.ends

end Outline

end Fonts
