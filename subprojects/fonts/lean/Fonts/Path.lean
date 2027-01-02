import Fonts.Outline
import Fonts.Shape
import Raster.Geometry

/-!
# Outlines as paths

What the points of an outline mean, as a path that `Raster` fills and strokes. Two points on the curve that follow each other have a
straight line between them (`ttch01#outlines`). A control point of a quadratic curve bends the way from the point before it to the point
after it, and two of a cubic curve do so together. Where two curves follow each other and the font has no point between them, they meet
halfway between their control points (`docs/open-points.md`).

A contour is closed, and it means the same whichever of its points the font writes first (`curves_of_contour_closed`).
-/

namespace Fonts

variable {α : Type}

/-- How the numbers of an outline become points of a path. An engine has whole numbers, and its own number between two of them. -/
structure Drawing (α : Type) where
  /-- The number halfway between two numbers. -/
  middle : α → α → α
  /-- Where a point of the outline is in the path. -/
  place : α → α → Raster.Point

/-- What is open at a place of a contour: nothing at a point on the curve, or the control points that came since then. -/
inductive Open (α : Type) where
  | none
  | quadratic (c : OutlinePoint α)
  | cubic (c : OutlinePoint α)
  | cubics (c₁ c₂ : OutlinePoint α)

namespace Drawing

variable (d : Drawing α)

/-- Where a point of an outline is. -/
def at_ (p : OutlinePoint α) : Raster.Point := d.place p.x p.y

/-- The point on the curve between two control points. -/
def between (p q : OutlinePoint α) : Raster.Point := d.place (d.middle p.x q.x) (d.middle p.y q.y)

def mixed {β : Type} : Read β := throw "a quadratic curve and a cubic one without a point between them"

def alone {β : Type} : Read β := throw "a cubic curve with one control point"

/-- What the next point does: the segment that ends there, if one does, and what is open then.
[`ttch01#outlines/8-10,12`] -/
def next : Open α → OutlinePoint α → Read (Option Raster.Segment × Open α)
  | .none, p => match p.kind with
    | .on => .ok (some (.line (d.at_ p)), .none)
    | .quadratic => .ok (none, .quadratic p)
    | .cubic => .ok (none, .cubic p)
  | .quadratic c, p => match p.kind with
    | .on => .ok (some (.quad (d.at_ c) (d.at_ p)), .none)
    | .quadratic => .ok (some (.quad (d.at_ c) (d.between c p)), .quadratic p)
    | .cubic => mixed
  | .cubic c, p => match p.kind with
    | .cubic => .ok (none, .cubics c p)
    | _ => alone
  | .cubics c₁ c₂, p => match p.kind with
    | .on => .ok (some (.cubic (d.at_ c₁) (d.at_ c₂) (d.at_ p)), .none)
    | .cubic => .ok (some (.cubic (d.at_ c₁) (d.at_ c₂) (d.between c₂ p)), .cubic p)
    | .quadratic => mixed

/-- The segment that ends a contour where it began. A line is none, for every contour of a path is closed by one. -/
def last (start : Raster.Point) : Open α → Read (List Raster.Segment)
  | .none => .ok []
  | .quadratic c => .ok [.quad (d.at_ c) start]
  | .cubic _ => alone
  | .cubics c₁ c₂ => .ok [.cubic (d.at_ c₁) (d.at_ c₂) start]

/-- The segments through the rest of a contour, after those that are done, the last one of these first. -/
def segments (start : Raster.Point) (opened : Open α) (done : List Raster.Segment) : List (OutlinePoint α) → Read (List Raster.Segment)
  | [] => do return done.reverseAux (← d.last start opened)
  | p :: rest => do
    let (segment?, opened) ← d.next opened p
    segments start opened (segment?.toList ++ done) rest

/-- The closed contour through some points. It begins with the first one, or with the last one, if only that is on the curve; and if neither
is, where the curve goes from the last one to the first one.
[`ttch01#outlines/11`] -/
def contour (points : List (OutlinePoint α)) : Read Raster.Contour := match points, points.getLast? with
  | first :: rest, some last =>
    if first.kind = .on then return { start := d.at_ first, segments := ← d.segments (d.at_ first) .none [] rest }
    else if last.kind = .on then return { start := d.at_ last, segments := ← d.segments (d.at_ last) .none [] points.dropLast }
    else if last.kind = first.kind then
      return { start := d.between last first, segments := ← d.segments (d.between last first) .none [] points }
    else mixed
  | _, _ => throw "a contour without points"

end Drawing

namespace Outline

/-- The points of each contour. One that ends before it begins has none. -/
def contours (o : Outline α) : Read (List (List (OutlinePoint α))) := go [] 0 o.ends.toList
where
  go (done : List (List (OutlinePoint α))) (first : Nat) : List Nat → Read (List (List (OutlinePoint α)))
    | [] => .ok done.reverse
    | last :: ends =>
      if o.points.size ≤ last then throw "a contour beyond the last point"
      else go ((o.points.extract first (last + 1)).toList :: done) (last + 1) ends

/-- The path of an outline. -/
def pathBy (d : Drawing α) (o : Outline α) : Read Raster.Path := do (← o.contours).mapM d.contour

/-- Rational numbers as they are. y grows upwards in a font, and downwards in a path. -/
def exact : Drawing Rat where
  middle a b := (a + b) / 2
  place x y := ⟨x, -y⟩

/-- The path of an exact outline, in the units of its font. -/
def path (o : Outline Rat) : Read Raster.Path := o.pathBy exact

end Outline

end Fonts
