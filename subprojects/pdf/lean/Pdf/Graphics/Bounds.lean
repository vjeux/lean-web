import Pdf.Graphics.Region

/-!
# How far paths, strokes and clips reach on the device (ISO 32000-2, 8.5)
-/

namespace Pdf

open Raster (Point Transform)

/-- The least rectangle around the stroke of a path in device space, by the pieces that it is made of. -/
def Pen.extent? (pen : Pen) (matrix : Transform) (path : Raster.Path) : Option Rectangle := do
  let (pen, matrix, pieces) ← pen.pieces? matrix path
  let half := pen.width / 2
  let both (way : Point) : List Point := let u := Stroke.unit way; [u, ⟨-u.x, -u.y⟩]
  -- A circle of user space is an ellipse on the device, and this is where that goes farthest to each side.
  let sides := both ⟨matrix.a, matrix.c⟩ ++ both ⟨matrix.b, matrix.d⟩
  Rectangle.around (pieces.flatMap fun
    | .polygon corners => corners.map matrix.apply
    | .disk center ahead =>
      -- A part of it ends at its middle and at both ends of its arc as well.
      let all := sides ++ ahead.flatMap fun way => both ⟨-way.y, way.x⟩
      let left := all.filter fun u => ahead.all fun way => 0 ≤ Stroke.dot u way
      (center :: left.map (Stroke.going center · half)).map matrix.apply)

/-- The least rectangle around a path. Curves are the lines that a fill takes for them (`linesOf`). -/
def pathExtent? (path : Raster.Path) : Option Rectangle := Rectangle.around ((linesOf path).flatMap fun line => [line.a, line.b])

/-- What a clip can leave at most: the part that the boxes of all its paths have (`docs/open-points.md`). -/
def Clip.extent? (clip : Clip) : Option Rectangle :=
  clip.foldl (init := none) fun before (_, path) => match before, pathExtent? path with
    | some before, some own => some (before.intersection own)
    | before, own => own <|> before

end Pdf
