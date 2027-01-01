import Pdf.Graphics.Page

/-!
# How far the content of a page reaches (ISO 32000-2, 12.3.2.2)

A destination can ask for the least rectangle around all that a page paints (0x9dd14ef4). It follows from the marks of the page: each shape
has points that say how far it reaches, and its clip leaves only a part of it.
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

/-- The least box around a glyph, in glyph space (9.2.4: 0x8b64ffd8, 0x413ccf31): that of its outline. -/
def Font.glyphBox? (program : Program) (glyph : Nat) : Except Stop (Option Rectangle) :=
  (program.outline? glyph).map (·.bind pathExtent?)

/-- What a clip can leave at most: the part that the boxes of all its paths have (`docs/open-points.md`). -/
def Clip.extent? (clip : Clip) : Option Rectangle :=
  clip.foldl (init := none) fun before (_, path) => match before, pathExtent? path with
    | some before, some own => some (before.intersection own)
    | before, own => own <|> before

/-- The least rectangle around what some marks paint, or nothing where that is nothing. What is hidden does not count. -/
def extentOf : List Mark → Option Rectangle
  | [] => none
  | mark :: rest =>
    let square (matrix : Transform) : Option Rectangle := Rectangle.around ((Rectangle.mk 0 0 1 1).corners.map matrix.apply)
    let inside (clip : Clip) (own : Option Rectangle) : Option Rectangle :=
      let left := match own, clip.extent? with | some own, some clip => some (own.intersection clip) | own, _ => own
      left.filter fun r => 0 ≤ r.width && 0 ≤ r.height
    let own := match mark with
      | .object shape _ look => inside look.clip (match shape with
        | .fill _ path => pathExtent? path
        | .stroke pen matrix path => let (pen, path) := look.adjusted pen matrix path; pen.extent? matrix path
        | .image _ matrix | .stencil _ matrix => square matrix
        | .shading .. => look.clip.extent?)
      | .group _ _ _ marks look => inside look.clip (extentOf marks)
      | .part _ isVisible marks => if isVisible then extentOf marks else none
    match own, extentOf rest with
    | some a, some b => some (a.join b)
    | a, b => a <|> b

/-- The least rectangle around all that the content of a page paints, in its own space, or nothing for an empty page. How wide a line with
stroke adjustment is depends on the pixels: here each unit of the page has one (`docs/open-points.md`). -/
def Page.contentBox? (page : Page) (file : File) (reading : Page.Reading) : Except Stop (Option Rectangle) := do
  let some box := page.mediaBox? file | throw (.wrong ⟨0, .node⟩)
  let (_, _, marks, _) ← page.marks file reading {} box
  return extentOf marks

end Pdf
