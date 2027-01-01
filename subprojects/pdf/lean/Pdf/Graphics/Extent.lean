import Pdf.Graphics.Bounds
import Pdf.Graphics.Page

/-!
# How far the content of a page reaches (ISO 32000-2, 12.3.2.2)

A destination can ask for the least rectangle around all that a page paints (0x9dd14ef4). It follows from the marks of the page: each shape
has points that say how far it reaches, and its clip leaves only a part of it.
-/

namespace Pdf

open Raster (Point Transform)

/-- The least box around a glyph, in glyph space (9.2.4: 0x8b64ffd8, 0x413ccf31): that of its outline. -/
def Font.glyphBox? (program : Program) (glyph : Nat) : Except Stop (Option Rectangle) :=
  (program.outline? glyph).map (·.bind pathExtent?)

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
