import Init

/-!
# Pens

What a path is stroked with: how wide it is, what is at the ends of an open path, and what is at its corners.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/include/core/SkPaint.h>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/include/core/SkStrokeRec.h>
-/

namespace Raster.Skia

/-- What an open path has at its ends. -/
inductive Cap where
  | butt
  | round
  | square
deriving DecidableEq, Repr, Inhabited

/-- What a path has at its corners. -/
inductive Join where
  | miter
  | round
  | bevel
deriving DecidableEq, Repr, Inhabited

/-- How a path is stroked (`SkStrokeRec`). -/
structure Pen where
  width : Float32 := 1
  cap : Cap := .butt
  join : Join := .miter
  /-- Up to how many widths a corner may be long before it is cut off. -/
  miterLimit : Float32 := 4
  /-- `kStrokeAndFill_Style`: whether what is inside of the path belongs to it. -/
  isFilled : Bool := false
deriving Repr, Inhabited

end Raster.Skia
