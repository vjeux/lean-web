import Raster.Blink.Geometry
import Raster.Skia.Device

/-!
# Drawing what was recorded, in Chromium

Chromium records what a page draws, and plays it back on Skia (`cc/paint/paint_op_buffer.cc`). On the way it changes one thing: a
stroke that is thinner than a pixel and is not antialiased, for Skia might not draw it at all (`cc/paint/scoped_raster_flags.cc`).
A canvas always draws with antialiasing, so this is for the shapes of SVG that turn it off. Before that a page leaves out what it
thinks nobody can see (`third_party/blink/renderer/platform/graphics/compositing/paint_chunks_to_cc_layer.cc`).

Converted from Chromium 159.0.8154.112, from these files:

* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/paint_op_buffer.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/scoped_raster_flags.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/scoped_raster_flags.h>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/cc/paint/paint_op.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/graphics/compositing/paint_chunks_to_cc_layer.cc>
* <https://github.com/chromium/chromium/blob/159.0.8154.112/third_party/blink/renderer/platform/graphics/compositing/chunk_to_layer_mapper.cc>
-/

namespace Raster.Blink

open Skia

/-- How something black is drawn. -/
structure Flags where
  style : Style := .fill
  isAntialiased : Bool := true
  alpha : Float32 := 1
deriving Inhabited, Repr

/-- `ScopedRasterFlags::AdjustStrokeIfNeeded`: a stroke without antialiasing that a matrix leaves thinner than a pixel is one of a
pixel's width, whose color is thinned out, if its ends and corners are the plain ones and it is thin in both directions. Else it is
antialiased. -/
def Flags.adjusted (f : Flags) (m : Matrix) : Flags :=
  match f.style with
  | .fill => f
  | .stroke pen dashes =>
    let (x, y) := (FPoint.length ⟨m.sx, m.ky⟩, FPoint.length ⟨m.kx, m.sy⟩)
    let (width, height) := (pen.width * x, pen.width * y)
    if f.isAntialiased || pen.width == 0 || !(x.isFinite && y.isFinite) || isNearZero x || isNearZero y ||
      (1 ≤ width && 1 ≤ height) then f
    else if pen.cap == .butt && pen.join == .miter && width < 1 && height < 1 then
      { f with style := .stroke { pen with width := 0 } dashes, alpha := f.alpha * (width * height).sqrt }
    else { f with isAntialiased := true }

/-- `SkColor4f::toSkColor`: an alpha as the nearest byte. -/
def byteOf (alpha : Float32) : UInt8 :=
  let scaled := alpha * 255 + 0.5
  let pinned := if scaled < 0 then 0 else if 255 < scaled then 255 else scaled
  (truncate pinned).toInt.toNat.toUInt8

/-- Whether an image leaves a shape out, because the box around it has no width or no height, in whole numbers of the shape's own
coordinates (`PaintChunksToCcLayer`, `ChunkToLayerMapper::MapVisualRect`). The box of a stroke has the pen in it, so it always has
both. -/
def isLeftOut (p : Skia.Path) (style : Style) : Bool :=
  match style, p.bounds with
  | .fill, some box => box.roundOut.isEmpty
  | _, _ => false

/-- `DrawPathOp::RasterWithFlags`: a path that is drawn on a bitmap of so many pixels, the first one of a recording. If it is
antialiased, it is asked whether it is convex when it is recorded (`DrawPathOp::CountSlowPaths`), as it is before the matrix. -/
def Flags.drawPath (f : Flags) (p : Skia.Path) (width height : Nat) (m : Matrix) (setup : Setup := {}) :
    Except Gap (Array Coat) :=
  let p := if f.isAntialiased then p.asked else p
  let f := f.adjusted m
  (p.drawOnCanvas width height f.isAntialiased m (style := f.style) (setup := setup)).map fun (coats, _) =>
    coats.map ({ · with alpha := byteOf f.alpha })

/-- `DrawRectOp::RasterWithFlags` -/
def Flags.drawRect (f : Flags) (r : FRect) (width height : Nat) (m : Matrix) (setup : Setup := {}) :
    Except Gap (Array Coat) :=
  let f := f.adjusted m
  (r.drawOnCanvas width height f.isAntialiased m f.style setup).map (·.map ({ · with alpha := byteOf f.alpha }))

end Raster.Blink
