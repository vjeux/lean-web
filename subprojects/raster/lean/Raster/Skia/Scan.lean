import Raster.Skia.Aliased
import Raster.Skia.Analytic

/-!
# Filling a path with antialiasing

`SkScan::AntiFillPath` (`src/core/SkScan_AntiPath.cpp`) and `SkScan::AAAFillPath` (`src/core/SkScan_AAAPath.cpp`): what Skia's
software rasterizer asks the device to draw for a path. `Raster.Skia.Device` says what a device makes of it.

A path is in the device's coordinates here, where the pixel (i, j) goes from i to i + 1 and from j to j + 1.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_AntiPath.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_AAAPath.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkDraw.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkPathPriv.h>
-/

namespace Raster.Skia

/-- `aaa_fill_path`: walks down the edges of a path in the rows of `bounds`, which are where it is. Nothing if that takes more
steps than there are. -/
def Path.walk (p : Path) (clip bounds : IRect) (painter : Painter) (inRows : Bool) : Option Painter :=
  let isInside := clip.contains bounds
  let start := if isInside then bounds.top else max bounds.top clip.top
  let stop := if isInside then bounds.bottom else min bounds.bottom clip.bottom
  let fixed (n : Int) : Fixed := ofInt n.toInt32
  let (left, right) := if painter.isMask then (max clip.left bounds.left, min clip.right bounds.right) else (clip.left, clip.right)
  let (low, high) := (fixed left, fixed right)
  -- four quarters in every row, each of which a convex shape can find that an edge ended at
  let steps := 8 * (stop - start).toNat + 8
  let edges := Sorting.quick Edge.isBefore (p.edges Edge.maker (if isInside then none else some clip.toFloat))
  match p.isConvex, edges.toList with
  | _, [] => some painter
  | true, l :: r :: edges => Convex.walk low high stop.toInt32 steps painter (max l.upperY r.upperY) l r edges
  | _, first :: edges =>
    let y := max first.upperY (fixed start)
    let edges := first :: edges
    let event := edges.foldl (fun event e => General.note event (if e.upperY ≤ y then e.lowerY else e.upperY) y) maxInt
    let area : General.Area := {
      rule := p.rule, low, high, stop := stop.toInt32, inRows
      ignoreCrossings := decide ((2 * (stop - start)).toNat < p.points.length) }
    -- the edges that begin above go to where the walk begins
    General.walk area steps painter y event (edges.map fun e => if e.upperY ≤ y then e.goTo y else e)

/-- `scalar_to_alpha`. -/
def scalarAlpha (x : Float32) : UInt8 :=
  let a := (x * 255 : Float32).toUInt8
  if 247 < a then 255 else if a < 8 then 0 else a

/-- `blitFatAntiRect`: a rectangle that is three pixels wide or more. -/
def fatRectangle (r : FRect) : List Blit :=
  let b := r.roundOut
  let width := b.width.toNat
  if b.height ≤ 0 then []
  else
    let left := Float32.ofInt (b.left + 1) - r.left
    let right := r.right - Float32.ofInt (b.right - 1)
    let top := if b.height == 1 then r.bottom - r.top else Float32.ofInt (b.top + 1) - r.top
    let bottom := r.bottom - Float32.ofInt (b.bottom - 1)
    let row (y : Int) (part : Float32) : Blit :=
      .runs b.left y ⟨#[scalarAlpha (left * part)] ++ .replicate (width - 2) (scalarAlpha part) ++ #[scalarAlpha (right * part)]⟩
    [row b.top top] ++
    (if 2 < b.height then
      [.antiRect b.left (b.top + 1) (width - 2) (b.height - 2).toNat (scalarAlpha left) (scalarAlpha right)] else []) ++
    (if 1 < b.height then [row (b.bottom - 1) bottom] else [])

/-- `SkScan::AAAFillPath`: what is drawn for a path at `bounds`. -/
def Path.fillAt (p : Path) (clip bounds : IRect) (inRows : Bool) : Option (Array Blit) :=
  let isSmall := bounds.width ≤ 32 && (bounds.width + 3) / 4 * 4 * bounds.height ≤ 1024
  let walk (adding : Adding) : Option (Array Blit) :=
    (p.walk clip bounds (.new adding bounds clip) inRows).map Painter.finish
  if isSmall && !inRows then
    match p.rect? with
    | some r => match r.inter clip.toFloat with
      | none => some #[]
      | some r => if r.roundOut.width < 3 then walk .mask else some (fatRectangle r).toArray
    | none => walk .mask
  else walk (if p.isConvex then .rows else .rowsSafely)

/-- `SkScan::AntiFillPath` in a rectangle of pixels. -/
def Path.fillAntialiased (p : Path) (clip : IRect) (inRows : Bool := false) : Except Gap (Array Blit) :=
  let bounds := (p.bounds.getD ⟨0, 0, 0, 0⟩).roundOut
  -- so that no width is beyond the integers
  let limit : Int := 536870911
  let bounds := if bounds.isEmpty then bounds else bounds.inter ⟨-limit, -limit, limit, limit⟩
  let shared := bounds.inter clip
  if bounds.isEmpty || shared.isEmpty then .ok #[]
  else if shared.left < -8192 || shared.top < -8192 || 8191 < shared.right || 8191 < shared.bottom then
    -- a quarter of a pixel would not fit into 16 bits
    .ok (p.fillAliased clip)
  else
    -- the runs of a row have 16 bits for a place in it
    let most : Int := 32767
    let clip := if most < clip.right || most < clip.bottom then clip.inter ⟨0, 0, most, most⟩ else clip
    if (bounds.inter clip).isEmpty then .ok #[]
    else match p.fillAt clip bounds inRows with
      | none => .error .tooManySteps
      | some blits =>
        let isWider := bounds.left < clip.left || clip.right < bounds.right
        .ok (if isWider then clipAll clip blits else blits)

/-- `SkPathPriv::TooBigForMath`: whether a rectangle reaches so far that Skia does not draw what is in it. -/
def FRect.isTooBig (r : FRect) : Bool :=
  let most : Float32 := Float32.ofBits 0x7F7FFFFF * 0.25
  !(-most ≤ r.left && -most ≤ r.top && r.right ≤ most && r.bottom ≤ most)

/-- `Draw::drawDevPath` in a rectangle of pixels: what Skia draws for a path. `inRows` says that every piece comes in the order
of the rows, which a clip that is antialiased itself needs. It draws nothing for a path with a number that is not finite. -/
def Path.fill (p : Path) (clip : IRect) (isAntialiased : Bool := true) (inRows : Bool := false) : Except Gap (Array Blit) :=
  if (p.bounds.getD ⟨0, 0, 0, 0⟩).isTooBig then .ok #[]
  else if isAntialiased then p.fillAntialiased clip inRows
  else .ok (p.fillAliased clip)

end Raster.Skia
