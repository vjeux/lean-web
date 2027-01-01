import Raster.Skia.Hairline

/-!
# Rectangles

A rectangle whose sides stay horizontal and vertical is not a path for Skia: it fills it and strokes it by its edges, in numbers
with 8 bits after the point (`src/core/SkScan_Antihair.cpp`), and without antialiasing in whole pixels (`src/core/SkScan.cpp`,
`src/core/SkScan_Hairline.cpp`).

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_Antihair.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScan_Hairline.cpp>
-/

namespace Raster.Skia

/-- `SkAlphaMul`, where 256 stands for all. -/
def alphaPart (alpha : UInt8) (part : Int32) : UInt8 := (alpha.toNat * part.toInt.toNat / 256).toUInt8

/-- Edges with 8 bits after the point (`FDot8`). -/
structure Edges where
  left : Int32
  top : Int32
  right : Int32
  bottom : Int32

namespace Edges

/-- Rows with one coverage between two edges, the pixels at the edges by how much of them is inside (`do_scanline`). -/
def row (left right y : Int32) (alpha : UInt8) : List Blit :=
  let one (x : Int32) (part : Int32) : Blit := .column x.toInt y.toInt 1 (alphaPart alpha part)
  if left >>> 8 == (right - 1) >>> 8 then [one (left >>> 8) (right - left)]
  else
    let first := (left + 255) >>> 8
    let stop := right >>> 8
    (if left &&& 255 == 0 then [] else [one (left >>> 8) (256 - (left &&& 255))]) ++
      evenRow first y (stop - first).toInt.toNat alpha ++
      (if right &&& 255 == 0 then [] else [one stop (right &&& 255)])

/-- `antifilldot8`: the pixels between the edges, or only those that an edge goes through. -/
def fill (e : Edges) (isInside : Bool) : List Blit :=
  if e.right ≤ e.left || e.bottom ≤ e.top then []
  else
    let top := e.top >>> 8
    let byte (x : Int32) : UInt8 := x.toUInt32.toUInt8
    if top == (e.bottom - 1) >>> 8 then row e.left e.right top (byte (e.bottom - e.top - 1))
    else
      let first := (e.top + 255) >>> 8
      let stop := e.bottom >>> 8
      let height := (stop - first).toInt.toNat
      let left := e.left >>> 8
      let (start, end_) := ((e.left + 255) >>> 8, e.right >>> 8)
      let middle : List Blit :=
        if height == 0 then []
        else if left == (e.right - 1) >>> 8 then [.column left.toInt first.toInt height (byte (e.right - e.left - 1))]
        else
          (if e.left &&& 255 == 0 then [] else [.column left.toInt first.toInt height (byte (256 - (e.left &&& 255)))]) ++
          (if start < end_ && isInside then [.rect start.toInt first.toInt (end_ - start).toInt.toNat height] else []) ++
          (if e.right &&& 255 == 0 then [] else [.column end_.toInt first.toInt height (byte (e.right &&& 255))])
      (if e.top &&& 255 == 0 then [] else row e.left e.right top (byte (256 - (e.top &&& 255)))) ++ middle ++
        (if e.bottom &&& 255 == 0 then [] else row e.left e.right stop (byte (e.bottom &&& 255)))

/-- `InvAlphaMul`: 1 - (1 - a)(1 - b). -/
def either (a b : UInt8) : UInt8 := (a.toNat + b.toNat - div255 (a.toNat * b.toNat)).toUInt8

/-- `inner_scanline`: a row that is outside of a hole up to its upper or lower edge, and the pixels at its left and right edge. -/
def rowAround (left right y : Int32) (alpha : UInt8) : List Blit :=
  let byte (x : Int32) : UInt8 := x.toUInt32.toUInt8
  let one (x : Int32) (part : UInt8) : Blit := .column x.toInt y.toInt 1 (either alpha part)
  if left >>> 8 == (right - 1) >>> 8 then
    let width := right - left
    [one (left >>> 8) (byte (width - (width >>> 8)))]
  else
    let first := (left + 255) >>> 8
    let stop := right >>> 8
    (if left &&& 255 == 0 then [] else [one (left >>> 8) (byte (left &&& 255))]) ++
      evenRow first y (stop - first).toInt.toNat alpha ++
      (if right &&& 255 == 0 then [] else [one stop (byte (~~~right &&& 255))])

/-- `innerstrokedot8`: the pixels that the edges of a hole go through, by what of them is outside of it. -/
def around (e : Edges) : List Blit :=
  let byte (x : Int32) : UInt8 := x.toUInt32.toUInt8
  let top := e.top >>> 8
  if top == (e.bottom - 1) >>> 8 then
    let alpha := 256 - (e.bottom - e.top)
    if alpha == 0 then [] else rowAround e.left e.right top (byte alpha)
  else
    let first := (e.top + 255) >>> 8
    let stop := e.bottom >>> 8
    let height := (stop - first).toInt.toNat
    (if e.top &&& 255 == 0 then [] else rowAround e.left e.right top (byte (e.top &&& 255))) ++
      (if height == 0 || e.left &&& 255 == 0 then [] else [.column (e.left >>> 8).toInt first.toInt height (byte (e.left &&& 255))]) ++
      (if height == 0 || e.right &&& 255 == 0 then []
        else [.column (e.right >>> 8).toInt first.toInt height (byte (~~~e.right &&& 255))]) ++
      (if e.bottom &&& 255 == 0 then [] else rowAround e.left e.right stop (byte (~~~e.bottom &&& 255)))

end Edges

/-- `SkScalarToFixed` -/
def toFixed (x : Float32) : Fixed :=
  let x := x * 65536
  if x.isNaN then 2147483520 else if x.isFinite then saturate (if x < 0 then -floor (-x) else floor x)
  else if x < 0 then -2147483520 else 2147483520

/-- `SkScan::AntiFillRect`: a rectangle, with antialiasing. -/
def FRect.fill (r : FRect) (clip : IRect) : List Blit :=
  match r.inter clip.toFloat with
  | none => []
  | some r =>
    let edge (x : Float32) : Int32 := (toFixed x + 128) >>> 8
    (⟨edge r.left, edge r.top, edge r.right, edge r.bottom⟩ : Edges).fill true

/-- A rectangle of whole pixels, if it has some. -/
def solid (left top right bottom : Int32) : List Blit :=
  if left < right && top < bottom then [.rect left.toInt top.toInt (right - left).toInt.toNat (bottom - top).toInt.toNat] else []

/-- `SkScan::AntiFrameRect`: the edge of a rectangle with corners that are not cut off, so wide in each direction, with
antialiasing. -/
def FRect.frame (r : FRect) (width height : Float32) (clip : IRect) : List Blit :=
  -- a rectangle that is only a line in one direction gets no longer
  let (x, y) := (width / 2, height / 2)
  let y := if r.right - r.left == 0 then 0 else y
  let x := if r.bottom - r.top == 0 then 0 else x
  let edge (x : Float32) : Int32 := truncate (x * 256)
  let outer : Edges := ⟨edge (r.left - x), edge (r.top - y), edge (r.right + x), edge (r.bottom + y)⟩
  let ceil (x : Int32) : Int32 := (x + 255) >>> 8
  let area : IRect := ⟨(outer.left >>> 8).toInt, (outer.top >>> 8).toInt, (ceil outer.right).toInt, (ceil outer.bottom).toInt⟩
  if !clip.meets area then []
  else
    let (x, y) := (width - x, height - y)
    let inner : Edges := ⟨edge (r.left + x), edge (r.top + y), edge (r.right - x), edge (r.bottom - y)⟩
    -- `align_thin_stroke`: two edges in one pixel move to where it begins
    let align (a b : Int32) : Int32 × Int32 := if a >>> 8 == b >>> 8 then (a &&& ~~~255, b - (a &&& 255)) else (a, b)
    let (outer, inner) :=
      if width < 1 || height < 1 then
        let (l, l') := align outer.left inner.left
        let (t, t') := align outer.top inner.top
        let (r', r) := align inner.right outer.right
        let (b', b) := align inner.bottom outer.bottom
        ((⟨l, t, r, b⟩ : Edges), (⟨l', t', r', b'⟩ : Edges))
      else (outer, inner)
    let (l, t, r, b) := (ceil outer.left, ceil outer.top, outer.right >>> 8, outer.bottom >>> 8)
    let blits := outer.fill false ++
      if inner.right ≤ inner.left || inner.bottom ≤ inner.top then solid l t r b
      else
        let (l', t', r', b') := (inner.left >>> 8, inner.top >>> 8, ceil inner.right, ceil inner.bottom)
        solid l t r t' ++ solid l t' l' b' ++ solid r' t' r b' ++ solid l b' r b ++ inner.around
    if clip.contains area then blits else blits.flatMap (Blit.clip clip)

/-- `sk_float_round2int`: the nearest integer, the higher one of two. -/
def round2int (x : Float32) : Int32 :=
  if x.isFinite then
    let below := floor x
    saturate (if 0.5 ≤ widen x - Float.ofInt below then below + 1 else below)
  else floor2int x

/-- `SkScan::FillRect`: a rectangle without antialiasing: the pixels whose middle is inside. -/
def FRect.fillAliased (r : FRect) (clip : IRect) : List Blit :=
  let p : IRect := ⟨(round2int r.left).toInt, (round2int r.top).toInt, (round2int r.right).toInt, (round2int r.bottom).toInt⟩
  let p := p.inter clip
  if !(r.left < r.right && r.top < r.bottom) || p.isEmpty then [] else [.rect p.left p.top p.width.toNat p.height.toNat]

/-- `SkScan::FrameRect`: the edge of a rectangle without antialiasing, as four rectangles. -/
def FRect.frameAliased (r : FRect) (width height : Float32) (clip : IRect) : List Blit :=
  let outer := r.outset (width / 2) (height / 2)
  if r.right - r.left ≤ width || r.bottom - r.top ≤ height then
    let outer := if r.right - r.left == 0 then { outer with top := r.top, bottom := r.bottom } else outer
    let outer := if r.bottom - r.top == 0 then { outer with left := r.left, right := r.right } else outer
    outer.fillAliased clip
  else
    let sides : List FRect := [
      { outer with bottom := outer.top + height },
      { outer with top := outer.bottom - height },
      ⟨outer.left, outer.top + height, outer.left + width, outer.bottom - height⟩,
      ⟨outer.right - width, outer.top + height, outer.right, outer.bottom - height⟩]
    sides.flatMap (·.fillAliased clip)

/-- `SkScan::HairRect`: the edge of a rectangle by lines of one pixel's width, without antialiasing. -/
def FRect.hairFrame (r : FRect) (clip : IRect) : List Blit :=
  let p : IRect :=
    ⟨(floor2int r.left).toInt, (floor2int r.top).toInt, (floor2int (r.right + 1)).toInt, (floor2int (r.bottom + 1)).toInt⟩
  let p := p.inter ⟨clip.left - 1, clip.top - 1, clip.right + 1, clip.bottom + 1⟩
  if p.isEmpty || !clip.meets p then []
  else
    let (width, height) := (p.width.toNat, p.height.toNat)
    let blits : List Blit :=
      if width ≤ 2 || height ≤ 2 then [.rect p.left p.top width height]
      else [.row p.left p.top width, .rect p.left (p.top + 1) 1 (height - 2), .rect (p.right - 1) (p.top + 1) 1 (height - 2),
        .row p.left (p.bottom - 1) width]
    if clip.contains p then blits else blits.flatMap (Blit.clip clip)

end Raster.Skia
