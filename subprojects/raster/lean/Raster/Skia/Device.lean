import Raster.Skia.Draw

/-!
# From pieces to pixels

What a device keeps of the pieces that the scan converter gives it, when black shapes are drawn on nothing: their coverage. A
pixel that two pieces touch has one drawn over the other, and each kind of device rounds that in its own way.

Converted from Skia at milestone 159, from these files:

* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkBlitter_ARGB32.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkBlitter_A8.cpp>
* <https://skia.googlesource.com/skia/+/9512aca3e71f1f5b9d8148e3936b43e7213d3c91/src/core/SkScalerContext.cpp>
-/

namespace Raster.Skia

/-- What a device keeps for a pixel, and what is drawn on it. -/
inductive Device where
  /-- 32 bits, of which 8 are alpha: a canvas, a page. What is drawn is black with some alpha (`SkARGB32_Blitter`,
  `SkARGB32_Black_Blitter`), so that the colors of the pixels stay 0. -/
  | argb32 (alpha : UInt8 := 255)
  /-- 8 bits of coverage: the mask of a glyph (`SkA8_Blitter`). -/
  | a8
deriving DecidableEq, Repr, Inhabited

namespace Device

/-- What a pixel has that had `old` when something comes over it with some coverage. -/
def over : Device → (old coverage : UInt8) → UInt8
  | argb32 alpha, old, coverage =>
    let new := alpha.toNat * (coverage.toNat + 1) / 256
    (new + old.toNat * (256 - new) / 256).toUInt8
  | a8, old, coverage => (coverage.toNat + div255 ((255 - coverage.toNat) * old.toNat)).toUInt8

/-- `blitAntiH2`, `blitAntiV2`: the same for a pixel that comes with another one. A color with less than all alpha has a formula
of its own then (`SkBlendARGB32`), which rounds the sum and not its parts. -/
def overPair (device : Device) (old coverage : UInt8) : UInt8 :=
  match device with
  | argb32 alpha =>
    if alpha == 255 then device.over old coverage
    else
      let part := alpha.toNat * (coverage.toNat + 1)
      let rest := 65535 - part
      ((part + old.toNat * ((rest + rest / 256) / 256)) / 256).toUInt8
  | a8 => device.over old coverage

/-- The pixels of an area, row by row, after some pieces are drawn over them. -/
def draw (device : Device) (area : IRect) (pixels : ByteArray) (blits : Array Blit) : ByteArray :=
  let change (pixels : ByteArray) (x y : Int) (f : UInt8 → UInt8) : ByteArray :=
    let i := ((y - area.top) * area.width + (x - area.left)).toNat
    if h : i < pixels.size then pixels.set i (f pixels[i]) else pixels
  let one (pixels : ByteArray) (x y : Int) (coverage : UInt8) : ByteArray := change pixels x y (device.over · coverage)
  let pair (pixels : ByteArray) (x y : Int) (coverage : UInt8) : ByteArray := change pixels x y (device.overPair · coverage)
  let rect (pixels : ByteArray) (x y : Int) (width height : Nat) (coverage : UInt8) : ByteArray :=
    (List.range height).foldl (init := pixels) fun pixels (j : Nat) =>
      (List.range width).foldl (init := pixels) fun pixels (i : Nat) => one pixels (x + i) (y + j) coverage
  blits.foldl (init := pixels) fun pixels b => match b with
    | .row x y width => rect pixels x y width 1 255
    | .runs x y alphas => alphas.size.fold (fun i isIn pixels => one pixels (x + i) y alphas[i]) pixels
    | .two x y a b => pair (pair pixels x y a) (x + 1) y b
    | .below x y a b => pair (pair pixels x y a) x (y + 1) b
    | .column x y height alpha => rect pixels x y 1 height alpha
    | .rect x y width height => rect pixels x y width height 255
    | .antiRect x y width height a b =>
      rect (rect (rect pixels x y 1 height a) (x + 1) y width height 255) (x + 1 + width) y 1 height b
    | .mask bounds shared alphas =>
      (List.range shared.height.toNat).foldl (init := pixels) fun pixels (j : Nat) =>
        (List.range shared.width.toNat).foldl (init := pixels) fun pixels (i : Nat) =>
          let (x, y) := (shared.left + i, shared.top + j)
          match alphas[((y - bounds.top) * bounds.width + (x - bounds.left)).toNat]? with
          | some alpha => one pixels x y alpha
          | none => pixels

/-- An area with nothing in it. -/
def empty (area : IRect) : ByteArray := ⟨.replicate (area.width * area.height).toNat 0⟩

/-- The coverage of the pixels of an area, row by row, after some pieces are drawn on nothing. -/
def coverage (device : Device) (area : IRect) (blits : Array Blit) : ByteArray := device.draw area (empty area) blits

end Device

/-- The alpha of the pixels of a bitmap, row by row, after some coats of black are drawn on nothing, one over the other. What
clears takes everything away where it is. -/
def alphas (width height : Nat) (coats : Array Coat) : ByteArray :=
  let area : IRect := ⟨0, 0, width, height⟩
  coats.foldl (init := Device.empty area) fun pixels coat =>
    if coat.clears then
      let gone := Device.a8.coverage area coat.blits
      ⟨pixels.data.zipWith (fun a gone => if gone == 0 then a else 0) gone.data⟩
    else (Device.argb32 (coat.alpha.toNat * coat.part / 256).toUInt8).draw area pixels coat.blits

/-- `SkScalerContext::GenerateImageFromPath`, up to the filters that follow: the coverage of a glyph's outline in the pixels of
`bounds`, row by row, with `samples` of them in a row for each pixel. Skia takes 1, or 4 for glyphs with colors of subpixels.
The outline is in pixels, y down. -/
def Path.glyph (p : Path) (bounds : IRect) (samples : Nat := 1) : Except Gap ByteArray :=
  let area : IRect := ⟨0, 0, bounds.width * samples, bounds.height⟩
  let placed := p.transform
    { sx := .ofNat samples, tx := -(.ofInt bounds.left) * .ofNat samples, ty := -(.ofInt bounds.top) }
  (placed.fill area).map (Device.a8.coverage area)

end Raster.Skia
