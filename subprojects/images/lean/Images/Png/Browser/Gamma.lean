/- Ported from libpng 1.6.59 and 1.6.40, and under their license, which is in `spec-data/libpng/1.6.59/LICENSE.md` and `spec-data/libpng/1.6.40/LICENSE.md`. -/
import Images.Png.Browser.Rows
import Raster.Binary
import Raster.Real.Interval

/-!
# libpng's gamma (spec 066 FR9, FR13, FR15)

Firefox 162.0.2 has libpng 1.6.59, which corrects a gamma alone by tables, and WebKit at 89ba57fa the system's libpng, 1.6.40 here, which does so for every file with one (`png.c`, `pngrtran.c`).
-/

namespace Images.Png.Browser

open Raster.Real (Interval binary64)

/-- x to the power y as a number of binary64, for x between 0 and 1: what a C library gives, but for its last bit. -/
def power (x y : Rat) : Float :=
  if x ≤ 0 then 0 else if 1 ≤ x then 1
  else match (Raster.Real.ofRat 90 x).pow 80 (Raster.Real.ofRat 90 y) with
    | some i => .ofBits (binary64.bitsOf (binary64.nearest i.low)).toUInt64
    | none => 0

namespace Libpng

/-- `floor (x + .5)` of a quotient. -/
def rounded (x : Rat) : Int := (x + 1 / 2).floor

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/png.c#L2909-L2925
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L3509-L3513
/-- Whether a product of gammas is far enough from 1 to be corrected, in 100,000ths: `png_gamma_significant`. -/
def isSignificant (gamma : Int) : Bool := gamma < 95000 || 105000 < gamma

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrtran.c#L1152-L1164
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngrtran.c#L1092-L1104
/-- Whether samples of a file with this gamma are changed for a screen with 2.2: `png_gamma_threshold`. -/
def isCorrected (file : Nat) : Bool := isSignificant (rounded (mkRat (220000 * file) 100000))

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/png.c#L3526-L3539
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L3864-L3908
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L4117-L4130
/-- The samples of 8 bits for a screen with a gamma of 2.2: `png_build_8bit_table`. -/
def bytes (file : Nat) : ByteArray :=
  let y := mkRat (rounded (mkRat (10 ^ 15) (220000 * file))) 100000
  let isOne := !isSignificant (rounded (mkRat (10 ^ 15) (220000 * file)))
  ⟨(Array.range 256).map fun (v : Nat) => if isOne || v = 0 || v = 255 then v.toUInt8 else (255 * power (mkRat v 255) y + 0.5).floor.toUInt8⟩

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/png.c#L3458-L3518
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/png.c#L3616-L3763
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L4049-L4109
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/png.c#L4196-L4326
/-- Samples of 16 bits for it, by their highest bits, as many as the chunk `sBIT` says and 8 to 11: `png_build_16to8_table`. The first is how many of the lowest bits don't count. In 1.6.59 the power is the quotient of 1 and the rounded one of `bytes`, and
in 1.6.40 the product of the two gammas. -/
def words (isNew : Bool) (file significant : Nat) : Nat × ByteArray :=
  let shift := min 8 (max 5 (if 0 < significant ∧ significant < 16 then 16 - significant else 0))
  let size := 2 ^ (16 - shift)
  let y := mkRat (if isNew then rounded (mkRat (10 ^ 10) (rounded (mkRat (10 ^ 15) (220000 * file))).natAbs) else rounded (mkRat (file * 220000) 100000)) 100000
  let bounds : Array Nat := (Array.range 255).map fun (i : Nat) =>
    let value := 257 * i + 128
    ((65535 * power (mkRat value 65535) y + 0.5).floor.toUInt32.toNat * (size - 1) + 32768) / 65535 + 1
  let go := (bounds.foldl (init := (ByteArray.emptyWithCapacity size, 0)) fun (out, i) bound => (fill i.toUInt8 (min bound size - out.size) out, i + 1)).1
  (shift, fill 255 (size - go.size) go)
where
  fill (v : UInt8) : Nat → ByteArray → ByteArray
    | 0, out => out
    | n + 1, out => fill v n (out.push v)

-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrtran.c#L2530-L2583
-- From https://github.com/mozilla-firefox/firefox/blob/240969af5975604545e2a230c17bcb3868808f45/media/libpng/pngrtran.c#L4085-L4277
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngrtran.c#L2450-L2470
-- From https://github.com/pnggroup/libpng/blob/v1.6.40/pngrtran.c#L3944-L4136
/-- What samples become by a gamma in 100,000ths. Firefox takes the nearest byte of 16 bits (`isNew`), and WebKit the higher one. -/
def tonesOf (isNew : Bool) (gamma : Option Nat) (significant : Nat) (isWide : Bool) : Tones :=
  let high (v : Nat) : UInt8 := if isNew then ((v * 255 + 32895) / 65536).toUInt8 else (v / 256).toUInt8
  match gamma.filter isCorrected with
  | none => { wide := high, alpha := high }
  | some gamma =>
    if isWide then let (shift, table) := words isNew gamma significant; { wide := fun v => table[v >>> shift]?.getD 0, alpha := high }
    else { wide := high, alpha := high, bytes := Libpng.bytes gamma }

end Libpng

end Images.Png.Browser
