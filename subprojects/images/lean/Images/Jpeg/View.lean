import Images.Bmp.Inside
import Images.Jpeg.Files
import Images.Jpeg.Libjpeg.Shown

/-!
# The picture of a JPEG file by the texts (T.81, T.871, T.872), and by libjpeg-turbo alone

T.81 gives samples of components that can have fewer columns and lines than the image (§A.1.1), T.871 says where these samples stand and which color three of them are (§6.2, §7, §9), and T.872 does so for four, which are inks (§6.1, §6.3, §7). How
a component becomes as large as the image isn't said anywhere, and neither is which color a mixture of inks has without a profile: here the nearest sample counts, and every ink lets through its own share of a color of light
(`docs/open-points.md`).

What others publish as the picture of a file is often what libjpeg-turbo's program `djpeg` makes of it, which knows nothing of profiles and of Exif: `Libjpeg.Shown.pixels?`. What a browser makes of it is `Images.Jpeg.Browser`.
-/

namespace Images.Jpeg

open Images.Bmp (argb)
open Files (Colors)

/-- The sample of a component that is the nearest to a place of the image: the one in whose share of the columns and lines it lies. `h` and `v` are the largest sampling factors of the image. -/
def nearestTo (h v : Nat) (own : Images.Gen.Jpeg.FrameComponent × Plane) (x y : Nat) : Int := own.2.nearest (x * own.1.H / h) (y * own.1.V / v)

/-- A share of a light, from 0 to 255, that an ink lets through which is there by so much, and black. -/
def through (ink black : Int) : Int := Files.round (((255 - ink : Int) : Rat) * ((255 - black : Int) : Rat) / 255)

/-- The colors of a file: by T.871 and T.872, or as the samples of one component. None where no text says what its components are. -/
def Decoded.colors? (d : Decoded) : Option Colors := Files.colors? d.components.size d.said.transform

/-- The picture of a file with 8 bits for a sample at most, each pixel with its alpha, red, green and blue. Lossless samples of fewer bits keep their share of the largest one. None where nobody says what the components are. -/
def Decoded.picture? (d : Decoded) : Option Images.Bmp.Picture := do
  guard (d.precision ≤ 8)
  let colors ← d.colors?
  let headers := d.components.map (·.1)
  let (h, v) := (mostH headers, mostV headers)
  let most : Int := 2 ^ d.precision - 1
  let whole (s : Int) : Int := if d.precision = 8 then s else Files.round ((s * 255 : Int) / (most : Rat))
  let byte (s : Int) : UInt8 := (Files.clamp s).toNat.toUInt8
  let light (r g b : Int) : UInt32 := argb 255 (byte r) (byte g) (byte b)
  let inks (C M Y K : Int) : UInt32 := light (through C K) (through M K) (through Y K)
  let pixel (x y : Nat) : UInt32 :=
    let at_ (i : Nat) : Int := (d.components[i]?.map fun own => whole (nearestTo h v own x y)).getD 0
    match colors with
    | .gray => light (at_ 0) (at_ 0) (at_ 0)
    | .rgb => light (at_ 0) (at_ 1) (at_ 2)
    | .ycc => let (r, g, b) := Files.toRgb (at_ 0) (at_ 1) (at_ 2); light r g b
    | .cmyk => inks (at_ 0) (at_ 1) (at_ 2) (at_ 3)
    | .complementedCmyk => inks (255 - at_ 0) (255 - at_ 1) (255 - at_ 2) (255 - at_ 3)
    | .ycck => let (C, M, Y, K) := Files.toCmyk (at_ 0) (at_ 1) (at_ 2) (at_ 3); inks C M Y K
  return { width := d.width, height := d.height, pixels := .ofFn fun i : Fin (d.width * d.height) => pixel (i.val % d.width) (i.val / d.width) }

/-- The samples of an image in gray that have more than 8 bits, as they are. None of another one. -/
def Decoded.gray? (d : Decoded) : Option (Array Int) := do
  let [(own, plane)] := d.components.toList | none
  guard (8 < d.precision)
  return .ofFn fun i : Fin (d.width * d.height) => nearestTo own.H own.V (own, plane) (i.val % d.width) (i.val / d.width)

/-- The pixels of samples with 8 bits, where somebody knows their colors: four inks let through what `djpeg` has for them (`cmyk_to_rgb`). -/
def Libjpeg.Shown.pixels? (s : Shown) : Option (Array UInt32) := do
  let count ← match s.colors with | .gray => some 1 | .rgb | .ycc => some 3 | .cmyk | .ycck => some 4 | _ => none
  guard (s.precision ≤ 8)
  let pixel (line : ByteArray) (x : Nat) : UInt32 :=
    let of (i : Nat) : Nat := (line[count * x + i]?.getD 0).toNat
    let through (i : Nat) : Nat := (of i * of 3 + 127) / 255
    let (r, g, b) := match count with | 1 => (of 0, of 0, of 0) | 3 => (of 0, of 1, of 2) | _ => (through 0, through 1, through 2)
    argb 255 r.toUInt8 g.toUInt8 b.toUInt8
  return s.runs.foldl (init := .emptyWithCapacity (s.width * s.height)) fun out (many, line) =>
    let own := Array.ofFn fun x : Fin s.width => pixel line x.val
    Nat.fold many (init := out) fun _ _ out => out ++ own

/-- The samples of red, green and blue, or three times those of gray, as they are where they have more than 8 bits, one pixel behind the other. -/
def Libjpeg.Shown.wide? (s : Shown) : Option (Array Nat) := do
  let count ← match s.colors with | .gray => some 1 | .rgb | .ycc => some 3 | _ => none
  guard (8 < s.precision)
  return s.lines.foldl (init := .emptyWithCapacity (3 * s.width * s.height)) fun out line =>
    Nat.fold (3 * s.width) (init := out) fun i _ out => let at_ := 2 * if count = 1 then i / 3 else i; out.push ((line[at_]?.getD 0).toNat * 256 + (line[at_ + 1]?.getD 0).toNat)

end Images.Jpeg
