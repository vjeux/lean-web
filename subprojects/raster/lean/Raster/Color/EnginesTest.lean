import Raster.Blink.Colors
import Raster.Color.IccTest
import Raster.Color.Lcms.Transform
import Raster.Color.Qcms.Transform
import Raster.Color.Skcms.Fit

/-!
# Tests of the browsers' color modules

What stands here as a result of Chromium 159.0.8154.112 (skcms and Skia), Firefox 162.0.2 (qcms) and WebKit 2413 (Little CMS 2.16) is what a canvas of theirs had on Jan 1 2027 of a picture with these colors and this profile.
-/

namespace Raster.EnginesTest

open Raster Raster.IccTest

/-! ## Powers -/

/-- spec 065 FR12: powers, logarithms and powers of 2 have the bits that glibc 2.39 has for them on a processor with FMA: near 1, small and large, below 0, and where there is none. -/
def powers_are_those_of_linux : Bool :=
  [((0x3FE0000000000000, 0x400199999999999A, 0x3FCBDB8CDADBE11F) : UInt64 × UInt64 × UInt64), (0x4000000000000000, 0x3FE0000000000000, 0x3FF6A09E667F3BCD), (0x3FE7880B5E230E4F, 0x4003333333333333, 0x3FDE9A943FA3478A),
    (0x01A56E1FC2F8F359, 0x3FF8000000000000, 0), (1, 0x3FD0000000000000, 0x2F26A09E667F3BCD), (0x3FF000000006DF38, 0x41CDCD6500000000, 0x3FF1AEC7B5CE0287), (0x4008000000000000, 0xC004000000000000, 0x3FB06C22E8802D6E),
    (0x3F69A5C37387B719, 0x3FDAAAAAAAAAAAAB, 0x3FB7294B41854F2A), (0x4202A05F20000000, 0x403E000000000000, 0x7E37E43C8800759C), (0xC000000000000000, 0x4008000000000000, 0xC020000000000000), (0, 0xBFF0000000000000, 0x7FF0000000000000)].all
      (fun (x, y, z) => (Libm.powWide (.ofBits x) (.ofBits y)).toBits == z) && (Libm.powWide (-2) 0.5).isNaN &&
  [((0x3F800000, 0) : UInt32 × UInt32), (0x3F000000, 0xBF800000), (0x40400000, 0x3FCAE00D), (0x42450B5A, 0x40B3EA82), (0x3F30A3D7, 0xBF090B80), (0x000116C2, 0xC304E08C), (0x7149F2CA, 0x42C750D1), (0x3F7FFFFF, 0xB3B8AA3B)].all
      (fun (x, y) => (Libm.log2f (.ofBits x)).toBits == y) &&
  [((0, 0x3F800000) : UInt32 × UInt32), (0x3F000000, 0x3FB504F3), (0xBFA00000, 0x3ED744FD), (0x401339C1, 0x409DA154), (0x40BCCCCD, 0x426EDB41), (0xC1A26666, 0x354FEFCD), (0x42C96666, 0x71CFEFA9)].all fun (x, y) => (Libm.exp2f (.ofBits x)).toBits == y

#guard powers_are_those_of_linux

/-! ## Colors by profiles -/

/-- A curve of 33 numbers, tables with three axes, and one of each kind of profile that the modules take another way with. -/
def ramp : ByteArray := table ((List.range 33).map fun i => min 65535 (i * i * 64))

def corners (a b c : Nat) (low : Nat × Nat × Nat) : List Nat := (List.range 8).flatMap fun i => [if i / 4 = 1 then a else low.1, if i / 2 % 2 = 1 then b else low.2.1, if i % 2 = 1 then c else low.2.2]

def profiles : List (String × ByteArray) := [
  ("a power", made {} display), ("a table", made {} (common ++ columns ++ curves ramp)), ("the formula of sRGB", made {} (common ++ columns ++ curves (para 3 [12 / 5, 1000 / 1055, 55 / 1055, 100 / 1292, 4045 / 100000]))),
  ("three curves", made {} (common ++ columns ++ [("rTRC", gamma 2), ("gTRC", gamma (22 / 10)), ("bTRC", ramp)])),
  ("other primaries", made {} (common ++ [("rXYZ", xyz (1431 / 10000) (606 / 10000) (7139 / 10000)), ("gXYZ", xyz (4361 / 10000) (2225 / 10000) (139 / 10000)), ("bXYZ", xyz (3851 / 10000) (7169 / 10000) (971 / 10000))] ++ curves (gamma (18 / 10)))),
  ("a grid", made { class_ := "scnr" } (common ++ [("A2B0", lut16 3 3 2 one (List.replicate 3 [0, 20000, 65535]) (corners 28000 30000 26000 (1000, 2000, 500)) (List.replicate 3 [0, 65535]))])),
  ("a grid with a matrix", made { class_ := "scnr" } (common ++ [("A2B0", newer "mAB " 3 3 (List.replicate 3 (gamma 1)) (some (List.replicate 3 (gamma 1), [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0])) (some (List.replicate 3 (gamma 2), [2, 2, 2], 1, corners 110 120 100 (2, 3, 1))))])),
  ("light", made {} (common ++ columns ++ curves (gamma 1))), ("numbers of H.273", made {} (display ++ [("cicp", typed "cicp" [u8 9, u8 16, u8 0, u8 1])]))]

/-- Four colors, one after the other. -/
def colors : List UInt8 := [200, 100, 50, 10, 240, 90, 255, 255, 255, 1, 2, 3]

def each (f : UInt8 → UInt8 → UInt8 → List UInt8) : List UInt8 → List UInt8
  | r :: g :: b :: rest => f r g b ++ each f rest
  | _ => []

/-- What a picture of these colors becomes in Chromium: where its profile is no color space of Skia's the decoder changes it, and then whoever draws it. -/
def chromium (data : ByteArray) : Option (List UInt8) := do
  let c ← Blink.Colors.read? data
  let (decoded?, drawn?) := (c.decoded? true .straight .straight, c.drawn? false)
  return each (fun r g b =>
    let p : Skcms.Pixel := ⟨Skcms.ofByte r, Skcms.ofByte g, Skcms.ofByte b, 1⟩
    let stored (p : Skcms.Pixel) : Skcms.Pixel := ⟨Skcms.ofByte (Skcms.toByte p.r), Skcms.ofByte (Skcms.toByte p.g), Skcms.ofByte (Skcms.toByte p.b), 1⟩
    let p := match decoded? with | none => p | some f => stored (f p)
    let p := match drawn? with | none => p | some d => d.run p
    [Skia.Pipeline.toByte p.r, Skia.Pipeline.toByte p.g, Skia.Pipeline.toByte p.b]) colors

def firefox (data : ByteArray) : Option (List UInt8) := do
  let f ← Qcms.rgb? (← Qcms.Profile.read? data)
  return each (fun r g b => let (r, g, b) := f r g b; [r, g, b]) colors

def webkit (data : ByteArray) : Option (List UInt8) := do
  let way ← Lcms.way? data
  return each (fun r g b => let (r, g, b) := way.apply r g b; [r, g, b]) colors

/-- spec 065 FR14: each browser's module has its own arithmetic for the same profile: for a power, a table, a formula, three different curves, other primaries, grids of older and newer tables, and for a profile that has numbers of H.273 beside its curves, which count in Chromium alone. -/
def profiles_give_the_colors_of_each_browser : Bool :=
  let all : List (String × List UInt8 × List UInt8 × List UInt8) := [
    ("a power", [0xc9, 0x64, 0x2e, 0x02, 0xf0, 0x5a, 255, 255, 255, 0, 0, 0], [0xc9, 0x64, 0x2e, 0x01, 0xf0, 0x5a, 255, 255, 255, 0, 0, 0], [0xc9, 0x64, 0x2e, 0x02, 0xf0, 0x5a, 255, 255, 255, 0, 0, 0]),
    ("a table", [0xce, 0x6d, 0x37, 0x05, 0xf2, 0x63, 255, 255, 255, 0, 1, 1], [0xce, 0x6d, 0x37, 0x04, 0xf2, 0x63, 255, 255, 255, 0, 1, 1], [0xce, 0x6d, 0x37, 0x05, 0xf2, 0x63, 255, 255, 255, 0, 1, 1]),
    ("the formula of sRGB", [0xc8, 0x64, 0x32, 0x0a, 0xf0, 0x5a, 255, 255, 255, 1, 2, 3], [0xc8, 0x64, 0x32, 0x09, 0xf0, 0x5a, 255, 255, 255, 1, 2, 3], [0xc8, 0x64, 0x32, 0x0a, 0xf0, 0x5a, 255, 255, 255, 1, 2, 3]),
    ("three curves", [0xce, 0x64, 0x37, 0x05, 0xf0, 0x63, 255, 255, 255, 0, 0, 1], [0xce, 0x64, 0x37, 0x04, 0xf0, 0x63, 255, 255, 255, 0, 0, 1], [0xce, 0x64, 0x37, 0x05, 0xf0, 0x63, 255, 255, 255, 0, 0, 1]),
    ("other primaries", [0x78, 0x41, 0xd2, 0xf3, 0x6d, 0x0a, 255, 255, 255, 1, 1, 0], [0x78, 0x41, 0xd2, 0xf3, 0x6d, 0x0a, 255, 255, 255, 0, 1, 0], [0x77, 0x41, 0xd2, 0xf3, 0x6d, 0x0a, 255, 255, 255, 1, 1, 0]),
    ("a grid", [0xdb, 0, 0x4a, 0, 0xe6, 0x33, 0xaa, 0xb7, 0xb9, 0, 0x3d, 0x17], [255, 0, 0x67, 0, 255, 0x49, 0xe8, 0xf9, 0xfb, 2, 0x56, 0x21], [255, 0, 0x67, 0, 255, 0x49, 255, 255, 255, 0x1e, 0x52, 0x24]),
    ("a grid with a matrix", [255, 0, 0x42, 0, 255, 0, 0xe7, 0xfd, 0xf9, 0x14, 0x30, 0x14], [255, 0, 0x42, 0, 255, 0, 0xe7, 0xfd, 0xf9, 0x14, 0x31, 0x14], [255, 0, 0x42, 0, 255, 0, 255, 255, 255, 0x14, 0x31, 0x14]),
    ("light", [0xe5, 0xa8, 0x7a, 0x38, 0xf8, 0xa0, 255, 255, 255, 0x0d, 0x16, 0x1c], [0xe5, 0xa8, 0x7a, 0x38, 0xf8, 0xa0, 255, 255, 255, 0x0d, 0x16, 0x1c], [0xe5, 0xa8, 0x7a, 0x38, 0xf8, 0xa0, 255, 255, 255, 0x0d, 0x16, 0x1c]),
    ("numbers of H.273", [255, 0, 0, 0, 255, 0, 255, 255, 255, 0, 0, 0], [0xc9, 0x64, 0x2e, 0x01, 0xf0, 0x5a, 255, 255, 255, 0, 0, 0], [0xc9, 0x64, 0x2e, 0x02, 0xf0, 0x5a, 255, 255, 255, 0, 0, 0])]
  all.length = profiles.length && all.all fun (name, skcms, qcms, lcms) => (profiles.find? (·.1 = name)).any fun (_, data) => chromium data == some skcms && firefox data == some qcms && webkit data == some lcms

#guard profiles_give_the_colors_of_each_browser

/-- spec 065 FR14: a profile for gray has its one curve for all three colors in Firefox, and none of its own in WebKit, which leaves such a picture as it is. In Chromium it is one for colors whose primaries all have the white of the profile. -/
def profiles_for_gray_have_one_curve : Bool :=
  let data := made { space := "GRAY" } (common ++ [("kTRC", gamma (18 / 10))])
  let gray? := (Qcms.Profile.read? data).bind Qcms.gray?
  gray?.any (fun f => [200, 10, 255, 1].map f == [0xd2, 0x0a, 255, 0]) && (Lcms.way? data).isNone && (Skcms.Profile.read? true data).any fun p => p.space = Icc.code "GRAY" && p.toXyz?.isSome

#guard profiles_for_gray_have_one_curve

/-- spec 065 FR14: profiles that are cut short or have a tag beyond their end are taken by none of the three. qcms doesn't look at the signature, and skcms takes none of version 5. -/
def broken_profiles_are_refused_as_by_each_browser : Bool :=
  let data := made {} display
  let taken (data : ByteArray) : Bool × Bool × Bool := ((Skcms.Profile.read? true data).isSome, (Qcms.Profile.read? data).isSome, (Lcms.way? data).isSome)
  taken data == (true, true, true) && taken (data.extract 0 200) == (false, false, false) && taken (changed data (132 + 12 * 3 + 4) (u32 100000)) == (false, false, false) &&
    taken (changed data 36 "acsq".toUTF8) == (false, true, false) && taken (made { version := 0x05000000 } display) == (false, true, true)

#guard broken_profiles_are_refused_as_by_each_browser

/-! ## Curves as formulas -/

/-- spec 065 FR14: skcms finds a formula near a table, and how far it is from it. Two numbers are a line, three are two lines, and a table that falls or is the same everywhere has none. -/
def tables_are_near_a_formula : Bool :=
  let own (values : List Nat) : Skcms.Curve := (Skcms.Read.curve? (table values) 0).elim default (·.1)
  let srgb := own ((List.range 256).map fun i => (65535 * (Skcms.Transfer.srgb.eval (i.toFloat32 / 255)) + 0.5).toUInt32.toNat)
  let isNear (x y by_ : Float32) : Bool := (x - y).abs < by_
  srgb.near?.any (fun (t, error) => isNear t.g 2.4 0.01 && isNear t.a 0.948 0.01 && isNear t.b 0.052 0.01 && isNear t.c 0.0774 0.001 && error < 1 / 512) && srgb.isUndoneBy .toSrgb &&
    (own [0, 65535]).near?.any (fun (t, _) => t == { g := 1 }) && (own [0, 20000, 65535]).near?.any (fun (t, _) => t.g == 1 && t.d == 0.5 && isNear t.a 1.38964 0.00001 && isNear t.c 0.610361 0.00001) && (own [65535, 0]).near?.isNone && (own [0, 0, 0]).near?.isNone

#guard tables_are_near_a_formula

/-! ## Bright lights -/

/-- The bytes of SMPTE ST 2094-50 in the profile `AppleHagc.icc` of skcms, which Apple made: for a picture whose brightest light is 2 to the power of 2.7839 times as bright as white, one curve with five points for a screen without bright lights. -/
def apple : ByteArray := ⟨#[0x00, 0x40, 0x6c, 0xbf, 0x14, 0x00, 0x00, 0x80, 0x20, 0x00, 0x00, 0x06, 0x4e, 0x0c, 0x31, 0x12, 0x13, 0x1a, 0x7c, 0x20, 0x3d, 0x3e, 0x61, 0x4c, 0x72, 0x56, 0x5b, 0x58, 0x10, 0x2c, 0x92, 0x38, 0x34, 0x3b, 0x42, 0x40, 0x10, 0x46, 0x50]⟩

/-- spec 065 FR14: metadata for bright lights are read as Skia reads them, and refused where a byte is missing, a bit that is kept free is set, a reader of a later version is asked for, or the curve is for a screen like the picture's own. -/
def gains_are_read : Bool :=
  let isNear (x y : Float32) : Bool := (x - y).abs < 0.0001
  let set (i : Nat) (v : UInt8) : ByteArray := changed apple i ⟨#[v]⟩
  let points : List (Float32 × Float32 × Float32) := [(0, -0.8253, -0.648168), (1.614, -1.5969, -0.326078), (3.121, -1.957, -0.252111), (4.627, -2.2107, -0.140541), (6.78, -2.2544, 0)]
  (Skia.Gains.read? apple).any (fun g => g.white == 203 && !g.isMade && g.map?.any fun m => isNear m.headroom 2.7839 && some m.primaries == Skia.ColorSpace.pointsOf? 12 && m.curves.size = 1 && m.curves.all fun c =>
      c.headroom == 0 && isNear c.mixture.largest 0.5 && isNear c.mixture.green (1 / 6) && c.mixture.own == 0 && c.points.size = 5 && (c.points.toList.zip points).all fun (p, (x, y, m)) => isNear p.x x && isNear p.y y && isNear p.slope m) &&
    (Skia.Gains.read? (apple.extract 0 (apple.size - 1))).isNone && (Skia.Gains.read? (set 0 1)).isNone && (Skia.Gains.read? (set 0 0x0c)).isNone && (Skia.Gains.read? (set 1 0x41)).isNone

#guard gains_are_read

/-- spec 065 FR14: on a dark screen no light is brighter than white: the brightest one that a picture has becomes white, white becomes darker, and where nothing is brighter than white nothing changes. A light that is clearly brighter than another one stays so for a picture of 1,000 or 4,000 cd/m². For one of 10,000 the eight points of the curve are too far from each other, and a light twice as bright as white is shown darker than one of 1.5 times. -/
def bright_lights_are_made_darker : Bool :=
  let of? (peak : Float32) : Option Skia.ToneMap := Skia.ToneMap.of? (.ofHeadroom (if peak ≤ 203 then 0 else Libm.log2f (peak / 203))) 1
  let lit (peak x : Float32) : Float32 := ((of? peak).map fun m => (m.lit ⟨x, x, x, 1⟩).r).getD (-1)
  let isNear (x y : Float32) : Bool := (x - y).abs < 0.005
  [1000, 4000, 10000].all (fun peak => isNear (lit peak (peak / 203)) 1 && isNear (lit peak 1) 0.5 && isNear (lit peak 0.2) 0.1) && isNear (lit 400 1) 0.787 && lit 203 1 == 1 && lit 100 0.3 == 0.3 &&
    ([1000, 4000].all fun peak => (List.range 40).all fun i => lit peak (i.toFloat32 / 8) < lit peak ((i + 1 : Nat).toFloat32 / 8)) && isNear (lit 10000 1.5) 0.618 && isNear (lit 10000 2) 0.59

#guard bright_lights_are_made_darker

end Raster.EnginesTest
