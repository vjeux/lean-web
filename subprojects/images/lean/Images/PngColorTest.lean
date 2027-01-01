import Images.PngBrowserTest

/-!
# What browsers make of the colors of small PNG files

Each of these files says what its colors are in one way or several: by an ICC profile, by numbers of H.273, by `sRGB`, or by a gamma and primaries. Chromium 159.0.8154.112, Firefox 162.0.2 and WebKit 2413 were shown each of them on Jan 1 2027, and what stands here is
what a canvas had of it. The profiles are made here.
-/

namespace Images.PngColorTest

open Raster (bigEndianBytes)
open Images.Png Images.Gen.Png Images.PngFilesTest Images.PngBrowserTest

/-! ## Profiles -/

def join (all : List ByteArray) : ByteArray := all.foldl (· ++ ·) .empty
def u16 (n : Nat) : ByteArray := bigEndianBytes 2 n
def u32 (n : Nat) : ByteArray := bigEndianBytes 4 n

/-- A profile of version 4 with these tags, each a multiple of four bytes long. -/
def made (space : String) (tags : List (String × ByteArray)) (intent : Nat := 0) : ByteArray :=
  let start := 132 + 12 * tags.length
  let (rows, data) := tags.foldl (init := (ByteArray.empty, ByteArray.empty)) fun (rows, data) (name, own) => (rows ++ name.toUTF8 ++ u32 (start + data.size) ++ u32 own.size, data ++ own)
  join ([u32 (start + data.size), u32 0, u32 0x04400000, "mntr".toUTF8, space.toUTF8, "XYZ ".toUTF8] ++ [2026, 12, 31, 0, 0, 0].map u16 ++
    ["acsp".toUTF8, u32 0, u32 0, u32 0, u32 0, u32 0, u32 0, u32 intent, u32 63190, u32 65536, u32 54061] ++ List.replicate 12 (u32 0) ++ [u32 tags.length, rows, data])

def xyz (x y z : Nat) : ByteArray := join ["XYZ ".toUTF8, u32 0, u32 x, u32 y, u32 z]
def gamma (g : Nat) : ByteArray := join ["curv".toUTF8, u32 0, u32 1, u16 g, u16 0]

/-- Red, green and blue of sRGB with a power, in 256ths, and more tags. -/
def rgb (g : Nat) (more : List (String × ByteArray) := []) : ByteArray :=
  made "RGB " ([("wtpt", xyz 63190 65536 54061), ("rXYZ", xyz 28578 14581 912), ("gXYZ", xyz 25241 46981 6362), ("bXYZ", xyz 9376 3972 46799), ("rTRC", gamma g), ("gTRC", gamma g), ("bTRC", gamma g)] ++ more)

/-- One for gray. -/
def grayProfile : ByteArray := made "GRAY" [("wtpt", xyz 63190 65536 54061), ("kTRC", gamma 461)]

/-- A curve for bright lights by SMPTE ST 2094-50, for a picture whose brightest light is 2 to the power of 2.7839 times as bright as white. -/
def gains : ByteArray :=
  join ["hagc".toUTF8, u32 0, u32 39, ⟨#[0x00, 0x40, 0x6c, 0xbf, 0x14, 0x00, 0x00, 0x80, 0x20, 0x00, 0x00, 0x06, 0x4e, 0x0c, 0x31, 0x12, 0x13, 0x1a, 0x7c, 0x20, 0x3d, 0x3e, 0x61, 0x4c, 0x72, 0x56, 0x5b, 0x58, 0x10, 0x2c, 0x92, 0x38, 0x34, 0x3b, 0x42, 0x40, 0x10, 0x46, 0x50, 0]⟩]

/-! ## Files -/

def profile (data : ByteArray) : ChunkData := .iCCP ⟨"x".toUTF8, 0, store data⟩
def codes (primaries transfer : Nat) (range : Nat := 1) : ChunkData := .cICP ⟨primaries, transfer, 0, range⟩

/-- Every file with its name. -/
def files : List (String × ByteArray) :=
  let color (more : List ChunkData) : ByteArray := fileWith ⟨3, 1, .truecolor, 8, false⟩ [[200, 100, 50, 10, 240, 90, 255, 255, 255]] more
  let half (more : List ChunkData) : ByteArray := fileWith ⟨3, 1, .truecolorWithAlpha, 8, false⟩ [[200, 100, 50, 128, 10, 240, 90, 77, 255, 255, 255, 200]] more
  let wide (more : List ChunkData) : ByteArray := fileWith ⟨3, 1, .truecolor, 16, false⟩ [[200, 99, 100, 7, 50, 201, 10, 14, 240, 128, 90, 77, 1, 2, 3, 4, 5, 6]] more
  -- As numbers of PQ and HLG these are lights from a tenth of white to five times as bright.
  let bright (more : List ChunkData) : ByteArray := fileWith ⟨4, 1, .truecolor, 8, false⟩ [[130, 110, 90, 90, 140, 100, 185, 150, 120, 180, 180, 180]] more
  let brightHalf (more : List ChunkData) : ByteArray := fileWith ⟨3, 1, .truecolorWithAlpha, 8, false⟩ [[130, 110, 90, 128, 90, 140, 100, 77, 180, 180, 180, 200]] more
  let brightWide (more : List ChunkData) : ByteArray := fileWith ⟨2, 1, .truecolor, 16, false⟩ [[130, 99, 110, 7, 90, 201, 180, 14, 170, 128, 150, 77]] more
  let grays (more : List ChunkData) : ByteArray := fileWith (gray 3 1) [[64, 128, 200]] more
  let points : ChunkData := .cHRM ⟨31270, 32900, 70800, 29200, 17000, 79700, 13100, 4600⟩
  [("a power", color [profile (rgb 461)]), ("half transparent", half [profile (rgb 461)]), ("16 bits", wide [profile (rgb 461)]), ("gray with gray", grays [profile grayProfile]), ("gray with colors", grays [profile (rgb 461)]), ("colors with gray", color [profile grayProfile]),
    ("numbers first", color [codes 9 13, profile (rgb 461), .sRGB ⟨0⟩, .gAMA ⟨100000⟩, points]), ("then a profile", color [profile (rgb 461), .gAMA ⟨100000⟩, points]), ("then sRGB", color [.sRGB ⟨0⟩, .gAMA ⟨100000⟩, points]),
    ("sRGB and a profile", color [.sRGB ⟨0⟩, profile (rgb 461)]), ("two profiles", color [profile (rgb 461), profile (rgb 256)]), ("a broken profile", color [profile ((rgb 461).extract 0 300)]), ("a broken stream", color [.iCCP ⟨"x".toUTF8, 0, (store (rgb 461)).extract 0 250⟩]),
    ("bright", bright [codes 9 16]), ("bright and half transparent", brightHalf [codes 9 16]), ("bright with 16 bits", brightWide [codes 9 16]), ("brighter", bright [codes 9 16, .cLLI ⟨40000000, 0⟩]), ("as bright as white", bright [codes 9 16, .cLLI ⟨2030000, 0⟩]),
    ("as its makers saw it", bright [codes 9 16, .mDCV ⟨#[⟨35400, 14600⟩, ⟨8500, 39850⟩, ⟨6550, 2300⟩], ⟨15635, 16450⟩, 40000000, 50⟩]), ("HLG", bright [codes 9 18]), ("narrow", color [codes 9 13 0]), ("gains", color [profile (rgb 563 [("HAGC", gains)])])]

/-- What each browser shows of these files, the first pixels as hexadecimal digits. -/
def shownColors : List (String × String × String × String) := [
    ("a power", "d27741ff0af36dffffffffff", "d27741ff09f36dffffffffff", "d27741ff0af36dffffffffff"),
    ("half transparent", "d37842800af26d4dffffffc8", "d17842800af26d4dffffffc8", "ed81428003ff774dffffffc8"),
    ("16 bits", "d27741ff0af36dff000103ff", "d27742ff09f36dff000103ff", "d27741ff0af36dff000103ff"),
    ("gray with gray", "515151ff929292ffd2d2d2ff", "515151ff929292ffd2d2d2ff", "404040ff808080ffc8c8c8ff"),
    ("gray with colors", "515151ff929292ffd2d2d2ff", "404040ff808080ffc8c8c8ff", "404040ff808080ffc8c8c8ff"),
    ("colors with gray", "c86432ff0af05affffffffff", "c86432ff0af05affffffffff", "c86432ff0af05affffffffff"),
    ("numbers first", "f14c1dff00fd2dffffffffff", "f14c1dff00fd2dffffffffff", "c86432ff0af05affffffffff"),
    ("then a profile", "d27741ff0af36dffffffffff", "d27741ff09f36dffffffffff", "e9b68dff4cf9afffffffffff"),
    ("then sRGB", "c86432ff0af05affffffffff", "e4a77aff3bf89fffffffffff", "c86432ff0af05affffffffff"),
    ("sRGB and a profile", "d27741ff0af36dffffffffff", "d27741ff09f36dffffffffff", "c86432ff0af05affffffffff"),
    ("two profiles", "d27741ff0af36dffffffffff", "d27741ff09f36dffffffffff", "e5a87aff38f8a0ffffffffff"),
    ("a broken profile", "c86432ff0af05affffffffff", "c86432ff0af05affffffffff", "c86432ff0af05affffffffff"),
    ("a broken stream", "c86432ff0af05affffffffff", "c86432ff0af05affffffffff", "c86432ff0af05affffffffff"),
    ("bright", "9f5736ff00ac3bffff753efff2f2f2ff", "1f0d05ff002306ff60210dff484848ff", "826e5aff5a8c64ffb99678ffb4b4b4ff"),
    ("bright and half transparent", "9d56368000a93c4df1f1f1c8", "200e06800024074d474747c8", "816e5a80598b634db4b4b4c8"),
    ("bright with 16 bits", "9f5637ffffca89ff", "1f0d05ff4e3b25ff", "826e5affb4aa96ff"),
    ("brighter", "9f5736ff00ac3bffff6736ffd9d9d9ff", "1f0d05ff002306ff60210dff484848ff", "826e5aff5a8c64ffb99678ffb4b4b4ff"),
    ("as bright as white", "d9794dff00ea54ffffde7bffffffffff", "1f0d05ff002306ff60210dff484848ff", "826e5aff5a8c64ffb99678ffb4b4b4ff"),
    ("as its makers saw it", "9f5736ff00ac3bffff6736ffd9d9d9ff", "1f0d05ff002306ff60210dff484848ff", "826e5aff5a8c64ffb99678ffb4b4b4ff"),
    ("HLG", "6c5243ff16714affc0765effa6a6a6ff", "5b4537ff105d3dff985c49ff7f7f7fff", "826e5aff5a8c64ffb99678ffb4b4b4ff"),
    ("narrow", "c86432ff0af05affffffffff", "f14c1dff00fd2dffffffffff", "c86432ff0af05affffffffff"),
    ("gains", "91461fff01a73cffa7a7a7ff", "c9642eff02f05affffffffff", "c9642eff03f05affffffffff")]

/-- Whether a part of the files, from the `first` one on, are shown so; three parts, so that no command takes stock Lean long. -/
def colorsFrom (first count : Nat) : Bool :=
  shownColors.length = files.length && (shownColors.drop first |>.take count).all fun (name, chromium, firefox, webkit) =>
    let shown (profile : Images.Browser.Profile) : String := match (files.find? (·.1 = name)).bind fun file => Images.Png.Browser.still? profile file.2 with | none => "refused" | some p => hexOf p
    shown .chromium == chromium && shown .firefox == firefox && shown .webkit == webkit

/-- spec 066 FR9, FR13, FR15: each browser takes what a file says of its colors in its own order, and with its own arithmetic: with a profile and with numbers, where they are broken or there are two, half transparent, in gray and with 16 bits, and where lights are brighter than white. -/
def colors_are_those_of_each_browser : Bool := colorsFrom 0 12
#guard colors_are_those_of_each_browser
#guard colorsFrom 12 6
#guard colorsFrom 18 100

end Images.PngColorTest
