# Fonts, shaping and glyph rasterization

Text from a font file to pixels: font files, glyph outlines and their hinting, variable and color fonts, shaping, and the rasterization of glyphs.

This is a sub-project of lean-web: it uses nothing of JavaScript, and everything of it is in this folder ([spec 060](../../specs/060-sub-projects/spec.md)).

## Use it from Lean

How to add lean-web to your project is in the [main README](../../README.md#use-it-from-lean); build this library with `lake build Fonts`.

The examples read Noto Sans: save [this file](https://github.com/google/fonts/raw/d50d12f162efc7bde4ce60f64b03949c56c9f317/ofl/notosans/NotoSans%5Bwdth%2Cwght%5D.ttf) as `NotoSans.ttf` where you run Lean, or take a font of your own.

**Open a font and look at a glyph.** Whatever reads a font gives a `Read`: the value, or a `Fault` that says why there is none ([its four kinds](#what-is-read-and-what-is-refused)).

```lean
import Fonts.Glyph

open Fonts

/-- What a font says of itself. -/
def describe (data : ByteArray) : Read String := do
  let font ← Font.ofFile data
  return s!"{← font.numGlyphs} glyphs, {(← font.head).unitsPerEm} units for an em"

#eval return describe (← IO.FS.readBinFile "NotoSans.ttf")
-- Except.ok "4515 glyphs, 1000 units for an em"
#eval describe (.mk #[0, 1, 0, 0])
-- Except.error (Fonts.Fault.broken "a read beyond the end")

/-- The points of a glyph, x and y. A value of an axis is in 1/65536, as fonts store it. -/
def points (data : ByteArray) (values : List (Tag × Int)) (glyph : Nat) : Read (Array (Rat × Rat)) := do
  let font ← Font.ofFile data
  let outline ← font.outline (← font.instance values) glyph
  return outline.points.map fun p => (p.x, p.y)

-- glyph 79 is the letter l, and the font is variable: here it is as it is stored, and at a weight of 650
#eval return points (← IO.FS.readBinFile "NotoSans.ttf") [] 79
-- Except.ok #[(173, 0), (85, 0), (85, 760), (173, 760)]
#eval return points (← IO.FS.readBinFile "NotoSans.ttf") [(.of "wght", 650 * 0x10000)] 79
-- Except.ok #[((439459 : Rat)/2048, 0), ((619275 : Rat)/8192, 0), ((619275 : Rat)/8192, 760), ((439459 : Rat)/2048, 760)]
```

An outline has exact coordinates: rational numbers in the font's own units, y upwards, as the standard says, before any engine rounds them. `outline.ends` has the last point of each contour, and `p.kind` says whether a point is on the curve or controls it.

Engines do round on their way, and a browser shows it: `font.outline place glyph { rounding := .freeType }` has the numbers of FreeType, and `.skrifa` those of skrifa, Chromium's engine (`Fonts.Rounding`). `cargo xtask differential fonts/outlines` asks both, and HarfBuzz, about every glyph of the font corpus at any place on its axes, and about random fonts.

**Draw a glyph.** `font.path` gives a glyph as a path at a size, in pixels and y downwards, and the library [`Raster`](../raster/README.md) says how much of each pixel that covers:

```lean
import Fonts.Glyph
import Raster.Curve

open Fonts

/-- A glyph in rows of signs, a darker one where it covers more of a pixel. -/
def draw (data : ByteArray) (glyph : Nat) (pixelsPerEm : Rat) (width above below : Nat) : Read (List String) := do
  let font ← Font.ofFile data
  let path ← font.path (← font.instance []) glyph pixelsPerEm
  return (List.range (above + below)).map fun (row : Nat) => String.ofList <| (List.range width).map fun (column : Nat) =>
    let (low, high) := path.coverage .nonzero column (row - above) 4
    ".:-=+*#%@".toList[((low + high) * 4).floor.toNat]!

-- glyph 68 is the letter a, here at 20 pixels per em
#eval do
  match draw (← IO.FS.readBinFile "NotoSans.ttf") 68 20 11 11 1 with
  | .ok rows => rows.forM IO.println
  | .error why => IO.println (repr why)
-- ..:+#%#*:..
-- ..*%*+*%%..
-- .......=@=.
-- .......:@+.
-- ....--=+@+.
-- ..*%%%##@+.
-- .*%+...:@+.
-- .%#....:@+.
-- .%#....+@+.
-- .#%+:-*#%+.
-- .:#@@%*.#+.
-- ...::......
```

A curve is halved four times here; `(low, high)` are two bounds of what it covers, and with one halving more they come closer to each other. A font can begin a contour with any of its points, and `Fonts.inside_of_contour_closed` proves that the same is inside.

**Read a table.** The structures of OpenType have readers in the modules of `Fonts.Gen`, and their fields have the standard's names. `Fonts.Gen.Gpos` is for the table `GPOS`:

```lean
import Fonts.Gen.Gpos
import Fonts.Sfnt

open Fonts

/-- The features in the table `GPOS`, each once. -/
def features (data : ByteArray) : Read (List String) := do
  let font ← Font.ofFile data
  let gpos ← Gpos.Header.read (← font.table (.of "GPOS"))
  let list ← gpos.featureListOffset.get
  let records ← list.featureRecords.toArray
  return (records.map fun r => toString r.featureTag).toList.eraseDups

#eval return features (← IO.FS.readBinFile "NotoSans.ttf")
-- Except.ok ["abvm", "blwm", "dist", "kern", "mark", "mkmk"]
```

`.get` reads what an offset leads to, and `.toArray` the elements of an array. Neither is read before you ask for it.

**Say how much a font can ask for.** One of a hundred bytes can ask for years of work, so an outline has limits, which the fonts that people use are far from. They are fields of `OutlineOptions`:

```lean
import Fonts.Glyph

open Fonts

#eval do
  let data ← IO.FS.readBinFile "NotoSans.ttf"
  return (do (← Font.ofFile data).outline #[] 79 { mostWork := 3 } : Read (Outline Rat))
-- Except.error (Fonts.Fault.limit "work for a glyph")
```

**Prove something about it.** A table for layout says with sets which glyphs it is about, and a glyph has an index in its set. What is proved here holds for every set that is in order, and you can use it in your own proofs:

```lean
import Fonts.Layout.Glyphs

open Fonts.Common

-- the set of the glyphs 5 to 7, whose indexes begin at 0, and of glyph 9
#eval [4, 5, 7, 9].map (coverageIndex [(5, 7, 0), (9, 9, 3)])
-- [none, some 0, some 2, some 3]

/-- The index of a glyph is its place among all glyphs of the set. -/
example (ranges : Ranges) (ordered : InOrder ranges) (glyph : Nat) :
    coverageIndex ranges glyph = (glyphsOf ranges).idxOf? glyph :=
  coverageIndex_isIndex ranges ordered glyph
```

**Open a font that a page brought.** WOFF 1.0 and WOFF 2.0 are fonts that are compressed: `Woff.One.unpack` and `Woff.Two.unpack` give the font back, and each condition for which the standards refuse a file is a fault. `pack` goes the other way, with a compressor that you give it, of zlib for the first and of Brotli for the second:

```lean
import Fonts.Woff.One

open Fonts

/-- A stream of zlib that only stores, for up to 65,535 bytes. -/
def stored (data : ByteArray) : ByteArray :=
  let (a, b) := data.foldl (init := (1, 0)) fun (a, b) x => let a := (a + x.toNat) % 65521; (a, (b + a) % 65521)
  let (n, rest) := (data.size, 0xFFFF - data.size)
  Woff.put32 (⟨#[0x78, 1, 1, .ofNat n, .ofNat (n / 0x100), .ofNat rest, .ofNat (rest / 0x100)]⟩ ++ data) (b * 0x10000 + a)

/-- A font with a single table of null bytes. -/
def font : ByteArray := Woff.fontOf 0x00010000 [{ tag := .of "post", data := .mk (Array.replicate 32 0), checksum := 0 }]

#eval (Woff.One.pack stored font >>= Woff.One.unpack).toOption.map fun file => (file.header.numTables, file.font == font)
-- some (1, true)
#eval match Woff.One.unpack font with | .ok _ => none | .error why => some why
-- some (Fonts.Fault.broken "no WOFF file")
```

`Fonts.Incremental` has W3C's Incremental Font Transfer: which patches a font asks for when a page needs more characters, and the font with these patches applied (`Incremental.extended`).

**Ask a font what a page asks it.** `Fonts.Face` has what CSS needs to lay out lines, in one module. `FontFile.open` takes the bytes that were fetched (an sfnt, a collection, WOFF or WOFF2), `face` a font of them, `at` a place on its axes, and `Sized` a size in pixels. A character that the font has not has no advance, and a run says which characters each glyph stands for:

```lean
import Fonts.Face

open Fonts

/-- A font at a weight and a size. -/
def openAt (bytes : ByteArray) (weight size : Rat) : Read Sized := do
  let face ← (← FontFile.open bytes).face
  return { at_ := ← face.at [("wght", weight)], size }

/-- The ascent and the descent in pixels, and the advances of three characters. -/
def sizes (bytes : ByteArray) : Read ((Rat × Rat) × List (Option Rat)) := do
  let font ← openAt bytes 400 20
  let lines ← font.lines
  return ((lines.ascent, lines.descent), ← [0x41, 0x20, 0x6C34].mapM font.advanceOf?)

#eval return sizes (← IO.FS.readBinFile "NotoSans.ttf")
-- Except.ok (((1069 : Rat)/50, (293 : Rat)/50), [some (639 : Rat)/50, some (26 : Rat)/5, none])

/-- The parts of a text that no line can end inside of: the first character, the one behind the last, and the width in pixels. -/
def widths (bytes : ByteArray) (text : String) : Read (List (Nat × Nat × Rat)) := do
  return parts (← (← openAt bytes 400 20).run (text.toList.map Char.toNat))

-- `V` and `A` are nearer to each other than their advances say, and `ffi` is one glyph
#eval return widths (← IO.FS.readBinFile "NotoSans.ttf") "VAffi"
-- Except.ok [(0, 1, (56 : Rat)/5), (1, 2, (639 : Rat)/50), (2, 5, (473 : Rat)/25)]

/-- What a file says of itself, for whoever chooses one font among several: its family with its style there, its version and its weight. -/
def says (bytes : ByteArray) : Read (FamilyName × Option (Nat × Nat) × Option Nat) := do
  let own ← (← (← FontFile.open bytes).face).font.saysOfItself
  return (own.families.typographic, own.version?, own.style.weight?)

#eval return says (← IO.FS.readBinFile "NotoSans.ttf")
-- Except.ok ((some "Noto Sans", some "Regular"), some (2, 15), some 400)
```

Lengths are exact rational numbers. With `scale := freeType16` they are those that FreeType has without hints. WOFF2 has to be decompressed, which takes about 50 ms for 100 kB: open each file once.

**Ask whether a font is made as the standard asks.** `Fonts.Rules` has what the pages of OpenType and Adobe's notes ask of whoever makes a font, 236 rules, each by the address of its sentence. `Rules.broken` has those that a font breaks:

```lean
import Fonts.Glyph
import Fonts.Rules.All

open Fonts

#eval do
  let .ok font := Font.ofFile (← IO.FS.readBinFile "NotoSans.ttf") | throw (IO.userError "no font")
  return (Rules.broken font, Rules.broken font .should)
-- (["recom#name-table/9", "recom#name-strings/10"],
--  ["fvar#instancerecord/19", "fvar#instancerecord/20", "os2#uswindescent/10", "recom#loca-table/1"])

/-- How far a line reaches above and below its baseline, and the space to the next one, at a weight. -/
def lineAt (data : ByteArray) (weight : Int) : Read (List Rat) := do
  let font ← Font.ofFile data
  let line ← font.lineMetrics (← font.instance [(.of "wght", weight * 0x10000)])
  return [line.ascender, line.descender, line.gap]

#eval return lineAt (← IO.FS.readBinFile "NotoSans.ttf") 650
-- Except.ok [1069, -293, 0]
```

**Lay out a text.** `font.layout` turns characters into glyphs with their places, from left to right: by the features and lookups of the font, and by the rules that Microsoft's pages have for each script. `TextOptions` say the script by its name in ISO 15924, the language, the direction, and which features are on or off:

```lean
import Fonts.Layout.HarfBuzz
import Fonts.Layout.Shape
import Fonts.Names

open Fonts

/-- The glyphs of a text from left to right: the name of each, where it is and how far the pen goes on, in units of the font. -/
def layOut (data : ByteArray) (text : String) (options : TextOptions := {}) : Read (List (String × Rat × Rat)) := do
  let font ← Font.ofFile data
  let glyphs ← font.layout (← font.instance []) (text.toList.map Char.toNat) options
  let name ← font.names
  return glyphs.map fun g => ((name g.glyph).getD "?", g.x, g.advance)

-- Devanagari has the sign of the vowel I in front of its letter
#eval return layOut (← IO.FS.readBinFile "NotoSans.ttf") "कि" { script := "Deva" }
-- Except.ok [("uni093F.04", 0, 259), ("uni0915", 259, 768)]

-- a profile does what a library does otherwise than the pages: HarfBuzz makes a fraction that nobody asked for
def namesOf (data : ByteArray) (text : String) (options : TextOptions := {}) : Read (List String) := do
  return (← layOut data text options).map (·.1)

#eval return namesOf (← IO.FS.readBinFile "NotoSans.ttf") "1⁄2"
-- Except.ok ["one", "fraction", "two"]
#eval return namesOf (← IO.FS.readBinFile "NotoSans.ttf") "1⁄2" { profile := .harfBuzz }
-- Except.ok ["one.numr", "fraction", "two.dnom"]
```

What each choice of `Layout.Profile.harfBuzz` is about is in [docs/disagreements.md](../../docs/disagreements.md#opentype-laying-out-text).

**Fit a glyph to the pixels.** A TrueType font has programs that move the points of its glyphs at each size. `TrueType.Fitter.of?` runs those of the font, and `fit` the one of a glyph. Here is a font of a single triangle, 32 units wide and 60 high, whose program moves its top to a whole pixel:

```lean
import Fonts.FileTest
import Fonts.Interpreter.Engine.Fit

open Fonts Fonts.FileTest Fonts.TrueType

/-- A glyph with its program: `SVTCA[0] PUSHB[000] 2 MDAP[1]`, so point 2 goes to the grid along y. -/
def triangle : List UInt8 := words [1, 0, 0, 32, 60, 2, 4] ++ [0x00, 0xB0, 2, 0x2F] ++ [0x31, 0x33, 0x27, 32, 32, 60]

def small : ByteArray := fontFile 0x00010000 [
  ("glyf", triangle), ("head", headTable 64 100), ("hhea", metricsHeader 1), ("hmtx", words [40, 0]), ("loca", words [0, 12]), ("maxp", words [1, 0, 1, 3, 1, 0, 0, 1, 0, 0, 0, 0, 16, 0, 0, 0])]

/-- The points of a glyph at a size in pixels, before and after its program. -/
def fitted (data : ByteArray) (glyph : Nat) (size : Rat) : Read (List (Rat × Rat) × List (Rat × Rat)) := do
  let font ← Font.ofFile data
  let before ← font.outline #[] glyph
  let some fitter ← Fitter.of? font #[] { ppemX := size, ppemY := size } | throw "no TrueType outlines"
  let (g, _) ← fitter.fit glyph
  let scale := size / (← font.head).unitsPerEm
  return (before.points.toList.map fun p => (p.x * scale, p.y * scale), g.outline.points.toList.map fun p => (p.x, p.y))

#eval fitted small 0 18
-- Except.ok ([(0, 0), (9, 0), (0, (135 : Rat)/8)], [(0, 0), (9, 0), (0, 17)])

/-- The advance of a glyph behind its program: by the pages, in FreeType with black and white, and in skrifa with grays, as Chromium draws. -/
def advances (data : ByteArray) (glyph : Nat) (size : Rat) : Read (Rat × Rat × Rat) := do
  let font ← Font.ofFile data
  let options : FitOptions := { ppemX := size, ppemY := size, rendering := { version := 40 } }
  let grays : Rendering := { version := 40, isClearType := true, isGrayClearType := true, isSymmetric := true }
  let some fitter ← Fitter.of? font #[] options | throw "no TrueType outlines"
  let some one ← Engine.Fitter.of? font #[] .freeType options | throw "no TrueType outlines"
  let some other ← Engine.Fitter.of? font #[] .skrifa { options with rendering := grays } | throw "no TrueType outlines"
  return ((← fitter.fit glyph).1.advances.1, (← one.fit glyph).1.advances.1, (← other.fit glyph).1.advances.1)

-- 40 units of 64 are 11 1/4 pixels, and engines have whole ones
#eval advances small 0 18
-- Except.ok ((45 : Rat)/4, 11, 11)
```

`TrueType.Fitter` is what the pages say, and `TrueType.Engine.Fitter` what FreeType and skrifa do, in every 64th of a pixel: `rendering` has the version of the interpreter that they are, and how they draw. Where the two part is in [docs/disagreements.md](../../docs/disagreements.md#instructions).

**Ask what a font says of itself.** `Font.styleName?` gives the names of a style, by the table `STAT`: for a font that varies at any place on its axes, and for both models of a family, the one that knows weights and widths and the older one of four styles. `Font.texts` has the texts of a name in each language. The other questions of `Fonts.Said` work the same way: `languages`, the boxes of `ideographs?`, `heightsAt?` and `wantedAt?` a size, and the pictures and bitmaps of a glyph, with `pictureOf?` and `bitmapOf?`.

```lean
import Fonts.Said

open Fonts

/-- The name of a style in English: that of a model that knows weights and widths, and those of the family and the style in a model of four styles. -/
def styleAt (data : ByteArray) (values : List (Tag × Int)) : Read (List String × List String × List String) := do
  let font ← Font.ofFile data
  let some style ← font.styleName? (values.map fun (tag, value) => (tag, value * 0x10000)) | return ([], [], [])
  let text (names : List Nat) : Read (List String) := names.flatMapM fun name => do
    return ((← font.texts name).filter (·.language = 0x409)).map (·.text)
  return (← text style.style, ← text style.familyOfFour, ← text style.styleOfFour)

-- a light and condensed style is the regular one of a family of its own, where a family has four styles
#eval return styleAt (← IO.FS.readBinFile "NotoSans.ttf") [(.of "wght", 300), (.of "wdth", 75)]
-- Except.ok (["Light", "Condensed"], ["Light", "Condensed"], ["Regular"])
#eval return styleAt (← IO.FS.readBinFile "NotoSans.ttf") []
-- Except.ok (["Regular"], [], ["Regular"])
```

**Paint a color glyph.** `Colr.glyph?` gives what `COLR` paints for a glyph, of version 0 or 1, at an instance and with a palette of `CPAL`, and `color` the color of a point of the design grid, as light with its alpha multiplied into it, which is how colors are mixed there; `toSrgb` gives what a client that draws in sRGB wants:

```lean
import Fonts.Color.Paint

open Fonts

/-- The colors of a glyph at some points of the design grid, with the first palette of the font, in 255ths of sRGB and alpha. -/
def colorsAt (data : ByteArray) (glyph : Nat) (points : List (Rat × Rat)) : Read (Option (List (List Int))) := do
  let font ← Font.ofFile data
  let some (source, table) ← Colr.source? font #[] | return none
  let some colored ← Colr.glyph? source table glyph | return none
  return some (points.map fun (x, y) =>
    let (red, green, blue, alpha) := (colored.color 4 ⟨x, y⟩).toSrgb
    [red, green, blue, alpha].map fun c => (c * 255 + 1 / 2).floor)

-- a font of HarfBuzz's tests whose glyph 1 is a square of one color
#eval return colorsAt (← IO.FS.readBinFile "ColrCheck.ttf") 1 [(100, 100), (5000, 100)]
-- Except.ok (some [[200, 0, 0, 255], [0, 0, 0, 0]])
```

A color glyph is drawn as the glyph itself: it has its advance. Bold or italic that a client makes of a font are for glyphs of one color (`colr#overview/28`). `drawn` is the glyph as a tree of outlines, colors, gradients, transforms, boxes and modes, for whoever draws it with a library of its own; HarfBuzz and skrifa are asked about that tree in `cargo xtask differential fonts/colors`. `Fonts.Color.Svg` has what the page `SVG ` says around a document, which the web's SVG draws.

**Set a formula.** `MathTable.source?` has what `MATH` says: `values?` its constants by their names, with functions for where the parts of a formula stand (`superscriptShift`, `numeratorShift`, `radicalDegree` and the others of `Fonts.Math.Constants`, each with what the page asks of it as a theorem), the corrections and the kerning of a glyph, and how a glyph grows. An assembly is as long as what is asked for, which is a theorem too; `stretch` does it as web pages do, by MathML Core:

```lean
import Fonts.Math.Constants
import Fonts.Math.Grow

open Fonts MathTable

/-- How far the numerator of a fraction goes up in a line of text, whose ink reaches 200 units below its baseline; and the glyphs of a parenthesis of a height, with the place of each. -/
def formula (data : ByteArray) (parenthesis : Nat) (height : Rat) : Read (Option Rat × List (Nat × Rat)) := do
  let font ← Font.ofFile data
  let some table ← source? font | return (none, [])
  let up := (← table.values?).map fun constants => numeratorShift constants {} ⟨500, 200⟩
  let some growing := table.variants? | return (up, [])
  match ← growing.grow table.setting true parenthesis height with
  | .glyph id => return (up, [(id, 0)])
  | .parts all _ => return (up, all.map fun part => (part.glyph, part.offset))

-- 1,000 units to an em: a parenthesis of 1,500 is one glyph, and one of 4,000 has an upper and a lower part with two pieces between them
#eval return formula (← IO.FS.readBinFile "STIXTwoMath.ttf") 1064 1500
-- Except.ok (some 585, [(1303, 0)])
#eval return formula (← IO.FS.readBinFile "STIXTwoMath.ttf") 1064 4000
-- Except.ok (some 585, [(4862, 0), (4861, 1173), (4861, 1575), (4860, 2727)])
```

**Not there yet:** the pixels that a browser draws, which has its own way to compute them.

## What is in this folder

- [Spec 064](specs/064-fonts/spec.md) says what it has to do, and which tests hold it to that.
- `lean/Fonts/` is its library, `Fonts`. It may import `Unicode`, `Compression` and `Raster`, and Lean's own library.
- `spec-data/opentype/` has the rows of the tables on the pages of the OpenType specification, and `spec-data/cff/` those of Adobe's notes on CFF, each with their own terms ([Microsoft's](spec-data/opentype/1.9.1/LICENSE.md), [Adobe's](spec-data/cff/2003-12/LICENSE.md)). `spec-data/language-subtags/` has the subtags of IANA's registry, which the tags for languages in `meta` are made of. `crates/fonts-tables/` makes the structures of the library and the tables of the notes from them. `crates/fonts-pages/` reads the pages whole, and compares each with what it prints again from what it has read. `crates/fonts-check/` has the suites, and `tests/` what they are expected to do.
- `spec-data/freetype/`, `harfbuzz/`, `skrifa/`, `skia/` and `chromium/` have the notices and licenses of the programs whose source files parts of this library and of its comparisons follow, with a table of which part follows which file and how that is known. Portions of this software are copyright © 2026 The FreeType Project (https://freetype.org). All rights reserved. It is based in part of the work of the FreeType Team, under the [FreeType License](spec-data/freetype/2-15-0/FTL.TXT).

## What there is

| Part | Modules |
|---|---|
| Font files: windows on bytes, the data types, structures written as the standard's tables, offsets with where they count from, the table directory and its rules | `Fonts.Bytes`, `Fonts.Shape`, `Fonts.Record`, `Fonts.Link`, `Fonts.Tree`, `Fonts.Sfnt`, `Fonts.Places`, `Fonts.Directory` |
| **Every structure of OpenType 1.9.1**, 350 of them, and its tables of masks and numbers | `Fonts.Gen.*`, generated, one module for each table or two; `Fonts.Gen.Common` for what layout tables share, and `Fonts.Gen.Numbers`. `Fonts.Table.*` for what is done with some of them |
| Variable fonts: axes and `avar`, regions and their scalars, the two kinds of stores, `gvar`, `cvar`, `HVAR`, `VVAR`, `MVAR` | `Fonts.Variations.*` |
| TrueType outlines: `glyf` and `loca`, and the glyph that they mean at an instance | `Fonts.TrueType.*` |
| CFF outlines: `CFF ` and `CFF2` with their operators, charsets and encodings, the interpreter of charstrings, and the glyph that they mean | `Fonts.Cff.*` |
| The outline of a glyph, for both kinds, and its path at a size; what the points of an outline mean, and that a contour is the same wherever it begins | `Fonts.Glyph`, `Fonts.Path`, `Fonts.Contour` |
| Layout, its beginning: which glyphs a table is about, and their classes; the registered scripts, languages, features, baselines and axes | `Fonts.Layout.Glyphs`, `Fonts.Layout.Registry`, `Fonts.Gen.Registry` |
| Which glyph a character has, by all formats of `cmap`, and the names of glyphs | `Fonts.Characters`, `Fonts.Names` |
| **Text as glyphs with their places**: features, all lookups of `GSUB` and `GPOS`, `kern`, language systems, baselines and the ends of a line; and what HarfBuzz does otherwise, as a profile | `Fonts.Layout.*`, with `Font.layout` in `Fonts.Layout.Shape` and `Profile.harfBuzz` in `Fonts.Layout.HarfBuzz` |
| **Apple's tables for the same**: `morx` and `mort`, `kerx` with `ankr`, the older `kern`, `trak`, `feat` and `ltag`, by Apple's manual; and what HarfBuzz does otherwise. `Font.layout` uses them where a font has them | `Fonts.Apple.*` |
| The scripts that need more than a font says: Arabic and its relatives, Hebrew, Hangul, Thai, Lao, Tibetan, Myanmar, Khmer, nine Indic scripts, and the Universal engine for all others | `Fonts.Script.*` |
| **The instructions of TrueType**: the interpreter with all its instructions, the programs of a font and a glyph, what ClearType does with older fonts, and the scan converter; and how FreeType and skrifa run all of that, each instruction held against that of the pages | `Fonts.Interpreter.*`, `Fonts.Interpreter.Engine.*` |
| **What a page asks a font**: a file in any of its four forms, advances, lines, runs and the widths inside of them, and what a file says of itself for whoever chooses one | `Fonts.Face`, `Fonts.Family` |
| What a font says of its lines, its strokes, its caret, its classes and where it can be used | `Fonts.Metrics`, `Fonts.InstanceMetrics` |
| What it says of its styles, its languages, its ideographs, its sizes and its signatures, and its glyphs as pictures and bitmaps: `STAT`, `name`, `meta`, `BASE`, `VDMX`, `gasp`, `DSIG`, `sbix`, `EBDT`, `CBDT` and `EBSC` | `Fonts.Said`, `Fonts.Style`, `Fonts.Table.Bitmap` |
| Where the edges and stems of a `CFF ` glyph go at a size, by the zones of its font | `Fonts.Cff.Zones` |
| Mathematics: the constants of `MATH` and where the parts of a formula stand, corrections and kerning of glyphs, and glyphs that grow to any size, by the steps of OpenType and by those of MathML Core | `Fonts.Math.*` |
| Color glyphs: the layers of `COLR` version 0 and its graph of paints of version 1, with gradients, transforms, compositing and variations, the palettes of `CPAL`, and what the page `SVG ` says around a document | `Fonts.Color.*` |
| What the pages ask of whoever makes a font, by their sentences | `Fonts.Rules.*` |

An outline is what the standard says, on rational numbers, and no engine's roundings are in it. What an engine makes of the same font will be a second answer in a namespace of its own, compared bit for bit with the engine; neither falls back on the other.

A structure is generated from the standard's own table, with its names and types, and its offsets with what they lead to:

```text
/-- The glyphs that take the place of one. … -/
record Sequence in "gsub" "Sequence table" where
  glyphCount : uint16
  substituteGlyphIDs : uint16[glyphCount]

record MultipleSubstFormat1 in "gsub" "MultipleSubstFormat1 subtable" where
  format : uint16
  coverageOffset : Offset16 → Common.Coverage
  sequenceCount : uint16
  sequenceOffsets : Offset16[sequenceCount] → Sequence
```

That gives the Lean structures, `MultipleSubstFormat1.read`, which reads one from a window of bytes, and `MultipleSubstFormat1.layouts`, the rows as they are written, with which a suite compares them with the page. Nothing behind an offset is read before somebody asks for it.

What a page says only in prose is in [prose.txt](crates/fonts-tables/src/prose.txt), in words of our own, below the page and the caption of the table that it is about:

```text
gpos | ValueRecord
  xPlacement if has valueFormat ValueFormat.X_PLACEMENT
```

A structure that is not in that file, or an offset to something that nothing here is called, stops the generator, so nothing of a new version of the pages goes in unseen.

## What is read, and what is refused

What breaks a rule of the format and still has one meaning is read, and what has none is a fault. A fault says which of four things it is:

- `broken`, with why: the font breaks its format. A read beyond the end of a table is one, and never a zero.
- `version`, with the structure's name: a table has a major version that is not known, so nothing of it is read. One that a font can do without counts as missing then, as OpenType says, and the font is read without it.
- `unsupported`, with where it is described: the font uses something that is not written yet. So far these are the path of a CFF glyph that is stroked, whose outline and whose line `Font.outline` and `Outlines.painting` give, and what is newer than OpenType 1.9.1 and known from the proposals of HarfBuzz's authors: glyphs in `GLYF` and in `VARC`, and version 2 of `avar`.
- `limit`, with its name: the font asks for more than a limit allows. Those that are no rule of the standard are fields of `OutlineOptions`: how many operators a charstring runs, how much work a TrueType glyph is, how many glyphs are inside of each other, and how many bits a number has. A font of a hundred bytes can ask for years of work, or for numbers that fit into no memory. The fonts that people use are far from every limit.

## What the texts leave open

Where OpenType, or Adobe's notes on CFF, leave a choice, say nothing or contradict themselves, and what is done then, is in the section "Fonts" of [docs/open-points.md](../../docs/open-points.md). What FreeType, HarfBuzz and skrifa do otherwise than these texts say is in [docs/disagreements.md](../../docs/disagreements.md#opentype).

## Checking

To build it and to check it alone, from the root of the repository:

```
lake build Fonts
cargo xtask full-check --cycle --sub-project fonts
```

What it is checked against:

```
cargo xtask conformance fonts/structures
cargo xtask conformance fonts/values
cargo xtask conformance fonts/examples
cargo xtask conformance fonts/tables
cargo xtask conformance fonts/shaping
cargo xtask conformance fonts/woff
cargo xtask conformance fonts/woff2
cargo xtask conformance fonts/ift
cargo xtask conformance fonts/rows
cargo xtask conformance fonts/sentences
cargo xtask differential fonts/rows
cargo xtask differential fonts/sentences
cargo xtask differential fonts/ift
cargo xtask differential fonts/outlines
cargo xtask differential fonts/hinting
cargo xtask coverage Fonts
```

- `structures` compares every structure with the tables of the OpenType specification, row by row, and `values` does the same with its tables of masks, of other numbers with a meaning, and of the tags of tables. Four of these are not written yet; they are of two instructions of TrueType.
- `examples` reads the bytes of the standard's 59 examples of whole tables, and compares what each number is, what it says, and where each offset leads. Fifteen of their rows are wrong: [a page](../../docs/spec-issues/opentype-examples.md) says which. The example of `CFF2` is a test in the kernel, `rectangle_of_the_standard`, which draws it; its DICTs and charstrings are not compared with their rows yet.
- `tables` reads every table of 1,055 fonts: DejaVu, Liberation, Lohit, Noto, STIX and others, and the test fonts of HarfBuzz. Every byte of a table has to be read as one number, or be one of up to three zeros that fill something up, and none as two. 92 of 14,040 tables do not pass, and [a page](tests/tables-that-are-not-whole.md) says what each of these fonts has. A table with more than 3,000,000 parts counts as a timeout, for a broken one can have billions; the largest here has 1.2 million. **What no font there has**, so that only the pages, their examples and the tests in the kernel speak for it: the tables `EBDT`, `EBLC`, `EBSC`, `MERG` and `PCLT`; bitmap images of the format 18 and an index of bitmaps of the format 4; coordinates by a contour point in `BASE` and `GDEF` (format 2); maps of delta sets with 32-bit counts; `FontDICTSelect` of the format 4; what `JSTF` says of a language; `kern` of the format 2, `name` of version 1, `post` of version 2.5, `STAT` of version 1.0, and collections of version 2.
- `shaping` lays out the texts of HarfBuzz's own tests, of Adobe's and of Unicode's, 6,692 of them, and compares each glyph with its place. `woff` and `woff2` read the W3C's 1,101 files for the two formats: those that have to be read, those that have to be refused, and fonts that become a file and come back. `ift` has the eight places where Chromium extends a font otherwise than Incremental Font Transfer says; the comparison of the same name makes such fonts from numbers, and asks the client that Chromium has the same.
- `outlines` and `hinting` ask FreeType, skrifa and, without instructions, HarfBuzz for glyphs of 95 to 111 fonts that people use, of fonts that nobody made, and of fonts whose programs somebody changed, at any size and any place on their axes, and compare each point. `hinting` also does every instruction a second time as the pages say, from the same machine, and refuses a difference without a line in [docs/disagreements.md](../../docs/disagreements.md#instructions).
- `rows` has a small font for each line of [docs/disagreements.md](../../docs/disagreements.md#opentype) about a library that browsers draw with, in hexadecimal digits with what is asked of it and what everybody gives for that. The suite holds the library here to the lines of FreeType, skrifa and HarfBuzz where it has their numbers, in its slice `libraries`, and the comparison of the same name asks these three. The lines under `standard` are the library's own: its slice `written-by-us` only tells when one of them changes.
- `sentences` has a small font with a text for each sentence of the pages about scripts that asks something, so far of those about standard scripts, Thaana and Lao, and what the sentence gives for it, worked out by hand before a program ran on it ([how one is written](tests/sentences/simple-scripts.txt)). The comparison asks Chromium, Firefox and WebKit how far the pen goes and where something is drawn, and holds them to [what they drew before](tests/sentences/browsers.txt). The suite holds the library to that: where all three do the same it does so, too ([DIFFERENCES.md](../../DIFFERENCES.md#opentype)), and where they differ it does what the sentence says.
- `coverage` counts the units of the specification's pages, and how many are done. A structure is when its suite passes. Every sentence is a unit of its own, in a section or in a cell of a table, by its number there, `` `gvar#processing/2` ``; so is each figure, each piece of code, and each table that no suite compares. It is done when a comment of the library calls it by that number, or its mark does (`marks.txt`), and a second agent has read the two beside each other. The address alone, `` `gvar#processing` ``, says where the Lean for a section is, and nothing of its sentences. `fonts-check coverage --input opentype=external/opentype/<version> --sentences`, run with `cargo run -p`, prints those that are open, each with its number, and `fonts-check units <page>` all of a page with what accounts for each.

They read Microsoft's pages, which `cargo xtask fetch` brings. The library is made from the rows in `spec-data/` and builds without the pages. `fonts-tables take` writes these rows again when newer pages are pinned, and `cargo xtask gen --check` compares them with the pages, where those are there. Microsoft may publish a page again and does not keep the one before. Then a new machine has to get the pinned pages from one that has them, until newer ones are pinned.

The rest is held to small fonts in bytes, about which the kernel computes every answer, in the modules whose names end in `Test`: `Fonts.FileTest` for files and metrics, `Fonts.Table.Test`, `Fonts.DirectoryTest`, `Fonts.Layout.GlyphsTest`, and those of `Fonts.Variations`, `Fonts.TrueType` and `Fonts.Cff`, where `Fonts.Cff.OperatorTest` has every operator of a charstring. Each choice of the page of open points that the code makes has a test, and so has each fault: the code was changed to the other choice, and a test noticed. The examples that the standard itself works out are among them.
