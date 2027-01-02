import Fonts.Face
import Fonts.Script.Test
import Fonts.Woff.Test

/-!
# What a page asks a font, on small ones

Each call of `Fonts.Face` on fonts of a few hundred bytes: `V`, `A`, `f`, `i`, `x` and `0`, with a ligature, a kerning of two letters, an axis that makes `A` wider, and names.
-/

namespace Fonts.FaceTest

open FileTest Layout Script.Test

/-- Glyphs 1 to 6 for `V`, `A`, `f`, `i`, `x` and `0`, and 7 for the ligature of `f` and `i`. Each is as wide as its number, a hundredfold; `V` and `A` come 80 units nearer to each other. -/
def letters : List Nat := [0x56, 0x41, 0x66, 0x69, 0x78, 0x30]
def small : ByteArray := fontWith "latn" letters 1 [⟨"liga", [3, 4], [7]⟩] (width := (100 * ·)) (positions := [("kern", pair 1 2 (-80))])

def told {α : Type} (x : Read α) : Option α := x.toOption

def faceOf? (data : ByteArray) : Option Face := told do (← FontFile.open data).face

/-- spec 064 FR24, FR12: a font comes in four forms, and what it says is the same in each. A file that is none says so, and a collection has as many fonts as it says. -/
def four_forms : Bool :=
  let form (data : ByteArray) : Option (FileForm × Nat) := told do let f ← FontFile.open data; return (f.form, f.count)
  let plain := Woff.Test.tidy small
  form plain = some (.sfnt, 1) &&
  ((Woff.One.pack Woff.Test.zlibOf plain).toOption.bind form) = some (.woff, 1) && ((Woff.Two.pack Woff.Test.brotliOf plain).toOption.bind form) = some (.woff2, 1) &&
  form Woff.Test.collection = some (.collection, 2) && form "no font".toUTF8 = none && form .empty = none &&
  ((Woff.Two.pack Woff.Test.brotliOf plain).toOption.bind faceOf?).map (fun f => (f.unitsPerEm, f.numGlyphs)) = some (1000, 8)

#guard four_forms

/-- spec 064 FR24, FR13, FR14: a character that the font has not has no advance, and glyph 0 stands for it. At 16 pixels for an em a unit is 0.016 of them, and FreeType's numbers have 16 bits behind the point. -/
def advances_of_characters : Bool :=
  (told do
    let own ← (← (← FontFile.open small).face).at
    let s : Sized := { at_ := own, size := 16 }
    return (own.face.has 0x56, own.face.has 0x42, ← own.advanceOf? 0x41, ← own.advanceOf? 0x42, ← own.missing, ← s.advanceOf? 0x41, ← ({ s with scale := freeType16 } : Sized).advanceOf? 0x41)) ==
  some (true, false, some 200, none, 0, some (mkRat 32 10), some (mkRat 209716 0x10000))

#guard advances_of_characters

/-- spec 064 FR16, FR6, FR24: a run has the glyphs of its text with the characters that each stands for. `f` and `i` are one glyph, whose width belongs to both, and `V` is narrower in front of `A`. Without `liga` and `kern` each letter stands by itself. In the
other direction the last character comes first. -/
def runs_of_glyphs : Bool :=
  let line (text : List Nat) (o : RunOptions) : Option (List (Nat × Nat × Nat × Rat)) := told do
    return (← (← (← (← FontFile.open small).face).at).run text o).map fun g => (g.glyph, g.first, g.stop, g.advance)
  line [0x56, 0x41, 0x66, 0x69] {} = some [(1, 0, 1, 20), (2, 1, 2, 200), (7, 2, 4, 700)] &&
  line [0x56, 0x41, 0x66, 0x69] { features := [("liga", 0), ("kern", 0)] } = some [(1, 0, 1, 100), (2, 1, 2, 200), (3, 2, 3, 300), (4, 3, 4, 400)] &&
  line [0x56, 0x41, 0x66, 0x69] { features := [("kern", 0), ("kern", 1)] } = some [(1, 0, 1, 20), (2, 1, 2, 200), (7, 2, 4, 700)] &&
  line [0x56, 0x78] { direction := .rightToLeft } = some [(5, 1, 2, 500), (1, 0, 1, 100)] && line [] {} = some []

#guard runs_of_glyphs

/-- spec 064 FR16: the width between two characters of a run is that of the glyphs between them, and a character that shares a glyph with others has its share of that. -/
def widths_between_characters : Bool :=
  (told do
    let line ← (← (← (← FontFile.open small).face).at).run [0x56, 0x41, 0x66, 0x69, 0x78]
    return (parts line, [(0, 5), (0, 2), (2, 4), (2, 3), (3, 5), (4, 4)].map fun (a, b) => widthBetween line a b)) ==
  some ([(0, 1, 20), (1, 2, 200), (2, 4, 700), (4, 5, 500)], [1420, 220, 700, 350, 850, 0])

#guard widths_between_characters

/-- `OS/2` and `post` of a font. -/
def style (selection : Int) (version : Int := 4) (heights : List Int := [520, 710]) : List UInt8 :=
  words [version, 500, 600, 4, 0, 650, 600, 0, 75, 650, 600, 0, 350, 50, 300, 0] ++ List.replicate 26 0 ++ [0x4E, 0x4F, 0x4E, 0x45] ++ words ([selection, 0x41, 0x78, 750, -250, 90, 900, 300, 1, 0, 0, 0] ++ heights ++ [0, 32, 2])
def below (angle : Int := 0) : List UInt8 := words [3, 0, angle, 0, -100, 40, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]

/-- A font with these tables. -/
def with_ (tables : List (String × List UInt8)) : ByteArray :=
  fontFile 0x00010000 ((tables ++ [("cmap", cmap letters), ("head", headTable 1000 100), ("hhea", metricsHeader 8), ("hmtx", words ((List.range 8).flatMap fun (k : Nat) => [(k * 100 : Int), 0])), ("maxp", words [0, 0x5000, 8])]).mergeSort
    fun a b => a.1 ≤ b.1)

/-- spec 064 FR24, FR14: the numbers that CSS asks a font for, in units and at a size: lines, `ex`, `cap`, `ch` and `ic`, the strokes, and the scripts below and above. Without `OS/2` and `post` the lines are those of `hhea`, CSS's own numbers stand for the
heights, and the others are not there. -/
def numbers_of_a_font : Bool :=
  let of (tables : List (String × List UInt8)) : Option (FaceMetrics × SizedLines) := told do
    let own ← (← (← FontFile.open (with_ tables)).face).at
    return (← own.faceMetrics, ← ({ at_ := own, size := 20 } : Sized).lines)
  (of [("OS/2", style 0x40), ("post", below (-9))]).any (fun (m, s) =>
    m.lines = ⟨750, -250, 90⟩ && m.xHeight? = some 520 && m.capHeight? = some 710 && m.zero? = some 600 && m.water? = none && m.italicAngle = -9 && m.underline? = some (-100, 40) && m.strikeout? = some (300, 50) &&
    m.subscript?.map (·.y) = some (-75) && m.superscript?.map (·.y) = some 350 && s = ⟨15, 5, mkRat 18 10, mkRat 104 10, mkRat 142 10⟩) &&
  (of [("OS/2", style 0x40 (heights := [0, 0]))]).any (fun (m, s) => m.xHeight? = none && m.capHeight? = none && s.xHeight = 10 && s.capHeight = s.ascent) &&
  (of []).any fun (m, _) => m.underline?.isNone && m.strikeout?.isNone && m.subscript?.isNone

#guard numbers_of_a_font

/-- spec 064 FR24, FR3: an axis says from where to where it goes, and an instance has the widths of its place. The angle of an instance is the value that somebody asks for on `slnt`. -/
def places_on_axes : Bool :=
  let axis (tag : String) (least usual most : Int) : List UInt8 := words [1, 0, 16, 2, 1, 20, 0, 8] ++ long (Tag.of tag).code ++ words [least, 0, usual, 0, most, 0, 1, 256]
  let wider : List UInt8 := words [1, 0] ++ long 20 ++ long 0 ++ long 0 ++ long 0 ++ words [1] ++ long 12 ++ words [1] ++ long 22 ++ words [1, 1, 0, 0x4000, 0x4000] ++ words [8, 1, 1, 0, 0, 0, 50, 0, 0, 0, 0, 0]
  let of (tables : List (String × List UInt8)) (asked : List (String × Rat)) : Option (List FaceAxis × Option Rat × Rat) := told do
    let face ← (← FontFile.open (with_ tables)).face
    let own ← face.at asked
    return (← face.axes, ← own.advanceOf? 0x41, (← own.faceMetrics).italicAngle)
  of [("fvar", axis "wght" 400 400 900), ("HVAR", wider)] [("wght", 900)] = some ([⟨"wght", 400, 400, 900, true⟩], some 250, 0) &&
  (of [("fvar", axis "wght" 400 400 900), ("HVAR", wider)] [("wght", 650), ("wdth", 3)]).map (·.2.1) = some (some 225) &&
  (of [("fvar", axis "slnt" (-12) 0 0), ("post", below)] [("slnt", -20)]).map (·.2.2) = some (-12) && (of [("fvar", axis "slnt" (-12) 0 0), ("post", below)] []).map (·.2.2) = some 0 &&
  (of [("post", below (-7))] [("slnt", -3)]).map (·.2.2) = some (-7)

#guard places_on_axes

/-- spec 064 FR7: what a file says of itself. A family has the names 16 and 17, or those of a family of four where they are not there, and the English name comes before the others. -/
def names_of_a_font : Bool :=
  let names (own : List (Int × Int × String)) : List UInt8 :=
    let texts := own.map fun (_, _, text) => text.toList.flatMap fun c => [(0 : UInt8), .ofNat c.toNat]
    let (records, _) := (own.zip texts).foldl (init := (([] : List UInt8), 0)) fun (out, at_) ((language, number, _), text) => (out ++ words [3, 1, language, number, text.length, at_], at_ + text.length)
    words [0, own.length, 6 + 12 * own.length] ++ records ++ texts.flatten
  let of (tables : List (String × List UInt8)) : Option FontNames := told do (← (← FontFile.open (with_ tables)).face).font.saysOfItself
  (of [("OS/2", style 0x221), ("name", names [(0x407, 1, "Beispiel"), (0x409, 1, "Example Light"), (0x409, 2, "Italic"), (0x409, 5, "Version 1.20; x 3.4"), (0x409, 6, "Example-Light"), (0x409, 16, "Example")])]).any (fun s =>
    s.families = ⟨(some "Example Light", some "Italic"), (some "Example", some "Italic"), (some "Example", some "Italic")⟩ && s.full? = none && s.postScript? = some "Example-Light" && s.version? = some (1, 20) &&
    s.style = ⟨some 600, some 4, true, true, true⟩) &&
  (of []).any fun s => s.families.four = (none, none) && s.style = ⟨none, none, false, false, false⟩

#guard names_of_a_font

/-- spec 064 FR7: the version is the first place in the text with digits on both sides of a point, each number below 65,535. -/
def versions_in_texts : Bool :=
  ["Version 1.05", "1.2.3", "Version 7", "Version 65535.1 or 2.0", ".5 and 12.", "a1.2", ""].map versionIn? = [some (1, 5), some (1, 2), none, some (2, 0), none, some (1, 2), none]

#guard versions_in_texts

end Fonts.FaceTest
