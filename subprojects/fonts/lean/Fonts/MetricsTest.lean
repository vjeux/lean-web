import Fonts.Rules.Test
import Fonts.Variations.Test

/-!
# What a font says of its lines, its classes and its sizes

Each value of `OS/2`, `hhea`, `MVAR` and `PCLT` that has a meaning of its own (`Fonts.Metrics`), on fonts of a few hundred bytes.
-/

namespace Fonts.MetricsTest

open Fonts.FileTest Fonts.Rules.Test

/-- The lines of a font at an instance, by OpenType's choice, that of CSS and FreeType's. -/
def lines (data : ByteArray) (instance_ : Array Int := #[]) (choices : List Metrics.LineChoice := [.openType, .css, .freeType]) : List (Option (Rat × Rat × Rat)) :=
  choices.map fun choice =>
    (do let m ← (← Font.ofFile data).lineMetrics instance_ choice; return (m.ascender, m.descender, m.gap) : Read _).toOption

/-- The font whose lines are asked for: the typographic metrics, those for Windows and those of `hhea` are all different. -/
def threefold (selection : Int) (version : Int := 0) (hhea : List Int := [810, -210, 90]) (typo : List Int := [750, -250, 100]) : Tables :=
  (plain.put "OS/2" (os2 (version := version) (selection := selection) (typo := typo ++ [900, 300]))).put "hhea" (line (lines := hhea))

/-- spec 064 FR14: which metrics a line has. By OpenType bit 7 of `fsSelection`, from version 4 on, chooses between the typographic ones and those for Windows, which have no gap, and `hhea` is for a
font without `OS/2` (`os2#stypoascender`, `os2#fsselection/49`). CSS takes the typographic ones of every font that has them. FreeType goes by the bit in every version, takes `hhea` without it, and
where that has nothing the typographic ones, and then those for Windows. skrifa does the same, and has the signs of its own. -/
def lines_of_a_font : Bool :=
  let (typo, windows, hhea) : Option (Rat × Rat × Rat) × Option (Rat × Rat × Rat) × Option (Rat × Rat × Rat) := (some (750, -250, 100), some (900, -300, 0), some (810, -210, 90))
  lines (file (threefold 0xC0)) == [typo, typo, typo] && lines (file (threefold 0x40)) == [windows, typo, hhea] && lines (file (threefold 0xC0 (version := -1))) == [windows, typo, typo] &&
  lines (file (threefold 0x40 (hhea := [0, 0, 0]))) == [windows, typo, typo] && lines (file (threefold 0x40 (hhea := [0, 0, 0]) (typo := [0, 0, 5]))) == [windows, some (0, 0, 5), windows] &&
  lines (file ((threefold 0x40).without "hhea")) == [windows, typo, typo] && lines (file ((threefold 0x40).without "OS/2")) == [hhea, hhea, hhea] &&
  lines (file (((threefold 0x40).without "OS/2").without "hhea")) == [some (0, 0, 0), some (0, 0, 0), some (0, 0, 0)] &&
  -- with the signs the other way round FreeType has -930 from line to line, which it makes 930
  lines (file (threefold 0x40 (hhea := [-810, 210, 90]))) (choices := [.freeType, .skrifa, .harfBuzz]) == [some (-810, 210, 1950), hhea, hhea] &&
  -- HarfBuzz takes what `hhea` says also where that is nothing, and the typographic ones by the bit or without `hhea` alone
  (let of (own : Tables) := lines (file own) (choices := [.harfBuzz])
   [of (threefold 0x40 (hhea := [0, 0, 7])), of (threefold 0xC0 (version := -1) (hhea := [0, 0, 7])), of ((threefold 0xC0).without "hhea"), of ((threefold 0x40).without "hhea"), of ((threefold 0x40).without "OS/2")] ==
     [[some (0, 0, 7)], [typo], [typo], [some (800, -200, 0)], [hhea]]) &&
  -- a gap below 0 is one of 0 in CSS alone
  lines (file (threefold 0xC0 (typo := [750, -250, -20]))) == [some (750, -250, -20), some (750, -250, 0), some (750, -250, -20)] && (⟨750, -250, 100⟩ : Metrics.LineMetrics).spacing == 1100

#guard lines_of_a_font

/-- spec 064 FR3, FR14: `MVAR` changes the values of its tags at an instance (`mvar#value-tags`): `hasc` the typographic ascender by 10 at the end of the axis, and `hcla` that for Windows. What `hhea`
says stays as it is, but FreeType adds `hasc` to whatever it took. -/
def values_that_vary : Bool :=
  let font (tag : String) (selection : Int := 0xC0) : ByteArray := file ((((varying.put "OS/2" (os2 (selection := selection) (typo := [750, -250, 100, 900, 300]))).put "hhea" (line (lines := [810, -210, 90])))).put "MVAR" (mvar [tag]))
  let all (x : Rat × Rat × Rat) : List (Option (Rat × Rat × Rat)) := List.replicate 3 (some x)
  lines (font "hasc") #[0x4000] == all (760, -250, 100) && lines (font "hasc") #[0x2000] == all (755, -250, 100) && lines (font "hasc") #[-0x4000] == all (750, -250, 100) &&
  lines (font "hasc" 0x40) #[0x4000] == [some (900, -300, 0), some (760, -250, 100), some (820, -210, 90)] && lines (font "hcla" 0x40) #[0x4000] == [some (910, -300, 0), some (750, -250, 100), some (810, -210, 90)] &&
  lines (file (((varying.without "OS/2").put "hhea" (line (lines := [810, -210, 90]))).put "MVAR" (mvar ["hasc"]))) #[0x4000] == [some (810, -210, 90), some (810, -210, 90), some (820, -210, 90)] &&
  (do let f ← Font.ofFile (varyingWith "MVAR" (mvar ["hcla"])); Metrics.clipping 900 300 (← f.mvar?) #[0x4000] : Read _).toOption == some (910, 300)

#guard values_that_vary

/-- spec 064 FR14: the libraries add whole numbers for an instance, FreeType in 16 bits: 32,760 and 10 are -32,766, and then the gap is counted from what it had before. An eighth of the way to the end `MVAR` adds 1.25. -/
def lines_of_libraries : Bool :=
  let font (ascender : Int) : ByteArray := file ((((varying.put "OS/2" (os2 (selection := 0x40) (typo := [750, -250, 100, 900, 300]))).put "hhea" (line (lines := [ascender, -100, 50])))).put "MVAR" (mvar ["hasc"]))
  let of (ascender place : Int) := lines (font ascender) #[place] [.freeType, .skrifa, .harfBuzz]
  of 32760 0x4000 == [some (-32766, -100, 65302), some (32770, -100, 50), some (32770, -100, 50)] && of 32760 0 == [some (32760, -100, -234), some (32760, -100, 50), some (32760, -100, 50)] &&
  of 700 0x800 == [some (701, -100, 50), some (701, -100, 50), some (2805 / 4, -100, 50)] && of 700 (-0x4000) == [some (700, -100, 50), some (700, -100, 50), some (700, -100, 50)] &&
  Metrics.linesOfFreeType 700 (-100) 50 none == ⟨700, -100, 50⟩ && Metrics.linesOfFreeType 700 (-100) 50 (some (1, 2, 3)) == ⟨701, -98, 53⟩ &&
  -- what is below 0 is made a number above 0 once, and not for an instance
  Metrics.linesOfFreeType (-700) 100 50 none == ⟨-700, 100, 1550⟩ && Metrics.linesOfFreeType (-700) 100 50 (some (-1000, 0, 0)) == ⟨-1700, 100, 1550⟩ && Metrics.linesOfFreeType 0 0 (-50) none == ⟨0, 0, 50⟩

/-- spec 064 FR14: FreeType has no lines for a font of bitmaps alone: one without outlines, or with those of color, whose outlines it does not look at. A strike without a size is none, one that the table has no room for is not
there, and neither is a table without a byte. -/
def fonts_of_bitmaps_alone : Bool :=
  let strike (ppem : UInt8) : List UInt8 := List.replicate 44 0 ++ [ppem, ppem, 1, 1]
  let places (version : Int) (strikes : List (List UInt8)) : List UInt8 := words [version, 0] ++ long strikes.length ++ strikes.flatten
  let bare := (plain.without "glyf").without "loca"
  let of (own : Tables) : Option Bool := (do (← Font.ofFile (file own)).hasBitmapsAlone : Read _).toOption
  of (bare ++ [("EBLC", places 2 [strike 10]), ("EBDT", words [2, 0])]) == some true && of (plain ++ [("EBLC", places 2 [strike 10]), ("EBDT", words [2, 0])]) == some false &&
  of (plain ++ [("CBLC", places 3 [strike 10]), ("CBDT", words [3, 0])]) == some true && of (plain ++ [("CBLC", places 3 [strike 0]), ("CBDT", words [3, 0])]) == some false && of (plain ++ [("CBLC", places 3 [strike 0, strike 9]), ("CBDT", words [3, 0])]) == some true &&
  of (bare ++ [("EBLC", places 2 [strike 10])]) == some false && of bare == some false && of plain == some false && of (plain ++ [("CBLC", []), ("EBLC", places 2 [strike 10]), ("EBDT", words [2, 0])]) == some false &&
  of (bare ++ [("glyf", []), ("EBLC", (places 2 [strike 10]).take 55), ("EBDT", words [2, 0])]) == some false && of (bare ++ [("glyf", []), ("EBLC", words [2, 0, 0, 9] ++ strike 10), ("EBDT", words [2, 0])]) == some true &&
  (let pictures (sizes : List Int) (flags : Int := 1) : List UInt8 := words [1, flags] ++ long sizes.length ++ (List.range sizes.length).flatMap (fun k => long (8 + 4 * sizes.length + 4 * k)) ++ sizes.flatMap fun n => words [n, 72]
   of (bare ++ [("sbix", pictures [20])]) == some true && of (plain ++ [("sbix", pictures [20])]) == some false && of (bare ++ [("sbix", pictures [0])]) == some false && of (bare ++ [("sbix", (pictures [20]).take 14)]) == some false &&
   -- a strike of `EBLC` comes before those of `sbix`
   of (bare ++ [("EBLC", places 2 [strike 0]), ("EBDT", words [2, 0]), ("sbix", pictures [20])]) == some false) &&
  lines (file (bare ++ [("EBLC", places 2 [strike 10]), ("EBDT", words [2, 0])])) == [some (800, -200, 90), some (800, -200, 90), some (0, 0, 0)]

#guard lines_of_libraries
#guard fonts_of_bitmaps_alone

/-- spec 064 FR3: the default place is a named instance also where no record has it, with the names of the font itself, and one name for PostScript can be missing. Its style is the typographic
subfamily, name 17, and name 2 only in a font without that (`name/Name IDs`, 17). -/
def named_instances : Bool :=
  let of (instances : List (List Int)) (names : List UInt8 := named [windows 1, windows 2, windows 6, windows 16, windows 17]) :=
    (do (← Font.ofFile (file ((varying.put "fvar" (fvar (instances := instances))).put "name" names))).namedInstances : Read _).toOption
  of [[2, 400, 6], [258, 700, 259]] == some [⟨2, some 6, [400 * 0x10000]⟩, ⟨258, some 259, [700 * 0x10000]⟩] &&
  of [[258, 700, -1]] == some [⟨17, some 6, [400 * 0x10000]⟩, ⟨258, none, [700 * 0x10000]⟩] && of [] == some [⟨17, some 6, [400 * 0x10000]⟩] &&
  of [] (named [windows 1, windows 2, windows 6]) == some [⟨2, some 6, [400 * 0x10000]⟩] && (do (← Font.ofFile (file plain)).namedInstances : Read _).toOption == some []

#guard named_instances

/-- spec 064 FR14: a subscript goes down by its offset and a superscript up, both in parts of the em, and a stroke has its upper edge and its lower one. -/
theorem scripts_and_strokes :
    Metrics.scripts 1000 650 600 0 75 true = ⟨65 / 100, 6 / 10, 0, -75⟩ ∧ Metrics.scripts 2000 1300 1200 10 700 false = ⟨65 / 100, 6 / 10, 10, 700⟩ ∧
    Metrics.strikeout 50 300 = (300, 250) := by
  decide +kernel

/-- spec 064 FR14: the mean width is that of the glyphs that have one. Before version 3 it was a sum of the 26 letters and the space by weights, whose sum is 1000. -/
theorem mean_widths :
    Metrics.averageWidth [600, 250, 0, 700] = 1550 / 3 ∧ Metrics.averageWidth [0] = 0 ∧
    Metrics.oldAverageWidth (List.replicate 26 500) 500 = 500 ∧ Metrics.oldAverageWidth (1000 :: List.replicate 25 0) 0 = 64 ∧
    Metrics.oldAverageWidth (List.replicate 26 0) 1000 = 166 := by
  decide +kernel

/-- spec 064 FR14: a place on `wght` is a weight class from 1 to 1000, and one on `wdth` that of its percentage, of which there are nine. Between two of these it is between their classes, and is rounded
(`dvaraxistag_wdth#additional-information`), a half of 68.75 or 175 upwards. -/
theorem classes_of_axes :
    [0, 650, 6505 / 10, 1200].map Metrics.weightOf = [1, 650, 651, 1000] ∧
    [40, 50, 625 / 10, 80, 875 / 10, 100, 108, 125, 150, 200, 300].map Metrics.widthOf = [1, 1, 2, 3, 4, 5, 6, 7, 8, 9, 9] ∧
    [687 / 10, 6875 / 100, 137, 1375 / 10, 1749 / 10, 175].map Metrics.widthOf = [2, 3, 7, 8, 8, 9] := by
  decide +kernel

/-- spec 064 FR14: the class of a family is the high byte, and its subclass the low one. Fonts are alike by both, or by the first alone, and a number that nobody has says nothing. Two of the subclass
0, which has none, or 15, which has all others, have only their class in common. -/
theorem classes_of_families :
    Metrics.familyClass 0x0805 = (8, 5) ∧ Metrics.familyClass (-1) = (255, 255) ∧
    [0x0805, 0x0807, 0x0600, 0x0D00, 0].map Metrics.isReservedClass = [false, true, true, true, false] ∧
    Metrics.likeness 0x0805 0x0805 = 2 ∧ Metrics.likeness 0x0805 0x0806 = 1 ∧ Metrics.likeness 0x0805 0x0105 = 0 ∧ Metrics.likeness 0 0 = 0 ∧ Metrics.likeness 0x0807 0x0807 = 0 ∧
    Metrics.likeness 0x0800 0x0800 = 1 ∧ Metrics.likeness 0x080F 0x080F = 1 ∧ Metrics.likeness 0x0100 0x0800 = 0 := by
  decide +kernel

/-- spec 064 FR14: bits count through all fields, the lowest one of the first field first. -/
theorem bits_of_fields : Metrics.bitsOf [1, 0, 0x80000000, 5] = [0, 95, 96, 98] := by decide +kernel

/-- spec 064 FR14: what a font lets a document do is the most that it says, and it is restricted only by the number 2, and not by 3 (`os2#fstype/13`). Versions 0 and 1 do not have the two bits about all of
it and about its bitmaps. -/
theorem documents :
    [0, 2, 4, 8, 6, 12, 14, 1, 3, 0x102].map Metrics.embedding =
      [.installable, .restricted, .preview, .editable, .preview, .editable, .editable, .installable, .installable, .restricted] ∧
    Metrics.isWhole 2 0x100 = true ∧ Metrics.isWhole 1 0x100 = false ∧ Metrics.isBitmapsOnly 2 0x200 = true ∧ Metrics.isBitmapsOnly 1 0x200 = false ∧
    Metrics.canBeEmbedded 4 0x200 false = false ∧ Metrics.canBeEmbedded 4 0x200 true = true ∧ Metrics.canBeEmbedded 4 2 true = false ∧ Metrics.canBeEmbedded 4 0 false = true := by
  decide +kernel

/-- spec 064 FR14: a size is one of a font from its lower end on and below its upper one, and 0xFFFF is no end. -/
theorem sizes_of_a_font :
    [119, 120, 239, 240].map (Metrics.isForSize 120 240) = [false, true, true, false] ∧ Metrics.isForSize 120 0xFFFF 0xFFFF = true := by
  decide +kernel

/-- spec 064 FR14: the parts of the numbers in `PCLT`, its strings, and its bits for characters, which are 0 for those that are there. -/
theorem numbers_for_printers :
    Metrics.fontNumber 0x8D000007 = (true, 13, 7) ∧ Metrics.fontNumber 0x4D000007 = (false, 77, 7) ∧ Metrics.pcltStyle 0b0000001011_101_10 = (11, 5, 2) ∧
    Metrics.pcltFamily 0x4005 = (4, 5) ∧ Metrics.symbolSet 629 = (19, some 'U') ∧ Metrics.symbolSet 32 = (1, none) ∧
    Metrics.pcltString [0x54, 0x69, 0x20, 0x20, 0, 0x41] = "Ti" ∧ Metrics.pcltString [0x54, 0x20, 0x69] = "T i" ∧
    [0, 1, 63].map (Metrics.isThereInPclt [-1, -1, -1, -1, -1, -1, -1, -2]) = [true, false, false] := by
  decide +kernel

end Fonts.MetricsTest
