import Fonts.Rules.Test
import Fonts.Run.Glyphs

/-!
# What the program answers about a font

A request about each kind of thing, on the fonts of `Fonts.Rules.Test`, with the answer as the program prints it.
-/

namespace Fonts.Run.AnswersTest

open Protocol Fonts.FileTest Fonts.Rules.Test

/-- The answer to a request about a font. -/
def answered (data : ByteArray) (ask : Font → Json → Except String Json) (request : List (String × Json)) : String := match Font.ofFile data with
  | .error _ => "no font"
  | .ok f => match ask f (.obj request) with
    | .ok answer => String.ofList answer.print
    | .error why => why

def ints (all : List Int) : Json := .arr (all.map .num)

/-- spec 064 FR13: a character has its glyph, one with a selector the one of its sequence, and one that the font has not has glyph 0. The mappings are those of the font, where one of the
Macintosh platform has a language that counts from 1. -/
def characters_and_mappings : Bool :=
  let font := with_ "cmap" (cmap [(0, 3, format4), (0, 5, format14 [(0x41, 0)]), (1, 0, format4 3), (3, 1, format4)])
  answered font charactersOf [("characters", .arr [ints [0x41], ints [0x42], ints [0x41, 0xFE00], ints [0x41, 0xFE01]])] ==
    "{\"glyphs\":[2,0,2,2],\"mappings\":[[0,3,4,null],[0,5,14,null],[1,0,4,2],[3,1,4,null]]}" &&
  answered font charactersOf [("characters", .arr [ints [1, 2, 3]])] == "a character has at most one selector" &&
  answered (file (plain.without "cmap")) charactersOf [("characters", .arr [ints [0x41]])] == "{\"glyphs\":[0],\"mappings\":[]}"

#guard characters_and_mappings

/-- spec 064 FR2, FR14, FR24: a glyph has its advance at an instance, its outline in units of the font, and at a size its path in pixels, y downwards. What is wrong with one glyph is said of
that one alone. -/
def glyphs_of_a_font : Bool :=
  let heavy : Json := .arr [.arr [.str "wght", .num 900, .num 1]]
  answered (file varying) glyphsOf [("glyphs", ints [1, 7]), ("axes", heavy)] ==
    "{\"place\":[16384],\"glyphs\":[{\"glyph\":1,\"name\":null,\"advance\":[250,1],\"painting\":\"filled\",\"points\":[],\"ends\":[],\"path\":null},{\"glyph\":7,\"fault\":\"an index beyond the end of an array\"}]}" &&
  answered (file varying) glyphsOf [("glyphs", ints [0]), ("axes", heavy), ("size", ints [10, 1])] ==
    "{\"place\":[16384],\"glyphs\":[{\"glyph\":0,\"name\":null,\"advance\":[610,1],\"painting\":\"filled\",\"points\":[[[0,1],[0,1],\"on\"],[[500,1],[0,1],\"on\"],[[500,1],[700,1],\"on\"],[[0,1],[700,1],\"on\"]],\"ends\":[3],\"path\":[[[[0,1],[0,1]],[[[5,1],[0,1]]],[[[5,1],[-7,1]]],[[[0,1],[-7,1]]]]]}]}" &&
  answered (file plain) glyphsOf [("glyphs", ints [0]), ("size", ints [1, 0])] == "a fraction has a denominator above 0" &&
  -- without `HVAR` the advance is the way between the phantom points: the point 2 of the last glyph is the right one, and moves by 9; with `HVAR` its own row counts
  let advance (tables : Tables) (weight : Int) : Bool :=
    ((answered (file tables) glyphsOf [("glyphs", ints [2]), ("axes", .arr [.arr [.str "wght", .num weight, .num 1]])]).splitOn "\"advance\":[709,1]").length = 2
  advance (varying.without "HVAR" ++ [("gvar", gvar [2])]) 900 && !advance (varying.without "HVAR" ++ [("gvar", gvar [2])]) 400 && !advance (varying ++ [("gvar", gvar [2])]) 900

#guard glyphs_of_a_font

/-- spec 064 FR1: which glyphs are one by `MERG`, and that without it all of them are (`merg#:5`). -/
def merged_glyphs : Bool :=
  let entries := FileTest.words [0, 2, 10, 1, 14] ++ [0, 1, 0, 0] ++ FileTest.words [16, 2, 1, 1, 1, 1]
  answered (file (plain ++ [("MERG", entries)])) mergedOf [("merged", ints [0, 1, 1])] == "{\"groups\":[[2,true,1],[1,false,1]]}" &&
  answered (file plain) mergedOf [("merged", ints [0, 1, 1])] == "{\"groups\":[[3,true,0]]}" && answered (file plain) mergedOf [("merged", .arr [])] == "{\"groups\":[]}" &&
  -- a table whose glyphs are out of order is ignored (`merg#table-formats:3`)
  let ranges (own : List Int) := file (plain ++ [("MERG", FileTest.words [0, 2, 10, 1, 14] ++ [0, 0, 0, 0] ++ FileTest.words [16, 2, 2] ++ FileTest.words own)])
  answered (ranges [1, 1, 1, 2, 2, 1]) mergedOf [("merged", ints [1, 2])] == "{\"groups\":[[1,false,1],[1,false,1]]}" && answered (ranges [2, 2, 1, 1, 1, 1]) mergedOf [("merged", ints [1, 2])] == "{\"groups\":[[2,true,0]]}"

#guard merged_glyphs

/-- spec 064 FR1: the rules that a font breaks, with those of its directory. The tables of these fonts are in no order and have no checksums. -/
def rules_of_a_font : Bool :=
  let data := file (plain.without "hmtx")
  (Font.ofFile data).toOption.map (fun f => String.ofList (rulesOf data 0 f).print) ==
    some "{\"directory\":[\"searchFields\",\"sorted\",\"checksums\",\"wholeChecksum\"],\"missing\":[\"hmtx\"],\"must\":[\"hmtx#:2\"],\"should\":[],\"unreadable\":[[\"hmtx#:5\",\"no table hmtx\"],[\"os2#xavgcharwidth\",\"no table hmtx\"]]}"

#guard rules_of_a_font

/-- spec 064 FR14: what a font says of itself, with the class of another one beside it, and values of axes that are no fractions refused. -/
def metrics_of_a_font : Bool :=
  let of (data : ByteArray) (request : List (String × Json)) := answered data (fun f request => metrics f (Font.ofFile (file plain)).toOption request) request
  let all := of (file varying) [("axes", .arr [.arr [.str "wght", .num 1301, .num 2]]), ("size", .num 200)]
  let has (part : String) : Bool := (all.splitOn part).length = 2
  ["\"instances\":[[2,6,[26214400]],[258,259,[45875200]]]", "\"lines\":[[800,1],[-200,1],[90,1],[1090,1]]", "\"weight\":651", "\"width\":5", "\"averageWidth\":[1550,3]", "\"embedding\":\"installable\"",
    "\"below\":[[13,20],[3,5],[0,1],[-75,1]]", "\"strikeout\":[[300,1],[250,1]]", "\"isForSize\":null", "\"defaultGlyph\":0", "\"likeness\":0"].all has &&
  of (file plain) [("axes", .arr [.num 1])] == "an axis has a tag and a fraction" &&
  -- the class of a font that doesn't vary is its own, and a value beyond the end of an axis is the end
  let heavy (tables : Tables) (weight : Int) : String := of (file tables) [("axes", .arr [.arr [.str "wght", .num weight, .num 1]])]
  let weighs (answer : String) (class_ : Nat) : Bool := (answer.splitOn s!"\"weight\":{class_},").length = 2
  weighs (heavy plain 700) 400 && weighs (heavy varying 700) 700 && weighs (heavy varying 1000) 900 && weighs (heavy varying 1) 100 &&
  -- without the bit a line has the metrics for Windows, and with CSS's choice the typographic ones
  let unmarked := file (plain.put "OS/2" (os2 (selection := 0x40) (typo := [750, -250, 100, 900, 300])))
  let lined (choice : List (String × Json)) (lines : String) : Bool := ((of unmarked choice).splitOn s!"\"lines\":{lines}").length = 2
  lined [] "[[900,1],[-300,1],[0,1],[1200,1]]" && lined [("choice", .str "OpenType")] "[[900,1],[-300,1],[0,1],[1200,1]]" && lined [("choice", .str "CSS")] "[[750,1],[-250,1],[100,1],[1100,1]]" &&
  lined [("choice", .str "FreeType")] "[[800,1],[-200,1],[90,1],[1090,1]]" && lined [("choice", .str "skrifa")] "[[800,1],[-200,1],[90,1],[1090,1]]" &&
  of unmarked [("choice", .str "nobody")] == "lines are chosen as by OpenType, CSS, FreeType or skrifa"

#guard metrics_of_a_font

end Fonts.Run.AnswersTest
