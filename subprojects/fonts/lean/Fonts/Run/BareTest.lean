import Fonts.Cff.SetTest
import Fonts.Run.Bare

/-!
# What the program answers about a file that is nothing but CFF

Requests as in `Fonts.Run.Bare`, on the font that Adobe #5176 prints and on sets that `Fonts.Cff.Test` makes.
-/

namespace Fonts.Run.BareTest

open Protocol Fonts.FileTest Fonts.Cff Fonts.Cff.Test

/-- Some fields of the answer as the program prints them; nothing for a request that is none. -/
def answer (fields : List String) (data : List UInt8) (asked : List Json) (called? : Option String := none) : List (Option String) :=
  let json? := (bareOf (window data) (.obj ([("set", .arr asked)] ++ called?.toList.map fun name => ("called", .str name)))).toOption
  fields.map fun field => (json?.bind (·.field? field)).map fun own => String.ofList own.print

/-- spec 064 FR2: the font of Appendix D has a glyph for a space, which is found by its number and by its name, with the width that the note says. A name that it has not, a CID and a number beyond the last glyph find none. -/
def the_font_of_the_note : Bool :=
  let space := "{\"glyph\":1,\"name\":\"space\",\"width\":[250,1],\"painting\":\"filled\"}"
  let names := some "[\"ABCDEF+Times-Roman\"]"
  answer ["names", "collection", "glyphs"] times [.num 1, .str "space", .str "A", .arr [.str "cid", .num 1], .num 2] == [names, some "null", some ("[" ++ space ++ "," ++ space ++ ",null,null,null]")] &&
    answer ["glyphs"] times [.num 0] (some "ABCDEF+Times-Roman") == [some "[{\"glyph\":0,\"name\":\".notdef\",\"width\":[250,1],\"painting\":\"filled\"}]"] &&
    answer ["names", "glyphs", "top"] times [.num 0] (some "Times") == [names, some "null", none] && answer ["fault"] [1, 0] [] == [some "\"a read beyond the end\""] && answer ["names"] times [.null] == [none]

#guard the_font_of_the_note

/-- What the DICTs of a font say, without what is there by default. -/
def saidOf (data : List UInt8) (names : List String) : Option (List String) :=
  let json? := (bareOf (window data) (.obj [("set", .arr [])])).toOption
  let of (json? : Option Json) := names.filterMap fun name => (json?.bind (·.field? name)).map fun own => s!"{name} {String.ofList own.print}"
  json?.map fun json => of (json.field? "top") ++ (((json.field? "dicts").bind Json.arr?).getD []).flatMap fun own => of (own.field? "font") ++ of (own.field? "private")

/-- spec 064 FR2: the DICTs of the font of Appendix D, by the names of their operators, as its annotated dump has them: strings for SIDs, and numbers as fractions. -/
def dicts_of_the_note : Bool :=
  saidOf times ["version", "FullName", "Weight", "isFixedPitch", "UniqueID", "FontBBox", "Private", "OtherBlues", "StdVW", "defaultWidthX", "ROS"] ==
    some [
      "version \"001.007\"", "FullName \"Times Roman\"", "Weight \"Roman\"", "isFixedPitch false", "UniqueID [28416,1]", "FontBBox [[-168,1],[-218,1],[1000,1],[898,1]]", "Private [[45,1],[102,1]]",
      "OtherBlues [[262,1],[270,1],[-218,1],[-217,1]]", "StdVW [84,1]", "defaultWidthX [250,1]"]

#guard dicts_of_the_note

/-- spec 064 FR2: of a set of three, one was taken out and has no name; another one is found by its own. A font with CIDs has these in the place of names, and its Top DICT says what they count. -/
def fonts_by_their_names : Bool :=
  -- the charset is the last part: format 0 with the CID 700 for glyph 1
  let cid : List UInt8 :=
    -- the strings 1 and 34 are `space` and `A`, for a registry and an ordering that nobody has
    let top (strings charset dicts select : Nat) : List UInt8 := [n 1, n 34, n 7, 12, 30] ++ number charset ++ [15] ++ number strings ++ [17] ++ number dicts ++ [12, 36] ++ number select ++ [12, 37]
    let before (top : List UInt8) := [1, 0, 4, 1] ++ index [[0x44]] ++ index [top] ++ index [] ++ index []
    let start := (before (top 0 0 0 0)).length
    let charStrings := index [[14], [n 9, 14]]
    let dicts := index [[n 1, 12, 38]]
    before (top start (start + charStrings.length + dicts.length + 3) (start + charStrings.length) (start + charStrings.length + dicts.length)) ++ charStrings ++ dicts ++ [0, 0, 0] ++ [0] ++ FileTest.words [700]
  let three := set [[0x41], [0, 0x42], [0x43]] [plain, plain, plain]
  let names := some "[\"A\",null,\"C\"]"
  answer ["names", "collection", "glyphs"] three [.num 1] (some "C") == [names, some "null", some "[{\"glyph\":1,\"name\":\"space\",\"width\":[9,1],\"painting\":\"filled\"}]"] &&
    answer ["names", "glyphs"] three [.num 1] (some "B") == [names, some "null"] &&
    answer ["names", "collection", "glyphs"] cid [.arr [.str "cid", .num 700], .str "space", .num 0] ==
      [some "[\"D\"]", some "[\"space\",\"A\",7]", some "[{\"glyph\":1,\"name\":[\"cid\",700],\"width\":[9,1],\"painting\":\"filled\"},null,{\"glyph\":0,\"name\":[\"cid\",0],\"width\":[0,1],\"painting\":\"filled\"}]"] &&
    saidOf cid ["ROS", "CIDCount", "FontName", "nominalWidthX"] == some ["ROS [\"space\",\"A\",[7,1]]", "CIDCount [8720,1]", "FontName \"space\"", "nominalWidthX [0,1]"]

#guard fonts_by_their_names

end Fonts.Run.BareTest
