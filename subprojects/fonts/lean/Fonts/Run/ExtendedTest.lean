import Fonts.Incremental.Test
import Fonts.Run.Extended
import Fonts.Run.Packed

/-!
# What the program answers about fonts that grow, and about those in files of pages

Requests as in `Fonts.Run.Extended` and `Fonts.Run.Packed`, on the small fonts of `Fonts.Incremental.Test` and `Fonts.Woff.Test`.
-/

namespace Fonts.Run.ExtendedTest

open Protocol Fonts.Incremental Fonts.Incremental.Test Fonts.FileTest

/-- A font with other tables, or with some more. -/
def with_ (font : ByteArray) (own : List (String × ByteArray)) : ByteArray := Except.toOption (do
  let f ← Font.ofFile font
  let tables := (← tablesOf f).filter fun t => !own.any (·.1 = t.1.toString)
  return fontWith f.sfntVersion (tables ++ own.map fun (tag, data) => (.of tag, data))) |>.getD .empty

/-- The glyphs 1 and 2 for A and B: a mapping of format 6. -/
def letters : List (String × ByteArray) := [("cmap", ⟨(FileTest.words [0, 1, 3, 1, 0, 12, 6, 14, 0, 0x41, 2, 1, 2]).toArray⟩)]

def whole : ByteArray := with_ triangles letters
def growing : ByteArray := with_ start letters
def patches : List (ByteArray × ByteArray) := [1, 2].filterMap fun n => (load (urlOf n)).map (urlOf n, ·)

/-- Some fields of the answer for a text, as the program prints them. -/
def answers (font : ByteArray) (there : List (ByteArray × ByteArray)) (text : List Int) (fields : List String) (request : List (String × Json) := []) (whole? : Option (ByteArray × List (ByteArray × ByteArray)) := none) :
    List String :=
  let answer := extendedWith font there {} (.obj ([("extended", .arr (text.map .num))] ++ request)) whole?
  fields.map fun field => ((answer.field? field).map fun j => String.ofList j.print).getD "-"

/-- spec 064 FR25: a font that grows for a text shows it then, with the entries that it needs, and looks as the whole font does; and with all patches it is the font that it was made from. -/
def fonts_that_grow : Bool :=
  let fields := ["applied", "ended", "needed", "before", "shown", "spans", "valid", "consistent", "newIdentifiers", "preserved", "equivalent"]
  answers growing patches [0x41] fields [] (some (whole, patches)) =
    ["[\"p04\"]", "\"complete\"", "[[0]]", "[false]", "[true]", "[[0,0]]", "true", "true", "true", "true", "true"] &&
  answers growing patches [0x42, 0x43, 0x41] fields [] (some (triangles, patches)) =
    ["[\"p04\",\"p08\"]", "\"complete\"", "[[0,1]]", "[false,false,false]", "[true,false,true]", "[[0,0],[2,2]]", "true", "true", "true", "true", "false"] &&
  -- what is not there is an answer without a patch, as Fetch says it
  answers growing (patches.drop 1) [0x41] ["applied", "failed", "shown", "valid"] = ["[]", "[\"p04\"]", "[false]", "false"]

#guard fonts_that_grow

/-- spec 064 FR25: what an encoder has done wrong: two orders with other ends, a map with the identifier of the one before it, and a second patch that gives a glyph another outline. -/
def fonts_of_a_wrong_encoder : Bool :=
  let of (p : ByteArray × (ByteArray → Loaded)) := answers p.1 ([1, 2, 3, 4].filterMap fun n => (p.2 (urlOf n)).map (urlOf n, ·)) [0x41, 0x42] ["valid", "consistent", "newIdentifiers"]
  -- the patch brings a map with the identifier 1 again, for B
  let again : ByteArray := writeMap 1 2 (templateOf "p" 128) [{ definition := { codePoints := .of [0x42] }, ids := [.number 3] }]
  let (font, _) := crossing 1
  let brought := [(urlOf 1, writeTableKeyed 1 [(Tag.of "IFT ", 1, again.size, Woff.Test.brotliOf again)])]
  of (crossing 1) = ["true", "true", "true"] && of (crossing 9) = ["false", "false", "true"] &&
    answers font brought [0x41] ["ended", "valid", "newIdentifiers"] = ["\"complete\"", "false", "false"] &&
    answers growing [(urlOf 1, patchOf 1 (dataOf 1)), (urlOf 2, patchOf 1 .empty)] [0x41] ["shown", "preserved"] = ["[true]", "false"]

#guard fonts_of_a_wrong_encoder

/-- spec 064 FR25: what a client does so that a server learns nothing of a text (§8.1): it asks for everything, or for entries that nobody needs, as well. -/
def text_that_is_hidden : Bool :=
  let of (discretion : Json) := answers growing patches [0x41] ["applied", "decoys"] [("discretion", discretion)]
  of (.str "everything") = ["[\"p04\",\"p08\"]", "[]"] && of (.arr [.num 0, .num 1]) = ["[\"p04\"]", "[\"p08\"]"] && of (.arr []) = ["[\"p04\"]", "[]"] && answers growing patches [0x41] ["decoys"] = ["-"]

#guard text_that_is_hidden

/-- spec 064 FR25, FR12: a font that grows comes back from a file of WOFF 2.0 as it was when it has been in one before, and not the first time: `head` gets a bit then, and another sum of all bytes, since `loca` goes right
behind `glyf` (WOFF 2.0 §5). Its glyphs are not rewritten when a patch changes `glyf` as a whole (Incremental Font Transfer §5.1). -/
def fonts_in_compressed_files : Bool :=
  let once : ByteArray := (Woff.Two.pack Woff.Test.brotliOf growing >>= fun file => unpacked file).toOption.getD .empty
  let glyphs : ByteArray := ⟨#[1, 2, 3, 4]⟩
  let ofTables := [(urlOf 1, writeTableKeyed 1 [(Tag.of "glyf", 1, glyphs.size, Woff.Test.brotliOf glyphs)])]
  let of (font : ByteArray) (there : List (ByteArray × ByteArray)) : List (Option Json) :=
    match (extendedWith font there {} (.obj [("extended", .arr [.num 0x41]), ("packed", .num 2)])).field? "packed" with
    | some own => [own.field? "rewritten", own.field? "survives"]
    | none => []
  of once patches == [some (.bool true), some (.bool true)] && of growing patches == [some (.bool true), some (.bool false)] && of once ofTables == [some (.bool false), some (.bool true)]

#guard fonts_in_compressed_files

/-- spec 064 FR12: a file is asked for by its version, by its type of media or by what `format()` calls it, and the type that WOFF 1.0 had at first is still one (WOFF 1.0, Appendix B; WOFF 2.0, Appendix A). -/
def files_by_their_types : Bool :=
  let one := (Woff.One.pack Woff.Test.zlibOf Woff.Test.triangles).toOption.getD .empty
  let two := (Woff.Two.pack Woff.Test.brotliOf Woff.Test.triangles).toOption.getD .empty
  let size (file : ByteArray) (version : Json) : Option Json := match packedOf file (.obj [("unpacked", version)]) with
    | .ok answer => answer.field? "size"
    | .error why => some (.str why)
  let said := some (Json.num 392)
  [.num 1, .str "font/woff", .str "application/font-woff", .str "woff"].all (fun name => size one name == said) && [.num 2, .str "font/woff2", .str "woff2"].all (fun name => size two name == said) &&
    size one (.str "font/woff2") == none && size two (.str "font/otf") == some (.str "neither a type of media nor a format of these files") && size two (.num 3) == some (.str "a version of WOFF is 1 or 2")

#guard files_by_their_types

end Fonts.Run.ExtendedTest
