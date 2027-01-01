import Fonts.Cff.Said
import Fonts.Run.Metrics

/-!
# The fonts of a file that is nothing but CFF, for whoever asks

`{"set": [1, "space", ["cid", 7]], "of": "<path>"}` or with the data as `"font"` in hexadecimal digits: a font that is embedded in a PDF can be the data of Adobe's Compact Font Format without a table around it. The answer has the
name of each font in it, `null` for one that was taken out, and what it says of some glyphs of one of them: of the first one, or of the one with the name `"called"`. A glyph is asked for by its number, by its name, or by its CID in a
font that has these in the place of names. Of each there are its number, its name or its CID, its width in units of its charstring, which is nowhere else in such a file, and how it is painted. `collection` says what the CIDs count: the
registry, the ordering in it and the supplement.

`top` is what the Top DICT says, and `dicts` what each Font DICT and its Private DICT do: the operators by their names, each with its values, or with its default where the font says nothing.
-/

namespace Fonts.Run

open Protocol Cff

def paintingJson : Table.Painting → Json
  | .filled => .str "filled"
  | .stroked width => .arr [.str "stroked", fraction width]

private def valueJson : Value → Json
  | .number x => fraction x
  | .boolean isSo => .bool isSo
  | .string s => .str s
  | .numbers all => .arr (all.toList.map fraction)

/-- What a DICT says: the value of an operator, or all of one that takes several. -/
private def dictJson (said : List (String × List Value)) : Json := .obj (said.map fun (name, values) => (name, match values with | [one] => valueJson one | all => .arr (all.map valueJson)))

/-- The bytes of a name as a text, each as the character with its number. -/
private def nameOf (bytes : List Nat) : Json := .str (String.ofList (bytes.map Char.ofNat))

/-- The number of a glyph, by what it is asked for. -/
private def glyphOf? (t : Table) : Json → Except String (Read (Option Nat))
  | .str name => .ok (t.glyphNamed? name)
  | .arr [.str "cid", cid] => match cid.nat? with
    | some cid => .ok (t.glyphOfCid? cid)
    | none => throw "a CID is a number"
  | asked => match asked.nat? with
    | some glyph => .ok (.ok (if glyph < t.charStrings.count then some glyph else none))
    | none => throw "a glyph is a number, a name or a CID"

def bareOf (b : Bytes) (request : Json) : Except String Json := do
  let some asked := (request.field? "set").bind Json.arr? | throw "the glyphs that are asked for"
  let refused (fault : Fault) : Json := .obj [("fault", .str (words fault))]
  let called ← match request.field? "called" with
    | none => pure none
    | some (.str name) => pure (some name)
    | some _ => throw "a font is called by its name"
  let font : Read (List Json × Option Table) := do
    let s ← FontSet.read b
    let names ← (List.range s.names.count).mapM s.name?
    let k? ← match called with | some name => s.find? name | none => pure (some 0)
    return (names.map fun name? => optional name? nameOf, ← k?.mapM s.font)
  match font with
  | .error fault => return refused fault
  | .ok (names, none) => return .obj [("names", .arr names), ("glyphs", .null)]
  | .ok (names, some t) =>
    let collection : Json := match t.collection? with
      | .ok own? => optional own? fun (registry, ordering, supplement) => .arr [.str registry, .str ordering, .num (supplement : Int)]
      | .error fault => .str (words fault)
    let glyphs ← asked.mapM fun one => do
      let found ← glyphOf? t one
      let own : Read Json := do
        let some glyph ← found | return .null
        let sid := (← t.charset)[glyph]?.getD 0
        let name : Json ← if t.isCid then pure (.arr [.str "cid", .num (sid : Int)]) else .str <$> t.string sid
        return .obj [("glyph", .num (glyph : Int)), ("name", name), ("width", fraction (← t.width glyph)), ("painting", paintingJson (← t.painting glyph))]
      return match own with | .ok json => json | .error fault => refused fault
    let orWhy (x : Read Json) : Json := match x with | .ok json => json | .error fault => refused fault
    return .obj [
      ("names", .arr names), ("collection", collection), ("top", orWhy (dictJson <$> t.topSaid)),
      ("dicts", orWhy (do return .arr ((← t.dictsSaid).map fun (own, privateDict) => .obj [("font", dictJson own), ("private", dictJson privateDict)]))), ("glyphs", .arr glyphs)]

end Fonts.Run
