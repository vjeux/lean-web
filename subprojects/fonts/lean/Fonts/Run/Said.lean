import Fonts.Cff.Zones
import Fonts.Run.Metrics
import Fonts.Said

/-!
# What a font says of itself beyond its metrics, for whoever asks

`{"said": "all", "of": "<path>", "axes": [["wght", 700, 1]], "size": 12, "glyph": 5, "ppi": 72, "down": true}`: the name of its style at a place on its axes, with the texts that the font has for it, its languages, the boxes of its ideographs, how high its glyphs reach at a size and
what it wants done there, the picture and the bitmaps of a glyph, for text that goes down or across, where its stems go by the zones of `CFF ` and `CFF2`, and what its signatures are about. What cannot be read says why in its own place, and nothing of the others. Of a collection the signature is
that of the whole file.
-/

namespace Fonts.Run

open Protocol

private def boxJson (b : Base.EmBox) : Json := .arr ([b.left, b.right, b.bottom, b.top].map fraction)

private def languageJson (t : Meta.ScriptLangTag) : Json := .str ("-".intercalate (t.language?.toList ++ t.script?.toList ++ t.region?.toList ++ t.others))

private def pixelsJson (p : Pixels) : Json := .obj [
  ("ppem", numbers [p.ppem.1, p.ppem.2]), ("target", optional p.target? fun (x, y) => numbers [x, y]), ("size", numbers [p.width, p.height]), ("bearing", optional p.place? fun p => .arr [.num p.left, .num p.top]), ("advance", optional p.place? fun p => .num (p.advance : Nat)),
  ("bits", .num (p.bitDepth : Nat)), ("pixels", numbers p.pixels.toList), ("png", optional p.png? fun b => Json.ofHex b.toByteArray)]

private def stemJson (s : Cff.AlignedStem) : Json :=
  let edge (at_ : Rat × Rat) : Json := .arr [fraction at_.1, fraction at_.2]
  .obj [("direction", .str (if s.isHorizontal then "lies" else "stands")), ("low", optional s.low? edge), ("high", optional s.high? edge), ("width", optional s.width? fraction)]

private def said? {α : Type} (x : Read (Option α)) (json : α → Json) : Json := match x with
  | .ok x? => optional x? json
  | .error why => .obj [("fault", .str (words why))]

def saidBy (f : Font) (ofFile? : Read (Option Signatures)) (user : List (Tag × Int)) (size ppi glyph : Nat) (isVertical : Bool) : Json :=
  let languages (all? : Option (List Meta.ScriptLangTag)) : Json := optional all? fun all => .arr (all.map languageJson)
  let at_ {α : Type} (ask : Coordinates → Read (Option α)) : Read (Option α) := do ask (← f.instance user)
  let signatures : Read (Option Signatures) := do match ← ofFile? with | some s => return some s | none => f.signatures?
  .obj [
    ("style", said? (f.styleName? user) fun s => .obj [("names", numbers s.names), ("family", numbers s.family), ("style", numbers s.style), ("familyOfFour", numbers s.familyOfFour), ("styleOfFour", numbers s.styleOfFour),
      ("linked", .arr (s.linked.map fun (tag, value) => .arr [.str tag.toString, .num value])),
      ("texts", said? (some <$> s.names.mapM f.texts) fun all => .arr (all.map fun own => .arr (own.map fun t => .arr ([.num t.platform, .num t.language, .str t.text] ++ (t.tag?.map Json.str).toList))))]),
    ("languages", said? (some <$> f.languages) fun (made, supported) => .obj [("madeFor", languages made), ("supports", languages supported)]),
    ("ideographs", said? (at_ fun place => f.ideographs? place) fun i => .obj [("box", boxJson i.em), ("middle", .arr [.num i.center.1, .num i.center.2]), ("ink", optional i.face? boxJson), ("hasWrongEdge", .bool i.hasWrongEdge)]),
    ("heights", said? (f.heightsAt? 1 1 size) fun (top, bottom) => .arr [.num top, .num bottom]),
    ("wanted", said? (at_ fun place => f.wantedAt? size place) fun w => .arr ([w.isFitted, w.isSmoothed, w.isFittedForClearType, w.isSmoothedForClearType].map .bool)),
    ("picture", said? (at_ fun place => f.pictureOf? glyph size ppi place) fun p =>
      .obj [("form", .str p.form.toString), ("ppem", .num (p.ppem : Nat)), ("place", .arr [fraction p.place.1, fraction p.place.2]), ("hasOutline", .bool p.hasOutline), ("data", Json.ofHex p.data.toByteArray)]),
    ("bitmap", said? (f.bitmapOf? false glyph size size isVertical) pixelsJson), ("colors", said? (f.bitmapOf? true glyph size size isVertical) pixelsJson),
    ("stems", said? (at_ fun place => do (← f.cff? place).mapM fun t => do t.stemsAt glyph (mkRat size (← f.head).unitsPerEm)) fun all => .arr (all.map stemJson)),
    ("signatures", said? signatures fun s => .obj [("canBeSigned", .bool s.canBeSigned), ("signatures", .arr (s.signatures.map numbers)), ("content", Json.ofHex s.content)])]

def said (data : ByteArray) (f : Font) (request : Json) : Except String Json := do
  let number (name : String) (default : Nat) : Except String Nat := match request.field? name with
    | none => pure default
    | some own => match own.nat? with | some n => pure n | none => throw s!"`{name}` is a number"
  let user := (← axesOf request).map fun (tag, value) => (Tag.of tag, ofDouble value)
  return saidBy f (signaturesOfCollection? data) user (← number "size" 12) (← number "ppi" 72) (← number "glyph" 0) (request.field? "down" == some (.bool true))

end Fonts.Run
