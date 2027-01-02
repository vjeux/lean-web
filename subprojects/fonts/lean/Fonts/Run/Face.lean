import Fonts.Face
import Fonts.Run.Metrics

/-!
# What a page asks a font, for whoever asks the program

`{"face": "all", "of": "<path>", "index": 0, "axes": [["wght", 650, 1]], "size": [16, 1], "scale": "FreeType", "choice": "CSS", "characters": [65, 0x6C34], "run": [65, 86], "language": "de", "direction": "rtl", "features": [["kern", 0]]}`: the font of a file
in any of its four forms, with its names, its version and its style, its axes, its numbers in units, and for a size in pixels its lines, the advances of some characters (null for one that the font has not), that of the glyph for missing ones, and the
glyphs of a run with the characters that each stands for. What the file cannot be read for is its `fault`.
-/

namespace Fonts.Run

open Protocol Layout

private def nameJson (x? : Option String) : Json := optional x? .str
private def familyJson (x : FamilyName) : Json := .arr [nameJson x.1, nameJson x.2]
private def two (x : Rat × Rat) : Json := .arr [fraction x.1, fraction x.2]

private def saysJson (s : FontNames) : List (String × Json) := [
  ("names", .obj [("four", familyJson s.families.four), ("typographic", familyJson s.families.typographic), ("wws", familyJson s.families.wws)]), ("full", nameJson s.full?), ("postScript", nameJson s.postScript?),
  ("version", optional s.version? fun (major, minor) => numbers [major, minor]), ("weight", optional s.style.weight? fun (n : Nat) => .num n), ("width", optional s.style.width? fun (n : Nat) => .num n),
  ("isBold", .bool s.style.isBold), ("isItalic", .bool s.style.isItalic), ("isOblique", .bool s.style.isOblique)]

private def formName : FileForm → String
  | .sfnt => "sfnt" | .collection => "collection" | .woff => "woff" | .woff2 => "woff2"

private def metricsJson (m : FaceMetrics) : Json :=
  let script (s : Metrics.ScriptMetrics) : Json := .arr ([s.scaleX, s.scaleY, s.x, s.y].map fraction)
  .obj [("lines", .arr ([m.lines.ascender, m.lines.descender, m.lines.gap].map fraction)), ("xHeight", optional m.xHeight? fraction), ("capHeight", optional m.capHeight? fraction), ("zero", optional m.zero? fraction), ("water", optional m.water? fraction),
    ("angle", fraction m.italicAngle), ("underline", optional m.underline? two), ("strikeout", optional m.strikeout? two), ("below", optional m.subscript? script), ("above", optional m.superscript? script)]

private def glyphJson (g : RunGlyph) : Json := .arr [.num (g.glyph : Int), .num (g.first : Int), .num (g.stop : Int), fraction g.advance, fraction g.x, fraction g.y]

def faceOf (file : ByteArray) (request : Json) : Except String Json := do
  let asked ← axesOf request
  let natural (name : String) : Option Nat := (request.field? name).bind Json.nat?
  let list (name : String) : List Nat := ((((request.field? name).bind Json.arr?).getD []).mapM Json.nat?).getD []
  let text (name usual : String) : String := ((request.field? name).bind Json.str?).getD usual
  let choice ← choiceOf request .css
  let size? ← match request.field? "size" with
    | none => pure none
    | some (.arr [.num numerator, denominator]) => match denominator.nat? with
      | some (n + 1) => pure (some (mkRat numerator (n + 1)))
      | _ => throw "a fraction has a denominator above 0"
    | some _ => throw "a size is a fraction"
  let features ← (((request.field? "features").bind Json.arr?).getD []).mapM fun
    | .arr [.str tag, value] => match value.nat? with | some value => pure (tag, value) | none => throw "a feature has a number"
    | _ => throw "a feature is a tag and a number"
  let direction ← match text "direction" "ltr" with
    | "ltr" => pure Direction.leftToRight | "rtl" => pure .rightToLeft | "ttb" => pure .topToBottom | "btt" => pure .bottomToTop
    | other => throw s!"no direction is called {other}"
  let options : RunOptions := { script := text "script" "Latn", language := text "language" "", direction, features, before := list "before", after := list "after" }
  let scale := if text "scale" "" = "FreeType" then freeType16 else exactly
  let answer : Read Json := do
    let opened ← FontFile.open file
    let face ← opened.face ((natural "index").getD 0)
    let own ← face.at asked
    let axes := (← face.axes).map fun a => .arr [.str a.tag, fraction a.least, fraction a.usual, fraction a.most, .bool a.isHidden]
    let sized (size : Rat) : Read (List (String × Json)) := do
      let s : Sized := { at_ := own, size, scale }
      let l ← s.lines choice
      let line ← s.run (list "run") options
      return [("pixels", .arr ([l.ascent, l.descent, l.gap, l.xHeight, l.capHeight].map fraction)), ("advances", .arr (← (list "characters").mapM fun c => return optional (← s.advanceOf? c) fraction)), ("missing", fraction (← s.missing)),
        ("glyphs", .arr (line.map glyphJson)), ("parts", .arr ((parts line).map fun (first, stop, width) => .arr [.num (first : Int), .num (stop : Int), fraction width])),
        ("halves", .arr ((List.range (list "run").length).map fun k => fraction (widthBetween line 0 (k + 1))))]
    return .obj ([("form", .str (formName opened.form)), ("fonts", .num (opened.count : Int)), ("unitsPerEm", .num (face.unitsPerEm : Int)), ("axes", .arr axes), ("units", metricsJson (← own.faceMetrics choice))] ++ saysJson (← face.font.saysOfItself) ++
      (← match size? with | some size => sized size | none => pure []))
  match answer with
  | .ok answer => return answer
  | .error fault => return .obj [("fault", .str (words fault))]

end Fonts.Run
