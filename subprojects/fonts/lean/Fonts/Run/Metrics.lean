import Fonts.Characters
import Fonts.Directory
import Fonts.Glyph
import Fonts.InstanceMetrics
import Fonts.Rules.All
import Fonts.Run.Walk

/-!
# What a font says of itself, for whoever asks

`{"rules": "all", "of": "<path>"}`: the rules that a font breaks, those that it must keep and those that it should, by the addresses of their sentences, and why a rule cannot be asked; the rules
of its table directory, by names of ours (`DirectoryRule`); and the tables that it lacks.

`{"metrics": "all", "of": "<path>", "axes": [["wght", 1301, 2], …], "size": <twentieths of a point>, "like": "<path of another font>"}`: its lines, the scripts above and below them, its strokes
its caret and its columns, and its classes at a place on its axes, here at a weight of 650.5. A number that need not be whole is a fraction, `[1301, 2]`. Its named instances have the numbers of their names, and values in
1/65536 as `fvar` has them. `"choice"` says whose choice among the metrics of lines counts (`Metrics.LineChoice`): `"OpenType"`, `"CSS"`, `"FreeType"`, `"skrifa"` or `"HarfBuzz"`.
-/

namespace Fonts.Run

open Protocol

def rulesOf (data : ByteArray) (index : Nat) (f : Font) : Json := .obj [
  ("directory", match brokenRulesOfFile data with
    | .ok all => .arr ((all[index]?.getD []).map fun rule => .str rule.name)
    | .error why => .str (words why)),
  ("missing", .arr (f.missingTables.map fun tag => .str (toString tag))),
  ("must", .arr ((Rules.broken f).map .str)), ("should", .arr ((Rules.broken f .should).map .str)),
  ("unreadable", .arr ((Rules.unreadable f).map fun (rule, why) => .arr [.str rule, .str (words why)]))]

def fraction (x : Rat) : Json := .arr [.num x.num, .num x.den]

def optional {α : Type} (x? : Option α) (json : α → Json) : Json := (x?.map json).getD .null

def numbers (all : List Nat) : Json := .arr (all.map (.num <| Int.ofNat ·))

private def scriptJson (s : Metrics.ScriptMetrics) : Json := .arr ([s.scaleX, s.scaleY, s.x, s.y].map fraction)

private def embeddingName : Metrics.Embedding → String
  | .restricted => "restricted" | .preview => "preview" | .editable => "editable" | .installable => "installable"

/-- The widths of the letters `a` to `z` and of the space, in a font that has them. -/
private def letterWidths? (f : Font) : Read (Option (List Nat × Nat)) := do
  let some _ ← f.table? (.of "cmap") | return none
  let (mapping, metrics) := (← f.mapping, ← f.horizontalMetrics)
  let width (c : Nat) : Read Nat := do return (← metrics.get (← mapping.glyph c)).advance
  return some (← (List.range' 0x61 26).mapM width, ← width 0x20)

/-- What `OS/2` says at an instance, each value with its tag of `MVAR` (`mvar#value-tags`). `user` are the values of the axes that the font has, by which a weight and a width have a class of their own
(`dvaraxistag_wght#additional-information`, `dvaraxistag_wdth#additional-information`). -/
private def ofOs2 (f : Font) (t : Os2) (instance_ : Array Int) (user : List (String × Rat)) (size : Nat) : Read (List (String × Json)) := do
  let v? ← f.mvar?
  let base := t.base
  let em := (← f.head).unitsPerEm
  let at_ (tag : String) (value : Int) : Read Rat := Metrics.valueAt v? instance_ tag value
  let script (tags : List String) (values : List Int) (isBelow : Bool) : Read Json := do
    match ← (tags.zip values).mapM fun (tag, value) => at_ tag value with
    | [xSize, ySize, xOffset, yOffset] => return scriptJson (Metrics.scripts em xSize ySize xOffset yOffset isBelow)
    | _ => return .null
  let metrics ← f.horizontalMetrics
  let widths ← (List.range (← f.numGlyphs)).mapM fun glyph => return (← metrics.get glyph).advance
  let average : Option Rat ← if base.version ≥ 3 then pure (some (Metrics.averageWidth widths)) else
    (← letterWidths? f).mapM fun (letters, space) => pure (Metrics.oldAverageWidth letters space)
  -- the character for a missing one, which is glyph 0 if this is 0 (`os2#usdefaultchar`)
  let default : Option Nat ← match t.heights?, ← f.table? (.of "cmap") with
    | some own, some _ => if own.usDefaultChar = 0 then pure (some 0) else some <$> (do (← f.mapping).glyph own.usDefaultChar)
    | _, _ => pure none
  let (top, bottom) := Metrics.strikeout (← at_ "strs" base.yStrikeoutSize) (← at_ "stro" base.yStrikeoutPosition)
  let (class_, subclass) := Metrics.familyClass base.sFamilyClass
  return [
    ("below", ← script ["sbxs", "sbys", "sbxo", "sbyo"] [base.ySubscriptXSize, base.ySubscriptYSize, base.ySubscriptXOffset, base.ySubscriptYOffset] true),
    ("above", ← script ["spxs", "spys", "spxo", "spyo"] [base.ySuperscriptXSize, base.ySuperscriptYSize, base.ySuperscriptXOffset, base.ySuperscriptYOffset] false),
    ("strikeout", .arr [fraction top, fraction bottom]),
    ("clipping", optional (← t.typo?.mapM fun own => Metrics.clipping own.usWinAscent own.usWinDescent v? instance_) fun (above, below) => .arr [fraction above, fraction below]),
    ("averageWidth", optional average fraction),
    ("weight", .num (((user.lookup "wght").map Metrics.weightOf).getD base.usWeightClass : Nat)), ("width", .num (((user.lookup "wdth").map Metrics.widthOf).getD base.usWidthClass : Nat)),
    ("class", numbers [class_, subclass]), ("hasClass", .bool (!Metrics.isReservedClass base.sFamilyClass)),
    ("ranges", numbers (Metrics.bitsOf [base.ulUnicodeRange1, base.ulUnicodeRange2, base.ulUnicodeRange3, base.ulUnicodeRange4])),
    ("codePages", optional t.codePages? fun p => numbers (Metrics.bitsOf [p.ulCodePageRange1, p.ulCodePageRange2])),
    ("embedding", .str (embeddingName (Metrics.embedding base.fsType))), ("isWhole", .bool (Metrics.isWhole base.version base.fsType)),
    ("canBeEmbedded", .bool (Metrics.canBeEmbedded base.version base.fsType (Rules.has f "EBDT" || Rules.has f "CBDT"))),
    ("isForSize", optional t.opticalSizes? fun s => .bool (Metrics.isForSize s.usLowerOpticalPointSize s.usUpperOpticalPointSize size)),
    ("defaultGlyph", optional default fun n => .num (n : Int))]

/-- What `PCLT` says of a font to a printer. -/
private def ofPclt (t : Pclt.Pclt) : Read Json := do
  let string (all : Elems Int) : Read Json := return .str (Metrics.pcltString (← all.toArray).toList)
  let (isConverted, maker, own) := Metrics.fontNumber t.fontNumber
  let (structure_, width, posture) := Metrics.pcltStyle t.style
  let (familyMaker, family) := Metrics.pcltFamily t.typeFamily
  let (number, letter?) := Metrics.symbolSet t.symbolSet
  let complement ← t.characterComplement.toArray
  return .obj [
    ("isConverted", .bool isConverted), ("fontNumber", numbers [maker, own]), ("style", numbers [structure_, width, posture]), ("family", numbers [familyMaker, family]),
    ("symbolSet", .str (toString number ++ (letter?.map toString).getD "")), ("typeface", ← string t.typeface), ("fileName", ← string t.fileName),
    ("characters", numbers ((List.range 64).filter (Metrics.isThereInPclt complement.toList)))]

/-- All of it, at the values of some axes. -/
def metricsOf (f : Font) (asked : List (String × Rat)) (size : Nat) (other? : Option Font) (choice : Metrics.LineChoice := .openType) : Read Json := do
  let instance_ ← f.instance (asked.map fun (tag, value) => (.of tag, ofDouble value))
  -- as for the instance, the last value for a tag counts
  let user ← match ← f.variationSpace? with
    | some space => pure (asked.reverse.filterMap fun (tag, value) => (space.valueOn? tag value).map (tag, ·))
    | none => pure []
  let lines ← f.lineMetrics instance_ choice
  let os2? ← f.os2?
  let own ← match os2? with | some t => ofOs2 f t instance_ user size | none => pure []
  let caret (c : Caret) : Json := .obj [("rise", fraction c.rise), ("run", fraction c.run), ("offset", fraction c.offset)]
  let header : List (String × Json) := [
    ("caret", optional (← f.caret? instance_) caret), ("caretOfColumns", optional (← f.caret? instance_ true) caret), ("italicAngle", fraction (← f.italicAngle asked)),
    ("underline", optional (← f.underline? instance_) fun (position, thickness) => .obj [("position", fraction position), ("thickness", fraction thickness)]),
    ("columns", optional (← f.columns? instance_) fun (l, spacing?) => .obj [("ascender", fraction l.ascender), ("descender", fraction l.descender), ("gap", fraction l.gap), ("spacing", optional spacing? fraction)])]
  let pclt? ← (← f.known? (.of "PCLT") Pclt.Pclt.read).mapM fun (_, t) => ofPclt t
  let like ← match os2?, ← other?.bindM (·.os2?) with
    | some a, some b => pure (.num (Metrics.likeness a.base.sFamilyClass b.base.sFamilyClass : Nat))
    | _, _ => pure .null
  let instances := (← f.namedInstances).map fun i => .arr [.num i.name, optional i.postScriptName? fun n => .num (n : Int), .arr (i.values.map .num)]
  return .obj ([("instances", .arr instances), ("lines", .arr ([lines.ascender, lines.descender, lines.gap, lines.spacing].map fraction))] ++ header ++ own ++ [("pclt", pclt?.getD .null), ("likeness", like)])

/-- The values of axes that a request has. -/
def axesOf (request : Json) : Except String (List (String × Rat)) := ((request.field? "axes").bind Json.arr?).getD [] |>.mapM fun
  | .arr [.str tag, .num numerator, denominator] => match denominator.nat? with
    | some (n + 1) => pure (tag, mkRat numerator (n + 1))
    | _ => throw "a fraction has a denominator above 0"
  | _ => throw "an axis has a tag and a fraction"

/-- Whose choice among the metrics of lines a request asks for. -/
def choiceOf (request : Json) (usual : Metrics.LineChoice) : Except String Metrics.LineChoice := match request.field? "choice" with
  | none => pure usual
  | some (.str "OpenType") => pure .openType
  | some (.str "CSS") => pure .css
  | some (.str "FreeType") => pure .freeType
  | some (.str "skrifa") => pure .skrifa
  | some (.str "HarfBuzz") => pure .harfBuzz
  | some _ => throw "lines are chosen as by OpenType, CSS, FreeType, skrifa or HarfBuzz"

/-- The answer to a request about a font, with the other font that it names. -/
def metrics (f : Font) (other? : Option Font) (request : Json) : Except String Json := do
  let user ← axesOf request
  let choice ← choiceOf request .openType
  match metricsOf f user (((request.field? "size").bind Json.nat?).getD 0) other? choice with
  | .ok all => return all
  | .error fault => return .obj [("fault", .str (words fault))]

end Fonts.Run
