import Fonts.Cff.Zones
import Fonts.Color.Svg
import Fonts.Run.Formula
import Fonts.Run.Metrics
import Fonts.Said

/-!
# What a font says of itself beyond its metrics, for whoever asks

`{"said": "all", "of": "<path>", "axes": [["wght", 700, 1]], "size": 12, "glyph": 5, "ppi": 72, "down": true}`: the name of its style at a place on its axes, with the texts that the font has for it, its languages, the boxes of its ideographs, how high its glyphs reach at a size and
what it wants done there, the picture and the bitmaps of a glyph, for text that goes down or across, its colors of `COLR` with a palette at the points of the design grid that `points`
has, the document of `SVG ` that has it with the properties that it is drawn with on a light or a `dark` background, what `MATH` says of it and of formulas
(`Fonts.Run.Formula`), where its stems go by the zones of `CFF ` and `CFF2`, and what its signatures are about. `"said": "mathematics"` asks for one of these alone, by its
name in the answer. What cannot be read says why in its own place, and nothing of the others. Of a collection the signature is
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

/-- A color as a client that draws in sRGB wants it, in 255ths, rounded. -/
private def srgbJson (c : Colr.Color) : Json :=
  let (red, green, blue, alpha) := c.toSrgb
  numbers ([red, green, blue, alpha].map fun x => (x * 255 + 1 / 2).floor.toNat)

/-- The paints of a color glyph as a tree: a list with what a paint is, its numbers in the units of the font, angles in half turns, colors in 255ths of sRGB with alpha, and the paints below it; null is
nothing. Of a line each stop has its offset and its color. -/
private def paintsJson : Colr.Painting → Json
  | .nothing => .null
  | .layers all => .arr [.str "layers", .arr (all.attach.map fun ⟨p, _⟩ => paintsJson p)]
  | .solid c => .arr [.str "solid", color c]
  | .linear l p₀ p₁ p₂ => gradient "linear" [p₀.x, p₀.y, p₁.x, p₁.y, p₂.x, p₂.y] l
  | .radial l c₀ r₀ c₁ r₁ => gradient "radial" [c₀.x, c₀.y, r₀, c₁.x, c₁.y, r₁] l
  | .sweep l center start stop => gradient "sweep" [center.x, center.y, start, stop] l
  | .clip glyph _ inner => .arr [.str "glyph", .num glyph, paintsJson inner]
  | .moved t inner => .arr [.str "moved", list [t.a, t.b, t.c, t.d, t.e, t.f], paintsJson inner]
  | .boxed (xMin, yMin, xMax, yMax) inner => .arr [.str "box", list [xMin, yMin, xMax, yMax], paintsJson inner]
  | .composite mode source backdrop => .arr [.str "composite", .num mode, paintsJson source, paintsJson backdrop]
where
  -- to 2⁻³², for numbers that are no fractions have some hundred digits
  list (all : List Rat) : Json := .arr (all.map fun x => fraction ((x * 0x100000000 + 1 / 2).floor / 0x100000000))
  color (c : Colr.Color) : Json := let (red, green, blue, alpha) := c.toSrgb; list ([red, green, blue, alpha].map (· * 255))
  gradient (kind : String) (numbers : List Rat) (l : Colr.Line) : Json :=
    .arr [.str kind, list numbers, .num l.extend_, .arr (l.stops.map fun (offset, c) => .arr [list [offset], color c])]

/-- The color glyph of `COLR` at an instance with a palette: its box if it has one, its paints, whether they are bounded, without which a glyph that has no box is not painted, and its colors at some
points of the design grid. -/
private def painted? (f : Font) (place : Coordinates) (palette glyph : Nat) (points : List (Rat × Rat)) : Read (Option Json) := do
  let some (s, h) ← Colr.source? f place palette | return none
  let some g ← Colr.glyph? s h glyph | return none
  return some (.obj [("box", optional g.box? fun (xMin, yMin, xMax, yMax) => .arr ([xMin, yMin, xMax, yMax].map fraction)),
    ("paints", paintsJson g.painting), ("isBounded", .bool g.painting.isBounded), ("colors", .arr (points.map fun (x, y) => srgbJson (g.color 4 ⟨x, y⟩)))])

/-- The document of `SVG ` that has a glyph, as text, and the element that is the glyph (`svg#glyph-identifiers`); the properties that it is drawn with, for black text and the palette that is for
the background (`svg#color-palettes`); what is ignored in it; and which of some colors it can have (`svg#colors`). -/
private def document? (f : Font) (glyph : Nat) (isDark? : Option Bool) (colors : List String) : Read (Option Json) := do
  let some d ← Svg.drawing? f glyph | return none
  let entries ← match ← f.known? (.of "CPAL") Cpal.Header.read with
    | some (_, c) => c.palette? (Svg.defaultPalette (← c.types) isDark?)
    | none => pure none
  let t := d.toDesign
  return some (.obj [("text", .str d.document), ("element", .str d.element), ("viewport", .arr [fraction d.viewport.1, fraction d.viewport.2]), ("ignoredOfRoot", .arr (d.ignoredOfRoot.map .str)),
    ("toDesign", .arr ([t.a, t.b, t.c, t.d, t.e, t.f].map fraction)),
    ("properties", .arr ((Svg.properties ((0, 0, 0), 1) (entries.getD #[])).map fun (name, (red, green, blue), alpha) => .arr [.str name, numbers [red, green, blue], fraction alpha])),
    ("ignored", .arr (Svg.ignoredElements.map .str)), ("colors", .arr (colors.map fun c => .bool (Svg.isSupportedColor c)))])

private def said? {α : Type} (x : Read (Option α)) (json : α → Json) : Json := match x with
  | .ok x? => optional x? json
  | .error why => .obj [("fault", .str (words why))]

def saidBy (which : String) (f : Font) (ofFile? : Read (Option Signatures)) (user : List (Tag × Int)) (size ppi glyph : Nat) (isVertical : Bool) (palette : Nat := 0) (points : List (Rat × Rat) := []) (isDark? : Option Bool := none) (colors : List String := [])
    (ppem? : Option Nat := none) (heights : List Rat := []) (parts? : Option Parts := none) : Json :=
  let languages (all? : Option (List Meta.ScriptLangTag)) : Json := optional all? fun all => .arr (all.map languageJson)
  let at_ {α : Type} (ask : Coordinates → Read (Option α)) : Read (Option α) := do ask (← f.instance user)
  let signatures : Read (Option Signatures) := do match ← ofFile? with | some s => return some s | none => f.signatures?
  let all : List (String × (Unit → Json)) := [
    ("style", fun _ => said? (f.styleName? user) fun s => .obj [("names", numbers s.names), ("family", numbers s.family), ("style", numbers s.style), ("familyOfFour", numbers s.familyOfFour), ("styleOfFour", numbers s.styleOfFour),
      ("linked", .arr (s.linked.map fun (tag, value) => .arr [.str tag.toString, .num value])),
      ("texts", said? (some <$> s.names.mapM f.texts) fun all => .arr (all.map fun own => .arr (own.map fun t => .arr ([.num t.platform, .num t.language, .str t.text] ++ (t.tag?.map Json.str).toList))))]),
    ("languages", fun _ => said? (some <$> f.languages) fun (made, supported) => .obj [("madeFor", languages made), ("supports", languages supported)]),
    ("ideographs", fun _ => said? (at_ fun place => f.ideographs? place) fun i => .obj [("box", boxJson i.em), ("middle", .arr [.num i.center.1, .num i.center.2]), ("ink", optional i.face? boxJson), ("hasWrongEdge", .bool i.hasWrongEdge)]),
    ("heights", fun _ => said? (f.heightsAt? 1 1 size) fun (top, bottom) => .arr [.num top, .num bottom]),
    ("wanted", fun _ => said? (at_ fun place => f.wantedAt? size place) fun w => .arr ([w.isFitted, w.isSmoothed, w.isFittedForClearType, w.isSmoothedForClearType].map .bool)),
    ("picture", fun _ => said? (at_ fun place => f.pictureOf? glyph size ppi place) fun p =>
      .obj [("form", .str p.form.toString), ("ppem", .num (p.ppem : Nat)), ("place", .arr [fraction p.place.1, fraction p.place.2]), ("hasOutline", .bool p.hasOutline), ("data", Json.ofHex p.data.toByteArray)]),
    ("bitmap", fun _ => said? (f.bitmapOf? false glyph size size isVertical) pixelsJson), ("colors", fun _ => said? (f.bitmapOf? true glyph size size isVertical) pixelsJson),
    ("painted", fun _ => said? (at_ fun place => painted? f place palette glyph points) id),
    ("svg", fun _ => said? (document? f glyph isDark? colors) id), ("mathematics", fun _ => said? (at_ fun place => mathematics? f place ppem? glyph heights parts?) id),
    ("stems", fun _ => said? (at_ fun place => do (← f.cff? place).mapM fun t => do t.stemsAt glyph (mkRat size (← f.head).unitsPerEm)) fun all => .arr (all.map stemJson)),
    ("signatures", fun _ => said? signatures fun s => .obj [("canBeSigned", .bool s.canBeSigned), ("signatures", .arr (s.signatures.map numbers)), ("content", Json.ofHex s.content)])]
  .obj (all.filterMap fun (name, json) => if which = "all" || which = name then some (name, json ()) else none)

def said (data : ByteArray) (f : Font) (request : Json) : Except String Json := do
  let number (name : String) (default : Nat) : Except String Nat := match request.field? name with
    | none => pure default
    | some own => match own.nat? with | some n => pure n | none => throw s!"`{name}` is a number"
  let user := (← axesOf request).map fun (tag, value) => (Tag.of tag, ofDouble value)
  let points := ((request.field? "points").bind Json.arr?).getD [] |>.filterMap fun p => match p.arr? with
    | some [x, y] => do some ((← x.int?), (← y.int?))
    | _ => none
  return saidBy (((request.field? "said").bind Json.str?).getD "all") f (signaturesOfCollection? data) user (← number "size" 12) (← number "ppi" 72) (← number "glyph" 0) (request.field? "down" == some (.bool true)) (← number "palette" 0)
    (points.map fun (x, y) => ((x : Rat), (y : Rat))) (match request.field? "dark" with | some (.bool isDark) => some isDark | _ => none)
    ((((request.field? "names").bind Json.arr?).getD []).filterMap Json.str?) ((request.field? "ppem").bind Json.nat?)
    ((((request.field? "heights").bind Json.arr?).getD []).filterMap fun h => h.int?.map fun n => (n : Rat)) (partsOf request)

end Fonts.Run
