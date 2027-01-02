import Fonts.Color.Paint
import Fonts.Table.Head
import Compression.Gzip

/-!
# Glyphs as SVG documents

What the page `svg` says besides SVG itself, which is in the specs of SVG: where the document of a glyph is, how it is encoded, which element
of it is the glyph, what the colors of a palette are called there, and how the document lies on the design grid.
-/

namespace Fonts.Svg

open Raster

/-- The document of a glyph (`svg#svg-table-formats/5`): the record whose range has it. Ranges are in order and apart from each other, and two
records can have one document.
[`svg#document-encoding-and-format/5`, `svg#example-1-svg-table-header-and-document-list/2,3`, `svg#svg-table-formats/2,3,6,7`] -/
def SVGDocumentList.find (l : SVGDocumentList) (glyph : Nat) : Read (Option Bytes) := do
  let some r := (← l.documentRecords.toArray).toList.find? fun r => r.startGlyphID ≤ glyph ∧ glyph ≤ r.endGlyphID | return none
  let b ← r.svgDocOffset.bytes
  some <$> b.sub 0 r.svgDocLength

/-- Whether a document is compressed: with gzip and deflate, by its first three bytes (`svg#document-encoding-and-format`). Both kinds are read
(`svg#document-encoding-and-format/1,3,4`). -/
def isCompressed (b : Bytes) : Bool := [0x1F, 0x8B, 0x08].zipIdx.all fun (v, k) => (b.u8 k).toOption = some v

/-- The document as text: in UTF-8 (`svg#document-encoding-and-format/6`). `most` is how long it can be.
[`svg#document-encoding-and-format/1,3`] -/
def text (b : Bytes) (most : Nat := 100000000) : Read String := do
  let data : ByteArray := ⟨(← (List.range b.size).mapM fun k => return UInt8.ofNat (← b.u8 k)).toArray⟩
  let data ← if !isCompressed b then pure data else
    let r := Compression.Gzip.decode data { output := some most }
    match r.ended with
    | .done => pure r.output
    | .limit _ => .error (.limit "bytes of an SVG document")
    | _ => throw "a document that is not compressed as its first bytes say"
  match String.fromUTF8? data with
  | some s => return s
  | none => throw "a document that is not in UTF-8"

/-- The ID of the element that is a glyph (`svg#glyph-identifiers`): its number is written without zeros before it.
[`svg#glyph-identifiers/3,7,8`] -/
def idOf (glyph : Nat) : String := s!"glyph{glyph}"

/-- What the colors of a palette are called in a document (`svg#color-palettes`): as many as the palette has.
[`svg#color-palettes/4,18,19`] -/
def colorNames (numPaletteEntries : Nat) : List String := (List.range numPaletteEntries).map fun k => s!"--color{k}"

/-- The names with their colors, each with its alpha apart, which is multiplied into the opacity of the property that has the color.
[`cpal#svg-and-cpal/1`, `svg#color-palettes/1,5,12-14,22,25,26,29-33`, `svg#svg-capability-requirements-and-restrictions/40`] -/
def customProperties (entries : Array (Nat × Nat × Nat × Nat)) : List (String × (Nat × Nat × Nat) × Rat) :=
  (colorNames entries.size).zip entries.toList |>.map fun (name, red, green, blue, alpha) => (name, (red, green, blue), (alpha : Rat) / 255)

/-- The properties that a document is drawn with (`svg#colors/8,10`, `svg#color-palettes/6,17`): `color`, whose value `currentColor` is, as the color of the text that the client gives with its
alpha apart, and then one for each entry of the palette.
[`cpal#svg-and-cpal/4`, `svg#colors/7,11-13`] -/
def properties (foreground : (Nat × Nat × Nat) × Rat) (entries : Array (Nat × Nat × Nat × Nat)) : List (String × (Nat × Nat × Nat) × Rat) :=
  ("color", foreground) :: customProperties entries

/-- What `CPAL` says of each of its palettes, or nothing in a table of version 0. -/
def _root_.Fonts.Cpal.Header.types (h : Cpal.Header) : Read (List Nat) := do
  let some l := h.paletteTypesArrayOffset | return []
  let some t ← l.get? | return []
  return (← t.paletteTypes.toArray).toList

/-- The palette that is used when nobody says one (`svg#color-palettes`): the first, or the first one that is for such a background. The flags are
those of `CPAL`.
[`cpal/Palette types array (values)/1,2`, `svg#color-palettes/15,16`] -/
def defaultPalette (types : List Nat) (isDark? : Option Bool) : Nat := match isDark? with
  | none => 0
  | some isDark => (types.findIdx? fun flags => if isDark then flags / 2 % 2 = 1 else flags % 2 = 1).getD 0

/-- Elements of SVG that a font can not have, which are ignored with all that is in them (`svg#svg-capability-requirements-and-restrictions/5`): text and fonts with the elements that SVG 1.1
has for them (its chapters 10 and 20), and the others that the page names; and those that say something about the document and are not drawn.
[`svg#svg-capability-requirements-and-restrictions/6-11,18`] -/
def ignoredElements : List String :=
  ["text", "tspan", "tref", "textPath", "altGlyph", "altGlyphDef", "altGlyphItem", "glyphRef"] ++
  ["font", "glyph", "missing-glyph", "hkern", "vkern", "font-face", "font-face-src", "font-face-uri", "font-face-format", "font-face-name"] ++
  ["foreignObject", "switch", "script", "a", "view", "color-profile"] ++ ["desc", "metadata", "title"]

/-- The names that CSS 2 has for the colors of a system: a document of a font cannot use them, and a color with one of them is none here
(`svg#colors/3`). `rgba` is none either (`svg#colors/5`, `svg#color-palettes/28`).
[`svg#svg-capability-requirements-and-restrictions/17`] -/
def systemColors : List String := ["activeborder", "activecaption", "appworkspace", "background", "buttonface", "buttonhighlight", "buttonshadow",
  "buttontext", "captiontext", "graytext", "highlight", "highlighttext", "inactiveborder", "inactivecaption", "inactivecaptiontext", "infobackground",
  "infotext", "menu", "menutext", "scrollbar", "threeddarkshadow", "threedface", "threedhighlight", "threedlightshadow", "threedshadow", "window",
  "windowframe", "windowtext"]
/-- [`svg#colors/4`] -/
def isSupportedColor (value : String) : Bool := let own := value.toLower; !systemColors.contains own && !own.startsWith "rgba("

/-- Where a point of the document is on the design grid (`svg#coordinate-systems-and-glyph-metrics`): the origins are the same and so are the
units, but y goes down in the document.
[`svg#coordinate-systems-and-glyph-metrics/1,2,21-23`] -/
def toDesign : Transform := { d := -1 }

/-- What the part that draws SVG needs to draw a glyph: a font has the document, and says this much around it. Its place in the text and its advance are those of the glyph, as `hmtx` and `vmtx` have
them, whatever the document shows and whether it moves or not (`svg#coordinate-systems-and-glyph-metrics/17`).
[`svg#animations/6`, `svg#coordinate-systems-and-glyph-metrics/4-7,16,19`, `svg#glyph-identifiers/9,12,15`] -/
structure Drawing where
  /-- The document as text, and the ID of the element that is the glyph. That element alone is drawn, as `use` draws it: as if it stood in the `defs` of the document, and a `use` of it were all
  that there is to draw (`svg#glyph-identifiers/10,14`). -/
  document : String
  element : String
  /-- The viewport: the em square, to the right and down from the origin. -/
  viewport : Rat × Rat
  /-- The properties of the root of the document that say nothing, whatever their values are: nothing is cut by the viewport (`svg#coordinate-systems-and-glyph-metrics/9`). -/
  ignoredOfRoot : List String := ["clip", "overflow"]
  /-- Where what is drawn is on the design grid (`svg#coordinate-systems-and-glyph-metrics/23`). -/
  toDesign : Transform := Svg.toDesign
deriving Repr

/-- The drawing of a glyph that has a document. Any other glyph is drawn from its outline, as in a font without the table (`svg#glyph-semantics-and-text-layout-processing`).
[`svg#coordinate-systems-and-glyph-metrics/3`, `svg#glyph-semantics-and-text-layout-processing/1,3-7`, `svg#svg-table-formats/1`] -/
def drawing? (f : Font) (glyph : Nat) : Read (Option Drawing) := do
  let some (_, h) ← f.known? (.of "SVG ") Header.read | return none
  let some b ← (← h.svgDocumentListOffset.get).find glyph | return none
  let side : Rat := (← f.head).unitsPerEm
  return some { document := ← text b, element := idOf glyph, viewport := (side, side) }

end Fonts.Svg
