import Fonts.Color.Paint
import Compression.Gzip

/-!
# Glyphs as SVG documents

What the page `svg` says besides SVG itself, which is in the specs of SVG: where the document of a glyph is, how it is encoded, which element
of it is the glyph, what the colors of a palette are called there, and how the document lies on the design grid.
-/

namespace Fonts.Svg

open Raster

/-- The document of a glyph (`svg#svg-table-formats:2`): the record whose range has it. Ranges are in order and apart from each other, and two
records can have one document. -/
def SVGDocumentList.find (l : SVGDocumentList) (glyph : Nat) : Read (Option Bytes) := do
  let some r := (← l.documentRecords.toArray).toList.find? fun r => r.startGlyphID ≤ glyph ∧ glyph ≤ r.endGlyphID | return none
  let b ← r.svgDocOffset.bytes
  some <$> b.sub 0 r.svgDocLength

/-- Whether a document is compressed: with gzip and deflate, by its first three bytes (`svg#document-encoding-and-format`). Both kinds are read
(`svg#document-encoding-and-format:1,2,3`). -/
def isCompressed (b : Bytes) : Bool := [0x1F, 0x8B, 0x08].zipIdx.all fun (v, k) => (b.u8 k).toOption = some v

/-- The document as text: in UTF-8 (`svg#document-encoding-and-format:4`). `most` is how long it can be. -/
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

/-- The ID of the element that is a glyph (`svg#glyph-identifiers`): its number is written without zeros before it. Who has the document as a tree draws that element alone, as `use` does: as if it
stood in the `defs` of the document, with everything else that is defined there, and a `use` of it were all that is drawn. What is around it in the document, such as a transform of a group, has no
say then, and the root of the document keeps its `viewBox` (`svg#coordinate-systems-and-glyph-metrics`). -/
def idOf (glyph : Nat) : String := s!"glyph{glyph}"

/-- What the colors of a palette are called in a document (`svg#color-palettes`): as many as the palette has. -/
def colorNames (numPaletteEntries : Nat) : List String := (List.range numPaletteEntries).map fun k => s!"--color{k}"

/-- The names with their colors, each with its alpha apart, which is multiplied into the opacity of the property that has the color. -/
def customProperties (entries : Array (Nat × Nat × Nat × Nat)) : List (String × (Nat × Nat × Nat) × Rat) :=
  (colorNames entries.size).zip entries.toList |>.map fun (name, red, green, blue, alpha) => (name, (red, green, blue), (alpha : Rat) / 255)

/-- The properties that a document is drawn with (`svg#colors:6,7`, `svg#color-palettes:2,10`): `color`, whose value `currentColor` is, as the color of the text that the client gives with its
alpha apart, and then one for each entry of the palette. -/
def properties (foreground : (Nat × Nat × Nat) × Rat) (entries : Array (Nat × Nat × Nat × Nat)) : List (String × (Nat × Nat × Nat) × Rat) :=
  ("color", foreground) :: customProperties entries

/-- What `CPAL` says of each of its palettes, or nothing in a table of version 0. -/
def _root_.Fonts.Cpal.Header.types (h : Cpal.Header) : Read (List Nat) := do
  let some l := h.paletteTypesArrayOffset | return []
  let some t ← l.get? | return []
  return (← t.paletteTypes.toArray).toList

/-- The palette that is used when nobody says one (`svg#color-palettes`): the first, or the first one that is for such a background. The flags are
those of `CPAL`. -/
def defaultPalette (types : List Nat) (isDark? : Option Bool) : Nat := match isDark? with
  | none => 0
  | some isDark => (types.findIdx? fun flags => if isDark then flags / 2 % 2 = 1 else flags % 2 = 1).getD 0

/-- Elements of SVG that a font can not have, which are ignored with all that is in them (`svg#svg-capability-requirements-and-restrictions:5`): text and fonts with the elements that SVG 1.1
has for them (its chapters 10 and 20), and the others that the page names; and those that say something about the document and are not drawn. -/
def ignoredElements : List String :=
  ["text", "tspan", "tref", "textPath", "altGlyph", "altGlyphDef", "altGlyphItem", "glyphRef"] ++
  ["font", "glyph", "missing-glyph", "hkern", "vkern", "font-face", "font-face-src", "font-face-uri", "font-face-format", "font-face-name"] ++
  ["foreignObject", "switch", "script", "a", "view", "color-profile"] ++ ["desc", "metadata", "title"]

/-- The names that CSS 2 has for the colors of a system: a document of a font cannot use them, and a color with one of them is none here
(`svg#colors:3`). `rgba` is none either (`svg#colors:4`, `svg#color-palettes:13`). -/
def systemColors : List String := ["activeborder", "activecaption", "appworkspace", "background", "buttonface", "buttonhighlight", "buttonshadow",
  "buttontext", "captiontext", "graytext", "highlight", "highlighttext", "inactiveborder", "inactivecaption", "inactivecaptiontext", "infobackground",
  "infotext", "menu", "menutext", "scrollbar", "threeddarkshadow", "threedface", "threedhighlight", "threedlightshadow", "threedshadow", "window",
  "windowframe", "windowtext"]
def isSupportedColor (value : String) : Bool := let own := value.toLower; !systemColors.contains own && !own.startsWith "rgba("

/-- Where a point of the document is on the design grid (`svg#coordinate-systems-and-glyph-metrics`): the origins are the same and so are the
units, but y goes down in the document. -/
def toDesign : Transform := { d := -1 }

/-- The viewport is the em square, and nothing is cut by it (`svg#coordinate-systems-and-glyph-metrics:1`). -/
def viewport (unitsPerEm : Nat) : Rat × Rat := (unitsPerEm, unitsPerEm)

/-- What draws a glyph that a font has in several ways (`svg#glyph-semantics-and-text-layout-processing`): its document if there is one, and
its outline otherwise. Its place and its advance are the same for both. -/
def isUsed (l : SVGDocumentList) (glyph : Nat) : Read Bool := return (← l.find glyph).isSome

end Fonts.Svg
