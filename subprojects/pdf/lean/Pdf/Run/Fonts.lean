import Pdf.Graphics.Extent
import Pdf.Run.Files

/-!
# The fonts of a page (spec 070 FR10, FR11)

What each font says of itself, and what somebody needs who has to look for another one in its place: its descriptor, the class of each kind
of its glyphs, the box of a glyph, and which characters are left in one that has only some of them. `"characters"` are numbers of glyphs or
characters that a request asks about.
-/

namespace Pdf.Run.Fonts

open Protocol (Json)

def ofDescriptor (descriptor : Descriptor) : Json :=
  .obj [("name", .str (nameText descriptor.name)), ("symbolic", .bool descriptor.isSymbolic), ("bold", .bool descriptor.forcesBold),
    ("flags", words descriptor.characteristics), ("box", orNull ofRectangle descriptor.box), ("angle", .str (near descriptor.italicAngle)),
    ("weight", orNull (fun x => .str (near x)) descriptor.weight), ("ascent", .str (near descriptor.ascent)),
    ("descent", .str (near descriptor.descent)),
    ("leading", .str (near descriptor.leading))]

/-- The classes of glyphs for which a font says something of its own (9.8.3.3), each with its name and how thick its stems are. -/
def classes (place : Place) (descriptor : Dictionary) : Json :=
  let own := ((Gen.CidFontDescriptor.get place descriptor Gen.CidFontDescriptor.FD).map Object.entries).getD []
  .obj (own.map fun (name, _) => (name, let all := Font.descriptorFor place descriptor name
    .arr [orNull ofObject ((place.find? all "FontName").map place.follow), orNull ofObject ((place.find? all "StemV").map place.follow)]))

/-- A font as a dictionary among the resources of a page has it. -/
def ofFont (place : Place) (characters : List Nat) (name : String) (object : Object) : Json := orStop id do
  let font ← Font.read place reading.predefined object limits
  -- A font whose program is not in the file, or can't be read, says all the rest for whoever looks for another one.
  let boxes : Except Stop (List (Option Rectangle)) := match font with
    | .type3 .. => .ok []
    | _ => do characters.mapM (Font.glyphBox? (← reading.program font))
  let entries := (place.follow object).entries
  -- The descriptor of a composite font is that of the one below it.
  let below := match (place.find? entries "DescendantFonts").map place.follow with
    | some (.array [own]) => (place.follow own).entries
    | _ => entries
  let descriptor := (((place.find? below "FontDescriptor").map place.follow).map Object.entries).getD []
  let set ← match (place.find? descriptor "CIDSet").map place.follow with
    | some (.stream own data) => (decoded place own data limits).map some
    | _ => pure none
  let (called, own) : String × Json := match font with
    | .simple _ name descriptor .. | .composite _ name descriptor .. => (name, ofDescriptor descriptor)
    | .type3 .. => ("", .null)
  let (whole, isPart) := Font.withoutTag called
  return .obj [("as", .str (Pdf.nameText name)), ("name", .str (Pdf.nameText whole)), ("part", .bool isPart),
    ("standard", .bool (Font.isStandard whole)),
    ("vertical", .bool font.isVertical), ("descriptor", own), ("classes", classes place descriptor),
    ("panose", orNull (fun (family, rest) => .arr [.str (digits family), .str (digits rest)]) (Font.panose? place descriptor)),
    ("boxes", orStop (fun all => .arr (all.map (orNull ofRectangle))) boxes), ("has", orNull (fun set =>
      .arr (characters.map fun n => .bool (Font.isInSet set n))) set)]

/-- The fonts that the content of a page can name, and those of its forms and patterns. -/
def fonts (request : Json) (file : File) (page : Page) : Json :=
  let place := page.place file
  let characters := (((request.field? "characters").bind Json.arr?).getD []).filterMap Json.nat?
  let own := (((place.find? (page.resources file) "Font").map place.follow).map Object.entries).getD []
  .arr (own.map fun (name, object) => ofFont place characters name object)

end Pdf.Run.Fonts
