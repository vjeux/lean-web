import Pdf.Graphics.Extent
import Pdf.Graphics.Transparency
import Pdf.PageTest
import Pdf.Security

/-!
# From a page to a device (ISO 32000-2, 8.7.3, 10.5 to 10.7, 11.7.5, 14.11.2 and annex Q)
-/

namespace Pdf.DeviceTest

open Raster (Point Transform)
open PageTest

/-- A device with four inks, or one with a gray. -/
def press (space : ColorSpace := .cmyk) : Device :=
  { space, ofLight := fun _ _ _ _ _ light => .ok [light.y], ofProfile? := fun _ _ _ => none, supportsOverprint := true }

def sheet? (own : Case) (device : Device) (scale : Rat := 1) (reading : Page.Reading := reading) (asPixels : Bool := false)
    : Option Page.Sheet := do
  let file ← (File.read own.bytes).toOption
  ((← (← file.pages.toOption).head?).sheet file reading device scale asPixels).toOption

/-- spec 070 FR12, FR14: which box of a page is shown and which one clips it, on a screen and on paper (table 147), each no larger than the
paper, and for another format the crop box. -/
def boxes_are_those_of_the_occasion : Bool :=
  let own : Case := { draws := "0 g 0 0 100 100 re f", page := [("CropBox", integers [10, 10, 90, 90]), ("TrimBox", integers [20, 20, 200, 80])]
                      catalog := [("ViewerPreferences", .dictionary [("PrintArea", name "TrimBox"), ("ViewClip", name "TrimBox"),
                        ("PrintClip", name "MediaBox")])] }
  let shown (occasion : OptionalContent.Occasion) : Option (Nat × Nat × Option (List (List Rat))) := do
    let sheet ← sheet? own screen 1 { reading with occasion }
    return (sheet.width, sheet.height, ([⟨1, 40⟩, ⟨11, 40⟩, ⟨40, 1⟩].mapM fun p => (sheet.at [1, 1, 1] p).toOption))
  -- On the screen the crop box from 10 to 90, of which only `[20 20 100 80]` is painted.
  shown .view == some (80, 80, some [white, black, white]) && shown .print == some (80, 60, some [black, black, black])
    && shown .export == some (80, 80, some [black, black, black])

#guard boxes_are_those_of_the_occasion

/-- spec 070 FR13: the cells of a pattern of the types 1 and 3 are a whole number of pixels from each other, and those of type 2 as far as
they say (table 74). -/
def cells_are_whole_pixels_apart : Bool :=
  let matrix (type : Int) (scale : Rat) : Transform :=
    let cell : TilingPattern := { isColored := true, tilingType := type, box := ⟨0, 0, 1, 1⟩, xStep := 10, yStep := 4, resources := [], matrix := {}
                                  content := .empty }
    Layer.cellMatrix cell (GraphicsState.initial ⟨scale, 0, 0, scale, 3, 0⟩ ⟨0, 0, 1, 1⟩)
  -- 10.4 and 4.16 pixels, so 10 and 4; and 0.1 pixels, which would be none.
  matrix 1 (104 / 100) == ⟨1, 0, 0, 1, 3, 0⟩ && matrix 3 (107 / 100) == ⟨11 / 10, 0, 0, 1, 3, 0⟩
    && matrix 2 (104 / 100) == ⟨104 / 100, 0, 0, 104 / 100, 3, 0⟩ && matrix 1 (1 / 100) == ⟨1 / 100, 0, 0, 1 / 100, 3, 0⟩

#guard cells_are_whole_pixels_apart

/-- A page whose second half is painted with the graphics state `G`. -/
def halves (state : Dictionary) (others : List Object := []) (draws : String := "0.5 g 0 0 50 100 re f /G gs 50 0 50 100 re f") : Case :=
  { draws, resources := [("ExtGState", .dictionary [("G", .dictionary state)])], others }

/-- A function that turns light around. -/
def turned : Object := .dictionary [("FunctionType", .integer 2), ("Domain", integers [0, 1]), ("C0", integers [1]), ("C1", integers [0]),
  ("N", .integer 1)]

/-- spec 070 FR13: the function of a halftone comes before that of the graphics state (10.5), and both count only where the topmost object
lets nothing through (11.7.5.2). A gray that goes to four inks is one component, and the three others stay 0. -/
def tones_are_those_of_the_topmost_object : Bool :=
  let halftone (more : Dictionary) : Object :=
    .dictionary ([("Type", name "Halftone"), ("HalftoneType", .integer 1), ("Frequency", .integer 10), ("Angle", .integer 0),
      ("SpotFunction", name "Round")] ++ more)
  let given (own : Case) (device : Device) (x : Rat) (color : List Rat) : Option (List Rat) := do
    ((← sheet? own device).toDevice [Except.ok] ⟨x, 50⟩ color).toOption
  let quarter := [(1 : Rat) / 4]
  given (halves [("TR", turned)]) (press .gray) 75 quarter == some [3 / 4] && given (halves [("TR", turned)]) (press .gray) 25 quarter == some quarter
    && given (halves [("HT", halftone [("TransferFunction", turned)])]) (press .gray) 75 quarter == some [3 / 4]
    && given (halves [("HT", halftone [("TransferFunction", name "Identity")]), ("TR", turned)]) (press .gray) 75 quarter == some quarter
    && given (halves [("TR", turned), ("ca", .real (1 / 2))]) (press .gray) 75 quarter == some quarter
    -- Black ink is no light: a half of it is a half of light, and that turned around.
    && given (halves [("TR", turned)]) (press .cmyk) 75 [0, 0, 0, 1 / 4] == some [0, 0, 0, 3 / 4]

#guard tones_are_those_of_the_topmost_object

/-- spec 070 FR13: a pixel gets its light by the screen of the topmost object, from the origin that this says (`HTO`), wholly or not at all
or in steps (10.6.4). -/
def pixels_are_those_of_their_screen : Bool :=
  let thresholds (all : List UInt8) (width : Int) : Object := .stream [("Type", name "Halftone"), ("HalftoneType", .integer 6),
    ("Width", .integer width), ("Height", .integer 1)] ⟨all.toArray⟩
  let own (more : Dictionary := []) : Case := halves ([("HT", .reference 5 0)] ++ more) [thresholds [50, 200] 2]
  let all (case : Case) (places : List Int) (steps : Nat) (gray : Rat) : Option (List (List Nat)) := do
    let sheet ← sheet? case (press .gray)
    places.mapM fun x => (sheet.pixel [Except.ok] (.one (.thresholds [(1, 1, [255])] 255) none) 72 x 50 [gray] steps).toOption
  -- A half of the light is 127.5, so the columns with 50 are white and those with 200 black; the device's own screen needs all of it.
  all (own) [60, 61, 62, 63, 10, 11] 1 (1 / 2) == some [[1], [0], [1], [0], [0], [0]]
    && all (own [("HTO", integers [1, 0])]) [60, 61, 62, 63] 1 (1 / 2) == some [[0], [1], [0], [1]]
    -- In four steps a gray of 5/8 is between the second and the third, a half of the way.
    && all (own) [60, 61] 4 (5 / 8) == some [[3], [2]] && all (own) [60, 61] 4 1 == some [[4], [4]]

#guard pixels_are_those_of_their_screen

/-- spec 070 FR13: an object is opaque only if nothing in it lets anything through (11.7.5.2): an image without a mask of its own, a pattern
whose cell has only such objects, and for an ink only if it doesn't leave that as it is. -/
def objects_are_opaque_as_a_whole : Bool :=
  let topmost (own : Case) (component : Nat := 0) : Option Bool := do
    let sheet ← sheet? own press
    let one ← (← (Page.topmost? sheet ⟨50, 50⟩ { space := .cmyk } true sheet.layers).toOption)
    return one.isOpaque component
  let image (more : Dictionary) : Object := .stream ([("Type", name "XObject"), ("Subtype", name "Image"), ("Width", .integer 1),
    ("Height", .integer 1), ("ColorSpace", name "DeviceGray"), ("BitsPerComponent", .integer 8)] ++ more) ⟨#[128]⟩
  let shown (more : Dictionary) : Case := { draws := "100 0 0 100 0 0 cm /X Do", resources := [("XObject", .dictionary [("X", .reference 5 0)])]
                                            others := [image more, image []] }
  let pattern (draws : String) : Case := {
    draws := "/Pattern cs /P scn 0 0 100 100 re f", resources := [("Pattern", .dictionary [("P", .reference 5 0)])]
    others := [.stream [("PatternType", .integer 1), ("PaintType", .integer 1), ("TilingType", .integer 1), ("BBox", integers [0, 0, 100, 100]),
      ("XStep", .integer 100), ("YStep", .integer 100), ("Resources", .dictionary [("ExtGState", .dictionary [("H", .dictionary [("ca",
        .real (1 / 2))])])])] draws.toUTF8] }
  let overprints (mode : Int) : Case := halves [("op", .boolean true), ("OPM", .integer mode)] [] "/G gs 0.5 0 0 0 k 0 0 100 100 re f"
  topmost (shown []) == some true && topmost (shown [("SMask", .reference 6 0)]) == some false
    && topmost (pattern "0 g 0 0 100 100 re f") == some true && topmost (pattern "/H gs 0 g 0 0 100 100 re f") == some false
    -- With `OPM` 1 a component that is 0 is left as it is (8.6.7).
    && [0, 1].map (topmost (overprints 1) ·) == [some true, some false] && [0, 1].map (topmost (overprints 0) ·) == [some true, some true]

#guard objects_are_opaque_as_a_whole

/-- spec 070 FR13: whether a page has anything transparent (annex Q): `SMaskInData` says something of an image only where its data are of
JPEG 2000 (table 87). -/
def masks_in_data_are_of_jpeg_2000 : Bool :=
  let image (more : Dictionary) : Case := { draws := "/X Do", resources := [("XObject", .dictionary [("X", .reference 5 0)])]
                                            others := [.stream ([("Type", name "XObject"), ("Subtype", name "Image"), ("Width", .integer 1),
      ("Height", .integer 1), ("ColorSpace", name "DeviceGray"), ("BitsPerComponent", .integer 8), ("SMaskInData", .integer 1)] ++ more) ⟨#[0]⟩] }
  let marks : List Mark := [.part (.xobject none ((((image [("Filter", name "JPXDecode")]).others.head?).map Object.entries).getD [])) true []]
  let transparent (marks : List Mark) : Option Bool := do
    let file ← (File.read (image []).bytes).toOption
    let page ← (← file.pages.toOption).head?
    (Page.isTransparent (page.context file reading {} ⟨0, 0, 1, 1⟩) 100 reading.limits.operators marks).toOption.map (·.1)
  let own := do
    let file ← (File.read (image []).bytes).toOption
    ((← (← file.pages.toOption).head?).hasTransparency file reading []).toOption
  own == some false && transparent marks == some true

#guard masks_in_data_are_of_jpeg_2000

/-- spec 070 FR13: what is hidden makes a page not transparent (Q.2), for only what is rendered counts. -/
def hidden_content_is_not_transparent : Bool :=
  let own (isOff : Bool) : Option Bool := do
    let case : Case := { draws := "/OC /P BDC /G gs 0 g 0 0 10 10 re f EMC", others := [.dictionary [("Type", name "OCG"), ("Name", .string "a".toUTF8)]]
                         resources := [("Properties", .dictionary [("P", .reference 5 0)]), ("ExtGState", .dictionary [("G", .dictionary [("ca",
                           .real (1 / 2))])])]
                         catalog := [("OCProperties", .dictionary [("OCGs", .array [.reference 5 0]),
                           ("D", .dictionary (if isOff then [("OFF", .array [.reference 5 0])] else []))])] }
    let file ← (File.read case.bytes).toOption
    ((← (← file.pages.toOption).head?).hasTransparency file reading []).toOption
  own false == some true && own true == some false

#guard hidden_content_is_not_transparent

/-- spec 070 FR13: a single transfer function is for the components of the device's own space (10.5); an ink beside them has one only from a halftone. -/
def spot_inks_have_functions_of_their_own : Bool :=
  let press := { press with inks := ["Gold"] }
  let given (state : Dictionary) (color : String := "0.1 0.1 0.1 0.1 k") : Option (List Rat) := do
    ((← sheet? (halves state (draws := s!"/G gs {color} 50 0 50 100 re f")) press).toDevice [Except.ok] ⟨75, 50⟩ [1 / 4, 1 / 4, 1 / 4, 1 / 4, 1 / 4]).toOption
  let halftone (more : Dictionary) : Object := .dictionary ([("Type", name "Halftone"), ("HalftoneType", .integer 1), ("Frequency", .integer 10),
    ("Angle", .integer 0), ("SpotFunction", name "Round")] ++ more)
  let several : Object := .dictionary [("Type", name "Halftone"), ("HalftoneType", .integer 5), ("Gold", halftone [("TransferFunction", turned)]),
    ("Default", halftone [])]
  given [("TR", turned)] == some [3 / 4, 3 / 4, 3 / 4, 3 / 4, 1 / 4] && given [("HT", several)] == some [1 / 4, 1 / 4, 1 / 4, 1 / 4, 3 / 4]
    -- A gray is one component of four inks, and none of the others.
    && given [("TR", turned)] "0.5 g" == some [1 / 4, 1 / 4, 1 / 4, 3 / 4, 1 / 4]

#guard spot_inks_have_functions_of_their_own

/-- spec 070 FR13: a page whose group says no space has its colors mixed in that of the device, or in that of its output intent for whoever asks for that (annex P):
the page's own before that of the document. -/
def pages_follow_their_intent : Bool :=
  let intent (n : Nat) : Object := .array [.dictionary [("Type", name "OutputIntent"), ("S", name "GTS_PDFX"), ("DestOutputProfile", .reference n 0)]]
  let profile (n : Int) : Object := .stream [("N", .integer n)] ⟨#[0]⟩
  let size (page catalog : Dictionary) (followsIntents : Bool) : Option (Option Nat) := do
    (← sheet? { draws := "", page, catalog, others := [profile 4, profile 1] } screen 1 { reading with followsIntents }).space.map (some ·.size)
      <|> some none
  let group := ("Group", Object.dictionary [("S", name "Transparency"), ("CS", name "DeviceRGB")])
  size [] [("OutputIntents", intent 5)] true == some (some 4) && size [] [("OutputIntents", intent 5)] false == some none && size [] [] true == some none
    && size [("OutputIntents", intent 6)] [("OutputIntents", intent 5)] true == some (some 1)
    && size [group] [("OutputIntents", intent 5)] true == some (some 3)

#guard pages_follow_their_intent

/-- spec 070 FR14: by the scan conversion of the text itself a shape paints every pixel that it touches, be it ever so little, and a clip
leaves every pixel that it touches (10.7.4); an image is asked for at the middle of a pixel alone. A line is a shape as well, with its joins
and its round ends, and a region that only ends at the side of a pixel doesn't touch it. Of two clips that share no point none is left,
though both touch the pixel. -/
def shapes_paint_what_they_touch : Bool :=
  let colors (draws : String) (asPixels : Bool) (points : List (Rat × Rat)) : Option (List (List Rat)) := do
    let sheet ← sheet? { draws } screen 1 reading asPixels
    points.mapM fun (x, y) => (sheet.at [1, 1, 1] ⟨x, 100 - y⟩).toOption
  let own : List (Rat × Rat) := [(21 / 2, 21 / 2), (41 / 2, 21 / 2), (43 / 2, 21 / 2)]
  -- From 10.6 to 20.4: the pixels 10 to 20.
  let square := "0 g 10.6 10.6 9.8 9.8 re f"
  -- The pixels by their lower left corners.
  let touched (draws : String) (pixels : List (Rat × Rat)) :=
    (colors ("0 G 0 g " ++ draws) true (pixels.map fun (x, y) => (x + 1 / 2, y + 1 / 2))).map (·.map (· == black))
  colors square false own == some [white, white, white] && colors square true own == some [black, black, white]
    && colors "10.6 10.6 9.8 9.8 re W n 0 g 0 0 100 100 re f" true own == some [black, black, white]
    && colors "q 9.8 0 0 9.8 10.6 10.6 cm BI /W 1 /H 1 /CS /G /BPC 8 ID \x00 EI Q" true own == some [white, white, white]
    -- A square with sides of a thousandth, and one that ends where the next pixel begins.
    && touched "10.0001 10.0001 0.001 0.001 re f" [(10, 10), (11, 10)] == some [true, false]
    && touched "10 10 10 10 re f" [(9, 15), (10, 15), (19, 15), (20, 15)] == some [false, true, true, false]
    -- A line with a width of 0.2 from (10.05, 50.5) to (12.95, 50.5), and with round ends to 13.05.
    && touched "0.2 w 10.05 50.5 m 12.95 50.5 l S" [(9, 50), (10, 50), (12, 50), (13, 50), (11, 51)] == some [false, true, true, false, false]
    && touched "0.2 w 1 J 10.05 50.5 m 12.95 50.5 l S" [(9, 50), (13, 50)] == some [true, true]
    -- The disk around (13.05, 51.05) with a radius of 0.05 ends where the pixel (13, 51) begins.
    && touched "0.1 w 1 J 1 j 13.05 51.05 m 13.05 51.05 l S" [(13, 51), (12, 51), (12, 50)] == some [true, false, false]
    -- A round corner right behind a flat beginning is a slice of a disk (table 54), so nothing of it is beside that.
    && touched "4 w 1 j 13.25 53 m 14 53 l 14 57 l S" [(12, 52), (12, 54), (13, 51), (15, 51), (15, 53)] == some [false, true, true, true, true]
    && touched "4 w 13.25 53 m 14 53 l 14 57 l S" [(12, 52), (12, 54), (13, 51), (15, 51), (15, 53)] == some [false, true, true, true, true]
    && touched "10.2 10.2 0.2 0.2 re W n 10.6 10.6 0.2 0.2 re W n 0 0 100 100 re f" [(10, 10)] == some [false]
    && touched "10.2 10.2 0.5 0.5 re W n 10.6 10.6 0.2 0.2 re W n 0 0 100 100 re f" [(10, 10)] == some [true]

#guard shapes_paint_what_they_touch

/-- spec 070 FR16: the least rectangle around what a page paints (12.3.2.2), with the ends, the corners and the width of its lines, only
what the clip leaves, and nothing for what is hidden. -/
def contents_have_a_box : Bool :=
  let box (draws : String) (more : Case := { draws }) : Option (Option Rectangle) := do
    let file ← (File.read ({ more with draws } : Case).bytes).toOption
    ((← (← file.pages.toOption).head?).contentBox? file reading).toOption
  let line (before : String) := box (before ++ " 4 w 20 50 m 60 50 l S")
  let corner (before : String) := box (before ++ " 10 w 20 20 m 50 20 l 50 50 l S")
  let hidden : Case := { draws := "", resources := [("Properties", .dictionary [("P", .reference 5 0)])]
                         catalog := [("OCProperties", .dictionary [("OCGs", .array [.reference 5 0]),
                           ("D", .dictionary [("OFF", .array [.reference 5 0])])])]
                         others := [.dictionary [("Type", name "OCG"), ("Name", .string "a".toUTF8)]] }
  box "0 g 10 20 30 40 re f" == some (some ⟨10, 20, 40, 60⟩) && line "0 J" == some (some ⟨20, 48, 60, 52⟩)
    && line "1 J" == some (some ⟨18, 48, 62, 52⟩) && line "2 J" == some (some ⟨18, 48, 62, 52⟩)
    -- A round corner reaches up to its arc alone, and not as far as the whole disk would.
    && box "4 w 1 j 13 53 m 14 53 l 14 57 l S" == some (some ⟨12, 51, 16, 57⟩)
    && corner "0 j" == some (some ⟨20, 15, 55, 50⟩) && corner "1 j" == some (some ⟨20, 15, 55, 50⟩) && corner "2 j" == some (some ⟨20, 15, 55, 50⟩)
    -- A corner of 45 degrees up and down: the miter goes `√2` times half the width above it.
    && (box "10 w 10 10 m 40 40 l 70 10 l S").map (·.any fun r => (r.top - 40) * (r.top - 40) < 51 && 49 < (r.top - 40) * (r.top - 40)) == some true
    && box "20 20 20 20 re W n 0 g 0 0 100 100 re f" == some (some ⟨20, 20, 40, 40⟩)
    && box "20 20 20 20 re W n 0 g 60 60 10 10 re f" == some none && box "" == some none
    && box "0 g 10 10 10 10 re f /OC /P BDC 0 0 100 100 re f EMC" hidden == some (some ⟨10, 10, 20, 20⟩)
    -- A dash without a length has both of its ends, which lie along the line.
    && box "2 J [0 100] 0 d 10 w 20 50 m 60 50 l S" == some (some ⟨15, 45, 25, 55⟩)

#guard contents_have_a_box

/-! ## Files for some people (7.6.5) -/

/-- spec 070 FR8: whether the metadata are encrypted is said by the filter of all streams, and is part of the keys that the document has,
but not of one that a stream names for itself (tables 23 and 27; 7.6.5.3). -/
def keys_of_public_keys_know_the_metadata : Bool :=
  let filter (more : Dictionary) : Object := .dictionary ([("Type", name "CryptFilter"), ("CFM", name "AESV2"), ("Length", .integer 16),
    ("Recipients", .array [.string "one".toUTF8])] ++ more)
  let security (whole : Bool) : Option Security := (Security.of? { version := ⟨2, 0⟩ } [("Encrypt", .dictionary [("Filter", name "Adobe.PubSec"),
      ("SubFilter", name "adbe.pkcs7.s5"), ("V", .integer 4), ("StmF", name "A"), ("StrF", name "B"), ("CF", .dictionary [
        ("A", filter [("EncryptMetadata", .boolean whole)]), ("B", filter []), ("C", filter [("EncryptMetadata", .boolean whole)])])])] none
    (some fun _ => some ("0123456789012345678901234".toUTF8.extract 0 24))).toOption.join
  let key (whole : Bool) (label : String) : Option ByteArray := (security whole).bind fun own => own.keys.lookup label
  (security true).map (·.handler.encryptsMetadata) == some true && (security false).map (·.handler.encryptsMetadata) == some false
    && key true "A" != key false "A" && key true "B" != key false "B" && key true "C" == key false "C" && (key true "C").isSome
    && key false "A" == key false "B" && key true "A" == key true "C"

#guard keys_of_public_keys_know_the_metadata

/-- spec 070 FR13: `Device.brightness` resolves special spaces and CIE alternates of `ICCBased` profiles without a profile reader (8.6.5.5, 11.5.3). -/
def brightness_resolves_special_and_icc_alternates : Bool :=
  let white : Xyz := ⟨1, 1, 1⟩
  let black : Xyz := ⟨0, 0, 0⟩
  let calRgb : ColorSpace := .calRgb white black (1, 1, 1) (⟨1, 0, 0⟩, ⟨0, 1, 0⟩, ⟨0, 0, 1⟩)
  let lab : ColorSpace := .lab white black (-100, 100) (-100, 100)
  let rgbHeader : ByteArray := ⟨(List.replicate 16 (0 : UInt8) ++ "RGB ".toUTF8.toList).toArray⟩
  let iccCalRgb : ColorSpace := .icc rgbHeader calRgb [(0, 1), (0, 1), (0, 1)]
  let iccLab : ColorSpace := .icc rgbHeader lab [(0, 100), (-100, 100), (-100, 100)]
  let indexed : ColorSpace := .indexed .rgb 1 ⟨#[255, 255, 255, 0, 0, 0]⟩
  (screen.brightness iccCalRgb [0, 1, 0]).toOption == some 1
    && (screen.brightness iccLab [50, 0, 0]).toOption == some ((35937 : Rat) / 195112)
    && (screen.brightness indexed [0]).toOption == some 1
    && (screen.brightness indexed [1]).toOption == some 0

#guard brightness_resolves_special_and_icc_alternates

/-- spec 070 FR13: `ColorSpace.resolved` for `Indexed` rounds half-up and clamps indices to `0 .. hival` (8.6.6.3). -/
def indexed_resolved_rounds_and_clamps : Bool :=
  let table : ByteArray := ⟨#[255, 0, 0, 0, 255, 0, 0, 0, 255]⟩
  let space : ColorSpace := .indexed .rgb 2 table
  let atIndex (x : Rat) := (space.resolved [x]).toOption.map (·.2)
  atIndex (8 / 5) == some [0, 0, 1]
    && atIndex (3 / 2) == some [0, 0, 1]
    && atIndex 5 == some [0, 0, 1]
    && atIndex (-2) == some [1, 0, 0]

#guard indexed_resolved_rounds_and_clamps

/-- spec 070 FR13: annex N has two ways to say whose halftone and transfer function count at a point. By the topmost object (N.2) one that
lets anything through leaves both to the page. By the object (N.3) it counts, unless nothing of it is there: where its opacity is 0, and no
knockout group has it, or where a soft mask takes its shape away. Where objects overprint each ink has the topmost one that marks it, and an
ink that nobody marks has that of the topmost object. -/
def objects_say_how_they_are_made : Bool :=
  let state (flatness : Int) (more : Dictionary := []) : Object := .dictionary ([("FL", .integer flatness)] ++ more)
  let clear : Object := state 3 [("ca", .integer 0)]
  let group (more : Dictionary) (draws : String) : Object := .stream [("Type", name "XObject"), ("Subtype", name "Form"),
    ("BBox", integers [0, 0, 100, 100]), ("Resources", .dictionary [("ExtGState", .dictionary [("C", clear)])]),
    ("Group", .dictionary ([("S", name "Transparency")] ++ more))] draws.toUTF8
  let states : Dictionary := [("A", state 1), ("B", state 2 [("ca", .real (1 / 2))]), ("C", clear),
    ("D", state 4 [("SMask", .dictionary [("S", name "Alpha"), ("G", .reference 5 0)]), ("AIS", .boolean true)]),
    ("O", state 5 [("op", .boolean true), ("OPM", .integer 1)])]
  let page (draws : String) : Case := {
    draws, resources := [("ExtGState", .dictionary states), ("XObject", .dictionary [("K", .reference 6 0), ("N", .reference 7 0)])]
    others := [group [] "0 0 50 100 re f", group [("K", .boolean true)] "/C gs 0 g 0 0 100 100 re f",
      group [] "/C gs 0 g 0 0 100 100 re f"] }
  -- Which object it is is told by its flatness, which changes nothing of it.
  let whose (draws : String) (approach : Page.Approach) (x : Rat) (component : Nat) : Option (Option Rat) := do
    let sheet ← sheet? (page draws) press
    return (← (sheet.workerAt? approach ⟨x, 50⟩ component).toOption).map (·.look.flatness)
  let both (draws : String) (x : Rat := 50) (component : Nat := 0) : List (Option (Option Rat)) :=
    [whose draws .topmost x component, whose draws .byObject x component]
  let on (more : String) : String := "/A gs 1 0 0 0 k 0 0 100 100 re f " ++ more
  let black (state : String) : String := on s!"/{state} gs 0 g 0 0 100 100 re f"
  let magenta := "/O gs 0 1 0 0 k 0 0 100 100 re f"
  both (on "") == [some (some 1), some (some 1)] && both "" == [some none, some none]
    && both (black "B") == [some none, some (some 2)] && both (black "C") == [some none, some (some 1)]
    && both (on "/K Do") == [some none, some (some 3)] && both (on "/N Do") == [some none, some (some 1)]
    && both (black "D") 25 == [some none, some (some 4)] && both (black "D") 75 == [some none, some (some 1)]
    -- Cyan is the first ink and magenta the second, and the fourth is of none of the two objects.
    && [0, 1, 3].map (both (on magenta) 50 ·) == [[some none, some (some 1)], [some (some 5), some (some 5)], [some none, some (some 1)]]
    && both magenta 50 3 == [some none, some (some 5)]

#guard objects_say_how_they_are_made

end Pdf.DeviceTest
