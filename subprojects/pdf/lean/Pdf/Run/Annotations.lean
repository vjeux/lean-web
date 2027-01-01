import Pdf.Interactive.Comment
import Pdf.Interactive.Document
import Pdf.Interactive.Model
import Pdf.Run.Files

/-!
# What lies on a page, and what a viewer has for it (spec 070 FR16)

The annotations of a page with what each says, its window and its icon, and the comments with their answers. What a redaction takes out of a
page is said by its regions and by the images in which they are; writing the document without it is for whoever does that.
-/

namespace Pdf.Run.OnPages

open Protocol (Json)
open Raster (Point Transform)

def ofColor (color : Color) : Json := .arr [.str color.space.family, numbers color.values]

def ofPoints (points : List Point) : Json := numbers (points.flatMap fun p => [p.x, p.y])

def ofTransform (m : Transform) : Json := numbers [m.a, m.b, m.c, m.d, m.e, m.f]

/-! ## Windows, icons and captions -/

/-- When it was changed last: a date, or the text that stands there. -/
def ofModified : Date ⊕ String → Json
  | .inl date => ofDate date
  | .inr text => .str text

def ofWindow (window : Annotation.Window) : Json :=
  .obj [("area", orNull ofRectangle window.area), ("title", .str window.title), ("text", .str window.text), ("rich", orNull .str window.rich),
    ("changed", orNull .str window.changed), ("color", orNull ofColor window.color),
    ("open", .bool window.isOpen)]

def ofHighlight : Highlight → Json
  | .nothing => .str "nothing"
  | .inverted isBorderOnly => .str (if isBorderOnly then "border" else "all")
  | .pushed hasDown => .str (if hasDown then "its own" else "pushed")

/-- What is put in the place of something that is taken out. -/
def ofOverlay : Annotation.Overlay → Json
  | .form _ matrix => .obj [("form", ofTransform matrix)]
  | .plain color text => .obj [("color", orNull ofColor color), ("text", orNull (fun (_, text, quadding, isRepeated) =>
      .arr [.str text, .num quadding, .bool isRepeated]) text)]

/-- An annotation in the order in which a key goes from one to the next (12.5.1). -/
def ofAnnotation (place : Place) (all : List Annotation) (one : Annotation) : Json :=
  let appearance := one.appearance? place .normal
  -- Where its appearance is on the page (12.5.5).
  let lies := appearance.bind fun (form, _) => do
    let get := Gen.FormXObject.get place form
    Annotation.appearanceMatrix? (← (get Gen.FormXObject.Matrix).bind place.matrix?)
      (← (get Gen.FormXObject.BBox).bind place.rectangle?) one.area
  let file := one.attachment? place
  let whole : List (String × Json) := [("type", .str one.type), ("known", .bool one.isKnown), ("markup", .bool one.isMarkup),
    ("area", ofRectangle one.area), ("contents", .str (one.contents place)), ("author", .str (one.author place)),
    ("intent", .str (one.intent place)),
    ("modified", orNull ofModified (one.modified place)), ("state", .str (Annotation.stateFor place all one "" "Review")),
    ("answers", .bool (one.answers? place).isSome), ("group", .num (Annotation.groupOf place all one).length),
    ("number", ofIdentifier one.identifier),
    ("appearance", orNull ofTransform lies), ("window", orNull ofWindow (one.window? place all)), ("icon", orNull .str (one.icon? place)),
    ("external", orNull (fun (type, _) => .str type) (one.externalData? place)),
    ("rich", orStop (orNull fun (text, style) => .arr [.str text, .str style]) (one.richText? place limits)),
    ("about", ofIdentifier ((one.externalData? place).bind fun (_, data) => Model.commentedMeasurement? place data)),
    ("title", if one.type == "Screen" then orNull .str (one.title? place) else .null)]
  let link : List (String × Json) := if ["Link", "Widget"].contains one.type then [("pressed", ofHighlight (highlightOf place one))] else []
  let attached : List (String × Json) := match file with
    | some file => [("file", ofFile place file), ("fileText", .str (one.fileText place file))]
    | none => []
  -- The caption of a line, for a text as wide as a tenth of the annotation and 10 units high.
  let caption : List (String × Json) := if one.type == "Line" then
    [("caption", orNull ofTransform (one.captionPlace? place (one.area.width / 10) 10))] else []
  let (way, area) := one.measured place
  let measured : List (String × Json) := (way.map fun way => ("way", Json.str way)).toList ++ (area.map fun area => ("inside", Json.str area)).toList
  let redaction : List (String × Json) := if one.type == "Redact" then
    [("takes", .arr ((one.redacted place reading.profile).map ofPoints)), ("puts", ofOverlay (one.overlay place))] else []
  .obj (whole ++ link ++ attached ++ caption ++ measured ++ redaction)

/-- A comment with its answers, by the numbers of their places among the annotations of the page. -/
def ofComment (all : List Annotation) : Annotation.Comment → Json
  | .mk annotation answers => .arr (orNull (fun (i : Nat) => .num i) (all.findIdx? fun one => one.identifier == annotation.identifier
      && one.entries == annotation.entries) :: ofComments all answers)
where
  ofComments (all : List Annotation) : List Annotation.Comment → List Json
    | [] => []
    | one :: rest => ofComment all one :: ofComments all rest

def annotations (file : File) (page : Page) : Json :=
  let place := page.place file
  let all := page.annotations file
  orStop id do
    let ordered ← page.annotationsInTabOrder file reading.profile limits
    return .obj [("all", .arr (ordered.map (ofAnnotation place all))),
      ("comments", .arr ((Annotation.threads place all).map (ofComment all)))]

/-! ## What the pointer does (12.6.3) -/

/-- What makes actions happen while a pointer moves over the annotations of a page: `[x, y]` in hundredths of a point, `down` and `up`. -/
def pointed (file : File) (page : Page) (events : List Json) : Except String Json := do
  let place := page.place file
  let all := page.annotations file
  let context := page.context file reading {} ⟨0, 0, 0, 0⟩
  -- What is hidden is not there for the pointer either (table 167).
  let isThere (one : Annotation) (p : Point) : Bool :=
    let isOn := (Machine.isVisible context (place.find? one.entries "OC")).toOption.getD false
    one.isHit place p reading.profile && one.isShown place false (one.appearance? place .normal).isSome isOn reading.profile
  let topmost (p : Point) : Option Nat := (all.mapIdx fun i one => (i, one)).reverse.findSome? fun (i, one) =>
    if isThere one p then some i else none
  let (_, said) ← events.foldlM (init := (({} : Action.Pointer), ([] : List Json))) fun (pointer, said) event => do
    let own : Action.PointerEvent ← match event with
      | .str "down" => pure .presses
      | .str "up" => pure .releases
      | .arr [.num x, .num y] => pure (.moves (topmost ⟨(x : Rat) / 100, (y : Rat) / 100⟩))
      | _ => throw "`pointer` has `[x, y]`, `down` and `up`"
    let (next, triggers) := pointer.after own
    return (next, .arr (triggers.map fun (i, trigger) => .arr [.num i, .str trigger.key,
      .bool ((all[i]?).any fun one => (Action.triggered? place one.entries trigger).isSome)]) :: said)
  return .arr said.reverse

/-! ## Images under what is taken out (12.5.6.23) -/

/-- The images that a page paints, each with the way from its square to the page. -/
def imagesIn : List Mark → List (Image × Transform)
  | [] => []
  | .object (.image image matrix) .. :: rest => (image, matrix) :: imagesIn rest
  | .object .. :: rest => imagesIn rest
  | .group _ _ _ marks _ :: rest => imagesIn marks ++ imagesIn rest
  | .part _ _ marks :: rest => imagesIn marks ++ imagesIn rest

/-- What the redactions of a page do to its images: of each how many of its bytes are others then. -/
def redactions (file : File) (page : Page) : Json := orStop id do
  let place := page.place file
  let regions := ((page.annotations file).filter (·.type == "Redact")).flatMap (·.redacted place reading.profile)
  if regions.isEmpty then return .null
  let some box := page.shownBox? file | throw (.wrong ⟨0, .node⟩)
  let (_, _, marks, _) ← page.marks file { reading with program := (Program.forText · (cutsMaps := true)) } {} box
  let touched := (imagesIn marks).filter fun (_, matrix) =>
    Annotation.touches regions ([⟨0, 0⟩, ⟨1, 0⟩, ⟨1, 1⟩, ⟨0, 1⟩].map matrix.apply)
  return .arr (touched.map fun (image, matrix) =>
    let after := Annotation.withoutRegions image matrix regions
    .num ((List.range image.samples.data.size).filter fun i => image.samples.data[i]? != after.samples.data[i]?).length)

end Pdf.Run.OnPages
