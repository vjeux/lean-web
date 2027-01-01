import Pdf.Graphics.Cutting
import Pdf.Interactive.Form
import Pdf.Interactive.Measure

/-!
# Comments, windows of their own, and what is taken out of a document (ISO 32000-2, 12.5.6)

Many annotations are there to say something about a page (12.5.6.2: 0x59beaae5; table 166, 0x0857fe1c). They have a text and somebody who
wrote it, others can answer them, and a small window shows this.

Told to whoever writes files: tables 172, 173, 182 and 184: 0x02c4e8c7, 0xb8be8b62, 0xd1dd0d07; 12.5.6.24, 0x8d3cae3b.
-/

namespace Pdf

open Raster (Point Transform)

namespace Annotation

def value? (annotation : Annotation) (place : Place) (key : String) : Option Object := (place.find? annotation.entries key).map place.follow

/-- What an annotation says. A text with a style of its own is in `RC` (`richText?`). -/
def contents (annotation : Annotation) (place : Place) : String := (textOf? (annotation.value? place "Contents")).getD ""
/-- Who wrote it (table 172, 0x5af951ab), which only a markup annotation says: `T` of others is the name of a field, a title, or nothing. -/
def author (annotation : Annotation) (place : Place) : String :=
  if annotation.isMarkup then (textOf? (Gen.MarkupAnnotation.get place annotation.entries Gen.MarkupAnnotation.T)).getD "" else ""

/-- When it was changed last: a date, or any other text, which is shown as it is (table 166, 0x841b8fcd). -/
def modified (annotation : Annotation) (place : Place) : Option (Date ⊕ String) := (textOf? (annotation.value? place "M")).map fun text =>
  match date? text with
  | some date => .inl date
  | none => .inr text

/-! ## Answers and groups -/

/-- The annotation that this one is about, and whether it is an answer to it, as it is where nothing else is said, or a part of the same
thing (table 172: 0x54505363, 0x5af6fc4c, 0xccbd0023, 0xeb5b95ec, 0x5564b103). -/
def answers? (annotation : Annotation) (place : Place) : Option ((Nat × Nat) × Bool) := do
  let to' ← (place.find? annotation.entries "IRT").bind place.identifier?
  return (to', nameIn (annotation.value? place "RT") "R" == "Group")

/-- Comments with their answers, as they are to be shown together (0xeb5b95ec). -/
inductive Comment where
  | mk (annotation : Annotation) (answers : List Comment)

def Comment.answers : Comment → List Comment | .mk _ answers => answers

theorem fewer_without {all : List Annotation} {one : Annotation} (isThere : one ∈ all) :
    (all.filter fun other => decide (other.identifier ≠ one.identifier)).length < all.length :=
  List.length_filter_lt_length_iff_exists.mpr ⟨one, isThere, by simp⟩

/-- An annotation with its answers, each with its own (12.5.6.3, 0xd2201754). `left` has the annotations that are in none of those around
it, so one that answers itself in a circle is there once. -/
def withAnswers (place : Place) (left : List Annotation) (one : Annotation) : Comment :=
  let isAnswer (other : Annotation) : Bool := one.identifier.isSome && answers? other place == one.identifier.map (·, false)
  .mk one ((left.filter isAnswer).attach.map fun other =>
    withAnswers place (left.filter fun item => decide (item.identifier ≠ other.1.identifier)) other.1)
termination_by left.length
decreasing_by exact fewer_without (List.mem_filter.mp other.2).1

mutual

/-- The annotations that are in a comment, by their numbers. -/
def Comment.identifiers : Comment → List (Option (Nat × Nat))
  | .mk annotation answers => annotation.identifier :: Comment.identifiersOf answers

def Comment.identifiersOf : List Comment → List (Option (Nat × Nat))
  | [] => []
  | one :: rest => one.identifiers ++ Comment.identifiersOf rest

end

/-- The comments of a page, each with its answers. One that answers an annotation which isn't there stands by itself, and where some only
answer each other in a circle the first of them begins it. What is one group with another annotation is shown with that (`groupOf`). -/
def threads (place : Place) (all : List Annotation) : List Comment :=
  let thread (one : Annotation) : Comment := withAnswers place (all.filter fun other => decide (other.identifier ≠ one.identifier)) one
  let isFirst (one : Annotation) : Bool := (answers? one place).all fun (identifier, _) => !all.any (·.identifier = some identifier)
  let (first, others) := (all.filter (·.isMarkup)).partition isFirst
  let own := first.map thread
  let inCircles := (others.filter fun one => (answers? one place).any (!·.2)).foldl (init := (([] : List Comment), Comment.identifiersOf own))
    fun (done, shown) one =>
      if shown.contains one.identifier then (done, shown) else let own := thread one; (own :: done, own.identifiers ++ shown)
  own ++ inCircles.1.reverse

/-- The annotations that are one group with this one, its first one in front (12.5.6.2: 0x0c33dcca, 0x6b78f453): what a user does to one of
them is done to all. -/
def groupOf (place : Place) (all : List Annotation) (annotation : Annotation) : List Annotation :=
  let first := match answers? annotation place with
    | some (identifier, true) => (all.find? (·.identifier = some identifier)).getD annotation
    | _ => annotation
  first :: all.filter fun one => first.identifier.isSome && answers? one place == first.identifier.map (·, true)

/-- An entry that is the same for a whole group: that of its first annotation (12.5.6.2, 0xad0e0714). -/
def ofGroup? (place : Place) (all : List Annotation) (annotation : Annotation) (key : String) : Option Object :=
  let isShared := ["Contents", "RC", "DS", "M", "C", "T", "Popup", "CreationDate", "Subj", "Open"].contains key
  let first := (groupOf place all annotation).head?.getD annotation
  (if isShared then first else annotation).value? place key

/-! ## States (12.5.6.3, 0x1285c5bd; table 174) -/

/-- What a user has said last about an annotation in a model, `Marked` or `Review`: that is in annotations of the type `Text` which are
answers to it (0x2609d5e1, 0x36f1bc26, 0x4610f4ad, 0x3049c4cb; table 175, 0xf2878d3e). -/
def stateFor (place : Place) (all : List Annotation) (annotation : Annotation) (user model : String) : String :=
  let default := if model == "Marked" then "Unmarked" else "None"
  let ofUser := all.filter fun one => one.type == "Text" && author one place == user && decide (one.identifier ≠ annotation.identifier)
  (said (withAnswers place ofUser annotation).answers).getLast?.getD default
where
  said : List Comment → List String
    | [] => []
    | .mk one answers :: rest =>
      let own := if (textOf? (one.value? place "StateModel")) == some model then (textOf? (one.value? place "State")).toList else []
      own ++ said answers ++ said rest

/-- spec 070 FR16: the states of table 174 are those of two models. -/
theorem states_are_those_of_the_table : Gen.annotationStates.all (fun one => one.model == "Marked" || one.model == "Review") = true :=
  by decide +kernel

/-! ## Windows and icons -/

/-- What a window for an annotation shows (12.5.6.2, 0x051b906e; 12.5.6.4, 0x9d20f369; 12.5.6.7 to 12.5.6.13: 0xafaf029e, 0xac6d43bc): its
place, its title, its text, when it was changed last, its color, and whether it is open at first (tables 175 and 186: 0xd6446055, 0xbdc9522f). -/
structure Window where
  area : Option Rectangle
  title : String
  text : String
  /-- `RC`, as it is in the file (`richText?`). -/
  rich : Option String
  /-- `M`, a date where it is written like one, and otherwise any text (table 166). -/
  changed : Option String
  color : Option Color
  isOpen : Bool

/-- The window of an annotation: that of its `Popup`, whose parent says what is in it (12.5.6.14, 0x92ca65b0; table 186: 0xe3296eb9,
0x2c27ce88) and what stands above it (table 172, 0x9a32a00b). A free text and a watermark have none (12.5.6.6, 0x3833824f; 12.5.6.22,
0x35e51124), nor have links, fields and what plays. -/
def window? (annotation : Annotation) (place : Place) (all : List Annotation) (limits : Limits := {}) : Option Window :=
  if !annotation.isMarkup || ["FreeText", "Sound", "Projection"].contains annotation.type then none
  else
    let popup := (((place.find? annotation.entries "Popup").map place.follow).map Object.entries).getD []
    let of (key : String) := ofGroup? place all annotation key
    some {
      area := (place.find? popup "Rect").bind place.rectangle?, title := (textOf? (of "T")).getD ""
      text := (textOf? (of "Contents")).getD "", rich := (Action.longText? place (of "RC") limits).toOption.join, changed := textOf? (of "M")
      color := color? place (of "C"), isOpen := flagOf ((place.find? popup "Open").map place.follow)
          || flagOf (annotation.value? place "Open") }

/-- The names of icons that a viewer has to know for some types (tables 175, 184, 187 and 188: 0x3b13692d, 0x3749f2f5, 0xd1dd0d07,
0xb745ff9e), the first of them for one that has no name. How they look is the viewer's. -/
def iconNames : String → List String
  | "Text" => named Gen.TextAnnotation.Name
  | "Stamp" => named Gen.StampAnnotation.Name
  | "FileAttachment" => named Gen.FileAttachmentAnnotation.Name
  -- The other name of table 188 is in a sentence.
  | "Sound" => named Gen.SoundAnnotation.Name ++ ["Mic"]
  | _ => []
where
  /-- What an entry is without any, and then the other values that its table has. -/
  named (entry : Entry) : List String :=
    let default := match entry.default with | some (.value (.name name)) => [name] | _ => []
    default ++ (entry.values.filterMap fun one => match one.object with | .name name => some name | _ => none).filter (!default.contains ·)

/-- The icon of an annotation. A caret has a sign for a new paragraph or none (table 183: 0x1dd599f6, 0x71649e5f, 0xca50b052). -/
def icon? (annotation : Annotation) (place : Place) : Option String :=
  if annotation.type == "Caret" then if nameIn (annotation.value? place "Sy") == "P" then some "¶" else none
  else (iconNames annotation.type).head?.map fun first => nameIn (annotation.value? place "Name") first

/-- What an annotation is meant as: its `IT`, or its type (tables 172, 178, 181 and 184: 0xb8be8b62, 0x6a8fc38b, 0xb56f407a, 0xa0599685). -/
def intent (annotation : Annotation) (place : Place) : String := nameIn (annotation.value? place "IT") annotation.type

/-- What is said beside a file (12.5.6.15: 0x4965577c, 0x235ce63c): the annotation's own text comes before that of the file. -/
def fileText (annotation : Annotation) (place : Place) (file : FileSpecification) : String :=
  match textOf? (annotation.value? place "Contents") with
  | some text => text
  | none => (textOf? (Gen.FileSpecification.get place file.entries Gen.FileSpecification.Desc)).getD ""

/-- What belongs to an annotation from elsewhere, such as a view of a model (table 173: 0xd3881da2, 0xdb07a3b0; 12.5.6.24, 0xd2ceb071). The
measure of a line or a polygon is `measure?`. -/
def externalData? (annotation : Annotation) (place : Place) : Option (String × Dictionary) := match annotation.value? place "ExData" with
  | some (.dictionary entries) => some (nameIn ((place.find? entries "Subtype").map place.follow), entries)
  | _ => none

/-- The measure of a line or a polygon, by which it says how long it is or how much it has inside (tables 178 and 181: 0xb71e11d5,
0x065a2a19). Its coordinates begin at the corner below on the left of the annotation, where it says no other origin. -/
def measure? (annotation : Annotation) (place : Place) : Option Measure := do
  guard (["Line", "Polygon", "PolyLine"].contains annotation.type)
  let entries := (← annotation.value? place "Measure").entries
  guard (!isOfEarth place entries)
  return Measure.read place entries { start := ⟨annotation.area.left, annotation.area.bottom⟩, toRight := true, toTop := true }

/-- What a line or a polygon says of itself by its measure: the length of its way, and for a polygon the area inside. -/
def measured (annotation : Annotation) (place : Place) : Option String × Option String :=
  match annotation.measure? place with
  | none => (none, none)
  | some measure =>
    let points := pointsOf (((place.find? annotation.entries (if annotation.type == "Line" then "L" else "Vertices")).bind
      (Function.numbers? place)).getD [])
    let isPolygon := annotation.type == "Polygon"
    ((measure.length? (if isPolygon then points ++ points.take 1 else points)).map (NumberFormat.text measure.distance),
      if isPolygon then (measure.areaOf? points).map (NumberFormat.text measure.area) else none)

/-! ## Where a link is (table 176: 0x5639097b, 0x9743b186) -/

/-- Whether a click at a point of the page is one on an annotation: in one of its quadrilaterals, or in its rectangle where it has none that
are inside of that. Chromium's viewer takes the whole rectangle for every link. -/
def isHit (annotation : Annotation) (place : Place) (p : Point) (profile : Profile) : Bool :=
  let quads := quadrilaterals profile (((place.find? annotation.entries "QuadPoints").bind (Function.numbers? place)).getD [])
  if annotation.type == "Link" && profile != .chromium && !quads.isEmpty && quads.all (·.all annotation.area.has) then quads.any fun quad =>
    Raster.inside .nonzero ((polyline quad {} true).flatten 0) p
  else annotation.area.has p

/-- What a click on a link does: its action, or a destination as an action of its own (table 176, 0xb30cd2b9). Sounds and movies are played
(12.5.6.16: 0x7f629434, 0x8a44e90d; 12.5.6.17, 0xde35ed3f; tables 188 and 189: 0xda7cbccd, 0xca9719a0, 0xcb2609de, 0x4ab03cda,
0x72a2a577). -/
def activation? (annotation : Annotation) (place : Place) (limits : Limits := {}) : Except Stop (Option Action) :=
  match annotation.type, place.find? annotation.entries "A", place.find? annotation.entries "Dest" with
  | "Sound", _, _ => .ok ((place.find? annotation.entries "Sound").map fun sound => .sound sound 1 false false false)
  | "Movie", own, _ => match own.map place.follow, annotation.identifier with
    | some (.boolean false), _ | _, none => .ok none
    | own, some identifier => .ok (some (.movie (.inl identifier) .play ((own.map Object.entries).getD [])))
  | _, some action, _ => (Action.read place (place.follow action).entries limits).map some
  | "Link", none, some goal => .ok (some (.goTo goal false))
  | _, _, _ => .ok none

/-! ## Text that is written on a page -/

/-- What a free text has on it (table 177: 0xe5e1454a, 0x22c73db2, 0x5b0c95e8, 0x9cde7ac7, 0x3dcaf0e8): its string `DA`, where its lines
begin, and the text, in the rectangle that `RD` leaves. -/
def freeText? (annotation : Annotation) (place : Place) (limits : Limits := {}) : Except Stop
    (Option (TextAppearance × String × Rectangle)) := do
  let some (.string appearance) := annotation.value? place "DA" | return none
  let quadding := match annotation.value? place "Q" with | some (.integer n) => n.toNat | _ => 0
  return some (← TextAppearance.read appearance quadding limits, annotation.contents place, annotation.inside place)

/-- The file that an annotation is a sign for (table 187, 0x50c0ef6c). -/
def attachment? (annotation : Annotation) (place : Place) : Option FileSpecification :=
  (Gen.FileAttachmentAnnotation.get place annotation.entries Gen.FileAttachmentAnnotation.FS).bind place.fileSpecification?

/-- The title of what plays in an annotation (table 190, 0xa660d57a). -/
def title? (annotation : Annotation) (place : Place) : Option String :=
  textOf? (Gen.ScreenAnnotation.get place annotation.entries Gen.ScreenAnnotation.T)

/-- A text with a style of its own, as XHTML (table 172, `RC`, 0x76b71fda), and the style that holds where it says nothing (table 177,
0x51495324). What they mean is in the specification of XFA 3.3, and nobody reads that here: whoever shows a window has both texts
(`Window.rich`), and can show the plain one (`docs/open-points.md`). -/
def richText? (annotation : Annotation) (place : Place) (limits : Limits := {}) : Except Stop (Option (String × String)) := do
  let some text ← Action.longText? place (place.find? annotation.entries "RC") limits | return none
  return some (text, (textOf? (Gen.FreeTextAnnotation.get place annotation.entries Gen.FreeTextAnnotation.DS)).getD "")

/-- Where the caption of a line begins and in which direction it goes, for one so many units wide (table 178: 0xff54b9d9, 0x5ef4b1d5,
0x77c1957f, 0x4da20142, 0x2c401518, 0x8fea5694; Figure 81 and Figure 82): in the middle of the line or above it, moved by `CO` along the
line and across it. It goes from the left to the right, however the line was drawn. -/
def captionPlace? (annotation : Annotation) (place : Place) (width height : Rat) : Option Transform := do
  guard (flagOf (annotation.value? place "Cap"))
  let [p, q] := pointsOf (((place.find? annotation.entries "L").bind (Function.numbers? place)).getD []) | none
  let (p, q) := if q.x < p.x then (q, p) else (p, q)
  let (dx, dy) := direction p q
  let (along, across) := match (place.find? annotation.entries "CO").bind (Function.numbers? place) with
    | some [a, b] => (a, b)
    | _ => (0, 0)
  let up := (if nameIn (annotation.value? place "CP") "Inline" == "Top" then height / 4 else -height / 3) + across
  let (cx, cy) := ((p.x + q.x) / 2, (p.y + q.y) / 2)
  let back := along - width / 2
  return ⟨dx, dy, -dy, dx, cx + back * dx - up * dy, cy + back * dy + up * dx⟩

/-! ## Taking something out (12.5.6.23) -/

/-- The regions that a redaction takes out of a page: its quadrilaterals, or its rectangle (0x6f47d7b4, 0xf7c4bc47). -/
def redacted (annotation : Annotation) (place : Place) (profile : Profile) : List (List Point) :=
  match quadrilaterals profile (((place.find? annotation.entries "QuadPoints").bind (Function.numbers? place)).getD []) with
  | [] => [annotation.area.corners]
  | quads => quads

/-- Bits of some bytes, from one place up to another, all the same. -/
def withBits (isOne : Bool) (data : ByteArray) (first last : Nat) : ByteArray :=
  let bytes := (last + 7) / 8 - first / 8
  bytes.fold (init := data) fun k _ data =>
    let i := first / 8 + k
    if h : i < data.size then
      -- The bits of this byte that count, the first one of them the highest.
      let from' := if k = 0 then first % 8 else 0
      let to := min 8 (last - 8 * i)
      let mask : UInt8 := (2 ^ (8 - from') - 2 ^ (8 - to) : Nat).toUInt8
      data.set i (if isOne then data[i] ||| mask else data[i] &&& (255 - mask)) h
    else data

/-- The samples of a row that a polygon without a bend inwards has anything of, from one up to another, where each of them is a square of
the size 1. What the polygon has of the row has a point above every place between its ends. -/
def inRow (region : List Point) (y width : Nat) : Option (Nat × Nat) :=
  let inside := Cutting.clipped ⟨0, -1, -(y + 1 : Nat)⟩ (Cutting.clipped ⟨0, 1, y⟩ region)
  match (inside.map (·.x)).min?, (inside.map (·.x)).max? with
  | some least, some greatest =>
    let (first, last) := (least.floor.toNat, min width greatest.ceil.toNat)
    if Cutting.isFlat inside || last ≤ first then none else some (first, last)
  | _, _ => none

/-- An image without what some regions have of it (0x81ceba19): its samples themselves are 0 there, or all ones, whatever they have been,
and nothing hides them. `toPage` leads from the unit square to the page. An image that has no area there shows nothing, and all of it goes.
What becomes of all else is in `File.redacted`. -/
def withoutRegions (image : Image) (toPage : Transform) (regions : List (List Point)) (isOne : Bool := false) : Image :=
  let samples := image.samples
  let size := samples.components * samples.bits
  let whole : List Point := [⟨0, 0⟩, ⟨samples.width, 0⟩, ⟨samples.width, samples.height⟩, ⟨0, samples.height⟩]
  let own : List (List Point) := match Matrix.inverse? toPage with
    | none => [whole]
    | some back => (regions.flatMap Cutting.convexParts).map fun region => region.map fun p =>
      let p := back.apply p
      ⟨p.x * samples.width, (1 - p.y) * samples.height⟩
  let data := samples.height.fold (init := samples.data) fun y _ data => own.foldl (init := data) fun data region =>
    match inRow region y samples.width with
    | some (first, last) => withBits isOne data (8 * samples.rowSize * y + size * first) (8 * samples.rowSize * y + size * last)
    | none => data
  { image with samples := { samples with data } }

/-- Whether the box of a mark of the page has anything in some regions, so that it has to go or to be made anew. -/
def touches (regions : List (List Point)) (corners : List Point) : Bool := match Rectangle.around corners with
  | none => false
  | some box => regions.any fun region => match Rectangle.around region with
    | some own => let both := own.intersection box; both.left < both.right && both.bottom < both.top
    | none => false

/-- What is put in the place of what was taken out (table 195: 0xc6c9f3ef, 0x9c5fcefd, 0xeab956e1, 0x71841855, 0xc9421f38): a form with its
origin at the corner below on the left, or a color and a text, once or as often as it fits. -/
inductive Overlay where
  | form (form : Object) (matrix : Transform)
  | plain (color : Option Color) (text : Option (ByteArray × String × Nat × Bool))

def overlay (annotation : Annotation) (place : Place) : Overlay :=
  match place.find? annotation.entries "RO" with
  | some form => .form form (Matrix.translation annotation.area.left annotation.area.bottom)
  | none =>
    let text := match textOf? (annotation.value? place "OverlayText"), annotation.value? place "DA" with
      | some text, some (.string appearance) =>
        some (appearance, text, (match annotation.value? place "Q" with | some (.integer n) => n.toNat | _ => 0),
            flagOf (annotation.value? place "Repeat"))
      | _, _ => none
    .plain (color? place (place.find? annotation.entries "IC")) text

end Annotation

end Pdf
