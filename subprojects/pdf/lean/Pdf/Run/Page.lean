import Pdf.Adobe.Collections
import Pdf.Adobe.Names
import Pdf.Compatibility
import Pdf.Graphics.Picture
import Pdf.Graphics.Program
import Pdf.Graphics.Screen
import Pdf.Interactive.Document
import Pdf.Run.Words

/-!
# The pages of a document as `lean-web-pdf` shows them (spec 070 FR12 to FR14, FR16)

`{"page": {"file": "<path>", "index": 0}}` asks for a page: its box, each glyph with where it stands, its marked content, whether anything
on it is transparent (annex Q), and its pixels on an sRGB screen. `"resolution"` says how many pixels an inch has, `"password"` opens the
file, `"occasion"` is `view`, `print` or `export`, and `"middles"` asks for shapes that paint only the pixels whose middle they have, and
not each one that they touch (10.7.4). A page is shown without its annotations for `"bare"`, and `"textOnly"` leaves out the pixels, for
which no program of a font is needed.
`"indexes"` asks for several pages at once, and `"told"` says beside them which of their errors a user is told: all but those for what is not known here, of which
only the first one is (I.2). `"intents"` shows a page as on the device of its output intent (14.11.5).
-/

namespace Pdf.Run

open Protocol (Json)

/-- What everything here is shown with: the program of each font, Adobe's names of glyphs and collections of characters, pairs of operators
that cross each other as Chromium's and Firefox's viewers take them, and a map of a font that is shorter than it says as FreeType and pdf.js
do. For all else it is the text's reading. -/
def reading : Page.Reading where
  program := (Program.of · (cutsMaps := true))
  unicode := { Adobe.glyphList with ofCollection? := Adobe.textOfCollection? }
  predefined := Adobe.predefined?
  pairing := .apart

/-- The same for one who does as the text says, where that is what none of the viewers does. -/
def standard : Page.Reading := { reading with pairing := .nested }

/-- What a request wants a page shown with: `"profile"` is `standard`, `chromium` or `firefox`. -/
def readingOf (request : Json) : Except String Page.Reading := match request.field? "profile" with
  | none => .ok reading
  | some (.str "standard") => .ok standard
  | some (.str "chromium") => .ok { reading with profile := .chromium }
  | some (.str "firefox") => .ok { reading with profile := .firefox }
  | _ => .error "`profile` is none of `standard`, `chromium` and `firefox`"

/-- A file that is asked for, with its password: `"file"` is where it is, and `"data"` has its bytes as hexadecimal digits. -/
def fileOf (request : Json) : Except String (IO (Except Stop File)) := do
  let password := match request.field? "password" with | some (.str password) => some password | _ => none
  match request.field? "file", request.field? "data" with
  | some (.str path), _ => return do return File.read (← IO.FS.readBinFile path) (password := password)
  | _, some (.str text) =>
    let some data := bytes? text | throw "`data` is not in hexadecimal digits"
    return do return File.read data (password := password)
  | _, _ => throw "neither `file` nor `data`"

def has (request : Json) (name : String) : Bool := request.field? name == some (.bool true)

/-- Other files of a request, `"others": {"<name>": "<path>"}`, by the names that the file has for them, each as its bytes. -/
def othersOf (request : Json) : IO (List (String × ByteArray)) := match request.field? "others" with
  | some (.obj fields) => fields.filterMapM fun (name, path) => match path with
    | .str path => return some (name, ← IO.FS.readBinFile path)
    | _ => return none
  | _ => return []

namespace Pages

def occasionOf : Option Json → Except String OptionalContent.Occasion
  | none | some (.str "view") => .ok .view
  | some (.str "print") => .ok .print
  | some (.str "export") => .ok .export
  | _ => .error "`occasion` is none of `view`, `print` and `export`"

/-- A glyph as text: what it says, where it begins and where the next one does, in the space of the page. -/
def ofGlyph (isVertical : Bool) (glyph : ShownText) : Json :=
  let (p, q) := (glyph.matrix.apply ⟨0, 0⟩, glyph.matrix.apply (if isVertical then ⟨0, glyph.advance⟩ else ⟨glyph.advance, 0⟩))
  .arr [orNull .str glyph.text, numbers [p.x, p.y, q.x, q.y]]

/-- The glyphs of a mark, one string after the other. What is hidden says nothing (8.11.3.1). -/
def textsOf : Mark → List Json
  | .object .. | .part _ false _ => []
  | .group _ _ _ marks _ => marks.flatMap textsOf
  | .part (.text _ isVertical glyphs) true marks => glyphs.map (ofGlyph isVertical) ++ marks.flatMap textsOf
  | .part _ true marks => marks.flatMap textsOf

/-- The tags of marked content in the order of the page, each with whether it means something by the text itself (table 352a). -/
def tagsOf : Structure.Content → List Json
  | .text .. => []
  | .xobject _ _ contents => contents.flatMap tagsOf
  | .sequence tag _ contents => .arr [.str tag, .bool (Structure.isTag tag)] :: contents.flatMap tagsOf

/-- A page with what is on it. -/
def answerFor (file : File) (index : Nat) (request : Json) (occasion : OptionalContent.Occasion) (reading : Page.Reading := reading) :
    Except Stop Json := do
  let some page := (← file.pages)[index]? | throw (.wrong ⟨0, .node⟩)
  let isTextOnly := has request "textOnly"
  let reading := { reading with occasion, hasImages := !isTextOnly
                                program := if isTextOnly then (Program.forText · (cutsMaps := true)) else reading.program }
  let some (box, _) := page.shownBoxes? file occasion | throw (.wrong ⟨0, .node⟩)
  let (machine, context, own, left) ← page.marks file reading {} box
  let (annotations, left) ← if has request "bare" then pure ([], left) else page.annotationMarks file reading {} box machine context left
  let marks := own ++ annotations.flatMap (·.2)
  let texts : List (String × Json) := [
    ("box", ofRectangle box), ("quarters", .num (page.quarters file reading.profile)),
    ("userUnit", .str (near (page.userUnit file reading.profile))),
    ("texts", .arr (marks.flatMap textsOf)), ("tags", .arr ((Structure.contentsOf marks).flatMap tagsOf))]
  -- An image can be transparent by itself, so nobody knows it of a page without them.
  if isTextOnly then return .obj texts
  let isTransparent ← Page.areTransparent context left own (annotations.map fun (annotation, marks) => (annotation.entries, marks))
  let resolution : Rat := match request.field? "resolution" with | some (.num n) => n | _ => 72
  let sheet ← if has request "bare" then page.sheet file reading (Screen.device reading.profile) (resolution / 72) (!has request "middles")
    else page.sheetOfAll file reading (Screen.device reading.profile) (resolution / 72) (!has request "middles")
  let picture ← sheet.picture
  return .obj (texts ++ [("isTransparent", .bool isTransparent), ("width", .num picture.width), ("height", .num picture.height),
    ("pixels", .str (digits picture.bytes))])

def answer (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  let occasion ← occasionOf (request.field? "occasion")
  let reading := { (← readingOf request) with followsIntents := has request "intents" }
  let one (index : Nat) (file : File) : Json := orStop id (answerFor file index request occasion reading)
  return do match ← file, request.field? "indexes", request.field? "index" with
    | .error stop, _, _ => return ofStop stop
    | .ok file, some (.arr indexes), _ =>
      let all := (indexes.filterMap Json.nat?).map fun index => answerFor file index request occasion reading
      let told := all.foldl (init := ({} : Told)) fun told own => match own with | .ok _ => told | .error stop => told.after stop
      return .obj [("pages", .arr (all.map (orStop id))), ("told", .arr (told.errors.map ofStop))]
    | .ok file, _, some (.num index) => return one index.toNat file
    | .ok file, _, _ => return one 0 file

end Pages

end Pdf.Run
