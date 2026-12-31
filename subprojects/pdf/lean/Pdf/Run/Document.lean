import Pdf.Compatibility
import Pdf.Interactive.Collection
import Pdf.Interactive.Comment
import Pdf.Interactive.Fragment
import Pdf.Interactive.Model
import Pdf.Interactive.Signature
import Pdf.Interchange.WebCapture
import Pdf.Run.Page
import Unicode.Gen.Editions

/-!
# What a viewer has of a document beside its pages (spec 070 FR16, FR18, FR24 to FR26)

`{"document": {"file": "<path>"}}` asks what a file says as a document. `"about"` names what is asked for: `information`, `outline`,
`text`, `structure`, `annotations`, `form`, `signatures`, `files`, `actions`, `models` and `measures`, or all of these. `"fragment"` opens
it as a URL with that behind it does (RFC 8118), `"clicks"` has points of the page that is shown then as `[x, y]` in hundredths of a point,
and `"moves"` are `forward` and `back` in a presentation.
-/

namespace Pdf.Run.Documents

open Protocol (Json)

/-- What a window is here, for whatever is fitted into it: as large as a sheet of paper of 8.5 by 11 inches at its own size. -/
def viewer : Viewer := { reading, width := 816, height := 1056, unicode := Unicode.reference, runsScripts := true }

def limits : Limits := {}

/-! ## What the file says of itself -/

def ofDate (date : Date) : Json :=
  .str s!"{date.year}-{date.month}-{date.day} {date.hour}:{date.minute}:{date.second} {date.offset}"

/-- The extensions of developers and all else that a viewer looks at first (7.12, 12.11, 14.3, annex I). -/
def information (file : File) : Json :=
  let own := file.information
  let warnings := file.warnings ⟨2, 0⟩ (fun _ => false) isRequirementType (file.requirements.map (·.type))
  .obj [("version", ofVersion file.place.version), ("created", orNull ofDate own.created), ("modified", orNull ofDate own.modified),
    ("texts", .obj (own.texts.map fun (key, text) => (key, .str text))), ("trapped", orNull .bool own.isTrapped),
    ("extensions", .arr (file.extensions.map fun one => .obj [("developer", .str one.developer), ("version", ofVersion one.version),
    ("level", .num one.level),
      ("url", orNull .str one.url)])),
    ("later", orNull ofVersion warnings.version), ("needs", words warnings.requirements),
    ("preferences", .str (nameOf file.preferences)), ("opened", .str (nameOf file.opened)),
    ("metadata", orStop (orNull fun bytes => .num bytes.size) (file.place.metadata? file.catalog limits))]

/-- An item of the outline with those below it. -/
def ofItem : OutlineItem → Json
  | .mk title goal action element color isItalic isBold isOpen kids => .obj [("title", .str title), ("goal", orNull ofObject goal),
    ("action", orNull (fun entries => ofObject (.dictionary entries)) action), ("element", orNull ofObject element),
    ("color", numbers color), ("italic", .bool isItalic),
    ("bold", .bool isBold), ("open", .bool isOpen), ("kids", .arr (ofItems kids))]
where
  ofItems : List OutlineItem → List Json
    | [] => []
    | item :: rest => ofItem item :: ofItems rest

/-! ## Text and structure (14.7, 14.8) -/

def ofRun (run : Structure.Run) : Json := .obj [("text", .str run.text), ("language", .str run.language), ("apart", .bool run.isApart)]

/-- A cell with its headers, by their places. -/
def ofCell (tree : Structure.Tree) (cells : List Structure.Cell) (cell : Structure.Cell) : Json :=
  let place (one : Structure.Cell) : Json := .arr [.num one.row, .num one.column]
  let (ofRow, ofColumn) := tree.headers cells cell
  .obj [("at", place cell), ("rows", .num cell.rows), ("columns", .num cell.columns), ("header", .bool cell.isHeader),
    ("scope", if cell.isHeader then .str (tree.scope cell) else .null),
    ("short", orNull .str (tree.short? cell)), ("ofRow", .arr (ofRow.map place)), ("ofColumn", .arr (ofColumn.map place))]

/-- An element with its type, and what the standard attributes say of it. -/
def ofElement (tree : Structure.Tree) (element : Structure.Element) (above : List Structure.Element) : Json :=
  let (role, _) := tree.role element
  let cells := if role == "Table" then tree.cells above element else []
  let own : List (String × Json) := [("type", .str element.type), ("role", .str role), ("depth", .num above.length)]
  let table : List (String × Json) := if cells.isEmpty then [] else [("cells", .arr (cells.map (ofCell tree cells)))]
  let list : List (String × Json) := if role == "L" then [("numbering", .str (tree.numbering above element))] else []
  let field : List (String × Json) := (tree.printedField? element).toList.map fun one =>
    ("field", .obj [("role", .str one.role), ("state", .str one.state), ("description", .str one.description)])
  let artifact : List (String × Json) := if role == "Artifact" then
    let one := tree.artifact [] element
    [("artifact", .obj [("type", .str one.type), ("subtype", .str one.subtype), ("box", orNull ofRectangle one.box),
      ("attached", words one.attached)])] else []
  let properties := tree.userProperties element
  let ofUser : List (String × Json) := if properties.isEmpty then [] else [("properties", .arr (properties.map fun one =>
    .obj [("name", .str one.name), ("shown", .str one.shown), ("hidden", .bool one.isHidden)]))]
  .obj (own ++ table ++ list ++ field ++ artifact ++ ofUser)

def structure' (file : File) : Json := match file.structure? limits with
  | .error stop => ofStop stop
  | .ok none => .null
  | .ok (some tree) => .obj [("tagged", .bool tree.isTagged), ("doubtful", .bool tree.isDoubtful),
    ("elements", .arr (tree.all.map fun (element, above) => ofElement tree element above)),
    ("problems", .arr (tree.problems.map fun (element, why) => .obj [("type", .str element.type), ("wrong", words why)])),
    ("objects", .arr (tree.objectsInOrder.map fun (number, _) => .num number))]

/-! ## Annotations and what they show (12.5, 13.6, 13.7) -/

def ofFile (place : Place) (file : FileSpecification) : Json :=
  let target := match file.target with | .name name => name.url | .url text => text | .other system => s!"{system}:"
  .obj [("target", .str target), ("embedded", .bool file.embedded.isSome), ("pdf", orNull .bool (file.isPdf? place)),
    ("type", orNull .str (file.embedded.bind (·.mediaType? place)))]

/-- The annotations of a page in the order in which a key goes from one to the next (12.5.1). -/
def annotations (file : File) (page : Page) : Json :=
  let place := page.place file
  let all := page.annotations file
  orStop .arr <| (page.annotationsInTabOrder file limits).map (·.map fun one => .obj [("type", .str one.type), ("known", .bool one.isKnown),
    ("markup", .bool one.isMarkup),
    ("area", ofRectangle one.area), ("contents", .str (one.contents place)), ("author", .str (one.author place)),
      ("intent", .str (one.intent place)),
    ("state", .str (Annotation.stateFor place all one "" "Review")), ("answers", .bool (one.answers? place).isSome),
      ("number", ofIdentifier one.identifier)])

def ofVector (v : Model.Vector) : Json := numbers [v.x, v.y, v.z]

/-- A view of a model (13.6.4, table 315). -/
def ofView (view : Model.View) : Json :=
  let camera : Json := match view.camera with
    | .matrix m => .arr [ofVector m.x, ofVector m.y, ofVector m.z, ofVector m.origin]
    | .path nodes => words nodes
    | .ofModel => .null
  .obj [("name", .str view.name), ("internal", .str view.internalName), ("camera", camera),
    ("orbit", orNull (fun n => .str (near n)) view.orbit),
    ("projection", .str (nameOf view.projection)), ("background", numbers view.background),
      ("sections", .num view.sections.length), ("nodes", .num view.nodes.length)]

/-- Annotations with a model or with rich media: what the model is, and the view that is shown first (13.6.2, 13.6.3, 13.7.2). -/
def models (file : File) (page : Page) : Json :=
  let place := page.place file
  .arr ((page.annotations file).filterMap fun annotation => match annotation.type with
    | "3D" => (Model.Scene.read? place annotation).map fun scene => orStop id do
      let some model ← Model.Model.read? place limits scene.model | return .null
      let view ← model.firstView? place limits scene.view
      return .obj [("format", .str model.format), ("known", .bool (Model.isFormat place false model.format)),
      ("size", .num model.data.size), ("views", .arr (model.views.map ofView)),
        ("first", orNull ofView view), ("activation", .str (nameOf scene.activation)), ("box", ofRectangle scene.box)]
    | "RichMedia" => some <| orStop id do
      let media ← Model.RichMedia.read place limits annotation
      return .obj [("type", .str media.type), ("assets", .arr (media.assets.map fun (name, file) => .arr [.str name, ofFile place file])),
        ("views", .arr (media.views.map ofView)),
        ("first", orNull ofView media.view), ("starts", .str media.starts), ("stops", .str media.stops)]
    | _ => none)

/-- The measures of a page with what an inch of it is in their units (12.9). -/
def measures (file : File) (page : Page) : Json :=
  let place := page.place file
  .arr ((page.viewports file).map fun port =>
    let measure := Measure.read place port.measure port.axes
    let inch := [⟨port.box.left, port.box.bottom⟩, ⟨port.box.left + 72, port.box.bottom⟩]
    .obj [("name", .str port.name), ("box", ofRectangle port.box), ("scale", .str measure.scale),
      ("inch", orNull (fun length => .str (NumberFormat.text measure.distance length)) (measure.length? inch))])

/-! ## Forms and signatures (12.7, 12.8) -/

def form (file : File) : Json := match file.form? limits with
  | .error stop => ofStop stop
  | .ok none => .null
  | .ok (some form) =>
    let place := file.place
    .arr (form.fields.map fun field => .obj [("name", .str field.name), ("type", .str (field.type place)),
      ("value", orNull ofObject (field.value? place)), ("shown", .str (field.shownName place)),
      ("options", .arr ((field.options place).map fun (value, text) => .arr [.str value, .str text])),
      ("selected", .arr ((field.selected place).map fun (i : Nat) => .num i)),
      ("widgets", .num field.widgets.length)])

/-- The signatures with what their format allows, and whether they are over all of a revision (12.8.1, 12.8.3; table 260). -/
def signatures (file : File) : Json := orStop .arr <|
  (file.signatures limits).map (·.map fun (field, role, signature) =>
    let said := signature.statement file.place
    .obj [("field", orNull (fun field => .str field.name) field), ("role", .str (wordOf role)),
    ("format", orNull (fun format => .str (wordOf format)) signature.format),
      ("deprecated", orNull ofVersion (signature.format.bind (·.deprecated?))),
      ("digests", .arr ((signature.format.map (·.digests)).getD [] |>.map fun (name, since, last) => .arr [.str name, ofVersion since,
        orNull ofVersion last])),
      ("keys", .arr ((signature.format.map (·.keys)).getD [] |>.map fun (name, most, since) => .arr [.str name,
        orNull (fun n => .num n) most, ofVersion since])),
      ("covers", .bool (signature.coversRevision file.bytes)), ("end", .num signature.revisionEnd),
      ("name", orNull .str said.name), ("time", orNull ofDate said.time),
      ("reason", orNull .str said.reason), ("rules", .arr ((signature.rules file.place).map fun rule => .str (nameOf rule)))])

/-! ## Files and actions -/

def files (file : File) : Json :=
  let place := file.place
  .obj [("attached", orFault (fun all => .arr (all.map fun (name, one) => .arr [.str (textOf name), ofFile place one])) file.attachments),
    ("associated", .arr ((place.associatedFiles file.catalog).map fun (one, relationship) => .arr [ofFile place one, .str relationship])),
    ("captured", .arr (file.captureCommands.map fun command => .arr [.str command.url, .num command.levels]))]

/-- What an action asks of whoever shows the document. -/
def ofAction (action : Action) : String × List (String × Json) := match action with
  | .goTo goal _ => ("GoTo", [("goal", ofObject goal)])
  | .goToOther _ goal _ _ => ("GoToR", [("goal", ofObject goal)])
  | .goToEmbedded _ goal _ _ => ("GoToE", [("goal", ofObject goal)])
  | .goToPart part => ("GoToDp", [("part", ofObject part)])
  | .launch .. => ("Launch", [])
  | .article _ article bead => ("Thread", [("article", ofObject article), ("bead", ofObject bead)])
  | .uri uri isMap => ("URI", [("uri", .str uri), ("map", .bool isMap)])
  | .sound _ volume isWaitedFor isRepeated isMixed => ("Sound", [("volume", .str (near volume)), ("flags", .arr ([isWaitedFor, isRepeated,
    isMixed].map .bool))])
  | .movie _ operation _ => ("Movie", [("operation", .str (wordOf operation))])
  | .hide targets isHidden => ("Hide", [("targets", .num targets.length), ("hidden", .bool isHidden)])
  | .named name => ("Named", [("name", .str name)])
  | .submitForm _ => ("SubmitForm", [])
  | .resetForm _ => ("ResetForm", [])
  | .importData _ => ("ImportData", [])
  | .setStates states _ => ("SetOCGState", [("groups", .num states.length)])
  | .rendition _ _ operation _ => ("Rendition", [("operation", orNull (fun one => .str (wordOf one)) operation)])
  | .transition own => ("Trans", [("style", .str own.style), ("seconds", .str (near own.duration))])
  | .goTo3DView _ view => ("GoTo3DView", [("view", ofObject view)])
  | .script text => ("JavaScript", [("size", .num text.length)])
  | .richMedia _ _ command arguments => ("RichMediaExecute", [("command", .str command), ("arguments", .arr (arguments.map ofObject))])
  | .unknown type => (type, [("unknown", .bool true)])

def ofAct (action : Action) : Json := let (type, own) := ofAction action; .obj (("type", .str type) :: own)

/-- The actions that the document says at its beginning, and those of its annotations on a page, each with those that follow it (12.6.2). -/
def actions (file : File) (page : Page) : Json :=
  let place := page.place file
  let ofEntry (entries : Dictionary) (key : String) : List Json := (place.find? entries key).toList.map fun object =>
    orStop (fun all => .arr (all.map ofAct)) (Action.sequence place limits Session.most [object])
  .obj [("opening", orFault (fun | .inl _ => .str "a page" | .inr action => .arr (ofEntry [("A", .dictionary action)] "A")) file.opening),
    ("annotations", .arr ((page.annotations file).flatMap fun one => ofEntry one.entries "A"))]

/-! ## A document that is open -/

def ofSubmission (submission : Submission) : Json :=
  .obj [("format", .str (nameOf submission.format)), ("type", orStop (orNull .str) submission.contentType?),
    ("names", words (submission.values.map (·.1))),
    ("at", orNull (fun (x, y) => .arr [.num x, .num y]) submission.coordinates)]

def ofEffect : Session.Effect → Json
  | .uri base uri => .obj [("uri", .str uri), ("base", orNull .str base)]
  | .submit submission => .obj [("submit", ofSubmission submission)]
  | .transition own _ => .obj [("transition", .str own.style), ("seconds", .str (near own.duration))]
  | .status text => .obj [("status", .str text)]
  | .openIn frame _ => .obj [("frame", .str frame)]
  | .other action => .obj [("action", ofAct action)]

def ofSession (session : Session) (effects : List Session.Effect) : Json :=
  .obj [("page", .num session.page), ("window", orNull (fun window => numbers [window.left, window.top, window.zoom]) session.window),
    ("switched", .arr (session.byHand.map fun ((number, _), isOn) => .arr [.num number, .bool isOn])),
    ("comment", orNull (fun (page, index) => .arr [.num page, .num index]) session.comment),
    ("found", orNull (fun (page, areas) => .arr (.num page :: areas.map ofRectangle)) session.found),
    ("highlights", .arr (session.highlights.map fun (page, area) => .arr [.num page, ofRectangle area])),
    ("embedded", orNull (fun (file, rest) => .arr [ofFile session.file.place file, .str rest]) session.embedded),
    ("effects", .arr (effects.map ofEffect))]

/-- A point as a request has it, in hundredths of a point. -/
def pointOf : Json → Except String Raster.Point
  | .arr [.num x, .num y] => .ok ⟨(x : Rat) / 100, (y : Rat) / 100⟩
  | _ => .error "a click is `[x, y]`"

/-- The document as it is opened, and after each click. -/
def opened (file : File) (fragment : String) (clicks : List Raster.Point) : Except Stop Json := do
  let (session, effects) ← Fragment.opened file viewer fragment
  let (_, all) ← clicks.foldlM (init := (session, [ofSession session effects])) fun (session, all) p => do
    let (session, effects) ← session.clicked viewer p
    return (session, ofSession session effects :: all)
  return .arr all.reverse

/-- A presentation from its first page on: for each move the page that is shown then, and the actions on the way (12.4.4). -/
def presented (file : File) (moves : List String) : Except Stop Json := do
  let pages ← file.pages
  let moves : List Move := match pages.head? with
    | some first => .toPage first false :: moves.map fun one => if one == "back" then .back else .forward
    | none => []
  let (_, _, all) ← moves.foldlM (init := ((none : Option Object), 0, [])) fun (node, index, all) move => do
    let (actions, node, page) ← navigate file node index move
    let index := (page.bind fun page => pages.findIdx? (·.identifier = page.identifier)).getD index
    let own := pages[index]?
    let (seconds, transition) := (own.map (·.presentation file)).getD (none, none)
    return (node, index, Json.obj [("page", .num index), ("changed", .bool page.isSome), ("actions", .num actions.length),
      ("seconds", orNull (fun n => .str (near n)) seconds),
      ("transition", orNull (fun one => .str one.style) transition), ("node", orNull ofObject node)] :: all)
  return .arr all.reverse

/-! ## Answers -/

/-- What can be asked for of a whole document, and of one of its pages. -/
def aboutFile : List (String × (File → Json)) :=
  [("information", information), ("outline", fun file => orStop (fun items => .arr (items.map ofItem)) (file.outline limits)),
    ("text", fun file => orStop (fun runs => .arr (runs.map ofRun)) (file.text { reading with program := (Program.forText · (cutsMaps := true)), hasImages := false })),
    ("structure", structure'), ("form", form),
    ("signatures", signatures), ("files", files)]

def aboutPage : List (String × (File → Page → Json)) :=
  [("annotations", annotations), ("actions", actions), ("models", models), ("measures", measures)]

def answer (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  let about ← match request.field? "about" with
    | none => pure ((aboutFile.map (·.1)) ++ aboutPage.map (·.1))
    | some (.arr names) => names.mapM fun | .str name => .ok name | _ => .error "`about` has names"
    | _ => throw "`about` is a list"
  if let some name := about.find? fun name => (aboutFile.lookup name).isNone && (aboutPage.lookup name).isNone then
    throw s!"nothing here is about `{name}`"
  let clicks ← match request.field? "clicks" with | some (.arr points) => points.mapM pointOf | _ => pure []
  let moves := match request.field? "moves" with | some (.arr moves) => some (moves.filterMap Json.str?) | _ => none
  return do
    let file ← file
    return orStop id do
      let file ← file
      let ofFile := about.filterMap fun name => (aboutFile.lookup name).map fun of => (name, of file)
      let pages ← file.pages
      let ofPages := about.filterMap fun name => (aboutPage.lookup name).map fun of => (name, .arr (pages.map (of file)))
      let session : List (String × Json) := match request.field? "fragment" with
        | some (.str fragment) => [("opened", orStop id (opened file fragment clicks))]
        | _ => []
      let shown : List (String × Json) := moves.toList.map fun moves => ("presented", orStop id (presented file moves))
      return .obj (ofFile ++ ofPages ++ session ++ shown)

end Pdf.Run.Documents
