import Pdf.Interactive.Fragment
import Pdf.Run.Annotations
import Pdf.Run.Fonts
import Pdf.Run.Media
import Pdf.Run.Models
import Pdf.Run.Print
import Pdf.Run.Signatures
import Pdf.Run.Structure
import Pdf.Run.Written
import Unicode.Gen.Editions

/-!
# What a viewer has of a document beside its pages (spec 070 FR16, FR18, FR24 to FR26)

`{"document": {"file": "<path>"}}` asks what a file says as a document. `"about"` names what is asked for: `information`, `outline`, `text`,
`structure`, `form`, `signatures`, `files`, `media`, `captured`, `optional` and `parts`, and of each page `annotations`, `actions`,
`models`, `measures`, `production`, `redactions`, `fonts` and `beside`, or all of these. `"fragment"` opens it as a URL with that behind it
does (RFC 8118), `"clicks"` has points of the page that is shown then as `[x, y]` in hundredths of a point, `"pointer"` moves over the first
page, and `"moves"` are `forward` and `back` in a presentation.
-/

namespace Pdf.Run.Documents

open Protocol (Json)

/-- What a window is here, for whatever is fitted into it: as large as a sheet of paper of 8.5 by 11 inches at its own size. -/
def viewer : Viewer := { reading, width := 816, height := 1056, unicode := Unicode.reference, runsScripts := true }

/-! ## What the file says of itself -/

/-- Whether somebody can do what a requirement asks for, by what a request says, `"can"`: all types of requirements that this program knows are
met without it. -/
def canDo (request : Json) (one : Requirement) : Option Bool :=
  let can := ((request.field? "can").bind Json.arr?).map (·.filterMap Json.str?)
  if !isRequirementType one.type then none else some ((can.map (·.contains one.type)).getD true)

/-- What a document needs. -/
def requirements (request : Json) (file : File) : Json :=
  let (lacks, goesOn, scripts) := evaluate file.requirements (canDo request)
  .obj [("lacks", .num lacks), ("goesOn", .bool goesOn), ("without", .num scripts.length), ("all", words (file.requirements.map (·.type))),
    ("signature", .arr (file.requirements.filterMap fun one => one.signature.map fun own =>
      let signature := Signature.read file.place own
      .arr [.str (signature.statement file.place).handler, orNull (fun format => .str (wordOf format)) signature.format])),
    ("encryption", .arr (file.requirements.filterMap fun one => one.encryption.map (ofObject ∘ .dictionary)))]

/-- What programs have left at the document, each with whether it is of what is there now (14.5). -/
def pieces (place : Place) (entries : Dictionary) : Json :=
  let programs := ((((place.find? entries "PieceInfo").map place.follow).map Object.entries).getD []).map (·.1)
  .arr (programs.filterMap fun program => (place.leftBy? entries program none).map fun (_, isCurrent) =>
    .arr [.str (Pdf.nameText program), .bool isCurrent])

/-- The extensions of developers and all else that a viewer looks at first (7.12, 12.11, 14.3, annex I). -/
def information (request : Json) (file : File) : Json :=
  let own := file.information
  let warnings := file.warnings ⟨2, 0⟩ (fun _ => false) isRequirementType (file.requirements.map (·.type))
  let pages := (file.pages.toOption).getD []
  let shown (i : Nat) : Json := .arr ((file.opened.together i pages.length).map fun (n : Nat) => .num n)
  .obj [("version", ofVersion file.place.version), ("created", orNull ofDate own.created), ("modified", orNull ofDate own.modified),
    ("texts", .obj (own.texts.map fun (key, text) => (key, .str text))), ("trapped", orNull .bool own.isTrapped),
    ("extensions", .arr (file.extensions.map fun one => .obj [("developer", .str one.developer), ("version", ofVersion one.version),
      ("level", .num one.level), ("url", orNull .str one.url), ("revision", orNull .str one.revision)])),
    ("later", orNull ofVersion warnings.version), ("needs", words warnings.requirements), ("requirements", requirements request file),
    ("preferences", .str (nameOf file.preferences)), ("opened", .str (nameOf file.opened)),
    ("together", .arr ((List.range (min pages.length 12)).map shown)),
    ("labels", orFault words (file.pageLabels pages.length)), ("pieces", pieces file.place file.catalog),
    ("appearances", orFault (fun all => words (all.map fun (name, _) => textOf name)) file.namedAppearances),
    ("metadata", orStop (orNull fun bytes => .num bytes.size) (file.place.metadata? file.catalog limits))]

/-- An item of the outline with those below it, and how many lines it adds when it is opened, or below 0 how many it has while it is
closed. -/
def ofItem (item : OutlineItem) : Json := match item with
  | .mk title goal action element color isItalic isBold isOpen kids => .obj [("title", .str title), ("goal", orNull ofObject goal),
    ("action", orNull (fun entries => ofObject (.dictionary entries)) action), ("element", orNull ofObject element),
    ("color", numbers color), ("italic", .bool isItalic),
    ("bold", .bool isBold), ("open", .bool isOpen), ("count", .num item.count), ("kids", .arr (ofItems kids))]
where
  ofItems : List OutlineItem → List Json
    | [] => []
    | item :: rest => ofItem item :: ofItems rest

/-! ## Optional content, and parts of a document (8.11, 14.12) -/

def ofFacts (facts : OptionalContent.GroupFacts) : Json :=
  .arr [orNull .str facts.creator, .str facts.subtype, .str facts.pagePart, words (facts.others.map (·.1))]

def ofEntry : OptionalContent.Entry → Json
  | .group _ name isLocked => .arr [.str name, .bool isLocked]
  | .list label entries => .obj [("label", orNull .str label), ("groups", .arr (ofEntries entries))]
where
  ofEntries : List OptionalContent.Entry → List Json
    | [] => []
    | one :: rest => ofEntry one :: ofEntries rest

/-- What a user sees of the groups for each configuration while each of the pages is to be seen. -/
def optional (file : File) : Json := match OptionalContent.properties? file.place file.catalog with
  | none => .null
  | some properties =>
    let panel (chosen : Nat) (page : Page) : Json :=
      orStop (fun all => .arr (ofEntry.ofEntries all)) (file.optionalContentPanel [page] chosen limits)
    let configurations := OptionalContent.configurations file.place properties
    let panels (chosen : Nat) : Json := orFault (fun pages => .arr (pages.map (panel chosen))) file.pages
    .obj [("configurations", words (configurations.map (·.1))),
      ("creators", .arr (configurations.map fun (_, own) => orNull .str (OptionalContent.creatorOf? file.place own))),
      ("facts", .arr ((OptionalContent.all file.place properties).map fun group => ofFacts (OptionalContent.factsOf file.place group))),
      ("panels", panels 0), ("others", .arr ((List.range (configurations.length - 1)).map (panels <| · + 1)))]

def parts (file : File) : Json := orStop id do
  let some (root, names, level) ← file.parts? limits | return .null
  let place := file.place
  let ofPart : Nat × DocumentPart → Json := fun (depth, .mk _ pages metadata files _) =>
    .obj [("depth", .num depth), ("level", orNull .str names[depth]?),
      ("pages", orNull (fun (first, last) => .arr [.num first, .num last]) pages),
      ("metadata", .arr [.num metadata.length, .bool (place.isPartMetadata (.dictionary metadata))]), ("files", .num files.length)]
  return .obj [("parts", .arr (root.all.map ofPart)), ("record", orNull (fun (n : Nat) => .num n) level),
    ("problems", words (← file.partProblems limits))]

/-! ## Files and actions -/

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

/-- The files that belong to the content of a page, sequence by sequence, in their order. -/
def filesIn (place : Place) : List Structure.Content → List (FileSpecification × String)
  | [] => []
  | .text .. :: rest => filesIn place rest
  | .sequence tag properties contents :: rest => place.filesOfContent tag properties ++ filesIn place contents ++ filesIn place rest
  | .xobject _ _ contents :: rest => filesIn place contents ++ filesIn place rest

/-- What a page has beside its content: its small picture, what programs have left at it, and the files that belong to parts of its content
(14.13.5). -/
def beside (file : File) (page : Page) : Json :=
  let place := page.place file
  let thumbnail := orStop (orNull fun (image : Image) =>
    .arr [.num image.samples.width, .num image.samples.height, .str image.space.family]) (page.thumbnail? file limits)
  let ofAssociated : FileSpecification × String → Json := fun (one, relationship) => .arr [ofFile place one, .str relationship]
  let own := do
    let some box := page.shownBox? file | throw (.wrong ⟨0, .node⟩)
    let (_, _, marks, _) ← page.marks file { reading with program := (Program.forText · (cutsMaps := true)), hasImages := false } {} box
    return Json.arr ((filesIn place (Structure.contentsOf marks)).map ofAssociated)
  let forms := (place.allResources (.dictionary (page.resources file))).filterMap fun (category, object) =>
    if category == "XObject" && nameIn ((place.find? (place.follow object).entries "Subtype").map place.follow) == "Form" then
      some (place.follow object).entries else none
  .obj [("thumbnail", thumbnail), ("pieces", pieces place page.entries), ("files", orStop id own),
    ("unknownForms", .num (forms.filter fun form => !place.isKnownForm form).length)]

/-! ## A document that is open -/

def ofSubmission (submission : Submission) : Json :=
  .obj [("format", .str (nameOf submission.format)), ("type", orStop (orNull .str) submission.contentType?),
    ("names", words (submission.values.map (·.1))),
    ("at", orNull (fun (x, y) => .arr [.num x, .num y]) submission.coordinates)]

def ofEffect : Session.Effect → Json
  | .uri base uri => .obj [("uri", .str uri), ("base", orNull .str base)]
  | .submit submission => .obj [("submit", ofSubmission submission)]
  | .missing fields => .obj [("missing", words fields)]
  | .transition own _ => .obj [("transition", .str own.style), ("seconds", .str (near own.duration))]
  | .status text => .obj [("status", .str text)]
  | .openIn frame _ => .obj [("frame", .str frame)]
  | .endAll => .obj [("end", .bool true)]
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

/-- The document as it is opened, and after each click. With `"can"` the viewer looks at what the document requires. -/
def opened (request : Json) (file : File) (fragment : String) (clicks : List Raster.Point) : Except Stop Json := do
  let viewer := { viewer with meets := (request.field? "can").map fun _ => canDo request }
  let (session, effects) ← Fragment.opened file viewer fragment
  let (_, all) ← clicks.foldlM (init := (session, [ofSession session effects])) fun (session, all) p => do
    let (session, effects) ← session.clicked viewer p
    return (session, ofSession session effects :: all)
  return .arr all.reverse

/-- Where the new page is seen, where both pages lie, and how much of the new one there is. -/
def ofFrame (frame : Transition.Frame) : Json :=
  let pair : Rat × Rat → Json := fun (x, y) => numbers [x, y]
  .obj [("seen", .arr (frame.seen.map fun one => numbers [one.left, one.bottom, one.right, one.top])), ("old", pair frame.old),
    ("new", pair frame.new), ("oldOnTop", .bool frame.isOldOnTop), ("share", .str (near frame.share)), ("dots", .bool frame.isByDots)]

/-- A presentation from its first page on: for each move the page that is shown then, and the actions on the way (12.4.4). Each transition
comes at its beginning, in its middle and at its end. -/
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
    let sizes := transition.map fun one => numbers ([0, 1 / 2, 1].map one.scaleAt)
    let frames := transition.map fun one => Json.arr ([0, 1 / 2, 1].map fun part => ofFrame (one.frameAt part))
    return (node, index, Json.obj [("page", .num index), ("changed", .bool page.isSome), ("actions", .num actions.length),
      ("seconds", orNull (fun n => .str (near n)) seconds),
      ("transition", orNull (fun one => .str one.style) transition), ("opaque", orNull (fun one => .bool one.isOpaque) transition),
      ("sizes", orNull id sizes), ("frames", orNull id frames),
      ("node", orNull ofObject node)] :: all)
  return .arr all.reverse

/-! ## Answers -/

/-- What can be asked for of a whole document, and of one of its pages, for a request with more words about it. -/
def aboutFile (request : Json) : List (String × (File → Json)) :=
  [("information", information request), ("outline", fun file => orStop (fun items => .arr (items.map ofItem)) (file.outline limits)),
    ("text", Structured.text), ("structure", Structured.structure' request), ("form", Signed.form request),
    ("signatures", Signed.signatures request), ("files", Attached.files request), ("media", Playing.media request),
    ("captured", Written.captured request),
    ("optional", optional), ("parts", parts)]

def aboutPage (request : Json) : List (String × (File → Page → Json)) :=
  [("annotations", OnPages.annotations), ("actions", actions), ("models", Models.models request), ("measures", Models.measures request),
    ("production", Printed.production), ("redactions", OnPages.redactions), ("fonts", Fonts.fonts request), ("beside", beside)]

def answer (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  let (ofFile, ofPage) := (aboutFile request, aboutPage request)
  let about ← match request.field? "about" with
    | none => pure (ofFile.map (·.1) ++ ofPage.map (·.1))
    | some (.arr names) => names.mapM fun | .str name => .ok name | _ => .error "`about` has names"
    | _ => throw "`about` is a list"
  if let some name := about.find? fun name => (ofFile.lookup name).isNone && (ofPage.lookup name).isNone then
    throw s!"nothing here is about `{name}`"
  let clicks ← match request.field? "clicks" with | some (.arr points) => points.mapM pointOf | _ => pure []
  let moves := match request.field? "moves" with | some (.arr moves) => some (moves.filterMap Json.str?) | _ => none
  let pointer := (request.field? "pointer").bind Json.arr?
  return do
    let file ← file
    return orStop id do
      let file ← file
      let ofFile := about.filterMap fun name => (ofFile.lookup name).map fun of => (name, of file)
      let pages ← file.pages
      let ofPages := about.filterMap fun name => (ofPage.lookup name).map fun of => (name, .arr (pages.map (of file)))
      let session : List (String × Json) := match request.field? "fragment" with
        | some (.str fragment) => [("opened", orStop id (opened request file fragment clicks))]
        | _ => []
      let shown : List (String × Json) := moves.toList.map fun moves => ("presented", orStop id (presented file moves))
      let pointed : List (String × Json) := match pointer, pages.head? with
        | some events, some page => [("pointed", match OnPages.pointed file page events with | .ok own => own | .error why => .str why)]
        | _, _ => []
      return .obj (ofFile ++ ofPages ++ session ++ shown ++ pointed)

/-! ## Bytes, writing and sending -/

/-- A second file of a request, if it names one. -/
def otherOf (request : Json) (name : String) : IO (Option File) := match request.field? name with
  | some (.str path) => return (File.read (← IO.FS.readBinFile path)).toOption
  | _ => return none

def ofBytes (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  return do
    let other ← otherOf request "other"
    let others ← othersOf request
    return orStop (fun file => match Written.bytes request file others, other with
      | .obj fields, some other => .obj (fields ++ [("match", Written.matchOf file other)])
      | own, _ => own) (← file)

def ofWriting (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  return do match ← file with
    | .error stop => return ofStop stop
    | .ok file => match Written.written request file with
      | .ok own => return orStop id own
      | .error why => return .obj [("error", .str why)]

def ofSending (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  return do
    let file ← file
    return orStop id do Written.sent request (← file) viewer

/-- What is in a file with the data of a form (12.7.8). -/
def ofData (request : Json) : Except String (IO Json) := do
  let some (.str path) := request.field? "file" | throw "no `file`"
  return do return orStop id (Written.dataIn (← IO.FS.readBinFile path) ((request.field? "password").bind Json.str?))

end Pdf.Run.Documents
