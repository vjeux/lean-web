import Pdf.Graphics.Extent
import Pdf.Interactive.Document
import Pdf.Interactive.Import
import Pdf.Interchange.Metadata
import Pdf.JsXfaGuard

/-!
# A document that is open (ISO 32000-2, 12.3.2, 12.6 and 12.7.6)

What somebody sees of a document at a moment, and what an action or a click makes of it. What it does to the document is done here: another
page, another window, other values of a form, other states of groups. All else, such as a sound or another document, comes out as an effect
for whoever shows the document.
-/

namespace Pdf

open Raster (Point)

/-- What a document is shown with. -/
structure Viewer where
  reading : Page.Reading
  /-- How many pixels the window has, and how many an inch of the paper takes at its own size. -/
  width : Rat
  height : Rat
  resolution : Rat := 96
  /-- The bytes at a URI that can be relative to the base that is given with it, or to the document's own address: whoever opens the
  document resolves it (table O.2, 0x77838f07) and gets it. The answer says whether it is XFDF. -/
  fetch : (base : Option String) → (uri : String) → Option (ByteArray × Bool) := fun _ _ => none
  /-- The encodings that an FDF file can name, by their names (table 246, 0x75774de5). -/
  decode : (encoding : String) → ByteArray → Option String := fun _ _ => none
  /-- Other documents that data of a form name for their pages (table 253, 0x47538d31). -/
  find : FileSpecification → Option File := fun _ => none
  unicode : Unicode.Database
  /-- Whether the viewer runs JavaScript actions (spec 070 FR16). -/
  runsScripts : Bool := false
  /-- Whether the viewer shows XFA forms (spec 070 FR16). -/
  showsXfa : Bool := false
  /-- Whether it can meet a requirement of a document, and nothing for one that it doesn't know (12.11.3). Where this is not there it looks at no
  requirement, as the viewers of both browsers, and a viewer doesn't have to (12.11.6, 0x6f237c3f). -/
  meets : Option (Requirement → Option Bool) := none

/-- What somebody sees of a document now. -/
structure Session where
  /-- The document as it is now, with all that was changed in it. -/
  file : File
  page : Nat := 0
  /-- What of the page is seen. It is `none` until something says it, and then the viewer shows the page as it likes to. -/
  window : Option Window := none
  /-- The groups of optional content that were switched. -/
  byHand : GroupStates := []
  /-- The configuration of optional content that holds, by its place (`Page.Reading.configuration`). -/
  configuration : Nat := 0
  /-- The annotation that is selected (table O.1, 0xc2c3991a), by its page and its place on it. -/
  comment : Option (Nat × Nat) := none
  /-- The first word that was found, and where it stands on its page (table O.2, 0xf0c8bd27). -/
  found : Option (Nat × List Rectangle) := none
  /-- What is marked: the page, and a rectangle of it (table O.2, 0xafc2308f; how it looks is a viewer's, 0x5e75398b). -/
  highlights : List (Nat × Rectangle) := []
  /-- A file in this one, which is opened then (table O.1, 0xfe489a2c), and what stands behind it in the URL, for the reader of its own
  type. Before that a viewer asks its user, or does not open it, if the document is not one that can be trusted (0x40067433, 0xc89ae9c2). -/
  embedded : Option (FileSpecification × String) := none

namespace Session

/-! ## Where it is -/

/-- What of a page is seen at first: its upper left corner, as large as on paper. -/
def firstWindow (box : Rectangle) (quarters : Nat) : Window :=
  let seen := box.quarterTurn quarters
  let corner := quarterTurn (4 - quarters % 4) ⟨seen.left, seen.top⟩
  { left := corner.x, top := corner.y, zoom := 1 }

/-- Another page is shown from its beginning. -/
def turnedTo (session : Session) (index : Nat) : Session :=
  if index = session.page then session else { session with page := index, window := none }

/-- The page with its window by a form of table 149. One that says nothing changes nothing. -/
def fitted (session : Session) (viewer : Viewer) (fit : Fit) : Except Stop Session := do
  if fit = .place none none none then return session
  let file := session.file
  let some page := (← file.pages)[session.page]? | return session
  let some box := page.shownBox? file | throw (.wrong ⟨0, .node⟩)
  let quarters := page.quarters file viewer.reading.profile
  let content ← if fit.isOfContent then page.contentBox? file viewer.reading else pure none
  let window := fit.window (session.window.getD (firstWindow box quarters)) viewer.width viewer.height box (content.getD box) quarters
    (viewer.resolution / 72 * page.userUnit file viewer.reading.profile)
  return { session with window := some window }

/-- What a destination leads to (12.6.4.2, 0x468cfb43; 12.3.2.1). One whose page the document does not have leads nowhere. -/
def goTo (session : Session) (viewer : Viewer) (goal : GoTo) : Except Stop Session := do
  match ← goal.pageIndex? session.file viewer.reading.limits with
  | some index => (session.turnedTo index).fitted viewer goal.fit
  | none => return session

/-- With what a page is read now: with the groups that were switched, and the configuration that was chosen. -/
def reading (session : Session) (viewer : Viewer) : Page.Reading :=
  { viewer.reading with byHand := session.byHand, configuration := session.configuration }

/-- The marks that are seen of the page with all that was changed. -/
def marks (session : Session) (viewer : Viewer) (matrix : Raster.Transform) (box : Rectangle) : Except Stop (List Mark) := do
  let some page := (← session.file.pages)[session.page]? | return []
  page.allMarks session.file (session.reading viewer) matrix box

/-- Another configuration of optional content is chosen, by its place (8.11.2.3, 0x53a33d8e; 8.11.4.2, 0x8f2be78e; table 98, 0x544aebde): from now on its
states hold, and its intent, its list and its locks. What was switched before is as that configuration says. -/
def withConfiguration (session : Session) (chosen : Nat) : Session := { session with configuration := chosen, byHand := [] }

/-- A user switches a group in the list that they see (`OptionalContent.switchedByUser`), with the others of its radio buttons. -/
def switchesGroup (session : Session) (viewer : Viewer) (group : Group) (isOn : Bool) : Session :=
  let place := session.file.place
  match Page.viewing? session.file (session.reading viewer) with
  | none => session
  | some viewing =>
    let before := viewing.statesIn place viewer.reading.profile
    let after := OptionalContent.switchedByUser place viewing.properties viewing.configuration group isOn before
    let switched := after.filter fun (one, isOn) => before.lookup one != some isOn
    { session with byHand := switched ++ session.byHand.filter fun (one, _) => (switched.lookup one).isNone }

/-- What is for whoever shows the document. -/
inductive Effect where
  /-- An address to go to, with the base that the document says and with the place of a click (12.6.4.8). -/
  | uri (base : Option String) (uri : String)
  | submit (submission : Submission)
  /-- A form isn't sent, since these of its fields have to have a value first (table 227, `Required`). Chromium's viewer says nothing of it. -/
  | missing (fields : List String)
  /-- What is seen now comes with a transition, and nothing is drawn between two of them or before the end of the actions (12.6.4.15:
  0x6b99f6fe, 0x40f84e61, 0x58af47de). -/
  | transition (transition : Transition) (seen : Session)
  /-- What data of a form say to the user, such as the answer to a submission (table 246, 0x3a5ed2ab). -/
  | status (text : String)
  /-- The document that data of a form belong to is opened in the frame of a browser with this name (table 246: 0xa5acff9b, 0x7b7b3c7e). -/
  | openIn (frame : String) (file : Option FileSpecification)
  /-- Everything ends that plays for this document, which is closed (13.2.6.1, 0xa598207f). -/
  | endAll
  /-- Another document, a program, something that plays, a view of a model or a script. -/
  | other (action : Action)

/-! ## Forms -/

/-- The form of the document, with the fields of the page that is shown which it doesn't list. -/
def form? (session : Session) (viewer : Viewer) : Except Stop (Option Form) := do
  session.file.form? viewer.reading.limits viewer.reading.profile (← session.file.pages)[session.page]?

/-- The document after another state of its form, with the looks of the fields whose values are others (12.7.4.3, 0x4be06282), and the
scripts that compute further values then, in their order (table 224, 0x5ac81e6b; 12.6.3, 0x07099a0c). -/
def withForm (session : Session) (viewer : Viewer) (form : Form) : Except Stop (Session × List Effect) := do
  let limits := viewer.reading.limits
  let before := ((← session.form? viewer).map (·.fields)).getD []
  let isChanged (field : Field) : Bool := match before.find? (·.isSame field) with
    | some own => own.value? session.file.place != field.value? session.file.place
    | none => true
  let file := session.file.withForm form
  -- The widgets have their new entries only in the form that is read from the new document.
  let file ← match (← file.pages)[session.page]?, ← ({ session with file } : Session).form? viewer with
    | some page, some now => file.withLooks (page.context file { viewer.reading with occasion := .view } {} ⟨0, 0, 0, 0⟩) now isChanged
    | _, _ => pure file
  let scripts ← (form.calculations file.place).mapM fun (_, object) => Action.read file.place (file.place.follow object).entries limits
  return ({ session with file }, scripts.map .other)

/-- The data of a file in the document (12.7.6.4, 0xc11ef008; 12.7.7, 0x1aa986d1): their annotations, new pages and scripts, and then the
values. The scripts come out in the order of table 248, those that all others use first (0x82cc23ba, 0x8b1d6984, 0x9a696ace), and last what
the data say to the user and where the document is to be opened. The script for when it is known what the user may do comes with those
behind the import, since a document says that itself (0x2e268d75). -/
def withData (session : Session) (viewer : Viewer) (bytes : ByteArray) : Except Stop (Session × List Effect) := do
  let limits := viewer.reading.limits
  let read ← Fdf.read bytes limits viewer.decode
  let scripts ← read.scripts limits
  let script (text : String) : Effect := .other (.script text)
  let (data, file) ← read.broughtInto session.file viewer.find limits
  let session := { session with file }
  let (session, calculations) ← match ← file.form? limits with
    | some form => session.withForm viewer (data.importedIntoForm file.place form)
    | none => pure (session, [])
  return (session, scripts.forDocument.map (script ·.2) ++ (scripts.before.map script).toList ++ calculations
    ++ (scripts.after.map script).toList ++ (scripts.afterPermissions.map script).toList ++ (read.status?.map .status).toList
    ++ (read.frame?.map fun frame => .openIn frame read.target?).toList)

/-! ## What an action does -/

/-- One action, by its type (12.6.4). `click` is the annotation that was clicked, and where. -/
def does (session : Session) (viewer : Viewer) (click : Option (Annotation × Point)) (action : Action)
    : Except Stop (Session × List Effect) := do
  let file := session.file
  let place := file.place
  let limits := viewer.reading.limits
  match action with
  | .goTo goal isStructure => match ← GoTo.read? file goal isStructure with
    | some goal => return (← session.goTo viewer goal, [])
    | none => return (session, [])
  -- 12.6.4.5, 0xbbcc724a
  | .goToPart part =>
    let start := (place.find? (place.follow part).entries "Start").bind place.identifier?
    let pages ← file.pages
    let index := start.bind fun start => pages.findIdx? (·.identifier = start)
    return (index.elim session session.turnedTo, [])
  | .named name => return (((Action.pageAfter? name session.page (← file.pages).length).elim session session.turnedTo), [])
  -- 12.6.4.7, 0xd9cf4fca; table 209: 0xab871a43, 0xe3e86dfe, 0x45817ccb, 0x1308d7ec, 0xe8c1d444
  | .article none article bead =>
    let some article := Action.articleOf? place (← file.articles) article | return (session, [])
    let own := match place.follow bead with
      | .integer n => if 0 ≤ n then article.beads[n.toNat]? else none
      | _ => article.beads.find? fun one => place.identifier? bead = some one.identifier
    let some own := own | return (session, [])
    let pages ← file.pages
    let some index := own.page.bind fun page => pages.findIdx? (·.identifier = page) | return (session, [])
    match own.area with
    | some area => return (← (session.turnedTo index).fitted viewer (.rectangle area), [])
    | none => return (session.turnedTo index, [])
  | .uri uri isMap =>
    return (session, [.uri file.baseUri? (Action.uriAt uri isMap (click.map fun (annotation, p) => (annotation.area, p)))])
  -- 12.6.4.11, 0xe106bd5d; table 214: 0x48eb9e53, 0x0b6b6d77, 0x947af4ff
  | .hide targets isHidden =>
    let form ← session.form? viewer
    let all := targets.flatMap fun
      | .inl identifier => [identifier]
      | .inr name => match form with
        | none => []
        | some form => (form.fields.filter fun field => field.name == name || field.name.startsWith (name ++ ".")).flatMap fun field =>
            field.widgets.filterMap (·.1)
    return ({ session with file := all.foldl (fun file identifier => file.withFlag identifier 2 isHidden) file }, [])
  -- 12.6.4.13, 0xb9fe094a
  | .setStates states keepsRadioButtons =>
    let some viewing := Page.viewing? file (session.reading viewer) | return (session, [])
    let before := viewing.statesIn place viewer.reading.profile
    let after := Action.statesAfter place viewing.properties viewing.configuration states keepsRadioButtons before
    let switched := after.filter fun (group, isOn) => states.any (·.1 = group) || before.lookup group != some isOn
    return ({ session with byHand := switched ++ session.byHand.filter fun (group, _) => (switched.lookup group).isNone }, [])
  | .resetForm entries =>
    let some form ← session.form? viewer | return (session, [])
    return ← session.withForm viewer (form.reset place entries)
  | .submitForm entries =>
    let some form ← session.form? viewer | return (session, [])
    let profile := viewer.reading.profile
    -- Firefox's viewer sends no form (`docs/disagreements.md`).
    if profile = .firefox then return (session, [])
    match form.withoutValues place entries profile with
    | [] => return (session, [.submit (← form.submission place entries (click.map fun (annotation, p) => (annotation.area, p)) limits profile)])
    | missing => return (session, [.missing (missing.map (·.name))])
  | .importData other =>
    let data ← match other.embedded, other.target with
      | some own, _ => (own.contents place limits).map fun bytes => some (bytes, false)
      | none, .url uri => pure (viewer.fetch file.baseUri? uri)
      | none, .name name => pure (viewer.fetch file.baseUri? name.url)
      | none, .other _ => pure none
    match data with
    | some (_, true) => throw (.unsupported "data of a form in XFDF (ISO 19444-1)")
    | some (bytes, false) => return ← session.withData viewer bytes
    | none => return (session, [.other action])
  | .transition own => return (session, [.transition own session])
  | .rendition _ (some annotation) _ _ => return (session, if Action.canPlay place annotation then [.other action] else [])
  | .unknown _ => return (session, [])
  | action => return (session, [.other action])

/-- What is still to be done, one after the other. -/
inductive Step where
  | object (object : Object) (click : Option (Annotation × Point))
  | known (action : Action) (click : Option (Annotation × Point))
  /-- Another page is opened. -/
  | turn (page : Nat) (window : Option Window)

/-- What is done when the document leaves a page and when it comes to one, by what they and their annotations say (`Action.atClosing`,
`Action.atOpening`). -/
def closing (session : Session) (page : Page) : List Step :=
  (Action.atClosing (page.place session.file) page.entries ((page.annotations session.file).map (·.entries))).map (.object · none)
def opening (session : Session) (page : Page) : List Step :=
  (Action.atOpening none (page.place session.file) page.entries ((page.annotations session.file).map (·.entries))).map (.object · none)

/-- Actions with all that follow them, tracking whether any step turned pages. -/
def afterTurning (viewer : Viewer) : (fuel : Nat) → List Step → Session → Bool → Except Stop (Session × List Effect × Bool)
  | _, [], session, turned => .ok (session, [], turned)
  | 0, _, _, _ => .error (.limit "actions one after the other")
  | fuel + 1, step :: rest, session, turned => do
    let place := session.file.place
    let one (action : Action) (click : Option (Annotation × Point)) (next : List Step) : Except Stop (Session × List Effect × Bool) := do
      let (own, effects) ← session.does viewer click action
      if own.page = session.page then
        let (session, more, turned) ← afterTurning viewer fuel (next ++ rest) own turned
        return (session, effects ++ more, turned)
      let pages ← own.file.pages
      let closing := ((pages[session.page]?).map (closing own)).getD []
      let opening := ((pages[own.page]?).map (opening own)).getD []
      let (session, more, turned) ← afterTurning viewer fuel (closing ++ .turn own.page own.window :: opening ++ next ++ rest)
        { own with page := session.page, window := session.window } turned
      return (session, effects ++ more, turned)
    match step with
    | .turn page window => afterTurning viewer fuel rest { session with page, window } true
    | .known action click => one action click []
    | .object object click => match place.follow object with
      | .dictionary entries =>
        let next := match place.find? entries "Next" with
          | none => []
          | some next => match place.follow next with | .array items => items | _ => [next]
        one (← Action.read place entries viewer.reading.limits) click (next.map (.object · click))
      | _ => afterTurning viewer fuel rest session turned

/-- Actions with all that follow them, in their order (table 196: 0x6b8a92d8, 0x525aeaba): each before those of its own `Next`, and an array
from its first to its last. Where one leads to another page, the page that is left has its actions first, then the other one is opened, and
then come its own (table 198: 0x2d400a96). Actions that lead in a circle end with a limit. -/
def after (viewer : Viewer) (fuel : Nat) (steps : List Step) (session : Session) : Except Stop (Session × List Effect) := do
  let (session, effects, _) ← afterTurning viewer fuel steps session false
  return (session, effects)

/-- How many actions follow each other at most. -/
def most : Nat := 10000

/-- The field of a widget, with its form and the place of the widget among those of the field. -/
def fieldOf? (session : Session) (viewer : Viewer) (annotation : Annotation) : Except Stop (Option (Form × Field × Nat)) := do
  return (← session.form? viewer).bind fun form => form.fields.findSome? fun field =>
    (field.widgets.findIdx? fun (identifier, _) => identifier.isSome && identifier = annotation.identifier).map ((form, field, ·))

/-! ## The beginning, and clicks -/

/-- A document that is opened (table 29: 0x0779e66f, 0x8b237f79; 12.6.1, 0x23f0ad91). Before any script comes what it requires, if the viewer
looks at that (12.11.6, 0x6f237c3f; 12.11.1: 0xc2dfa115, 0x5c3469f7): then a document that asks for too much that isn't there goes no further, and
of its scripts those are left out that only ask for what the viewer knows by itself (tables 273 and 276: 0x8c118a5c, 0x54b572dd). Then come the
scripts that all others use (12.6.4.17, 0x6563aba7), what it says to show or to do first, and what its page and the annotations there do. -/
def opened (file : File) (viewer : Viewer) : Except Stop (Session × List Effect) := do
  let (goesOn, without) := match viewer.meets with
    | some canDo => (evaluate file.requirements canDo).2
    | none => (true, [])
  if !goesOn then throw (.unsupported "what the document requires (12.11)")
  if !viewer.runsScripts then
    if ← file.hasJavaScript? viewer.reading.limits then
      throw (.unsupported "JavaScript (12.6.4.17)")
  if !viewer.showsXfa && file.hasXfa? then
    throw (.unsupported "XFA (Annex K)")
  let scripts := (← file.scripts viewer.reading.limits).filter fun (name, _) => !(without.contains (textOf name))
  let (first, opening) : Session × List Step ← match ← file.opening with
    | .inl goal => do pure (← ({ file } : Session).goTo viewer goal, [])
    | .inr action => pure ({ file }, [.object (.dictionary action) none])
  let page := (← file.pages)[first.page]?
  let (session, effects, didTurn) ← afterTurning viewer most opening first false
  -- Where the action has turned to another page (even if a later step turned back), that page's opening actions have already run.
  let own := if !didTurn then (page.map (Session.opening session)).getD [] else []
  let (session, more) ← after viewer most own session
  return (session, scripts.map (.other ·.2) ++ effects ++ more)

/-- The topmost annotation at a point of the page that a user can click. One with the flag `ReadOnly` can be clicked like any other, as in both
viewers (`Annotation.isShown`). A widget whose field is read-only doesn't answer (table 227, 0x42404009), but covers what lies below it. -/
def hit? (session : Session) (viewer : Viewer) (p : Point) : Except Stop (Option Annotation) := do
  let file := session.file
  let some page := (← file.pages)[session.page]? | return none
  let context := page.context file (session.reading viewer) {} ⟨0, 0, 0, 0⟩
  let found ← (page.annotations file).reverse.findM? fun annotation => do
    let isOn ← Machine.isVisible context (context.place.find? annotation.entries "OC")
    return annotation.isHit context.place p viewer.reading.profile
      && annotation.isShown context.place false (annotation.appearance? context.place .normal).isSome isOn viewer.reading.profile
  let some annotation := found | return none
  let field := (← session.fieldOf? viewer annotation).map (·.2.1)
  return if field.all (·.canInteract context.place viewer.reading.profile) then some annotation else none

/-- What a click at a point of the page does (12.5.6.5, 12.5.6.19): a check box or a radio button changes its state, and the action of the
annotation is done. -/
def clicked (session : Session) (viewer : Viewer) (p : Point) : Except Stop (Session × List Effect) := do
  let some annotation ← session.hit? viewer p | return (session, [])
  let place := session.file.place
  let limits := viewer.reading.limits
  let (session, scripts) ← match ← session.fieldOf? viewer annotation with
    | some (form, field, which) =>
      if field.type place == "Btn" && !field.has place "Pushbutton" then
        let (states, value) := field.clicked place which
        let next : Field := { field with
          entries := ("V", .name value) :: field.entries.filter (·.1 != "V")
          widgets := (field.widgets.zip states).map fun ((identifier, widget), state) =>
            (identifier, ("AS", .name state) :: widget.filter (·.1 != "AS")) }
        session.withForm viewer { form with fields := form.fields.map fun one => if one.isSame field then next else one }
      else pure (session, [])
    | none => pure (session, [])
  let click := some (annotation, p)
  -- A link has an action with all that follow it, or a destination. `A` of a movie is no action.
  let steps : List Step ← match annotation.type, place.find? annotation.entries "A" with
    | "Link", none | "Sound", _ | "Movie", _ => do pure ((← annotation.activation? place limits).toList.map (.known · click))
    | _, _ => pure ((Action.triggered? place annotation.entries .up).toList.map (.object · click))
  let (session, effects) ← after viewer most steps session
  return (session, scripts ++ effects)

end Session

end Pdf
