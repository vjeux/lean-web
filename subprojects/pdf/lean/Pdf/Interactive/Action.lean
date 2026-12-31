import Pdf.Interactive.Annotation
import Pdf.Reach

/-!
# Actions (ISO 32000-2, 12.6)

What happens when somebody clicks on something, opens a page or closes a document. An action says what is to be done, and here it is read
and put in its order; doing it is for whoever shows the document, but for what changes the document itself.

Told to whoever writes files: 12.6.3, 0x9b1fc80f; 12.6.4.8, 0x5fd62632; 12.6.4.10, 0x702b1b16; table 208: 0xd3b462a9, 0xc5be2663; table 213,
0x9e47e75e.
-/

namespace Pdf

/-- The way from a document to another one that is inside of it or that it is inside of (12.6.4.4: 0x65450dc7, 0x23cac1c0, 0x3b3a4eb1,
0xc4927cd5; table 205): a step, and the way from there. -/
inductive TargetPath where
  /-- The document that is reached. -/
  | here
  | parent (rest : TargetPath)
  /-- A file of the tree `EmbeddedFiles`, by its name. -/
  | embedded (name : ByteArray) (rest : TargetPath)
  /-- One that is attached to a page: by an index or a destination, and by an index among its annotations or by the name of one. -/
  | attached (page : Nat ⊕ Object) (annotation : Nat ⊕ String) (rest : TargetPath)

/-- What to do with something that plays (tables 213 and 218). -/
inductive Playing where
  | play
  | stop
  | pause
  | resume
  /-- Go on where it was paused, or begin. -/
  | playOrResume
deriving Repr, DecidableEq

/-- What a user sees of another document: in a window of its own or not, or as the viewer likes (tables 203, 204 and 207: 0xedd378a3,
0x3a8637ee, 0x2e52fcd9, 0x2914a879). A file that is no PDF is always seen as the viewer likes (0xd3a26790). -/
abbrev InNewWindow := Option Bool

/-- An action by its type (table 201; 12.6.4). -/
inductive Action where
  /-- `GoTo`: `SD` comes before `D` (table 202, 0x7106ea11). -/
  | goTo (goal : Object) (isStructure : Bool)
  /-- `GoToR` (table 203, 0x4ea754ef). -/
  | goToOther (file : FileSpecification) (goal : Object) (isStructure : Bool) (inNewWindow : InNewWindow)
  /-- `GoToE`. -/
  | goToEmbedded (file : Option FileSpecification) (goal : Object) (path : TargetPath) (inNewWindow : InNewWindow)
  /-- `GoToDp`: a part of the document (14.12). -/
  | goToPart (part : Object)
  /-- `Launch` (table 207: 0xe6cd3bb9, 0xc0d7cf7f; table 208: 0xd931529c, 0x428aa22f, 0xca3feed6, 0x89e797b1). -/
  | launch (file : Option FileSpecification) (parameters : Option (ByteArray × String × String × String)) (inNewWindow : InNewWindow)
  /-- `Thread`: an article of a file and one of its beads (table 209, 0xd020dd51). -/
  | article (file : Option FileSpecification) (article bead : Object)
  | uri (uri : String) (isMap : Bool)
  /-- Table 212: 0x2fae7ee4, 0x22b0c361, 0x9ed53420: one that is repeated is never waited for. -/
  | sound (sound : Object) (volume : Rat) (isWaitedFor isRepeated isMixed : Bool)
  /-- Table 213: 0x9e994c1f, 0xb61d7b9d, 0xf44b83dd, 0x9168f2cd. -/
  | movie (annotation : Nat × Nat ⊕ String) (operation : Playing) (entries : Dictionary)
  /-- `Hide`: annotations, or fields by their names, to be hidden or shown (table 214, 0xc2a5a12e). -/
  | hide (targets : List (Nat × Nat ⊕ String)) (isHidden : Bool)
  /-- One of table 215, or a name that a viewer can know (12.6.4.12: 0xb54edee4, 0xdd7304e5; table 216, 0x3c12f0aa). -/
  | named (name : String)
  | submitForm (entries : Dictionary)
  | resetForm (entries : Dictionary)
  | importData (file : FileSpecification)
  /-- Groups with the state that each gets, or `none` for the other one than it has, in their order (12.6.4.13: 0x585d0eb8, 0x9d7fa771,
  0xc4c9c180; table 217, 0x238f14de). -/
  | setStates (states : List (Group × Option Bool)) (keepsRadioButtons : Bool)
  /-- Table 218: 0x6fb28471, 0x91b84e39; 12.6.4.14: 0x2ce8c1d6, 0xe27f9e67, 0x356ccf7f. -/
  | rendition (rendition : Option Object) (annotation : Option (Nat × Nat)) (operation : Option Playing) (script : Option String)
  | transition (transition : Transition)
  | goTo3DView (annotation : Option (Nat × Nat)) (view : Object)
  /-- `JavaScript` (12.6.4.17: 0xf9819e83, 0x8a43ff0e). -/
  | script (text : String)
  /-- Tables 222 and 223: 0x9a56a9d2, 0x964da728. -/
  | richMedia (annotation instance_ : Option (Nat × Nat)) (command : String) (arguments : List Object)
  /-- One that nobody knows, or that lacks what it needs. -/
  | unknown (type : String)

namespace Action

/-- A text in a string or in a stream (7.9.3), such as a script. -/
def longText? (place : Place) (object : Option Object) (limits : Limits) : Except Stop (Option String) :=
  match object.map place.follow with
  | some (.string bytes) => .ok (some (textOf bytes))
  | some (.stream entries data) => (decoded place entries data limits).map fun data => some (textOf data)
  | _ => .ok none

/-- `T` of table 204 and 205. -/
def targetPath (place : Place) (object : Option Object) : Except Fault TargetPath := do
  return (← place.chain (fun _ => some "T") object).foldr (init := .here) fun one rest =>
    let get := Gen.Target.get place (place.follow one).entries
    match get Gen.Target.R, get Gen.Target.N, get Gen.Target.P, get Gen.Target.A with
    | some (.name "P"), _, _, _ => .parent rest
    | some (.name "C"), some (.string name), _, _ => .embedded name rest
    | some (.name "C"), _, some page, some annotation =>
      let page := match page.natural? with | some n => .inl n | none => .inr page
      let annotation := match annotation.natural? with | some n => .inl n | none => .inr ((textOf? (some annotation)).getD "")
      .attached page annotation rest
    | _, _, _, _ => .here

/-- The groups of a `State` array, each with the last name before it. -/
def statesOf (place : Place) : List Object → (name : String) → List (Group × Option Bool)
  | [], _ => []
  | item :: rest, name => match place.follow item with
    | .name name => statesOf place rest name
    | .dictionary _ => match place.identifier? item with
      | some group => (group, if name == "ON" then some true else if name == "OFF" then some false else none) :: statesOf place rest name
      | none => statesOf place rest name
    | _ => statesOf place rest name

/-- Whether the text has a type of actions by this name (table 201). An action of any other type does nothing (12.6.4.1). -/
def isType (name : String) : Bool := Gen.actionTypes.any (·.name == name)

/-- What an action does (12.6.2, table 196). -/
def read (place : Place) (entries : Dictionary) (limits : Limits := {}) : Except Stop Action := do
  let type := nameIn ((place.find? entries "S").map place.follow)
  if !isType type then return .unknown type
  let file (entry : Entry) (table : Table) : Option FileSpecification := (table.get place entries entry).bind place.fileSpecification?
  let window (entry : Entry) (table : Table) : InNewWindow := match table.get place entries entry with
    | some (.boolean b) => some b
    | _ => none
  -- A name of an annotation or of a field.
  let target (item : Object) : Option (Nat × Nat ⊕ String) := match place.follow item with
    | .string name => some (.inr (textOf name))
    | .dictionary _ => (place.identifier? item).map .inl
    | _ => none
  let script ← match type with
    | "Rendition" => longText? place (Gen.RenditionAction.get place entries Gen.RenditionAction.JS) limits
    | "JavaScript" => longText? place (Gen.EcmaScriptAction.get place entries Gen.EcmaScriptAction.JS) limits
    | _ => pure none
  let path : TargetPath ←
    if type == "GoToE" then targetPath place (Gen.EmbeddedGoToAction.get place entries Gen.EmbeddedGoToAction.T) else pure .here
  return match type with
  | "GoTo" => match place.find? entries "SD", place.find? entries "D" with
    | some goal, _ => .goTo goal true
    | none, some goal => .goTo goal false
    | none, none => .unknown type
  | "GoToR" => match file Gen.RemoteGoToAction.F Gen.RemoteGoToAction, place.find? entries "SD", place.find? entries "D" with
    | some other, some goal, _ => .goToOther other goal true (window Gen.RemoteGoToAction.NewWindow Gen.RemoteGoToAction)
    | some other, none, some goal => .goToOther other goal false (window Gen.RemoteGoToAction.NewWindow Gen.RemoteGoToAction)
    | _, _, _ => .unknown type
  | "GoToE" => match place.find? entries "D" with
    | some goal =>
      .goToEmbedded (file Gen.EmbeddedGoToAction.F Gen.EmbeddedGoToAction) goal path
        (window Gen.EmbeddedGoToAction.NewWindow Gen.EmbeddedGoToAction)
    | none => .unknown type
  | "GoToDp" => match place.find? entries "Dp" with | some part => .goToPart part | none => .unknown type
  | "Launch" =>
    let win := (Gen.LaunchAction.get place entries Gen.LaunchAction.Win).map Object.entries
    let parameters := win.bind fun own =>
      let string (entry : Entry) (default : String) := (textOf? (Gen.WindowsLaunchParameters.get place own entry)).getD default
      match Gen.WindowsLaunchParameters.get place own Gen.WindowsLaunchParameters.F with
      | some (.string name) => some (name, string Gen.WindowsLaunchParameters.D "", string Gen.WindowsLaunchParameters.O "open",
          string Gen.WindowsLaunchParameters.P "")
      | _ => none
    let other := file Gen.LaunchAction.F Gen.LaunchAction
    let isOther := other.any (·.isPdf? place == some false)
    .launch other parameters (if isOther then none else window Gen.LaunchAction.NewWindow Gen.LaunchAction)
  | "Thread" => match place.find? entries "D" with
    | some goal => .article (file Gen.ThreadAction.F Gen.ThreadAction) goal ((place.find? entries "B").getD (.integer 0))
    | none => .unknown type
  | "URI" => match Gen.UriAction.get place entries Gen.UriAction.URI with
    | some (.string bytes) =>
      .uri ((String.fromUTF8? bytes).getD (textOf bytes)) (flagOf (Gen.UriAction.get place entries Gen.UriAction.IsMap))
    | _ => .unknown type
  | "Sound" =>
    let get := Gen.SoundAction.get place entries
    match get Gen.SoundAction.Sound with
    | some own =>
      let isRepeated := flagOf (get Gen.SoundAction.Repeat)
      .sound own (((get Gen.SoundAction.Volume).bind Object.number?).getD 1) (!isRepeated
          && flagOf (get Gen.SoundAction.Synchronous)) isRepeated (flagOf (get Gen.SoundAction.Mix))
    | none => .unknown type
  | "Movie" =>
    let get := Gen.MovieAction.get place entries
    let operation : Playing := match nameIn (get Gen.MovieAction.Operation) with
      | "Stop" => .stop
      | "Pause" => .pause
      | "Resume" => .resume
      | _ => .play
    match (place.find? entries "Annotation").bind place.identifier?, textOf? (get Gen.MovieAction.T) with
    | some identifier, _ => .movie (.inl identifier) operation entries
    | none, some title => .movie (.inr title) operation entries
    | none, none => .unknown type
  | "Hide" =>
    let targets := match (place.find? entries "T"), (place.find? entries "T").map place.follow with
      | _, some (.array items) => items.filterMap target
      | some one, _ => (target one).toList
      | _, _ => []
    .hide targets (Gen.HideAction.get place entries Gen.HideAction.H != some (.boolean false))
  | "Named" => .named (nameIn (Gen.NamedAction.get place entries Gen.NamedAction.N))
  | "SubmitForm" => .submitForm entries
  | "ResetForm" => .resetForm entries
  | "ImportData" => match file Gen.ImportDataAction.F Gen.ImportDataAction with | some other => .importData other | none => .unknown type
  | "SetOCGState" =>
    let states := match Gen.SetOcgStateAction.get place entries Gen.SetOcgStateAction.State with
      | some (.array items) => statesOf place items "ON"
      | _ => []
    .setStates states (Gen.SetOcgStateAction.get place entries Gen.SetOcgStateAction.PreserveRB != some (.boolean false))
  | "Rendition" =>
    let get := Gen.RenditionAction.get place entries
    let operation : Option Playing := match get Gen.RenditionAction.OP with
      | some (.integer 0) => some .play
      | some (.integer 1) => some .stop
      | some (.integer 2) => some .pause
      | some (.integer 3) => some .resume
      | some (.integer 4) => some .playOrResume
      | _ => none
    if operation.isNone && script.isNone then .unknown type
    else .rendition (place.find? entries "R") ((place.find? entries "AN").bind place.identifier?) operation script
  | "Trans" => match Gen.TransitionAction.get place entries Gen.TransitionAction.Trans with
    | some (.dictionary own) => .transition (Transition.read place own)
    | _ => .unknown type
  | "GoTo3DView" => match place.find? entries "V" with
    | some view => .goTo3DView ((place.find? entries "TA").bind place.identifier?) view
    | none => .unknown type
  | "JavaScript" => match script with | some text => .script text | none => .unknown type
  | "RichMediaExecute" => match Gen.RichMediaExecuteAction.get place entries Gen.RichMediaExecuteAction.CMD with
    | some (.dictionary command) =>
      let arguments := match Gen.RichMediaCommand.get place command Gen.RichMediaCommand.A with
        | some (.array items) => items
        | some one => [one]
        | none => []
      .richMedia ((place.find? entries "TA").bind place.identifier?) ((place.find? entries "TI").bind place.identifier?)
          ((textOf? (Gen.RichMediaCommand.get place command Gen.RichMediaCommand.C)).getD "") arguments
    | _ => .unknown type
  | _ => .unknown type

/-- An action and all that follow it, in their order (table 196: 0x6b8a92d8, 0x525aeaba): each before those of its own `Next`, and an array
from its first to its last. -/
def sequence (place : Place) (limits : Limits := {}) : (fuel : Nat) → List Object → Except Stop (List Action)
  | 0, _ => .error (.limit "actions one after the other")
  | _, [] => .ok []
  | fuel + 1, object :: rest => match place.follow object with
    | .dictionary entries => do
      let next := match place.find? entries "Next" with
        | none => []
        | some next => match place.follow next with | .array items => items | _ => [next]
      return (← read place entries limits) :: (← sequence place limits fuel (next ++ rest))
    | _ => sequence place limits fuel rest

/-- Whether something is drawn between two actions of a sequence: only where a transition is, and then with it (12.6.4.15: 0x6b99f6fe,
0x40f84e61, 0x58af47de). -/
def shownWith : Action → Option Transition
  | transition own => some own
  | _ => none

/-- The page after a named action, by its index (table 215): it does nothing for a name that nobody knows, and at the end of the
document. -/
def pageAfter? (name : String) (current count : Nat) : Option Nat := match name with
  | "NextPage" => if current + 1 < count then some (current + 1) else none
  | "PrevPage" => if current = 0 then none else some (current - 1)
  | "FirstPage" => if count = 0 then none else some 0
  | "LastPage" => if count = 0 then none else some (count - 1)
  | _ => none

/-- spec 070 FR16: all names of table 215 lead to a page. -/
theorem all_named_actions : Gen.namedActions.all (fun one => (pageAfter? one.name 1 3).isSome) = true := by decide +kernel

/-- The states of the groups after a set-OCG-state action (table 217: 0xa5a9dd79, 0x7e02c3f0, 0x84bb2082): one after the other, and one that
is switched on switches off all others that are in a list of `RBGroups` with it. -/
def statesAfter (place : Place) (properties : Dictionary) (states : List (Group × Option Bool)) (keepsRadioButtons : Bool)
    (before : GroupStates) : GroupStates :=
  let configuration := (((place.find? properties "D").map place.follow).map Object.entries).getD []
  states.foldl (init := before) fun before (group, state) =>
    let isOn := state.getD !((before.lookup group).getD true)
    if keepsRadioButtons then OptionalContent.switched place properties configuration group isOn before
    else (group, isOn) :: before.filter (·.1 ≠ group)

/-! ## A URI (12.6.4.8) -/

/-- The URI of an action with the place that was clicked (0xb95ad4f8, 0xfdd324eb, 0x5fb560ee; table 210, 0xf3efd5d1): how far it is to the
right of the upper left corner of the annotation and below it, in whole numbers. It counts only where an annotation was clicked. -/
def uriAt (uri : String) (isMap : Bool) (click : Option (Rectangle × Raster.Point)) : String :=
  match isMap, click with
  | true, some (area, p) => s!"{uri}?{(p.x - area.left + 1 / 2).floor},{(area.top - p.y + 1 / 2).floor}"
  | _, _ => uri

/-- What a relative URI is relative to (table 211: 0x88edcd04, 0x876d047a), in an action and wherever else one stands: the base that the
catalog says, or the place of the document. -/
def _root_.Pdf.File.baseUri? (file : File) : Option String := do
  let entries := (← Gen.Catalog.get file.place file.catalog Gen.Catalog.URI).entries
  textOf? (Gen.Uri.get file.place entries Gen.Uri.Base)

/-! ## When they are done (12.6.3) -/

/-- What can make an action happen (tables 197 to 200), by the key that it has. -/
inductive Trigger where
  /-- For an annotation: `E` and `X`, `D` and `U`, `Fo` and `Bl`, `PO` and `PC`, `PV` and `PI` (table 197: 0x36667468, 0xd536667b,
  0x38c54ee0, 0xb6cbec44, 0xc8e608bd, 0x9fe5419e, 0x84540684, 0xabf399fa, 0x994f09ae, 0x135af709). -/
  | enter | exit | down | up | focus | blur | pageOpened | pageClosed | pageSeen | pageHidden
  /-- For a page: `O` and `C` (table 198: 0x3a94a690, 0x9aa93f84). -/
  | opened | closed
  /-- For a field: `K`, `F`, `V` and `C` (table 199: 0x7de5dfc5, 0x3657baef, 0xeea8163b, 0x7dd1690c). -/
  | keystroke | format | validate | calculate
  /-- For a document: `WC`, `WS`, `DS`, `WP` and `DP` (table 200: 0x15d90067, 0xcaa48e14, 0x377ecb76, 0xe11ffdc0, 0x646996f3; table 29,
  0xd4552513). -/
  | willClose | willSave | didSave | willPrint | didPrint
deriving Repr, DecidableEq

def Trigger.key : Trigger → String
  | enter => "E" | exit => "X" | down => "D" | up => "U" | focus => "Fo" | blur => "Bl" | pageOpened => "PO" | pageClosed => "PC"
  | pageSeen => "PV" | pageHidden => "PI"
  | opened => "O" | closed => "C" | keystroke => "K" | format => "F" | validate => "V" | calculate => "C"
  | willClose => "WC" | willSave => "WS" | didSave => "DS" | willPrint => "WP" | didPrint => "DP"

/-- What happens to a pointing device (12.6.3: 0x57d91fe6, 0x8a907600, 0x15088bdb): it goes to an annotation or to none, or its button is
pressed or released. -/
inductive PointerEvent where
  | moves (to : Option Nat)
  | presses
  | releases
deriving Repr, DecidableEq

/-- What is known of such a device: which annotation is below it, which one it has entered and not left yet, whether its button is down, and
the annotation in which it was pressed. -/
structure Pointer where
  over : Option Nat := none
  entered : Option Nat := none
  isDown : Bool := false
  pressed : Option Nat := none
deriving Repr, DecidableEq

/-- What an annotation below the pointer gets when it can be entered, which is only while the button is up (0x520a384b). -/
def Pointer.entering (pointer : Pointer) : Pointer × List (Nat × Trigger) :=
  if pointer.isDown || pointer.over = pointer.entered then (pointer, [])
  else ({ pointer with entered := pointer.over }, pointer.over.toList.map (·, Trigger.enter))

/-- What makes actions happen then, each with its annotation, one after the other. Only what was entered is left (0x667068be), and that
before another one is entered (0xc99b3638). The button is released on an annotation only if it was pressed there, which it has entered then
(0x5c769e8d). -/
def Pointer.after (pointer : Pointer) (event : PointerEvent) : Pointer × List (Nat × Trigger) :=
  match event with
  | .moves to =>
    let stays := to = pointer.entered
    let left := if stays then [] else pointer.entered.toList.map (·, Trigger.exit)
    let (next, more) := Pointer.entering { pointer with over := to, entered := if stays then to else none }
    (next, left ++ more)
  | .presses => ({ pointer with isDown := true, pressed := pointer.entered }, pointer.entered.toList.map (·, Trigger.down))
  | .releases =>
    let (next, more) := Pointer.entering { pointer with isDown := false, pressed := none }
    (next, more ++ if pointer.pressed = pointer.over then pointer.pressed.toList.map (·, Trigger.up) else [])

/-- The action that a dictionary has for a trigger, in its `AA` (table 31, 0x9e2183fb). `A` of an annotation comes before `U` (tables 176
and 190: 0x277bcd70, 0xea2ecfb0), and those for the input focus are for widgets alone (table 197, `Fo` and `Bl`). -/
def triggered? (place : Place) (entries : Dictionary) (trigger : Trigger) : Option Object :=
  let own := (((place.find? entries "AA").map place.follow).map Object.entries).getD []
  match trigger with
  | .up => place.find? entries "A" <|> place.find? own trigger.key
  | .focus | .blur =>
    if (place.find? entries "Subtype").map place.follow == some (.name "Widget") then place.find? own trigger.key else none
  | _ => place.find? own trigger.key

/-- What is done when a page is opened, in its order (table 197, 0xa3dd7a4e; table 198, 0xef2b3d9a): the action of the document if it has
just been opened, that of the page, and those of its annotations. -/
def atOpening (opening : Option Object) (place : Place) (page : Dictionary) (annotations : List Dictionary) : List Object :=
  opening.toList ++ (triggered? place page .opened).toList ++ annotations.filterMap (triggered? place · .pageOpened)

/-- What is done when a page is closed, before another one is opened (table 197, 0x3a628cb6; table 198, 0x2d400a96). -/
def atClosing (place : Place) (page : Dictionary) (annotations : List Dictionary) : List Object :=
  annotations.filterMap (triggered? place · .pageClosed) ++ (triggered? place page .closed).toList

/-- The scripts that a document has for all others, which run when it is opened, in the order of their names (12.6.4.17, 0x6563aba7). -/
def _root_.Pdf.File.scripts (file : File) (limits : Limits := {}) : Except Stop (List (ByteArray × Action)) := do
  (← file.namesOf "JavaScript").mapM fun (name, object) => do
    return (name, ← read file.place (file.place.follow object).entries limits)

/-- The article that a thread action means (12.6.4.7, 0x97b0e6fb; table 209, 0x97b0e6fb): an index, a title, of which the first counts, or
its first bead. -/
def articleOf? (place : Place) (articles : List Article) (thread : Object) : Option Article := match place.follow thread with
  | .integer n => (Object.integer n).natural?.bind (articles[·]?)
  | .string title => articles.find? fun article => (textOf? ((place.find? article.information "Title").map place.follow))
      == some (textOf title)
  | .dictionary entries => do
    let first ← (place.find? entries "F").bind place.identifier?
    articles.find? fun article => article.beads.head?.any (·.identifier = first)
  | _ => none

/-- Which view of a 3D annotation is meant after another one (12.6.4.16: 0x7909515c, 0x88dc5c7a): `F`, `L`, `N`, `P` or `D`, around the
list, and the default one where the last view was not one of it. -/
def viewAfter (name : String) (last : Option Nat) (default count : Nat) : Nat := match name, last with
  | "F", _ => 0
  | "L", _ => count - 1
  | "N", some i => if i + 1 < count then i + 1 else 0
  | "P", some i => if i = 0 then count - 1 else i - 1
  | _, _ => default

/-- Whether a rendition action can be done (12.6.4.14, 0x5dc2e75d; 0x1be5d64d is for whoever shows it): its annotation is on the page that
it names (12.5.6.18: 0xc691ec18, 0x5add3892). -/
def canPlay (place : Place) (annotation : Nat × Nat) : Bool :=
  let entries := (place.follow (.reference annotation.1 annotation.2)).entries
  let page := ((place.find? entries "P").map place.follow).map Object.entries
  match page.bind (place.find? · "Annots") |>.map place.follow with
  | some (.array items) => items.any fun item => place.identifier? item = some annotation
  | _ => false

end Action

end Pdf
