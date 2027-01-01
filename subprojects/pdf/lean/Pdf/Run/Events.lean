import Pdf.Interactive.Events
import Pdf.Run.Page

/-!
# What somebody does to a document that is open (spec 070 FR16, FR17)

`"events"` of a request has one thing after the other: a click as `[x, y]` in hundredths of a point of the page that is shown then;
`{"in": <number>, "type": "<text>"}` for a text that is typed into the widget with this number, and with `"choose": [<places>]` options that are
chosen there; `{"in": <number>, "look": "<text>"}` for what a script wants its value to look like; `"leave"` for the end of that; `{"remove": <number>}`, `{"move": <number>, "by": [x, y]}` and `{"change": <number>, "to": "<text>"}` for
another annotation; `{"switch": <number>, "on": <true or false>}` for a group of optional content and `{"configuration": <place>}` for another
configuration of it; `{"see": [<pages>]}` for the pages that are seen; and `"save"`, `"print"` and `"close"`.
-/

namespace Pdf.Run.Events

open Protocol (Json)

/-- What a window is here, for whatever is fitted into it: as large as a sheet of paper of 8.5 by 11 inches at its own size. -/
def viewerOf (reading : Page.Reading) : Viewer := { reading, width := 816, height := 1056, unicode := Unicode.reference, runsScripts := true }

/-- A point as a request has it, in hundredths of a point. -/
def pointOf : Json → Except String Raster.Point
  | .arr [.num x, .num y] => .ok ⟨(x : Rat) / 100, (y : Rat) / 100⟩
  | _ => .error "a click is `[x, y]`"

def eventOf (event : Json) : Except String Session.Event := do
  let natOf (one : Json) : Except String Nat := match one.nat? with | some n => .ok n | none => .error "a place is a number from 0 on"
  match event with
  | .str "leave" => return .leave
  | .str "save" => return .use .save
  | .str "print" => return .use .print
  | .str "close" => return .use .close
  | .arr _ => return .click (← pointOf event)
  | _ =>
  if let some one := event.field? "remove" then return .edit (← natOf one, 0) .remove
  if let some one := event.field? "move" then
    let way ← pointOf ((event.field? "by").getD .null)
    return .edit (← natOf one, 0) (.move way.x way.y)
  if let (some one, some (.str text)) := (event.field? "change", event.field? "to") then return .edit (← natOf one, 0) (.say text)
  if let (some one, some (.bool isOn)) := (event.field? "switch", event.field? "on") then return .switch (← natOf one, 0) isOn
  if let some one := event.field? "configuration" then return .configure (← natOf one)
  if let (some one, some (.str text)) := (event.field? "in", event.field? "look") then return .look (← natOf one, 0) text
  match event.field? "see", event.field? "in", event.field? "type", event.field? "choose" with
    | some (.arr pages), _, _, _ => return .see (← pages.mapM natOf)
    | _, some widget, some (.str text), _ => return .type (← natOf widget, 0) text
    | _, some widget, _, some (.arr which) => return .choose (← natOf widget, 0) (← which.mapM natOf)
    | _, _, _, _ => throw "nobody knows this event"

def eventsOf (request : Json) : Except String (List Session.Event) := match request.field? "events" with
  | none => .ok []
  | some (.arr events) => events.mapM eventOf
  | _ => .error "`events` is a list"

/-- A document that is opened, after all these events, and what whoever shows it has to do after the last one. -/
def afterAll (file : File) (viewer : Viewer) (events : List Session.Event) : Except Stop (Session × List Session.Effect) := do
  let (session, _) ← Session.opened file viewer
  let (used, effects) ← events.foldlM (init := (({ session } : Session.Used), ([] : List Session.Effect))) fun (used, _) event => used.after viewer event
  return (used.session, effects)

def after (file : File) (viewer : Viewer) (events : List Session.Event) : Except Stop Session := return (← afterAll file viewer events).1

/-- The page that is shown then. -/
def page (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  let reading ← readingOf request
  let events ← eventsOf request
  return do
    let file ← file
    return orStop id do
    let session ← after (← file) (viewerOf reading) events
    Pages.answerFor session.file session.page request .view (session.reading (viewerOf reading))

/-- The format of a form that is sent, by its name. -/
def formatOf : SubmitFormat → String
  | .html _ => "html"
  | .fdf => "fdf"
  | .xfdf => "xfdf"
  | .pdf _ => "pdf"

/-- What is sent when the last of some things happens: nothing, or the format and the names of the fields (12.7.6.2). -/
def submits (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  let reading := { ← readingOf request with program := (Program.forText · (cutsMaps := true)) }
  let events ← eventsOf request
  return do
    let file ← file
    return orStop id do
    let (_, effects) ← afterAll (← file) (viewerOf reading) events
    return .obj [("sends", orNull id (effects.findSome? fun
      | .submit own => some (.arr [.str (formatOf own.format), .arr (own.values.map (.str ·.1))])
      | _ => none))]

/-- What each field of the document has then, by its name, or by the number of its object where it has none. Nobody sees a glyph, so that no program
of a font is needed. -/
def fields (request : Json) : Except String (IO Json) := do
  let file ← fileOf request
  let reading := { ← readingOf request with program := (Program.forText · (cutsMaps := true)) }
  let events ← eventsOf request
  return do
    let file ← file
    return orStop id do
    let viewer := viewerOf reading
    let session ← after (← file) viewer events
    let place := session.file.place
    let valueOf (field : Field) : Except Stop String := match field.value? place with
      | some (.name name) => .ok name
      | some (.array items) => .ok (" ".intercalate (items.filterMap fun item => textOf? (some (place.follow item))))
      | _ => return (← field.text? place viewer.reading.limits).getD ""
    let all := ((← session.form? viewer).map (·.fields)).getD []
    return .arr (← all.mapM fun field => do
      let own := if field.name == "" then s!"{(field.identifier.map (·.1)).getD 0}" else field.name
      return .arr [.str own, .str (← valueOf field)])

end Pdf.Run.Events
