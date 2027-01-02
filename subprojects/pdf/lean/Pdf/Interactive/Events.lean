import Pdf.Interactive.Session

/-!
# What happens to an open document beside clicks (ISO 32000-2, 12.6.3 and 12.7.5)

A user types into a field, chooses options, goes to another field and on to other pages, and then saves the document, prints it or closes it.
Each of these is an event for which the document can have actions. They come out in the order in which they are to be done, and what an action
of the document's own does to it is done here. A script is for whoever runs it (12.6.4.17): it can refuse what was typed, so that whoever shows
the document asks the script first and does not commit the value then.
-/

namespace Pdf.Session

open Raster (Point)

/-- The actions of a dictionary for some triggers, one after the other, with all that follow them. -/
def triggered (session : Session) (viewer : Viewer) (entries : Dictionary) (triggers : List Action.Trigger) :
    Except Stop (Session × List Effect) :=
  after viewer most (triggers.filterMap fun trigger => (Action.triggered? session.file.place entries trigger).map (.object · none)) session

/-! ## Fields that are filled in (12.7.5.3, 12.7.5.4) -/

/-- A value that a user has given a field and that isn't committed yet: what is typed or chosen so far. -/
structure Draft where
  /-- The widget, by its object. -/
  widget : Nat × Nat
  /-- The entries of the field for its value, in place of `V` and `I`. -/
  value : Dictionary

/-- The widget that a user fills in, if its field is not only to be read (table 227). The flags `Locked` and `LockedContents` of the widget don't
count, but for Firefox's viewer where it has both: that one shows no text and no choice which is locked so, and a user finds nothing to fill in
(`docs/spec-issues/pdf-flags-that-lock-annotations.md`). -/
def filled? (session : Session) (viewer : Viewer) (widget : Nat × Nat) : Except Stop (Option (Form × Field × Annotation)) := do
  let some page := (← session.file.pages)[session.page]? | return none
  let some annotation := (page.annotations session.file).find? (·.identifier = some widget) | return none
  let place := session.file.place
  let isLocked := viewer.reading.profile = .firefox && annotation.has place .locked && annotation.has place .lockedContents
  return (← session.fieldOf? viewer annotation).bind fun (form, field, _) =>
    if field.has place "ReadOnly" || isLocked then none else some (form, field, annotation)

/-- Whether a text goes beyond what its field shows, with the font and the size that its string `DA` says: a line that is too wide, or lines that
are too high together. With the size 0 a text of one line is made small enough, and one of several lines is never smaller than 4. -/
def overflows (session : Session) (viewer : Viewer) (form : Form) (field : Field) (annotation : Annotation) (text : String) : Except Stop Bool := do
  let place := session.file.place
  let some page := (← session.file.pages)[session.page]? | return false
  let context := page.context session.file viewer.reading {} ⟨0, 0, 0, 0⟩
  let appearance ← field.textAppearance place annotation.entries context.limits
  let isMultiline := field.has place "Multiline"
  if appearance.size = 0 && !isMultiline then return false
  let fonts := (((place.find? (withFont place (form.resources place) appearance.font) "Font").map place.follow).map Object.entries).getD []
  let some object := place.find? fonts appearance.font | throw (.wrong ⟨0, .font⟩)
  let font ← Font.read place context.predefined object context.limits (if context.isForScreen then some context.profile else none)
  let program ← context.program font
  let (leading, _) := font.lineMetrics program
  let (_, _, turns) := widgetFrame place annotation.entries
  let area := annotation.area
  let (width, height) := if turns % 2 = 1 then (area.height, area.width) else (area.width, area.height)
  let padding := 4 * (annotation.border place).width
  let size := if appearance.size = 0 then 4 else appearance.size
  let lines ← (((text.replace "\r\n" "\n").replace "\r" "\n").splitOn "\n").mapM (setText font (← font.codes program context.unicode))
  let wide (all : List (List SetCharacter)) : Bool := all.any fun line => decide (width - padding < (line.map (·.width)).sum * size)
  if !isMultiline then return wide lines
  return height - padding < (lines.flatMap (brokenLines ((width - padding) / size))).length * leading * size

/-- As much of a text as a field takes that must not scroll (table 231, `DoNotScroll`: 0x21df691d, 0x018c723a), character after character: once it
is full it takes no more. In Chromium's viewer it is full when something of the text is not seen any more, so that one character more stands in
it (`docs/open-points.md`). Firefox's viewer takes any text, and only shows no bar to scroll with. -/
def fitting (session : Session) (viewer : Viewer) (form : Form) (field : Field) (annotation : Annotation) (text : String) : Except Stop String := do
  let place := session.file.place
  let profile := viewer.reading.profile
  if field.type place != "Tx" || !field.has place "DoNotScroll" || (field.cells? place).isSome || profile = .firefox then return text
  let (_, taken) ← text.toList.foldlM (init := (false, "")) fun (isFull, taken) c => do
    if isFull then return (true, taken)
    let next := taken.push c
    if !(← session.overflows viewer form field annotation next) then return (false, next)
    return (true, if profile = .chromium then next else taken)
  return taken

/-- A text that a user types into a field, in place of the one that is there: as much of it as the field takes (`Field.typed`, `fitting`). `K` of the
field is asked about it (table 199, 0x7de5dfc5). Nothing comes out for a field that takes no text. -/
def types (session : Session) (viewer : Viewer) (widget : Nat × Nat) (text : String) : Except Stop (Option Draft × Session × List Effect) := do
  let some (form, field, annotation) ← session.filled? viewer widget | return (none, session, [])
  if !field.takesText session.file.place then return (none, session, [])
  let text ← session.fitting viewer form field annotation (field.typed session.file.place text)
  let (after, effects) ← session.triggered viewer field.entries [.keystroke]
  return (some { widget, value := [("V", Write.text text)] }, after, effects)

/-- The value of a field that a user has finished with (tables 199 and 224: 0xeea8163b, 0x3657baef, 0x7dd1690c, 0x5ac81e6b): `V` of the field
is asked about it, then it is the field's, then the fields that are computed from others are, and then `F` says how it is to look: whoever runs that
script gives its text to `shows`, and until then the field shows its value as it is. -/
def commits (session : Session) (viewer : Viewer) (draft : Draft) : Except Stop (Session × List Effect) := do
  let some (form, field, _) ← session.filled? viewer draft.widget | return (session, [])
  let (session, asked) ← session.triggered viewer field.entries [.validate]
  let next : Field := { field with entries := draft.value ++ field.entries.filter fun (key, _) => !["V", "I"].contains key }
  let (session, computed) ← session.withForm viewer { form with
    fields := form.fields.map fun one => if one.isSame field then next else one }
  let (session, formatted) ← session.triggered viewer field.entries [.format]
  return (session, asked ++ computed ++ formatted)

/-- The document after the script `F` has said how the value of a field is to look (table 199: 0x3657baef, 0xf3d1c5f0): all widgets of the field are made
anew with this text, and its value stays. -/
def shows (session : Session) (viewer : Viewer) (widget : Nat × Nat) (text : String) : Except Stop Session := do
  let file := session.file
  let some page := (← file.pages)[session.page]? | return session
  let some annotation := (page.annotations file).find? (·.identifier = some widget) | return session
  let some (form, field, _) ← session.fieldOf? viewer annotation | return session
  let context := page.context file { viewer.reading with occasion := .view } {} ⟨0, 0, 0, 0⟩
  return { session with file := ← file.withLooks context form (·.isSame field) (some text) }

/-- Options of a choice field that a user chooses, by their places (`Field.chosen`). The value is the field's at once where the field says so
(table 233, `CommitOnSelChange`: 0x5c90a19a, 0x11b7850f), and otherwise when the user leaves it (0x2d0b760e): then it comes out as a draft. -/
def chooses (session : Session) (viewer : Viewer) (widget : Nat × Nat) (which : List Nat) : Except Stop (Option Draft × Session × List Effect) := do
  let some (_, field, _) ← session.filled? viewer widget | return (none, session, [])
  let place := session.file.place
  if field.type place != "Ch" then return (none, session, [])
  let draft : Draft := { widget, value := field.chosen place which }
  let (session, asked) ← session.triggered viewer field.entries [.keystroke]
  if !field.has place "CommitOnSelChange" then return (some draft, session, asked)
  let (session, effects) ← session.commits viewer draft
  return (none, session, asked ++ effects)

/-- The input focus goes from one widget to another one, or away from all (table 197, `Fo` and `Bl`: 0xc8e608bd, 0x9fe5419e), and what was typed
or chosen in the first is its value then (0x2d0b760e). -/
def focuses (session : Session) (viewer : Viewer) (draft : Option Draft) (old new : Option (Nat × Nat)) : Except Stop (Session × List Effect) := do
  let entries (session : Session) (widget : Option (Nat × Nat)) : Dictionary :=
    ((widget.bind (session.file.objects[·]?)).map Object.entries).getD []
  let (session, committed) ← match draft with | some draft => session.commits viewer draft | none => pure (session, [])
  let (session, left) ← session.triggered viewer (entries session old) [.blur]
  let (session, entered) ← session.triggered viewer (entries session new) [.focus]
  return (session, committed ++ left ++ entered)

/-! ## Annotations that are changed (12.5.3) -/

/-- What a user does to an annotation that is no field: it goes away, it goes to another place, so far to the right and up, or it says something else. -/
inductive Edit where
  | remove
  | move (dx dy : Rat)
  | say (text : String)
deriving Repr, DecidableEq

/-- The document after a user has changed an annotation, or as it was where its flags or the viewer don't let them (`Annotation.canChange`). A text that
stands on the page by itself has an appearance that says the old one, so that goes away (12.5.6.6). -/
def edits (session : Session) (viewer : Viewer) (identifier : Nat × Nat) (edit : Edit) : Except Stop Session := do
  let file := session.file
  let some page := (← file.pages)[session.page]? | return session
  let some annotation := (page.annotations file).find? (·.identifier = some identifier) | return session
  if annotation.type == "Widget" then return session
  let can := annotation.canChange file.place viewer.reading.profile
  let changed (file : File) : Session := { session with file }
  match edit with
  | .remove => return if can .annotation then changed (file.withoutAnnotation page identifier) else session
  | .move dx dy => return if can .annotation then changed (file.withEntries identifier (annotation.moved file.place dx dy)) else session
  | .say text =>
    if !can .contents then return session
    let old := if annotation.type == "FreeText" then ["Contents", "RC", "AP"] else ["Contents", "RC"]
    let left := annotation.entries.filter fun (key, _) => !old.contains key
    return changed (file.withEntries identifier (("Contents", Write.text text) :: left))

/-! ## Pages that are seen (12.6.3: 0xa57527fa, 0x769fa631) -/

/-- What the annotations do of pages that come into view, and of those that go out of it, each time when a viewer scrolls or turns to another
page (table 197, `PV` and `PI`: 0x994f09ae, 0x135af709): first those that are no longer seen. This goes by what is seen, and not by which page
is the current one, for which a page has `O` and `C`. -/
def sees (session : Session) (viewer : Viewer) (before now : List Nat) : Except Stop (Session × List Effect) := do
  let pages ← session.file.pages
  let of (indexes : List Nat) (trigger : Action.Trigger) : List Step := indexes.flatMap fun index => ((pages[index]?).map fun page =>
    (page.annotations session.file).filterMap fun annotation =>
      (Action.triggered? session.file.place annotation.entries trigger).map (Step.object · none)).getD []
  after viewer most (of (before.filter (!now.contains ·)) .pageHidden ++ of (now.filter (!before.contains ·)) .pageSeen) session

/-! ## The document as a whole (table 200) -/

/-- What a user does with the whole document. -/
inductive Use where
  | save
  | print
  | close
deriving Repr, DecidableEq

/-- What is done before a document is saved, printed or closed, and what after it (table 200: 0xcaa48e14, 0x377ecb76, 0xe11ffdc0, 0x646996f3,
0x15d90067). Before a document is closed, the actions of its page for that are done, too (table 198, 0x2d400a96). Then everything ends that it
plays (13.2.6.1, 0xa598207f), which is the last effect: nothing comes after it. -/
def uses (session : Session) (viewer : Viewer) (use : Use) : Except Stop ((Session × List Effect) × (Session × List Effect)) := do
  let catalog := session.file.catalog
  let (earlier, later) : List Action.Trigger × List Action.Trigger := match use with
    | .save => ([.willSave], [.didSave])
    | .print => ([.willPrint], [.didPrint])
    | .close => ([.willClose], [])
  let (first, before) ← session.triggered viewer catalog earlier
  match use with
  | .close =>
    let page := (← first.file.pages)[first.page]?
    let (last, more) ← after viewer most ((page.map first.closing).getD []) first
    return ((last, before ++ more), (last, [.endAll]))
  | _ => return ((first, before), ← first.triggered viewer catalog later)

/-! ## One thing after the other -/

/-- A document in the hands of a user: what is shown of it, the widget that has the input focus, what was typed or chosen there and isn't its value
yet, and the pages that are seen. -/
structure Used where
  session : Session
  focus : Option (Nat × Nat) := none
  draft : Option Draft := none
  seen : List Nat := []

/-- What a user does: a click, a text typed into a widget or options chosen there, leaving the one that has the focus, changing another annotation,
switching a group of optional content or choosing another configuration of it, scrolling to other pages, and something with the whole document. What a
script says of the look of a field comes between them. -/
inductive Event where
  | click (p : Point)
  | type (widget : Nat × Nat) (text : String)
  | choose (widget : Nat × Nat) (which : List Nat)
  | look (widget : Nat × Nat) (text : String)
  | leave
  | edit (annotation : Nat × Nat) (edit : Edit)
  | switch (group : Group) (isOn : Bool)
  | configure (chosen : Nat)
  | see (pages : List Nat)
  | use (use : Use)
deriving Repr, DecidableEq

/-- The document after the focus has gone to another widget, or to none. Nothing happens where it stays. -/
def Used.withFocus (used : Used) (viewer : Viewer) (next : Option (Nat × Nat)) : Except Stop (Used × List Effect) := do
  if used.focus = next && next.isSome then return (used, [])
  let (session, effects) ← used.session.focuses viewer used.draft used.focus next
  return ({ used with session, focus := next, draft := none }, effects)

/-- The document after something that a user does, and what whoever shows it has to do then. Before the whole document is used, the value that
somebody is giving a field is the field's. -/
def Used.after (used : Used) (viewer : Viewer) (event : Event) : Except Stop (Used × List Effect) := do
  let filling (widget : Nat × Nat) (fill : Session → Except Stop (Option Draft × Session × List Effect)) : Except Stop (Used × List Effect) := do
    let (used, first) ← used.withFocus viewer widget
    let (draft, session, effects) ← fill used.session
    return ({ used with session, draft := draft <|> used.draft }, first ++ effects)
  match event with
  | .click p =>
    let widget := (← used.session.hit? viewer p).bind fun one => if one.type == "Widget" then one.identifier else none
    let (used, first) ← used.withFocus viewer widget
    let (session, effects) ← used.session.clicked viewer p
    return ({ used with session }, first ++ effects)
  | .type widget text => filling widget (·.types viewer widget text)
  | .choose widget which => filling widget (·.chooses viewer widget which)
  | .look widget text => return ({ used with session := ← used.session.shows viewer widget text }, [])
  | .leave => used.withFocus viewer none
  | .edit annotation edit => return ({ used with session := ← used.session.edits viewer annotation edit }, [])
  | .switch group isOn => return ({ used with session := used.session.switchesGroup viewer group isOn }, [])
  | .configure chosen => return ({ used with session := used.session.withConfiguration chosen }, [])
  | .see pages =>
    let (session, effects) ← used.session.sees viewer used.seen pages
    return ({ used with session, seen := pages }, effects)
  | .use what =>
    let (used, first) ← used.withFocus viewer none
    let ((_, before), (session, after)) ← used.session.uses viewer what
    return ({ used with session }, first ++ before ++ after)

end Pdf.Session
