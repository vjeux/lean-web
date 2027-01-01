import Pdf.DocumentTest
import Pdf.Interactive.Reference
import Pdf.Interactive.Session

/-!
# What a field, an action and a click make of a document (ISO 32000-2, 8.10.4, 12.5.6, 12.6 and 12.7)
-/

namespace Pdf.SessionTest

open Raster (Point)
open DocumentTest PageTest

def text (value : String) : Object := DocumentTest.text value

def viewer : Viewer := { reading := DocumentTest.reading, width := 100, height := 100, resolution := 72, unicode := Unicode.reference }

/-- The colors at some points of a page after something was done, from its lower left corner. -/
def colorsAt (session : Session) (points : List (Rat × Rat)) (reading : Page.Reading := viewer.reading) : Option (List (List Rat)) := do
  let page ← (← session.file.pages.toOption)[session.page]?
  let box ← page.shownBox? session.file
  let (matrix, _, _) := Page.toDevice box 0 1
  let reading := { reading with byHand := session.byHand }
  let marks ← (page.allMarks session.file reading matrix box).toOption
  let context := page.context session.file reading matrix box
  let (layers, _) ← (Layer.ofMarks context context.limits.depth context.limits.operators marks).toOption
  points.mapM fun (x, y) => (Render.pageAt { device := screen, place := context.place } [1, 1, 1] false none layers ⟨x, 100 - y⟩).toOption

/-- A field that is its own widget, in `[10 10 90 30]`, with a form whose font has the letters `a` and `b`. -/
def field? (type : String) (more : Dictionary) (form : Dictionary := []) (rectangle : List Int := [10, 10, 90, 30]) : Option File :=
  file? [("AcroForm", .dictionary ([("Fields", .array [.reference 10 0]), ("DR", .dictionary [("Font", .dictionary [("F", .reference 9 0)])]),
      ("DA", text "0 0 1 rg /F 10 Tf")] ++ form))]
    [("Annots", .array [.reference 10 0])]
    [.dictionary ([("Type", name "Annot"), ("Subtype", name "Widget"), ("Rect", integers rectangle), ("FT", name type), ("T", text "f")] ++ more),
      .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10])] "1 0 0 rg 0 0 10 10 re f".toUTF8]

/-- spec 070 FR16: a field without an appearance has one made of its value (12.7.4.3): at the left, in the middle or at the right, in
several lines, one character in each cell, a sign for each one of a password, with the background and the border that `MK` says, and turned.
With an appearance it has that, unless the form says that all are to be made anew. -/
def fields_are_drawn : Bool :=
  let colors (type : String) (more : Dictionary) (points : List (Rat × Rat)) (form : Dictionary := [])
      (rectangle : List Int := [10, 10, 90, 30]) : Option (List (List Rat)) :=
    (field? type more form rectangle).bind fun file => colorsAt { file } points
  -- The font has no metrics, so a line is as high as its size: from 15 to 25, with its letters 2.5 above that. The border is 1 wide.
  let value := ("V", text "ab")
  let no := ("BS", .dictionary [("W", .integer 1)])
  let flags (n : Int) := ("Ff", Object.integer n)
  let look := ("AP", Object.dictionary [("N", .reference 11 0)])
  -- `a` is 10 wide and high and begins 2 from the edge, and `b` is half of that.
  colors "Tx" [value, no] [(13, 18), (21, 27), (24, 18), (24, 25), (30, 18)] == some [blue, blue, blue, white, white]
    && colors "Tx" [value, no, ("Q", .integer 2)] [(60, 18), (74, 18), (87, 18)] == some [white, blue, blue]
    && colors "Tx" [value, no] [(13, 18), (44, 18), (55, 18)] [("Q", .integer 1)] == some [white, blue, blue]
    -- Table 231, 25 with `MaxLen`: four cells of 20, each character in the middle of one, and `Q` for whole cells.
    && colors "Tx" [value, no, flags (2 ^ 24), ("MaxLen", .integer 4)] [(14, 18), (16, 18), (24, 18), (36, 18), (41, 18), (43, 18)]
      == some [white, blue, blue, white, blue, white]
    && [1, 2].map (fun (q : Int) => colors "Tx" [value, no, flags (2 ^ 24), ("MaxLen", .integer 4), ("Q", .integer q)] [(16, 18), (40, 18), (60, 18), (80, 18)])
      == [some [white, blue, blue, white], some [white, white, blue, blue]]
    && colors "Tx" [value, ("MK", .dictionary [("BG", integers [0, 1, 0]), ("BC", integers [1, 0, 0])])] [(50, 20), (15, 20), (21 / 2, 20), (5, 20)]
      == some [green, blue, red, white]
    && colors "Tx" [value, look] [(50, 20), (15, 20)] == some [red, red]
    && colors "Tx" [value, look] [(50, 20), (15, 20)] [("NeedAppearances", .boolean true)] == some [white, blue]
    -- Table 192, `R`: a quarter against the clock, so the text goes up from 12, and its line is at 22.5 with the letters to the left of it.
    && colors "Tx" [value, ("MK", .dictionary [("R", .integer 90)])] [(20, 15), (20, 25), (15, 25), (20, 32), (12, 15)] [] [10, 10, 30, 90]
      == some [blue, blue, white, white, white]
    && colors "Tx" [] [(15, 20)] == some [white]

#guard fields_are_drawn

/-- spec 070 FR16: what a field says by its type and its flags (tables 228, 231, 233 and 234): the text, a sign for each character of a
password, the option that is chosen in a combo box, and all options of a list from the first that is seen on. A line that is too long goes
on in the next one, before a word. -/
def fields_say_their_values : Bool :=
  let setting (type : String) (more : Dictionary) : Option (Option Setting) := do
    let file ← field? type more
    let field ← (← (← file.form?.toOption)).fields.head?
    (field.setting? file.place {}).toOption
  let flags (n : Int) := ("Ff", Object.integer n)
  let options := ("Opt", Object.array [.array [text "1", text "one"], text "two", text "three"])
  let line (text : String) : List SetCharacter := text.toList.map fun c => { character := c, code := .empty, width := 1 }
  let broken (widest : Rat) (text : String) : List String := (brokenLines widest (line text)).map fun one => .ofList (one.map (·.character))
  setting "Tx" [("V", text "a")] == some (some (.line "a")) && setting "Tx" [("V", text "a"), flags (2 ^ 12)] == some (some (.lines "a"))
    && setting "Tx" [("V", text "abc"), flags (2 ^ 13)] == some (some (.line "***")) && setting "Tx" [] == some none
    && setting "Ch" [options, ("V", text "one"), flags (2 ^ 17)] == some (some (.line "one"))
    && setting "Ch" [options, ("V", text "other"), flags (2 ^ 17 + 2 ^ 18)] == some (some (.line "other"))
    && setting "Ch" [options, ("V", text "two"), ("TI", .integer 1)] == some (some (.options [("two", true), ("three", false)]))
    && setting "Sig" [] == some none
    && broken 5 "aa bb cc" == ["aa bb ", "cc"] && broken 5 "aa bbb" == ["aa ", "bbb"] && broken 3 "aaaa b" == ["aaa", "a b"]
    && broken 5 "" == [""]

#guard fields_say_their_values

/-- spec 070 FR16: a push button has the caption and the icon that its `TP` has a place for, by what the pointer does (tables 192 and 250):
its icon fits the rectangle in its proportions, unless `IF` says something else, and the border counts unless `FB` is set. A check box has
only its caption, while it is on. -/
def buttons_have_captions_and_icons : Bool :=
  let characteristics (more : Dictionary) := ("MK", Object.dictionary more)
  let push := ("Ff", Object.integer (2 ^ 16))
  let colors (more : Dictionary) (points : List (Rat × Rat)) : Option (List (List Rat)) :=
    (field? "Btn" more).bind fun file => colorsAt { file } points
  let icon := ("I", Object.reference 11 0)
  let looks (more : Dictionary) (touch : Annotation.Touch) : Option (Option String × Bool × CaptionPlace) := do
    let file ← field? "Btn" (push :: more)
    let field ← (← (← file.form?.toOption)).fields.head?
    let look := field.buttonLook file.place (file.objects.getD (10, 0) .null).entries touch
    return (look.caption, look.icon.isSome, look.captionPlace)
  let captions := characteristics [("CA", text "a"), ("RC", text "b"), icon, ("TP", .integer 2)]
  let matrix (fit : Dictionary) : Raster.Transform := iconMatrix { version := ⟨2, 0⟩ } fit ⟨0, 0, 10, 10⟩ ⟨0, 0, 40, 20⟩ 2
  -- The icon is as high as what the border leaves, 18, and stands in the middle: from 41 to 59.
  colors [push, characteristics [icon, ("TP", .integer 1)]] [(50, 20), (42, 20), (39, 20), (50, 21 / 2)] == some [red, red, white, white]
    && colors [push, characteristics [("CA", text "a")]] [(50, 20), (43, 20), (57, 20)] == some [blue, white, white]
    && looks [captions] .normal == some (some "a", true, .below) && looks [captions] .rollover == some (some "b", true, .below)
    && looks [characteristics [("CA", text "a"), icon]] .normal == some (some "a", false, .alone)
    && looks [characteristics [("CA", text "a"), icon, ("TP", .integer 1)]] .down == some (none, true, .iconOnly)
    && matrix [] == ⟨8 / 5, 0, 0, 8 / 5, 12, 2⟩ && matrix [("FB", .boolean true)] == ⟨2, 0, 0, 2, 10, 0⟩
    && matrix [("SW", name "N"), ("A", integers [0, 1])] == ⟨1, 0, 0, 1, 2, 8⟩ && matrix [("S", name "A")] == ⟨18 / 5, 0, 0, 8 / 5, 2, 2⟩
    && matrix [("SW", name "B")] == ⟨1, 0, 0, 1, 15, 5⟩
    && colors [characteristics [("CA", text "a")], ("AS", name "On")] [(50, 20)] == some [blue]
    && colors [characteristics [("CA", text "a")], ("AS", name "Off")] [(50, 20)] == some [white]

#guard buttons_have_captions_and_icons

/-- spec 070 FR16: a free text without an appearance is written into the rectangle that `RD` leaves (12.5.6.6), and a watermark with
`FixedPrint` lies at its place on the medium, as large as it is on that (12.5.6.22). -/
def texts_and_watermarks_have_their_places : Bool :=
  let free : Option File := file? [("AcroForm", .dictionary [("Fields", .array []), ("DR", .dictionary [("Font", .dictionary [("F",
      .reference 9 0)])])])] [("Annots", .array [.reference 10 0])]
    [.dictionary [("Type", name "Annot"), ("Subtype", name "FreeText"), ("Rect", integers [0, 0, 100, 100]), ("RD", integers [20, 10, 10, 60]),
      ("DA", text "0 0 1 rg /F 10 Tf"), ("Contents", text "a"), ("C", .array [])]]
  let mark : Option File := file? [] [("Annots", .array [.reference 10 0])]
    [.dictionary [("Type", name "Annot"), ("Subtype", name "Watermark"), ("Rect", integers [70, 70, 80, 80]), ("F", .integer 4),
      ("AP", .dictionary [("N", .reference 11 0)]), ("FixedPrint", .dictionary [("Type", name "FixedPrint"),
        ("Matrix", integers [1, 0, 0, 1, 5, 0]), ("H", .real (1 / 2)), ("V", .real (1 / 4))])],
      .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10])] "1 0 0 rg 0 0 10 10 re f".toUTF8]
  -- On a paper that is 200 wide and 200 high, on which the page is half as large: at `(105, 50)` there, which is `(210, 100)` of the page,
  -- and as large as 20 of it.
  let printed := do
    let file ← mark
    let page ← (← file.pages.toOption).head?
    let paper : Paper := { width := 200, height := 200, toPaper := ⟨1 / 2, 0, 0, 1 / 2, 0, 0⟩ }
    let marks ← (page.allMarks file { viewer.reading with occasion := .print } {} ⟨0, 0, 400, 400⟩ paper).toOption
    extentOf marks
  -- The text begins 2 from the edge of `[20 60 90 90]` and at its top: from 80.5 on, and 10 high.
  free.bind (fun file => colorsAt { file } [(25, 82), (25, 91), (18, 82), (35, 82)]) == some [blue, white, white, white]
    -- On the screen the medium is the media box: `100 / 2 + 5` and `100 / 4`.
    && mark.bind (fun file => colorsAt { file } [(60, 30), (56, 26), (54, 30), (75, 75)]) == some [red, red, white, white]
    && printed == some ⟨210, 100, 230, 120⟩

#guard texts_and_watermarks_have_their_places

/-- A document with actions: its second page says when it is opened and closed that it submits, a field with two values and a script, and
two groups of optional content that are never on together. -/
def acting? (action : Dictionary) (page : Dictionary := []) (catalog : Dictionary := []) : Option File :=
  let uri (value : String) : Object := .dictionary [("S", name "URI"), ("URI", text value)]
  let group : Object := .dictionary [("Type", name "OCG"), ("Name", text "g")]
  file? ([("AcroForm", .dictionary [("Fields", .array [.reference 12 0]), ("CO", .array [.reference 12 0])]),
      ("OCProperties", .dictionary [("OCGs", .array [.reference 13 0, .reference 14 0]),
        ("D", .dictionary [("OFF", .array [.reference 14 0]), ("RBGroups", .array [.array [.reference 13 0, .reference 14 0]])])]),
      ("Threads", .array [.dictionary [("Type", name "Thread"), ("F", .reference 15 0)]])] ++ catalog)
    ([("Annots", .array [.reference 10 0]), ("AA", .dictionary [("O", uri "opens"), ("C", uri "closes")])] ++ page)
    [.dictionary [("Type", name "Annot"), ("Subtype", name "Link"), ("Rect", integers [0, 0, 20, 20]), ("A", .dictionary action),
        ("AA", .dictionary [("PO", uri "seen"), ("PC", uri "left")])], .null,
      .dictionary [("T", text "f"), ("FT", name "Tx"), ("V", text "Ada"), ("DV", text "Eve"),
        ("AA", .dictionary [("C", .dictionary [("S", name "JavaScript"), ("JS", text "f()")])])], group, group,
      .dictionary [("T", .reference 16 0), ("N", .reference 15 0), ("V", .reference 15 0), ("P", .reference 4 0), ("R", integers [10, 10, 60, 60])]]

/-- What an effect says, in short. -/
def short : Session.Effect → String
  | .uri _ uri => uri
  | .submit _ => "submit"
  | .missing fields => "missing " ++ " ".intercalate fields
  | .transition _ session => s!"transition at {session.page}"
  | .status text => text
  | .openIn frame _ => frame
  | .endAll => "ends"
  | .other (.script text) => text
  | .other _ => "other"

/-- The page, the value of the field and the effects after a click on the link. -/
def clicked (action : Dictionary) (page : Dictionary := []) (p : Point := ⟨5, 5⟩) : Option (Nat × String × List String) := do
  let file ← acting? action page
  let (session, effects) ← (({ file } : Session).clicked viewer p).toOption
  let value := do ((← (← (← session.file.form?.toOption)).field? "f").text? session.file.place).toOption.join
  return (session.page, value.getD "", effects.map short)

/-- spec 070 FR16: an action is done with all that follow it, each before its own `Next`; the page that is left has its actions before the
next one is opened, and an annotation its own before that (tables 197 and 198); a named action at the end does nothing; and actions that
lead in a circle end with a limit. -/
def actions_are_done_in_their_order : Bool :=
  let uri (value : String) (more : Dictionary := []) : Object := .dictionary ([("S", name "URI"), ("URI", text value)] ++ more)
  let named (value : String) (more : Dictionary := []) : Dictionary := [("S", name "Named"), ("N", name value)] ++ more
  let circle := do
    let file ← acting? (named "FirstPage" [("Next", .reference 11 0)])
    let file := file.withObjects [(11, .dictionary (named "FirstPage" [("Next", .reference 11 0)]))]
    return match (({ file } : Session).clicked viewer ⟨5, 5⟩) with | .error (.limit _) => true | _ => false
  clicked (named "NextPage" [("Next", uri "x")]) == some (1, "Ada", ["left", "closes", "x"])
    && clicked [("S", name "URI"), ("URI", text "a"), ("Next", .array [uri "b" [("Next", uri "c")], uri "d"])]
      == some (0, "Ada", ["a", "b", "c", "d"])
    && clicked [("S", name "URI"), ("URI", text "a"), ("IsMap", .boolean true)] == some (0, "Ada", ["a?5,15"])
    && clicked (named "PrevPage") == some (0, "Ada", []) && clicked (named "Nothing") == some (0, "Ada", [])
    && clicked (named "LastPage") [] ⟨50, 50⟩ == some (0, "Ada", [])
    && clicked (named "NextPage" [("Next", .dictionary (named "PrevPage"))]) == some (0, "Ada", ["left", "closes", "opens", "seen"])
    && clicked [("S", name "Trans"), ("Trans", .dictionary [("S", name "Fade")])] == some (0, "Ada", ["transition at 0"])
    && circle == some true

#guard actions_are_done_in_their_order

/-- spec 070 FR16: what the actions for the document itself do (12.6.4): a reset gives the fields their default values and leads to the
scripts that compute others, an annotation is hidden, a group is switched and another one of its list with it, an article leads to its bead,
and a destination to a part of its page. -/
def actions_change_the_document : Bool :=
  let after (action : Dictionary) : Option Session := do
    ((({ file := ← acting? action } : Session).clicked viewer ⟨5, 5⟩).toOption).map (·.1)
  let hides (more : Dictionary) := ([("S", name "Hide"), ("T", .reference 10 0)] : Dictionary) ++ more
  let flags (session : Session) : Option Object := (session.file.objects.getD (10, 0) .null).entries.lookup "F"
  let states (more : Dictionary) := ([("S", name "SetOCGState"), ("State", .array [name "Toggle", .reference 14 0])] : Dictionary) ++ more
  clicked [("S", name "ResetForm")] == some (0, "Eve", ["f()"])
    && clicked [("S", name "SubmitForm"), ("F", text "u")] == some (0, "Ada", ["submit"])
    && (after (hides [])).bind flags == some (.integer 2) && (after (hides [("H", .boolean false)])).bind flags == some (.integer 0)
    -- What is hidden can't be clicked any more.
    && ((after (hides [])).bind fun session => (session.hit? viewer ⟨5, 5⟩).toOption).map (·.isSome) == some false
    && (after (states [])).map (fun session => [((14, 0), true), ((13, 0), false)].all session.byHand.contains) == some true
    && (after (states [("PreserveRB", .boolean false)])).map (·.byHand) == some [((14, 0), true)]
    && (after [("S", name "Thread"), ("D", .integer 0)]).map (fun session => (session.page, session.window)) == some (1, some ⟨10, 60, 2⟩)
    && (after [("S", name "GoTo"), ("D", .array [.reference 4 0, name "FitR", .integer 0, .integer 0, .integer 50, .integer 50])]).map
      (fun session => (session.page, session.window)) == some (1, some ⟨0, 50, 2⟩)

#guard actions_change_the_document

/-- spec 070 FR16: a document that is opened does what it says itself, then what its page says, and then its annotations (table 197, `PO`);
if that leads to another page, the first one is left as any other. The scripts for all others come first. -/
def documents_do_what_they_say_first : Bool :=
  let opened (catalog : Dictionary) : Option (Nat × List String) := do
    ((Session.opened (← acting? [("S", name "Named"), ("N", name "LastPage")] [] catalog) { viewer with runsScripts := true }).toOption).map fun (session, effects) =>
      (session.page, effects.map short)
  opened [] == some (0, ["opens", "seen"])
    && opened [("OpenAction", .dictionary [("S", name "URI"), ("URI", text "first")]),
        ("Names", .dictionary [("JavaScript", .dictionary [("Names", .array [text "s", .dictionary [("S", name "JavaScript"), ("JS", text "g()")]])])])]
      == some (0, ["g()", "first", "opens", "seen"])
    && opened [("OpenAction", .dictionary [("S", name "Named"), ("N", name "NextPage")])] == some (1, ["left", "closes"])
    && opened [("OpenAction", .array [.reference 4 0, name "Fit"])] == some (1, [])

#guard documents_do_what_they_say_first

/-- spec 070 FR16: a click on a check box changes its value and its state, and another one changes them back; a field that is only to be
read stays as it is (table 227). A text that is reset is written anew into the appearance that is there, and all else of that stays. -/
def fields_change_with_a_click : Bool :=
  let look := ("AP", Object.dictionary [("N", .dictionary [("On", .reference 11 0), ("Off", .reference 11 0)])])
  let states (more : Dictionary) (clicks : Nat) : Option (Option Object × Option Object) := do
    let file ← field? "Btn" (look :: more)
    let session ← (List.range clicks).foldlM (init := ({ file } : Session)) fun session _ => ((session.clicked viewer ⟨20, 20⟩).toOption).map (·.1)
    let entries := (session.file.objects.getD (10, 0) .null).entries
    return (entries.lookup "V", entries.lookup "AS")
  let reset := do
    let file ← file? [("AcroForm", .dictionary [("Fields", .array [.reference 10 0]), ("DR", .dictionary [("Font", .dictionary [("F",
          .reference 9 0)])]), ("DA", text "0 0 1 rg /F 10 Tf")])]
      [("Annots", .array [.reference 10 0, .reference 12 0])]
      [.dictionary [("Type", name "Annot"), ("Subtype", name "Widget"), ("Rect", integers [10, 10, 90, 30]), ("FT", name "Tx"), ("T", text "f"),
          ("V", text "a"), ("DV", text "ab"), ("AP", .dictionary [("N", .reference 11 0)])],
        .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 80, 20])]
          "0 1 0 rg 60 0 20 20 re f /Tx BMC q 1 0 0 rg 0 0 20 20 re f Q EMC 1 0 0 rg 70 0 10 20 re f".toUTF8,
        .dictionary [("Type", name "Annot"), ("Subtype", name "Link"), ("Rect", integers [0, 90, 10, 100]),
          ("A", .dictionary [("S", name "ResetForm")]), ("C", .array [])]]
    let (session, _) ← (({ file } : Session).clicked viewer ⟨5, 95⟩).toOption
    colorsAt session [(13, 18), (24, 18), (11, 11), (75, 20), (85, 20)]
  states [] 1 == some (some (name "On"), some (name "On")) && states [] 2 == some (some (name "Off"), some (name "Off"))
    && states [("Ff", .integer 1)] 1 == some (none, none) && reset == some [blue, blue, white, green, red]

#guard fields_change_with_a_click

/-- spec 070 FR12, FR16: a form that refers to a page of another document has that page in its place for whoever has it, in its own matrix
and no more of it than its box has, with the annotations that are seen on paper; and stands for it where nobody has it, or a version of it
with another identifier (8.10.4). -/
def pages_of_others_are_painted : Bool :=
  let other (label : Dictionary) : Option File := file? label [("Annots", .array [.reference 10 0, .reference 12 0])]
    [.dictionary [("Type", name "Annot"), ("Subtype", name "Stamp"), ("Rect", integers [0, 0, 10, 10]), ("F", .integer 4),
        ("AP", .dictionary [("N", .reference 11 0)])],
      .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10])] "1 0 0 rg 0 0 10 10 re f".toUTF8,
      .dictionary [("Type", name "Annot"), ("Subtype", name "Stamp"), ("Rect", integers [20, 0, 30, 10]),
        ("AP", .dictionary [("N", .reference 11 0)])]] "0 0 1 rg 0 0 100 100 re f"
  let own (page : Object) (more : Dictionary := []) : Option File :=
    let form : Object := .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 40, 40]),
      ("Matrix", integers [1, 0, 0, 1, 10, 10]), ("Ref", .dictionary ([("F", text "o.pdf"), ("Page", page)] ++ more))]
      "0 1 0 rg 0 0 40 40 re f".toUTF8
    let case : Case := { draws := "/X Do", resources := [("XObject", .dictionary [("X", .reference 5 0)])], others := [form] }
    (File.read case.bytes).toOption
  let colors (page : Object) (hasOther : Bool := true) (more : Dictionary := []) : Option (List (List Rat)) := do
    let file ← own page more
    let others ← other [("PageLabels", .dictionary [("Nums", .array [.integer 0, .dictionary [("P", text "A")]])])]
    let reading := viewer.reading.withDocuments file fun _ => if hasOther then some others else none
    colorsAt { file } [(15, 15), (45, 45), (35, 15), (55, 55)] reading
  colors (.integer 0) == some [red, blue, blue, white] && colors (.integer 1) == some [white, white, white, white]
    && colors (text "A") == some [red, blue, blue, white] && colors (text "none") == some [green, green, green, white]
    && colors (.integer 0) false == some [green, green, green, white] && colors (.integer 7) == some [green, green, green, white]

#guard pages_of_others_are_painted

/-- spec 070 FR16: hiding a non-terminal parent field hides its descendants (table 214), and an `OpenAction` that turns away and back does not run page 0's opening actions twice. -/
def hide_descendants_and_opening_turn_once : Bool :=
  let hideOk : Bool :=
    let parent : Object := .dictionary [("T", text "Group"), ("Kids", .array [.reference 11 0])]
    let child : Object := .dictionary [("Type", name "Annot"), ("Subtype", name "Widget"), ("FT", name "Tx"),
      ("Parent", .reference 10 0), ("T", text "a"), ("Rect", integers [0, 0, 20, 20])]
    match file? [("AcroForm", .dictionary [("Fields", .array [.reference 10 0])])]
        [("Annots", .array [.reference 11 0])] [parent, child] with
    | none => false
    | some file => match (Session.does { file } viewer none (.hide [.inr "Group"] true)).toOption with
      | some (s, _) => (s.file.place.follow (.reference 11 0)).entries.lookup "F" == some (.integer 2)
      | none => false
  let openOk : Bool :=
    let uri (u : String) : Object := .dictionary [("S", name "URI"), ("URI", text u)]
    let nextBack : Object := .dictionary [("S", name "Named"), ("N", name "NextPage"),
      ("Next", .dictionary [("S", name "Named"), ("N", name "PrevPage")])]
    let p0 := (3, .dictionary [("Type", name "Page"), ("Parent", .reference 2 0), ("MediaBox", integers [0, 0, 100, 100]),
      ("Resources", .dictionary []), ("AA", .dictionary [("O", uri "p0-O"), ("C", uri "p0-C")])])
    let p1 := (4, .dictionary [("Type", name "Page"), ("Parent", .reference 2 0), ("MediaBox", integers [0, 0, 100, 100]),
      ("Resources", .dictionary [])])
    let objects : List (Nat × Object) := [
      (1, .dictionary [("Type", name "Catalog"), ("Pages", .reference 2 0), ("OpenAction", nextBack)]),
      (2, .dictionary [("Type", name "Pages"), ("Kids", .array [.reference 3 0, .reference 4 0]), ("Count", .integer 2)]),
      p0, p1]
    match (Write.file? ⟨1, 7⟩ objects [("Root", .reference 1 0)]).bind fun b => (File.read b).toOption with
    | none => false
    | some file => match (Session.opened file viewer).toOption with
      | some (s, [.uri none "p0-C", .uri none "p0-O"]) => s.page == 0
      | _ => false
  hideOk && openOk

#guard hide_descendants_and_opening_turn_once

end Pdf.SessionTest
