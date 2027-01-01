import Pdf.Interactive.Events
import Pdf.SessionTest

/-!
# What a user does to a document, by profile (ISO 32000-2, 12.5.3, 12.5.6, 12.6.3, 12.7 and 12.11)

Where the viewers of Chromium and Firefox do something else than the text, or than each other, a test here has all three. What they do was seen
in Chromium 159.0.8154.112 and Firefox 162.0.2, unless it says that it was read in their sources.
-/

namespace Pdf.EventsTest

open Raster (Point)
open DocumentTest PageTest SessionTest

def profiles : List Profile := [.standard, .chromium, .firefox]

def viewerOf (profile : Profile) : Viewer := { SessionTest.viewer with reading := { SessionTest.viewer.reading with profile } }

def uri (value : String) : Object := .dictionary [("S", name "URI"), ("URI", DocumentTest.text value)]

def annotation (type : String) (rectangle : List Int) (more : Dictionary) : Object :=
  .dictionary ([("Type", name "Annot"), ("Subtype", name type), ("Rect", integers rectangle)] ++ more)

/-- What a click does to a page with some annotations, for each profile. -/
def clicks (annotations : List Object) (p : Point) (form : Dictionary := []) : Option (List (List String)) := do
  let file ← file? form [("Annots", .array ((List.range annotations.length).map fun i => .reference (10 + i) 0))] annotations
  profiles.mapM fun profile => ((({ file } : Session).clicked (viewerOf profile) p).toOption).map (·.2.map short)

/-- The colors of a page with some annotations at some points, for each profile. -/
def shows (annotations : List Object) (points : List (Rat × Rat)) (more : List Object := []) (draws : String := "") : Option (List (List (List Rat))) := do
  let file ← file? [] [("Annots", .array ((List.range annotations.length).map fun i => .reference (10 + i) 0))] (annotations ++ more) draws
  profiles.mapM fun profile => colorsAt { file } points (viewerOf profile).reading

/-- spec 070 FR16, FR17: four points in the order of the text, in that of programs, in rows, and turned (tables 176 and 182): each viewer makes an
upright rectangle of them, which in PDFium has no width for the order of the text. A figure that would cross itself is none for anybody. -/
def quadrilaterals_by_profile : Bool :=
  let mark (points : List Int) : Object := annotation "Highlight" [0, 0, 100, 100] [("C", integers [1, 0, 0]), ("QuadPoints", integers points)]
  let under (points : List Int) : Object := annotation "Underline" [0, 0, 100, 100] [("C", integers [1, 0, 0]), ("QuadPoints", integers points)]
  -- In the middle, and near its left and its right side.
  let places : List (Rat × Rat) := [(50, 50), (22, 42), (78, 58), (22, 58)]
  let all := [red, red, red, red]
  let none' := [white, white, white, white]
  shows [mark [20, 40, 80, 40, 80, 60, 20, 60]] places == some [all, none', all]
    && shows [mark [20, 60, 80, 60, 20, 40, 80, 40]] places == some [all, all, all]
    && shows [mark [20, 40, 80, 40, 20, 60, 80, 60]] places == some [all, all, all]
    -- A square on its corner, which PDFium makes a quarter of.
    && shows [mark [50, 20, 80, 50, 50, 80, 20, 50]] [(50, 50), (25, 25), (75, 75), (60, 60)]
      == some [[red, white, white, red], [white, white, red, red], [red, red, red, red]]
    -- The line is below the text, whichever of the two orders it is that crosses itself.
    && (shows [under [20, 60, 80, 60, 20, 40, 80, 40]] [(50, 40), (50, 60)]).map (·.head?) == some (some [red, white])
    && (shows [under [20, 40, 80, 40, 20, 60, 80, 60]] [(50, 40), (50, 60)]).map (·.head?) == some (some [red, white])

#guard quadrilaterals_by_profile

/-- spec 070 FR16, FR17: a link is where its quadrilaterals are (table 176), and in Chromium's viewer in all of its rectangle; one with the flag
`ReadOnly` is followed by both viewers, and so by everybody (table 167), and a push button whose field is only to be read does its action in
Firefox's viewer alone (table 227). -/
def what_answers_a_click : Bool :=
  let link (more : Dictionary) : Object := annotation "Link" [0, 0, 20, 20] ([("A", uri "a")] ++ more)
  let half := ("QuadPoints", integers [0, 20, 20, 20, 0, 10, 20, 10])
  let button (flags : Int) : Object := annotation "Widget" [0, 0, 20, 20]
    [("FT", name "Btn"), ("T", DocumentTest.text "f"), ("Ff", .integer (65536 + flags)), ("A", uri "a")]
  let form : Dictionary := [("AcroForm", .dictionary [("Fields", .array [.reference 10 0])])]
  clicks [link [half]] ⟨10, 15⟩ == some [["a"], ["a"], ["a"]] && clicks [link [half]] ⟨10, 5⟩ == some [[], ["a"], []]
    && clicks [link [("F", .integer 64)]] ⟨10, 5⟩ == some [["a"], ["a"], ["a"]]
    && clicks [button 0] ⟨10, 5⟩ form == some [["a"], ["a"], ["a"]] && clicks [button 1] ⟨10, 5⟩ form == some [[], [], ["a"]]
    -- It lies on top of a link, which isn't clicked either.
    && clicks [link [], button 1] ⟨10, 5⟩ [("AcroForm", .dictionary [("Fields", .array [.reference 11 0])])] == some [[], [], ["a"]]

#guard what_answers_a_click

/-- spec 070 FR16, FR17: `BM`, `ca` and `CA` of an annotation don't count beside an appearance (12.5.5, table 166), and count for what is drawn
without one. -/
def opacity_beside_an_appearance : Bool :=
  let form : Object := .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10])] "1 0 0 rg 0 0 10 10 re f".toUTF8
  let stamp (more : Dictionary) : Object := annotation "Stamp" [20, 20, 40, 40] ([("AP", .dictionary [("N", .reference 11 0)])] ++ more)
  let mark : Object := annotation "Highlight" [20, 20, 40, 40] [("C", integers [1, 0, 0]), ("CA", .real (1 / 2)),
    ("QuadPoints", integers [20, 40, 40, 40, 20, 20, 40, 20])]
  let page := "0 1 1 rg 0 0 100 100 re f"
  let of (one : Object) := shows [one] [(30, 30)] [form] page
  of (stamp [("BM", name "Multiply")]) == some [[red], [red], [red]]
    && of (stamp [("CA", .real (1 / 2)), ("ca", .real (1 / 2))]) == some [[red], [red], [red]]
    && of mark == some [[[0, 1 / 2, 1 / 2]], [[0, 1 / 2, 1 / 2]], [[0, 1 / 2, 1 / 2]]]

#guard opacity_beside_an_appearance

/-- spec 070 FR16, FR17: which changes of an annotation that is no field its flags forbid to a user (table 167): each flag its own for the text, and for
Firefox's viewer both together. Chromium's has none. -/
def annotations_can_be_locked : Bool :=
  let can (flags : Int) : Option (List (Bool × Bool)) := do
    let file ← file? [] [("Annots", .array [.reference 10 0])] [annotation "Highlight" [0, 0, 10, 10] [("F", .integer flags)]]
    let own ← ((← (← file.pages.toOption).head?).annotations file).head?
    return profiles.map fun profile => (own.canChange file.place profile .annotation, own.canChange file.place profile .contents)
  can 4 == some [(true, true), (false, false), (true, true)] && can 132 == some [(false, true), (false, false), (true, true)]
    && can 516 == some [(true, false), (false, false), (true, true)] && can 644 == some [(false, false), (false, false), (false, false)]

#guard annotations_can_be_locked

/-- spec 070 FR16, FR17: an annotation goes away with its window, goes to another place with all of its points, and says something else, where its flags let a
user do so (12.5.3). -/
def annotations_are_changed : Bool :=
  let all (flags : Int) : List Object := [annotation "Highlight" [10, 10, 50, 20] [("F", .integer flags), ("Popup", .reference 11 0),
      ("QuadPoints", integers [10, 20, 50, 20, 10, 10, 50, 10])], annotation "Popup" [60, 60, 80, 80] [], annotation "Ink" [0, 0, 5, 5]
        [("InkList", .array [integers [0, 0, 5, 5]])]]
  let after (flags : Int) (edit : Session.Edit) (number : Nat := 10) : Option (Nat × Option Object × Option Object) := do
    let file ← file? [] [("Annots", .array [.reference 10 0, .reference 11 0, .reference 12 0])] (all flags)
    let session ← (({ file } : Session).edits SessionTest.viewer (number, 0) edit).toOption
    let left := (← (← session.file.pages.toOption).head?).annotations session.file
    let own := (left.find? (·.identifier = some (number, 0))).map (·.entries)
    return (left.length, own.bind (·.lookup "QuadPoints"), (own.bind (·.lookup "Contents")) <|> own.bind (·.lookup "InkList"))
  let reals (all : List Rat) : Object := .array (all.map .real)
  let before := some (integers [10, 20, 50, 20, 10, 10, 50, 10])
  after 4 .remove == some (1, none, none) && after 132 .remove == some (3, before, none) && after 516 .remove == some (1, none, none)
    && after 4 (.move 1 2) == some (3, some (reals [11, 22, 51, 22, 11, 12, 51, 12]), none) && after 132 (.move 1 2) == some (3, before, none)
    && after 4 (.move 1 2) 12 == some (3, none, some (.array [reals [1, 2, 6, 7]]))
    && after 132 (.say "x") == some (3, before, some (DocumentTest.text "x")) && after 516 (.say "x") == some (3, before, none)

#guard annotations_are_changed

/-! ## Fields that are filled in -/

/-- A field that is its own widget, as of `SessionTest.field?`, with a script for each thing that happens to it, and a second one that is computed
from it. -/
def form? (type : String) (more : Dictionary) (rectangle : List Int := [10, 10, 90, 30]) : Option File :=
  let script (text : String) : Object := .dictionary [("S", name "JavaScript"), ("JS", DocumentTest.text text)]
  file? [("AcroForm", .dictionary [("Fields", .array [.reference 10 0, .reference 11 0]), ("CO", .array [.reference 11 0]),
      ("DR", .dictionary [("Font", .dictionary [("F", .reference 9 0)])]), ("DA", DocumentTest.text "0 0 1 rg /F 10 Tf")])]
    [("Annots", .array [.reference 10 0])]
    [annotation "Widget" rectangle ([("FT", name type), ("T", DocumentTest.text "f"), ("BS", .dictionary [("W", .integer 1)]),
        ("AA", .dictionary [("K", script "K"), ("V", script "V"), ("F", script "F"), ("Fo", script "Fo"), ("Bl", script "Bl")])] ++ more),
      .dictionary [("T", DocumentTest.text "g"), ("FT", name "Tx"), ("AA", .dictionary [("C", script "C")])]]

def valueOf (session : Session) (profile : Profile) : Option String := do
  let form ← (← (session.form? (viewerOf profile)).toOption)
  return ((← ((← form.field? "f").text? session.file.place).toOption).getD "")

/-- What a field has after a user has typed a text and gone away from it, and what happened meanwhile. -/
def typed (more : Dictionary) (text : String) (type : String := "Tx") (rectangle : List Int := [10, 10, 90, 30]) : Option (List (String × List String)) := do
  let file ← form? type more rectangle
  profiles.mapM fun profile => (do
    let viewer := viewerOf profile
    let (draft, session, first) ← ({ file } : Session).types viewer (10, 0) text
    let (session, more) ← session.focuses viewer draft (some (10, 0)) none
    return ((valueOf session profile).getD "?", (first ++ more).map short) : Except Stop _).toOption

/-- spec 070 FR16, FR17: a text that somebody types (12.7.5.3): `K` is asked about it, and when the field is left `V`, then it is the value, those that are
computed follow, and `F` and `Bl` come last. A field that is only to be read takes nothing, and so does a choice without a place for a text. The flags
that lock a widget count only in Firefox's viewer and only both together, a limit of 0 is none, and one line has no line ends. -/
def texts_are_typed : Bool :=
  let happens := ["K", "V", "C", "F", "Bl"]
  let same (value : String) (all : List String) : Option (List (String × List String)) := some (profiles.map fun _ => (value, all))
  typed [] "ab" == same "ab" happens && typed [("Ff", .integer 1)] "ab" == same "" ["Bl"]
    && typed [("MaxLen", .integer 3)] "ababab" == same "aba" happens && typed [("MaxLen", .integer 0)] "ababab" == same "ababab" happens
    && typed [("F", .integer 516)] "ab" == same "ab" happens && typed [] "a\nb" == same "ab" happens
    && typed [("F", .integer 644)] "ab" == some [("ab", happens), ("ab", happens), ("", ["Bl"])]
    && typed [("Ff", .integer 4096)] "a\nb" == same "a\nb" happens
    && typed [("Opt", .array [DocumentTest.text "a"])] "b" "Ch" == same "" ["Bl"]
    && typed [("Ff", .integer 131072)] "b" "Ch" == same "" ["Bl"] && typed [("Ff", .integer 393216)] "b" "Ch" == same "b" happens

#guard texts_are_typed

/-- spec 070 FR16, FR17: a field that must not scroll is full at some point (table 231): `a` is 10 wide here and `b` 5, in 76 points, and three lines of 10
fit in 36. By the text all that it takes is seen, Chromium's viewer takes the character behind that too, and Firefox's takes any number. -/
def texts_fill_their_fields : Bool :=
  let all (n : Nat) : String := .ofList (List.replicate n 'a')
  let flags (n : Int) : Dictionary := [("Ff", .integer n)]
  let values (found : Option (List (String × List String))) : Option (List Nat) := found.map (·.map (·.1.length))
  values (typed (flags (2 ^ 23)) (all 20)) == some [7, 8, 20] && values (typed [] (all 20)) == some [20, 20, 20]
    && values (typed (flags (2 ^ 23)) "aaaaaaab") == some [8, 8, 8] && values (typed (flags (2 ^ 23)) "aaaaaaabb") == some [8, 9, 9]
    && values (typed (flags (2 ^ 23 + 2 ^ 12)) (all 40) "Tx" [10, 10, 90, 50]) == some [21, 22, 40]

#guard texts_fill_their_fields

/-- spec 070 FR16: a choice: one option, or several where the field takes more, whose places are beside their texts (12.7.5.4, table 234), and its value at
once where the field says so (table 233), otherwise when it is left. -/
def options_are_chosen : Bool :=
  let options := ("Opt", Object.array [DocumentTest.text "a", .array [DocumentTest.text "1", DocumentTest.text "b"], DocumentTest.text "ab"])
  let chosen (flags : Int) (which : List Nat) : Option (Bool × Option Object × Option Object × List String) := do
    let file ← form? "Ch" [options, ("Ff", .integer flags)]
    let (draft, session, effects) ← (({ file } : Session).chooses SessionTest.viewer (10, 0) which).toOption
    let entries := (session.file.objects.getD (10, 0) .null).entries
    return (draft.isSome, entries.lookup "V", entries.lookup "I", effects.map short)
  let left (flags : Int) (which : List Nat) : Option (Option Object × Option Object) := do
    let file ← form? "Ch" [options, ("Ff", .integer flags)]
    let (draft, session, _) ← (({ file } : Session).chooses SessionTest.viewer (10, 0) which).toOption
    let (session, _) ← (session.focuses SessionTest.viewer draft (some (10, 0)) none).toOption
    let entries := (session.file.objects.getD (10, 0) .null).entries
    return (entries.lookup "V", entries.lookup "I")
  let several : Int := 2 ^ 21
  let atOnce : Int := 2 ^ 26
  chosen atOnce [1] == some (false, some (DocumentTest.text "b"), some (integers [1]), ["K", "V", "C", "F"])
    && chosen 0 [1] == some (true, none, none, ["K"])
    && left 0 [2, 1] == some (some (DocumentTest.text "b"), some (integers [1]))
    && left several [2, 0] == some (some (.array [DocumentTest.text "a", DocumentTest.text "ab"]), some (integers [0, 2]))
    && left several [] == some (none, none)

#guard options_are_chosen

/-- spec 070 FR16, FR17: an object of `Fields` without a name is no field but a widget (12.7.4.2), and one for Firefox's viewer; a widget that the form doesn't
list is a field of its page for everybody, also where the document has no form. -/
def fields_without_names : Bool :=
  let box (more : Dictionary) : Object := annotation "Widget" [0, 0, 20, 20] ([("FT", name "Btn"),
    ("AP", .dictionary [("N", .dictionary [("On", .reference 11 0), ("Off", .reference 11 0)])])] ++ more)
  let form : Object := .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10])] .empty
  let after (own : Object) (catalog : Dictionary) : Option (List (Option Object)) := do
    let file ← file? catalog [("Annots", .array [.reference 10 0])] [own, form]
    profiles.mapM fun profile => ((({ file } : Session).clicked (viewerOf profile) ⟨5, 5⟩).toOption).map fun (session, _) =>
      (session.file.objects.getD (10, 0) .null).entries.lookup "AS"
  let listed : Dictionary := [("AcroForm", .dictionary [("Fields", .array [.reference 10 0])])]
  let on := some (name "On")
  after (box [("T", DocumentTest.text "a")]) listed == some [on, on, on] && after (box []) listed == some [none, none, on]
    && after (box [("T", DocumentTest.text "a")]) [] == some [on, on, on]
    && after (box []) [("AcroForm", .dictionary [("Fields", .array [])])] == some [none, none, on]
    && ((file? listed [] [box [], form]).bind fun file => ((file.form?).toOption.join).map (·.fields.length)) == some 0

#guard fields_without_names

/-! ## What stands in tables (12.2, 12.3.5, 12.9) -/

/-- spec 070 FR16: a collection that is hidden or shown by a layout has no splitter, whatever it says (table 153); and where that is, is a part of the window
from 0 to 100 (table 158). -/
def collections_are_split : Bool :=
  let split (more : Dictionary) : Option (String × Option Rat) := do
    let file ← file? [("Collection", .dictionary ([("Type", name "Collection")] ++ more))] []
    return (← ((Collection.read? file).toOption.join)).split
  let own (direction : String) (position : Int) : String × Object :=
    ("Split", .dictionary [("Direction", name direction), ("Position", .integer position)])
  let navigator := ("Navigator", Object.dictionary [("Layout", .array [name "D"])])
  split [own "V" 30] == some ("V", some 30) && split [own "V" 130] == some ("V", some 100) && split [own "H" (-5)] == some ("H", some 0)
    && split [("View", name "H"), own "V" 30] == some ("N", none) && split [("View", name "C"), navigator, own "V" 30] == some ("N", none)
    && split [("View", name "T")] == some ("V", none) && split [("View", name "D")] == some ("H", none)

#guard collections_are_split

/-- spec 070 FR16: a preference can only be enforced where the document has a value for it that says something (table 148). -/
def preferences_are_enforced : Bool :=
  let enforced (own : Dictionary) : Option (List String) :=
    (file? [("ViewerPreferences", .dictionary (own ++ [("Enforce", .array [name "PrintScaling", name "HideToolbar"])]))] []).map
      (·.preferences.enforced)
  enforced [("PrintScaling", name "None")] == some ["PrintScaling"] && enforced [("PrintScaling", name "AppDefault")] == some []
    && enforced [("PrintScaling", name "Large")] == some [] && enforced [] == some []

#guard preferences_are_enforced

/-- spec 070 FR16: a line says how long it is, and a polygon how far it is around it and how much it has inside, by the measure that each has (tables 178 and
181). Behind a label there is a space by itself (table 268, `SS`). -/
def lines_say_how_long_they_are : Bool :=
  let unit (label : String) (factor : Int) : Object := .array [.dictionary [("U", DocumentTest.text label), ("C", .integer factor), ("D", .integer 1)]]
  let measure := ("Measure", Object.dictionary [("R", DocumentTest.text "1:2"), ("X", unit "m" 2), ("D", unit "m" 1), ("A", unit "sqm" 1)])
  let of (type : String) (more : Dictionary) : Option (Option String × Option String) := do
    let file ← file? [] [("Annots", .array [.reference 10 0])] [annotation type [0, 0, 10, 10] more]
    let own ← ((← (← file.pages.toOption).head?).annotations file).head?
    return own.measured file.place
  of "Line" [measure, ("L", integers [0, 0, 3, 4])] == some (some "10 m ", none)
    && of "Polygon" [measure, ("Vertices", integers [0, 0, 3, 0, 3, 4])] == some (some "24 m ", some "24 sqm ")
    && of "PolyLine" [measure, ("Vertices", integers [0, 0, 3, 0, 3, 4])] == some (some "14 m ", none)
    && of "Line" [("L", integers [0, 0, 3, 4])] == some (none, none)

#guard lines_say_how_long_they_are

/-! ## Pages and the document -/

/-- spec 070 FR16: what annotations do when their page comes into view and goes out of it (table 197), and the document before and after it is saved, printed
and closed (table 200), with the page that is left then and everything that ends (13.2.6.1). -/
def pages_are_seen_and_documents_closed : Bool :=
  let found := do
    let own (number : Nat) : Object := annotation "Link" [0, 0, 20, 20]
      [("AA", .dictionary [("PV", uri s!"seen {number}"), ("PI", uri s!"hidden {number}")])]
    let file ← file? [("AA", .dictionary [("WC", uri "WC"), ("WS", uri "WS"), ("DS", uri "DS"), ("WP", uri "WP"), ("DP", uri "DP")])]
      [("Annots", .array [.reference 10 0]), ("AA", .dictionary [("C", uri "closes")])] [own 0, own 1]
    let second := (file.objects.getD (4, 0) .null).entries
    let file := file.withEntries (4, 0) (("Annots", .array [.reference 11 0]) :: second)
    let session : Session := { file }
    let seen (before now : List Nat) := ((session.sees SessionTest.viewer before now).toOption).map (·.2.map short)
    let used (use : Session.Use) := ((session.uses SessionTest.viewer use).toOption).map fun (before, after) => (before.2.map short, after.2.map short)
    return ([seen [] [0], seen [0] [0, 1], seen [0, 1] [1]], [used .save, used .print, used .close])
  found == some ([some ["seen 0"], some ["seen 1"], some ["hidden 0"]],
    [some (["WS"], ["DS"]), some (["WP"], ["DP"]), some (["WC", "closes"], ["ends"])])

#guard pages_are_seen_and_documents_closed

/-- spec 070 FR16: a viewer that looks at what a document requires does so before any script (12.11.6): one that asks for too much that isn't there is not
shown, and a script that only asks for what the viewer knows by itself doesn't run (table 276). One that looks at nothing shows it, as both browsers' viewers
do. -/
def requirements_come_first : Bool :=
  let opened (penalties : List Int) (meets : Option (Requirement → Option Bool)) : Option (Option (List String)) := do
    let one (penalty : Int) : Object := .dictionary [("Type", name "Requirement"), ("S", name "EnableJavaScripts"), ("Penalty", .integer penalty),
      ("RH", .dictionary [("Type", name "ReqHandler"), ("S", name "JS"), ("Script", DocumentTest.text "asks")])]
    let script (text : String) : Object := .dictionary [("S", name "JavaScript"), ("JS", DocumentTest.text text)]
    let file ← file? [("Requirements", .array (penalties.map one)),
      ("Names", .dictionary [("JavaScript", .dictionary [("Names", .array [DocumentTest.text "asks", script "1", DocumentTest.text "does", script "2"])])])] []
    return ((Session.opened file { SessionTest.viewer with runsScripts := true, meets }).toOption).map (·.2.map short)
  opened [100, 100] none == some (some ["1", "2"]) && opened [100, 100] (some fun _ => some false) == some none
    && opened [100, 100] (some fun _ => some true) == some (some ["2"]) && opened [100] (some fun _ => some false) == some (some ["2"])
    && opened [100] (some fun _ => none) == some (some ["1", "2"])

#guard requirements_come_first

end Pdf.EventsTest
