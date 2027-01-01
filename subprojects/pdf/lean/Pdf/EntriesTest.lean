import Pdf.DocumentTest
import Pdf.Interactive.Media
import Pdf.Interactive.Model
import Pdf.Interactive.Session
import Pdf.Interactive.Signature
import Pdf.Interchange.Production

/-!
# What the entries of tables say, where another entry decides whether they count (ISO 32000-2, clauses 12 to 14)
-/

namespace Pdf.EntriesTest

open DocumentTest PageTest

def text (value : String) : Object := DocumentTest.text value
def place : Place := { version := ⟨2, 0⟩ }

/-! ## The data of a form by themselves (12.7.8) -/

/-- An FDF file with these entries of its catalog and other objects from the number 2 on. -/
def data (entries : Dictionary) (others : List Object := []) (header : String := "1.2") (catalog : Dictionary := []) : ByteArray :=
  let one (number : Nat) (value : Object) : List UInt8 := (Write.definition? number 0 value).getD []
  s!"%FDF-{header}\n".toUTF8 ++ ⟨(one 1 (.dictionary ([("FDF", .dictionary entries)] ++ catalog))
    ++ (others.mapIdx fun i value => one (i + 2) value).flatten).toArray⟩ ++ "trailer\n<</Root 1 0 R>>\n".toUTF8

/-- The form of a document that can be read. -/
def ownForm? (file : File) : Option Form := (file.form?).toOption.join

/-- A form with a text, a choice and a push button, each its own widget; and its document. -/
def form? : Option File :=
  let field (type : String) (label : String) (more : Dictionary) : Object := .dictionary ([("Type", name "Annot"), ("Subtype", name "Widget"),
    ("Rect", integers [0, 0, 10, 10]), ("FT", name type), ("T", text label)] ++ more)
  file? [("AcroForm", .dictionary [("Fields", .array [.reference 10 0, .reference 11 0, .reference 12 0, .reference 13 0]),
        ("DA", text "/F 10 Tf"), ("DR", .dictionary [("Font", .dictionary [("F", .reference 9 0)])])]),
      ("Names", .dictionary [("Pages", .dictionary [("Names", .array [text "look", .reference 4 0])])])]
    [("Annots", .array [.reference 10 0, .reference 11 0, .reference 12 0, .reference 13 0])]
    [field "Tx" "t" [("V", text "a")], field "Ch" "c" [("Opt", .array [text "x"]), ("V", text "x")],
      field "Btn" "b" [("Ff", .integer (2 ^ 16)), ("MK", .dictionary [("CA", text "go"), ("IF", .dictionary [])]),
        ("AP", .dictionary [("N", .reference 14 0)])],
      field "Tx" "d" [("V", text "D:20261230"), ("Ff", .integer 4)],
      .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10])] "0 0 5 5 re f".toUTF8]

/-- spec 070 FR16: data go to the fields of the same names (table 249): the value in the encoding that the file says (table 246), options
for a choice alone, each only its text, how an icon fits into `MK` of a button, a page that it is to look like, and what they refer to under
another number, since theirs mean something else here. -/
def data_go_into_their_fields : Bool :=
  let after (entries : Dictionary) (others : List Object := []) : Option File := do
    let viewer : Viewer := { reading := DocumentTest.reading, width := 100, height := 100, unicode := Unicode.reference
                             decode := fun encoding bytes => if encoding == "Turned" then some (.ofList (textOf bytes).toList.reverse) else none }
    return (← ((({ file := ← form? } : Session).withData viewer (data entries others)).toOption)).1.file
  let field (file : Option File) (label : String) : Option Field := do (← ownForm? (← file)).field? label
  let value (file : Option File) (label key : String) : Option Object := do (← field file label).entries.lookup key
  let widget (file : Option File) (label key : String) : Option Object := do
    let file ← file
    let (_, own) ← (← field (some file) label).widgets.head?
    return file.place.follow (← own.lookup key)
  let one (label : String) (more : Dictionary) : Dictionary := [("Fields", .array [.dictionary (("T", text label) :: more)])]
  -- The values have only the letters that the font has.
  let options := ("Opt", Object.array [.array [text "y", .string "/F 1 Tf".toUTF8], text "z"])
  value (after (one "t" [("V", text "b"), options])) "t" "V" == some (text "b") && value (after (one "t" [options])) "t" "Opt" == none
    && value (after (one "c" [options])) "c" "Opt" == some (.array [text "y", text "z"])
    && value (after (("Encoding", name "Turned") :: one "t" [("V", text "ab")])) "t" "V" == some (text "ba")
    -- With its name turned as well.
    && value (after (("Encoding", name "Turned") :: one "eht" [("V", text "ab")])) "t" "V" == some (text "a")
    && (after (("Encoding", name "Nobody") :: one "t" [])).isNone
    && widget (after (one "b" [("IF", .dictionary [("SW", name "N")])])) "b" "MK"
      == some (.dictionary [("IF", .dictionary [("SW", name "N")]), ("CA", text "go")])
    && (widget (after (one "b" [("AP", .dictionary [("N", .reference 2 0)])] ) ) "b" "AP").isSome
    && ((widget (after (one "b" [("A", .dictionary [("S", name "URI"), ("URI", .reference 2 0)])]) ) "b" "A").map Object.entries).map
      (·.lookup "URI") == some (some .null)
    && (do
      let file ← after (one "b" [("A", .dictionary [("S", name "URI"), ("URI", .reference 2 0)])]) [text "u"]
      let own ← widget (some file) "b" "A"
      return file.place.follow (← own.entries.lookup "URI")) == some (text "u")
    -- Table 249, `APRef`: the page with the name is as large as its box, and is a form here.
    && (do
      let file ← after (one "b" [("APRef", .dictionary [("N", .dictionary [("Name", text "look")])])])
      let look ← widget (some file) "b" "AP"
      return (file.place.find? (file.place.follow (← look.entries.lookup "N")).entries "BBox")).join.map
        (fun object => (Function.numbers? place object)) == some (some [0, 0, 100, 100])

#guard data_go_into_their_fields

/-- What data make of the document with a form, and what they say to whoever shows it. -/
def brought? (entries : Dictionary) (others : List Object := []) (start : Option File := form?) (find : FileSpecification → Option File := fun _ => none)
    : Option (File × List String) := do
  let viewer : Viewer := { reading := DocumentTest.reading, width := 100, height := 100, unicode := Unicode.reference, find }
  let (session, effects) ← (({ file := ← start } : Session).withData viewer (data entries others)).toOption
  return (session.file, effects.map fun
    | .status text => s!"status {text}"
    | .openIn frame _ => s!"frame {frame}"
    | .other (.script text) => text
    | _ => "other")

/-- spec 070 FR16: the annotations of such data come to the page that each names (table 254), with whatever they refer to; an answer to
another one knows it by its name, which is one of the data or of the page (table 172), and an annotation takes the place of one that is
called the same (table 166). None comes in of a type that such data can't have, or for a page that isn't there. -/
def data_bring_their_annotations : Bool :=
  let remark (page : Int) (more : Dictionary) (type : String := "Text") : Object :=
    .dictionary ([("Type", name "Annot"), ("Subtype", name type), ("Rect", integers [0, 0, 5, 5]), ("Page", .integer page)] ++ more)
  let start := file? [] [("Annots", .array [.reference 10 0])] [remark 0 [("NM", text "old"), ("Contents", text "before")]]
  let after := brought? [("Annots", .array [.reference 2 0, remark 0 [("NM", text "two"), ("IRT", text "one")],
      remark 1 [("IRT", text "old"), ("Popup", .reference 3 0)], remark 0 [] "Link", remark 7 [],
      remark 0 [("IRT", text "old")]])]
    [remark 0 [("NM", text "one"), ("Contents", text "x")], .dictionary [("Type", name "Annot"), ("Subtype", name "Popup")]] start
  let shown := do
    let (file, _) ← after
    let pages ← file.pages.toOption
    return pages.map fun page => (page.annotations file).map fun one =>
      let get (key : String) := (file.place.find? one.entries key).map file.place.follow
      let answered := (get "IRT").bind fun other => textOf? ((file.place.find? other.entries "NM").map file.place.follow)
      (textOf? (get "NM"), answered, (get "Popup").isSome, (get "Page").isSome,
        (file.place.find? one.entries "P").bind file.place.identifier? == some page.identifier || (get "P").isNone)
  let replaced := do
    let (file, _) ← brought? [("Annots", .array [remark 0 [("NM", text "old"), ("Contents", text "after")]])] [] start
    let page ← (← file.pages.toOption).head?
    return (page.annotations file).map fun one => textOf? (file.place.find? one.entries "Contents")
  shown == some [[(some "old", none, false, true, true), (some "one", none, false, false, true), (some "two", some "one", false, false, true),
      (none, some "old", false, false, true)], [(none, none, true, false, true)]]
    && replaced == some [some "after"]

#guard data_bring_their_annotations

/-- spec 070 FR16: scripts of such data run in the order of table 248, and those for others stay in the document; then comes what the data
say to the user, and the frame in which the document is opened (table 246). -/
def data_bring_scripts_and_a_status : Bool :=
  let entries : Dictionary := [("Status", text "thanks"), ("Target", text "top"), ("JavaScript", .dictionary [("Before", text "b()"),
    ("After", text "a()"), ("AfterPermsReady", text "p()"), ("Doc", .array [text "two", text "g()", text "one", text "f()"])])]
  let after := brought? entries
  after.map (·.2) == some ["g()", "f()", "b()", "a()", "p()", "status thanks", "frame top"]
    && (after.bind fun (file, _) => (file.scripts).toOption).map (·.map fun (name, action) => (textOf name, match action with
      | .script text => text
      | _ => "")) == some [("one", "f()"), ("two", "g()")]

#guard data_bring_scripts_and_a_status

/-- A document whose second page can be copied: a red square, a field `t` below `Form`, and one of two widgets. The third one has a remark
and its window. -/
def templates? : Option File := do
  let widget (more : Dictionary) : Object := .dictionary ([("Type", name "Annot"), ("Subtype", name "Widget")] ++ more)
  let file ← file? [("AcroForm", .dictionary [("Fields", .array [.reference 10 0, .reference 14 0]), ("DA", text "0 0 1 rg /F 10 Tf"),
        ("DR", .dictionary [("Font", .dictionary [("F", .reference 9 0)])])]),
      ("Names", .dictionary [("Templates", .dictionary [("Names", .array [text "one", .reference 17 0, text "two", .reference 18 0])])])]
    [] [.dictionary [("T", text "Form"), ("Kids", .array [.reference 11 0, .reference 12 0]), ("FT", name "Tx")],
      widget [("T", text "t"), ("Parent", .reference 10 0), ("Rect", integers [10, 10, 40, 30]), ("BS", .dictionary [("W", .integer 1)])],
      .dictionary [("T", text "u"), ("Parent", .reference 10 0)], .null,
      .dictionary [("T", text "c"), ("FT", name "Btn"), ("Kids", .array [.reference 15 0, .reference 16 0]), ("V", name "Off")],
      widget [("Parent", .reference 14 0), ("Rect", integers [50, 0, 60, 10])], widget [("Parent", .reference 14 0), ("Rect", integers [70, 0, 80, 10])],
      .dictionary [("Type", name "Template"), ("MediaBox", integers [0, 0, 100, 50]), ("Resources", .dictionary []), ("Contents", .reference 19 0),
        ("Annots", .array [.reference 11 0, .reference 15 0, .reference 16 0])],
      .dictionary [("Type", name "Template"), ("MediaBox", integers [0, 0, 100, 100]), ("Resources", .dictionary []), ("Contents", .reference 20 0),
        ("Annots", .array [.reference 21 0, .reference 22 0])],
      .stream [] "1 0 0 rg 0 0 100 50 re f".toUTF8, .stream [] "0 1 0 rg 0 0 50 50 re f".toUTF8,
      .dictionary [("Subtype", name "Text"), ("Rect", integers [60, 60, 80, 80]), ("T", text "Ada"), ("Popup", .reference 22 0)],
      .dictionary [("Subtype", name "Popup"), ("Rect", integers [80, 60, 99, 80]), ("Parent", .reference 21 0)]]
  return file

/-- spec 070 FR16: a page that data add is made of others by their names (12.7.8.3.3): one with its size, its look, its annotations and its
fields, whose names get a number of the page, the template and one more where they are there already, unless the data say that they stay; or
several, each on top of the one before. The data for its fields go into those. -/
def data_bring_new_pages : Bool :=
  let template (label : String) (more : Dictionary := []) : Object := .dictionary ([("TRef", .dictionary [("Name", text label)])] ++ more)
  let field := ("Fields", Object.array [.dictionary [("T", text "Form"), ("Kids", .array [.dictionary [("T", text "t"), ("V", text "a")]])]])
  let after (templates : List Object) (start : Option File := templates?) (find : FileSpecification → Option File := fun _ => none) : Option File :=
    (brought? [("Pages", .array [.dictionary [("Templates", .array templates)]])] [] start find).map (·.1)
  let colors (file : Option File) (points : List (Rat × Rat)) : Option (Nat × Option (List (List Rat))) := do
    let file ← file
    let pages ← file.pages.toOption
    let page ← pages.getLast?
    let box ← page.mediaBox? file
    let sheet ← (page.sheet file DocumentTest.reading screen 1).toOption
    let own ← page.shownBox? file
    let (matrix, _, _) := Page.toDevice own 0 1
    let marks ← (page.allMarks file DocumentTest.reading matrix own).toOption
    let (layers, _) ← (Layer.ofMarks (page.context file DocumentTest.reading matrix own) DocumentTest.reading.limits.depth
        DocumentTest.reading.limits.operators marks).toOption
    return (pages.length, points.mapM fun (x, y) =>
      (Render.pageAt { device := screen, place := file.place } [1, 1, 1] false none layers ⟨x, box.top - y⟩).toOption.filter fun _ => 0 < sheet.width)
  let names (file : Option File) := (file.bind ownForm?).map fun form => form.fields.map fun one => (one.name, textOf? (one.entries.lookup "V"))
  let plain := after [template "one" [field]]
  let kept := after [template "one" [field, ("Rename", .boolean false)]]
  let elsewhere := after [.dictionary [("TRef", .dictionary [("Name", text "one"), ("F", text "o.pdf")])]] (file? [] []) fun _ => templates?
  -- `a` is blue from 2 beside the edge of its field on, in the middle of its height.
  colors plain [(80, 40), (15, 18), (80, 49)] == some (3, some [[1, 0, 0], [0, 0, 1], [1, 0, 0]])
    && names plain == some [("Form.t", none), ("Form.u", none), ("c", none), ("P3.one_0.Form.t", some "a"), ("P3.one_0.c", none)]
    && names kept == some [("Form.t", some "a"), ("Form.u", none), ("c", none), ("Form.t", some "a"), ("c", none)]
    && ((plain.bind ownForm?).bind (·.field? "P3.one_0.c")).map (fun one => (one.widgets.length, one.entries.lookup "V")) == some (2, some (name "Off"))
    && names elsewhere == some [("Form.t", none), ("c", none)] && colors elsewhere [(80, 40)] == some (3, some [[1, 0, 0]])
    && colors (after [template "one", template "two"]) [(25, 25), (75, 25), (75, 60)] == some (3, some [[0, 1, 0], [1, 0, 0], [1, 1, 1]])
    && colors (after [template "none"]) [] == some (2, some []) && (plain.bind (·.pages.toOption)).map (·.map (·.entries.lookup "TemplateInstantiated"))
      == some [none, none, some (name "one")]

#guard data_bring_new_pages

/-- spec 070 FR16: a remark on a page that is copied keeps its author, and its window still knows whose it is (tables 172 and 186). -/
def remarks_are_copied_with_their_author : Bool :=
  let found := do
    let template := Object.dictionary [("TRef", .dictionary [("Name", text "two")])]
    let (file, _) ← brought? [("Pages", .array [.dictionary [("Templates", .array [template])]])] [] templates? fun _ => none
    let page ← (← file.pages.toOption).getLast?
    let [remark, window] := page.annotations file | none
    let to (annotation : Annotation) (key : String) : Option (Nat × Nat) := (annotation.entries.lookup key).bind file.place.identifier?
    return (remark.type, textOf? (remark.entries.lookup "T"), window.type, to remark "Popup" == window.identifier && window.identifier.isSome,
      to window "Parent" == remark.identifier && remark.identifier.isSome, to remark "P" == some page.identifier)
  found == some ("Text", some "Ada", "Popup", true, true, true)

#guard remarks_are_copied_with_their_author

/-- spec 070 FR16: the version of the data is the later one of the header's and of `Version` (table 245), and a file in it that is encrypted
opens with its password (table 247). -/
def data_have_a_version_and_a_password : Bool :=
  let version (header : String) (own : String) : Option Version :=
    ((Fdf.read (data [] [] header [("Version", name own)])).toOption).map (·.version)
  let secret := Crypto.Rc4.apply (Fdf.fileKey "p".toUTF8) "inside".toUTF8
  let inside (password : Option String) (revision : Int) : Option ByteArray := do
    let file ← (Fdf.read (data [("EmbeddedFDFs", .array [.dictionary [("Type", name "Filespec"), ("F", text "a"),
      ("EF", .dictionary [("F", .reference 2 0)])]])] [.stream [("EncryptionRevision", .integer revision)] (← secret)])).toOption
    let one ← (← file.embedded.head?).embedded
    (file.embeddedData one (password.map String.toUTF8)).toOption
  version "1.2" "1.7" == some ⟨1, 7⟩ && version "1.7" "1.4" == some ⟨1, 7⟩ && version "1.2" "x" == some ⟨1, 2⟩
    && inside (some "p") 1 == some "inside".toUTF8 && inside none 1 == none && inside (some "p") 2 == none
    && inside (some "q") 1 != some "inside".toUTF8

#guard data_have_a_version_and_a_password

/-- What a submit-form action with some flags sends, from the document with a form. -/
def submitted? (flags : Int) (more : Dictionary := []) (extras : Fdf.Extras := {}) : Option (Submission × Option Fdf) := do
  let file ← form?
  let submission ← ((← ownForm? file).submission file.place ([("S", name "SubmitForm"), ("F", text "u"), ("Flags", .integer flags)] ++ more)
    (some (⟨10, 10, 30, 30⟩, ⟨15, 22⟩))).toOption
  return (submission, (Fdf.file? file.place submission extras).bind fun bytes => (Fdf.read bytes).toOption)

/-- spec 070 FR16: what goes with a submission by its flags (table 240): in FDF the fields with their values, a push button with its look
and only if the action names fields, the updates, the annotations of all or of the user, and the file or its name; in HTML's form the place
of a click; and with the flag for the whole document no other one but that for `GET`. A field that isn't to leave the document never does.
-/
def submissions_have_what_their_flags_say : Bool :=
  let named := ("Fields", Object.array [.reference 10 0, .reference 12 0])
  let labels (own : Option (Submission × Option Fdf)) : Option (List String) := own.map fun (submission, _) => submission.values.map (·.1)
  let extras : Fdf.Extras := {
    updates := some "changes".toUTF8, file := some (text "me.pdf"), user := "Ada"
    annotations := [(0, { identifier := none, type := "Text", area := ⟨0, 0, 1, 1⟩, entries := [("Subtype", name "Text"), ("T", text "Ada")] }),
      (1, { identifier := none, type := "Text", area := ⟨0, 0, 1, 1⟩, entries := [("Subtype", name "Text"), ("T", text "Bob")] }),
      (1, { identifier := none, type := "Link", area := ⟨0, 0, 1, 1⟩, entries := [("Subtype", name "Link")] })] }
  let fdf (flags : Int) (more : Dictionary := []) : Option Fdf := (submitted? flags more extras).bind (·.2)
  let has (flags : Int) (key : String) : Option Bool := (fdf flags).map fun own => (own.entries.lookup key).isSome
  let look := do
    let own ← fdf 0 [named]
    let button ← own.fields.find? (·.name == "b")
    let looks ← own.place.find? button.entries "AP"
    match own.place.follow (← own.place.find? (own.place.follow looks).entries "N") with | .stream _ data => some data | _ => none
  labels (submitted? 0) == some ["t", "c"] && labels (submitted? 0 [named]) == some ["t", "b"]
    && labels (submitted? 4 [named]) == some ["t"] && look == some "0 0 5 5 re f".toUTF8
    && (submitted? 0).map (·.1.format) == some .fdf && (submitted? (2 ^ 5)).map (·.1.format) == some .xfdf
    && (submitted? (4 + 8 + 16)).map (fun (own, _) => (own.format, own.coordinates)) == some (.html true, some (5, 8))
    && (submitted? (2 ^ 8 + 4)).map (fun (own, _) => (own.format, own.values.length, own.coordinates)) == some (.pdf false, 0, none)
    && (submitted? (2 ^ 8 + 8)).map (·.1.format) == some (.pdf true)
    && [0, 2 ^ 6].map (has · "Differences") == [some false, some true] && [0, 2 ^ 11].map (has · "F") == [some true, some false]
    && [0, 2 ^ 7, 2 ^ 7 + 2 ^ 10].map (fun flags => (fdf flags).map fun own => own.annotations.map (·.1)) == [some [], some [0, 1], some [0]]
    && (fdf 0).map (fun own => own.fields.map fun one => (one.name, one.entries.lookup "V")) == some [("t", some (text "a")), ("c", some (text "x"))]

#guard submissions_have_what_their_flags_say

/-- spec 070 FR16: each way to submit has the type of what is sent, as whoever sends it needs it (table 240; 12.7.5.3; 12.7.8.1; RFC 8118,
§8), and `GET` has none, for all of it is in the URL. -/
def submissions_have_a_type : Bool :=
  let type (flags : Int) (more : Dictionary := []) : Option (Except Stop (Option String)) := (submitted? flags more).map (·.1.contentType?)
  let is (found : Option (Except Stop (Option String))) (wanted : Option String) : Bool := match found with
    | some (.ok own) => own == wanted
    | _ => false
  is (type 0) (some "application/fdf") && is (type 4) (some "application/x-www-form-urlencoded") && is (type (4 + 8)) none
    && is (type (2 ^ 8)) (some "application/pdf") && is (type (2 ^ 8 + 8)) (some "application/pdf")
    && (match type (2 ^ 5) with | some (.error (.unsupported _)) => true | _ => false)
    && is ((submitted? 4).map fun (own, _) => { own with values := [("f", .file "a.txt")] }.contentType?) (some "multipart/form-data")

#guard submissions_have_a_type

/-- spec 070 FR16: `NewWindow` of a launch action counts unless the file is no PDF (table 207): by the type that it has inside of the
document, or by the end of its name, which RFC 8118, §8 has; and a name without one, or a URL, says nothing. -/
def only_a_pdf_gets_a_window : Bool :=
  let window (file : Object) : Option (Option Bool) := do
    match (← (Action.read place [("S", name "Launch"), ("F", file), ("NewWindow", .boolean true)]).toOption) with
    | .launch _ _ own => some own
    | _ => none
  let inside (type : String) : Object := .dictionary [("F", text "a.pdf"), ("EF", .dictionary [("F", .stream [("Subtype", name type)] .empty)])]
  window (text "b/a.PDF") == some (some true) && window (text "b.pdf/a.txt") == some none && window (text "b.txt/pdf") == some (some true)
    && window (inside "application/pdf") == some (some true) && window (inside "text/plain") == some none
    && window (.dictionary [("FS", name "URL"), ("F", text "https://a.example/b")]) == some (some true)

#guard only_a_pdf_gets_a_window

/-- spec 070 FR16: names and values in the way of a form of HTML, in the encoding that the action names (table 239, `CharSet`), and one that
nobody has stops with its name. -/
def submissions_are_written_for_a_url : Bool :=
  let written (charset : Option String) : Option (Except Stop String) := do
    let (submission, _) ← submitted? 4 ((charset.map fun one => ("CharSet", text one)).toList ++ [("Fields", .array [.reference 10 0])])
    return Fdf.urlencoded submission "b" fun name value => if name == "up" then some value.toUpper.toUTF8 else none
  (match written none with | some (.ok own) => own | _ => "") == "t=a" && (match written (some "up") with | some (.ok own) => own | _ => "") == "T=A"
    && (match written (some "none") with | some (.error (.unsupported _)) => true | _ => false)

#guard submissions_are_written_for_a_url

/-! ## Signatures (12.8 and 12.7.5.5) -/

/-- spec 070 FR16: a time stamp says nothing of who signed, whatever stands beside it (table 255); a rule about changes that nobody knows
leaves a verdict open where `V` is 1; a file from before 2.0 that names no hash function for a rule has MD5 (table 256); and a policy for
signatures counts only with its identifier (table 238). -/
def signatures_say_what_their_tables_say : Bool :=
  let signature (more : Dictionary) (place : Place := place) : Signature := .read place ([("Type", name "Sig"), ("Name", text "Ada")] ++ more)
  let rule (method : String) (more : Dictionary := []) := ("Reference", Object.array [.dictionary (("TransformMethod", name method) :: more)])
  let stamped := signature [("SubFilter", name "ETSI.RFC3161"), rule "DocMDP"]
  let plain := signature [("SubFilter", name "adbe.pkcs7.detached"), rule "DocMDP"]
  let policy (more : Dictionary) := (Signature.policy? place more).map fun own => (own.identifier, own.function, own.commitments)
  let digest (version : Version) := ((plain.references { version }).head?.map (·.digest))
  (stamped.statement place).name == none && (plain.statement place).name == some "Ada" && (stamped.references place).isEmpty
    && (plain.references place).length == 1 && digest ⟨1, 7⟩ == some (some "MD5") && digest ⟨2, 0⟩ == some none
    && (signature [rule "Mine", ("V", .integer 1)]).hasUnknownRule place && !(signature [rule "Mine"]).hasUnknownRule place
    && !(signature [rule "DocMDP", ("V", .integer 1)]).hasUnknownRule place
    && policy [("SignaturePolicyHashAlgorithm", name "SHA256")] == none
    && policy [("SignaturePolicyOID", text "1.2"), ("SignaturePolicyHashAlgorithm", name "SHA256"),
      ("SignaturePolicyCommitmentType", .array [text "a", text "b"])] == some ("1.2".toUTF8, some "SHA256", some ["a", "b"])
    && policy [("SignaturePolicyOID", text "1.2"), ("SignaturePolicyCommitmentType", .array [text ""])] == some ("1.2".toUTF8, none, none)

#guard signatures_say_what_their_tables_say

/-- spec 070 FR16: what `SigFlags` says of a document (table 225), and the lock and the wishes of a field for a signature (table 235). -/
def forms_say_what_their_signatures_need : Bool :=
  let file (flags : Int) : Option File := file? [("AcroForm", .dictionary [("SigFlags", .integer flags), ("Fields", .array [.dictionary [
    ("T", text "s"), ("FT", name "Sig"), ("Lock", .dictionary [("Action", name "All")])]])])] []
  let said (flags : Int) := (file flags).bind fun file => (ownForm? file).map (·.signatures file.place)
  let signing := (file 0).bind fun file => (ownForm? file).bind fun form => (form.fields.head?).map (·.signing file.place)
  said 0 == some (false, false) && said 1 == some (true, false) && said 3 == some (true, true)
    && signing.map (fun (lock, seed) => (lock.isSome, seed.isSome)) == some (true, false)

#guard forms_say_what_their_signatures_need

/-! ## Media (13.2) -/

/-- spec 070 FR24: a window has the parameters that its kind has a use for (table 294): color and opacity count but for one that nobody
sees, a monitor for one of its own or for the whole screen, and what is inside of `F` only for one of its own, whose title is there with its
bar alone, in the language of the reader. A value that nobody knows is as if it were not there where it is only wished, and against it where
it is required. -/
def windows_have_what_they_can_use : Bool :=
  let screen (kind : Int) (more : Dictionary := []) (own : Dictionary := []) (language : String := "en") : Option Media.Screen :=
    Media.Screen.read? place [("MH", .dictionary ([("W", .integer kind), ("B", integers [1, 0, 0]), ("O", .real (1 / 2)), ("M", .integer 3)] ++ more)),
      ("BE", .dictionary [("F", .dictionary own)])] language
  let titled := [("T", Object.boolean true), ("TT", .array [text "de", text "Bild", text "", text "Picture"])]
  let at' (wished required : Int) : Option Media.Screen := Media.Screen.read? place
    [("BE", .dictionary [("W", .integer wished)]), ("MH", .dictionary (if required < 0 then [] else [("M", .integer required)]))]
  (screen 0).map (fun own => (own.color, own.opacity, own.monitor)) == some (some [1, 0, 0], 1 / 2, 3)
    && (screen 2).map (fun own => (own.color, own.opacity, own.monitor)) == some (none, 1, 0)
    && (screen 1).map (fun own => (own.opacity, own.monitor)) == some (1, 3) && (screen 3).map (·.monitor) == some 0
    && (screen 0 [] titled).map (fun own => (own.hasTitle, own.title)) == some (true, "Picture")
    && (screen 0 [] titled "de").map (·.title) == some "Bild" && (screen 0 [] (("T", .boolean false) :: titled.drop 1)).map (·.title) == some ""
    && (screen 3 [] titled).map (·.title) == some "" && (at' 9 (-1)).map (·.window) == some 3 && (at' 0 9).isNone

#guard windows_have_what_they_can_use

/-- spec 070 FR24: a rendition can be played by a machine with a player that is allowed and knows its type (13.2.3.2, 13.2.7.2.2): one that
a document needs has to be there, one that it forbids doesn't count, and a player that can't be told a base is none for a clip that needs
one. A form needs none. A software identifier with something that nobody knows is no player that has to be there. -/
def renditions_find_their_players : Bool :=
  let identifier (own : String) (more : Dictionary := []) : Object :=
    .dictionary [("PID", .dictionary ([("Type", name "SoftwareIdentifier"), ("U", text s!"vnd.adobe.swname:{own}")] ++ more))]
  let system : Media.System := { players := [{ name := "one", version := [2], plays := (· == "video/a"), takesBase := false },
    { name := "two", version := [3], plays := (· == "video/b") }] }
  let clip (type : String) (more : Dictionary := []) : Object := .dictionary ([("S", name "MCD"), ("CT", text type),
    ("D", .dictionary [("Type", name "Filespec"), ("F", text "a")])] ++ more)
  let plays (own : Option Object) (parameters : Dictionary := []) : Bool :=
    (Media.isPlayable place system { name := "", clip := own, parameters, screen := [] }).toOption == some true
  let players (key : String) (all : List Object) : Dictionary := [("PL", .dictionary [(key, .array all)])]
  let form : Object := .dictionary [("S", name "MCD"), ("D", .stream [("Type", name "XObject"), ("Subtype", name "Form"),
    ("BBox", integers [0, 0, 1, 1])] .empty)]
  plays (some (clip "video/a")) && plays (some (clip "video/b")) && !plays (some (clip "video/c")) && plays (some form)
    && plays (some (clip "video/a")) (players "MU" [identifier "one"]) && !plays (some (clip "video/a")) (players "MU" [identifier "two"])
    && !plays (some (clip "video/a")) (players "NU" [identifier "one"]) && !plays (some (clip "video/a")) (players "MU" [identifier "one"
      [("L", integers [5])]])
    -- One that says something unknown is one of those that may not play.
    && !plays (some (clip "video/a")) (players "MU" [identifier "one" [("Mine", .integer 1)]])
    && !plays (some (clip "video/a" [("MH", .dictionary [("BU", text "https://a.example/")])]))
    && plays (some (clip "video/b" [("MH", .dictionary [("BU", text "https://a.example/")])]))
    && !plays none && plays none (players "A" [identifier "two"])
    -- Table 285, 0x4817d3f8: the data say themselves what they are.
    && !plays (some (.dictionary [("S", name "MCD"), ("CT", text "video/a"), ("D", .dictionary [("F", text "a")])]))

#guard renditions_find_their_players

/-- spec 070 FR16: a transition has only the entries that its style has a use for (table 164), and without a direction it goes to the right.
-/
def transitions_have_what_their_style_uses : Bool :=
  let one (style : String) (more : Dictionary := []) : Transition := .read place ([("S", name style)] ++ more)
  let all : Dictionary := [("Dm", name "V"), ("M", name "O"), ("Di", .integer 90), ("SS", .integer 2), ("B", .boolean true)]
  let used (style : String) := let own := one style all; (own.isVertical, own.isOutward, own.direction.isSome, own.scale == 2, own.isOpaque)
  used "Split" == (true, true, false, false, false) && used "Blinds" == (true, false, false, false, false)
    && used "Box" == (false, true, false, false, false) && used "Wipe" == (false, false, true, false, false)
    && used "Fly" == (false, true, true, true, true) && used "Dissolve" == (false, false, false, false, false)
    && (one "Wipe").direction == some 0 && (one "Wipe" [("Di", .integer 270)]).direction == some 270
    && (one "Fly" [("Di", name "None"), ("SS", .integer 2)]).direction == none && (one "Dissolve").direction == none

#guard transitions_have_what_their_style_uses

/-! ## Models (13.6) -/

/-- spec 070 FR24: the planes of a view are where the model begins and ends, unless the projection says that it has its own (table 316,
`CS`), and what is nearer than the first or farther than the second isn't seen. -/
def models_are_cut_by_their_planes : Bool :=
  let projection (more : Dictionary) : Model.Projection := .read place ([("Subtype", name "O")] ++ more)
  let own := [("CS", name "XNF"), ("N", Object.integer 2), ("F", .integer 5)]
  let seen (more : Dictionary) (z : Rat) : Bool :=
    let one := projection more
    (one.project? (one.planes 1 9) 1 10 10 (10, 10) ⟨0, 0, z⟩).isSome
  (projection []).planes 1 9 == (1, some 9) && (projection own).planes 1 9 == (2, some 5) && (projection (own.take 2)).planes 1 9 == (2, none)
    && [1 / 2, 1, 9, 10].map (seen []) == [false, true, true, false] && [1, 2, 5, 6].map (seen own) == [false, true, true, false]

#guard models_are_cut_by_their_planes

/-- spec 070 FR24: a comment on a view belongs to the annotation of the model that it names, by the object or by its name on the page
(table 324). -/
def comments_know_their_model : Bool :=
  let file := file? [] [] [.dictionary [("Subtype", name "3D"), ("NM", text "m")], .dictionary [("Subtype", name "3D"), ("NM", text "n")]]
  let seen (own : Object) : Option Bool := file.map fun file =>
    let annotation : Annotation := { identifier := some (10, 0), type := "3D", area := ⟨0, 0, 1, 1⟩
                                     entries := (file.objects.getD (10, 0) .null).entries }
    (Model.commentState file.place [("3DA", own)] annotation none .empty).1
  [Object.reference 10 0, .reference 11 0, text "m", text "n"].map seen == [some true, some false, some true, some false]

#guard comments_know_their_model

/-! ## Collections, structure, printing (12.3.5, 14.8 and 14.11) -/

/-- spec 070 FR16: the colors of a collection, each with its three numbers in their range (table 157), and the numbers that new folders can
have (table 159). -/
def collections_have_colors_and_numbers : Bool :=
  let own := do
    let file ← file? [("Collection", .dictionary [("Colors", .dictionary [("Background", integers [1, 0, 2]), ("CardBorder", integers [0, 1])]),
      ("Folders", .dictionary [("ID", .integer 0), ("Name", text "r"), ("Free", integers [3, 5, 9, 7, 8, 8])])])] []
    (Collection.read? file).toOption.join
  own.map (fun one => (one.colors.background, one.colors.card, one.colors.border)) == some (some [1, 0, 1], none, none)
    && own.map (·.free) == some [(3, 5), (8, 8)]

#guard collections_have_colors_and_numbers

/-- spec 070 FR25: where a background lies (table 363): on all of the page without a box, on its box, along the edges of the page that it is
attached to where two of them are opposite, or on what it stands behind; and what is part of a running head has its own box only. -/
def backgrounds_cover_what_they_say : Bool :=
  let crop : Rectangle := ⟨0, 0, 100, 200⟩
  let artifact (type : String) (more : Dictionary) : Structure.Artifact := .read place ([("Type", name type)] ++ more)
  let box := ("BBox", integers [10, 20, 30, 40])
  let edges (all : List String) := ("Attached", Object.array (all.map name))
  (artifact "Background" []).covers crop == some crop && (artifact "Background" [box]).covers crop == some ⟨10, 20, 30, 40⟩
    && (artifact "Background" [box, edges ["Left", "Right"]]).covers crop == some ⟨0, 20, 100, 40⟩
    && (artifact "Background" [box, edges ["Top"]]).covers crop == some ⟨10, 20, 30, 40⟩
    && (artifact "Background" [box, edges ["Left", "Right"]]).covers crop (some ⟨5, 5, 50, 50⟩) == some ⟨10, 20, 30, 40⟩
    && (artifact "Background" []).covers crop (some ⟨5, 5, 50, 50⟩) == some ⟨5, 5, 50, 50⟩
    && (artifact "Pagination" [box, edges ["Top", "Bottom"]]).covers crop == some ⟨10, 0, 30, 200⟩ && (artifact "Layout" []).covers crop == none

#guard backgrounds_cover_what_they_say

/-- spec 070 FR25: pictures that stand for larger ones in both versions (tables 406 and 407): the ink of a gray one, which is black where
nothing is said, or its inks by their names; and an output intent with a profile that is elsewhere (table 402). -/
def pictures_and_profiles_from_elsewhere : Bool :=
  let proxy (version : String) (more : Dictionary) : Option Production.Proxy := Production.proxy? place [("OPI", .dictionary [(version,
    .dictionary more)])]
  let old := proxy "1.3" [("Type", name "OPI"), ("Version", .real (13 / 10)), ("F", text "a"), ("Tint", .real (1 / 2)), ("GrayMap", integers [0, 9])]
  let colored := proxy "1.3" [("Color", .array [.integer 1, .integer 0, .integer 0, .integer 0, text "Blue"]), ("ColorType", name "Separation")]
  let new (inks : Object) := (proxy "2.0" [("Inks", inks), ("IncludedImageQuality", .integer 2)]).map fun one => (one.inks, one.includedQuality)
  let intent : Production.OutputIntent := .read place [("S", name "GTS_PDFX"), ("DestOutputProfileRef", .dictionary [
    ("CheckSum", text "sum"), ("ColorantTable", .array [name "Cyan", name "Gold"]), ("ProfileName", text "p"), ("ProfileCS", text "CMYK"),
      ("URLs", .array [.dictionary [("FS", name "URL"), ("F", text "https://a.example/p")]])])]
  old.map (fun one => (one.color, one.colorType, one.tint, one.grays)) == some (some ([0, 0, 0, 1], "Black"), "Spot", 1 / 2, [0, 9])
    && colored.map (fun one => (one.color, one.colorType)) == some (some ([1, 0, 0, 0], "Blue"), "Separation")
    && new (name "full_color") == some (some .fullColor, some 2) && new (name "registration") == some (some .registration, some 2)
    && new (.array [name "monochrome", text "Gold", .real (1 / 2), text "Cyan", .integer 1])
      == some (some (.monochrome [("Gold", 1 / 2), ("Cyan", 1)]), some 2)
    && (proxy "1.4" []).isNone
    && intent.profileElsewhere.map (fun own => (own.checksum, own.inks, own.space, own.name, own.files.length))
      == some (some "sum".toUTF8, ["Cyan", "Gold"], some "CMYK", some "p", 1)

#guard pictures_and_profiles_from_elsewhere

/-! ## Optional content and the order of annotations (8.11.4 and 12.5.1) -/

/-- spec 070 FR12, FR16: the list of groups for a user (table 99): all of them, or only those that a page has which is seen, each with
whether it is locked; and a group that is locked stays as it is for a user, but not for an action. -/
def groups_are_listed_for_a_user : Bool :=
  let group (label : String) : Object := .dictionary [("Type", name "OCG"), ("Name", text label)]
  let file (more : Dictionary) : Option File := file? [("OCProperties", .dictionary [("OCGs", .array [.reference 10 0, .reference 11 0]),
      ("D", .dictionary ([("Order", .array [.reference 10 0, .reference 11 0]), ("Locked", .array [.reference 11 0])] ++ more))])]
    [("Resources", .dictionary [("Properties", .dictionary [("P", .reference 11 0)])])] [group "a", group "b"]
  let shown (more : Dictionary) := (file more).bind fun file => (file.pages.toOption).map fun pages =>
    ((file.optionalContentPanel (pages.take 1)).toOption.getD []).filterMap fun
      | .group _ label isLocked => some (label, isLocked)
      | .list .. => none
  let switched := (file []).bind fun file => (OptionalContent.properties? file.place file.catalog).map fun properties =>
    let configuration := (((file.place.find? properties "D").map file.place.follow).map Object.entries).getD []
    let before := OptionalContent.initial file.place properties
    ([(10, 0), (11, 0)] : List Group).map fun one =>
      ((OptionalContent.switchedByUser file.place properties configuration one false before).lookup one,
        (OptionalContent.switched file.place properties configuration one false before).lookup one)
  shown [] == some [("a", false), ("b", true)] && shown [("ListMode", name "VisiblePages")] == some [("b", true)]
    && switched == some [(some false, some false), (some true, some false)]

#guard groups_are_listed_for_a_user

/-- spec 070 FR16: the order in which a key goes through the annotations of a page (12.5.1): by its rows and its columns as they are seen,
also where the page is turned, from the right in a document that is read so, by the structure, and fields first. -/
def annotations_are_visited_in_order : Bool :=
  -- 10 is above on the left, 11 above on the right, and 12, a field, below on the left.
  let one (type : String) (area : List Int) : Object := .dictionary [("Type", name "Annot"), ("Subtype", name type), ("Rect", integers area)]
  let order (tabs : String) (more : Dictionary := []) (catalog : Dictionary := []) : Option (List Nat) := do
    let file ← file? catalog ([("Tabs", name tabs), ("Annots", .array [.reference 12 0, .reference 11 0, .reference 10 0])] ++ more)
      [one "Text" [0, 80, 20, 100], one "Text" [80, 80, 100, 100], one "Widget" [0, 0, 20, 20],
        .dictionary [("Type", name "StructTreeRoot"), ("K", .dictionary [("S", name "P"), ("K", .array [
          .dictionary [("Type", name "OBJR"), ("Obj", .reference 11 0), ("Pg", .reference 3 0)],
          .dictionary [("Type", name "OBJR"), ("Obj", .reference 10 0), ("Pg", .reference 3 0)]])])],
        .dictionary [("Type", name "StructTreeRoot"), ("K", .dictionary [("S", name "Div"), ("K", .array [
          .dictionary [("S", name "Form"), ("K", .dictionary [("Type", name "OBJR"), ("Obj", .reference 12 0), ("Pg", .reference 3 0)])],
          .dictionary [("Type", name "OBJR"), ("Obj", .reference 10 0), ("Pg", .reference 3 0)],
          .dictionary [("S", name "Annot"), ("K", .dictionary [("Type", name "OBJR"), ("Obj", .reference 11 0), ("Pg", .reference 3 0)])]])])]]
    let page ← (← file.pages.toOption).head?
    return (← (page.annotationsInTabOrder file .standard).toOption).filterMap fun one => one.identifier.map (·.1)
  let fromRight : Dictionary := [("ViewerPreferences", .dictionary [("Direction", name "R2L")])]
  order "R" == some [10, 11, 12] && order "C" == some [10, 12, 11] && order "A" == some [12, 11, 10] && order "W" == some [12, 10, 11]
    && order "R" [] fromRight == some [11, 10, 12]
    && order "S" [] [("StructTreeRoot", .reference 13 0)] == some [11, 10, 12]
    -- An element in front of an annotation has another one in it, which comes first then.
    && order "S" [] [("StructTreeRoot", .reference 14 0)] == some [12, 10, 11]
    -- A quarter clockwise: what was below on the left is above on the left, and what was above on the left is above on the right.
    && order "R" [("Rotate", .integer 90)] == some [12, 10, 11] && order "C" [("Rotate", .integer 90)] == some [12, 10, 11]
    && order "C" [("Rotate", .integer 180)] == some [11, 12, 10]

#guard annotations_are_visited_in_order

/-- spec 070 FR25: a sequence in the appearance of an annotation is found by the annotation that owns the stream (table 357, `StmOwn`), and
one in a stream of the page by that. -/
def texts_of_annotations_are_in_the_tree : Bool :=
  let look (value : String) : Object := .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10]),
    ("Resources", .dictionary [("Font", .dictionary [("F", .reference 9 0)])])] s!"/P <</MCID 0>> BDC BT /F 10 Tf ({value}) Tj ET EMC".toUTF8
  let file := file? [("StructTreeRoot", .reference 12 0)] [("Annots", .array [.reference 10 0])]
    [.dictionary [("Type", name "Annot"), ("Subtype", name "Stamp"), ("Rect", integers [0, 0, 10, 10]), ("AP", .dictionary [("N", .reference 11 0)])],
      look "b", .dictionary [("Type", name "StructTreeRoot"), ("K", .dictionary [("S", name "P"), ("Pg", .reference 3 0), ("K", .array [
        .dictionary [("Type", name "MCR"), ("Pg", .reference 3 0), ("Stm", .reference 11 0), ("StmOwn", .reference 10 0), ("MCID", .integer 0)],
        .integer 0])])]] "/P <</MCID 0>> BDC BT /F 10 Tf (a) Tj ET EMC"
  (file.bind fun file => (file.text DocumentTest.reading).toOption).map (fun runs => String.join (runs.map (·.text))) == some "ba"

#guard texts_of_annotations_are_in_the_tree

/-! ## Integers below 0 -/

/-- spec 070 FR2, FR16: an integer below 0 names nothing where an index, a number of a page or a permission is meant, and not the first of
what there is (tables 147, 205, 209, 234, 236 and 309): a thread, an attached file, a view, pages to print, an option and what a lock
allows. -/
def integers_below_zero_name_nothing : Bool :=
  let minus : Object := .integer (-1)
  let article (thread : Object) := (Action.articleOf? place [{ information := [("Title", text "a")], beads := [] }] thread).isSome
  let target (page annotation : Object) : Option (Option Nat × Option Nat) :=
    match Action.targetPath place (some (.dictionary [("R", name "C"), ("P", page), ("A", annotation)])) with
    | .ok (.attached page annotation _) => some (page.getLeft?, annotation.getLeft?)
    | _ => none
  let view (own : Object) (default : Option Object) : Option String :=
    match Model.Model.read? place {} (.stream ([("Type", name "3D"), ("Subtype", name "U3D"), ("VA", .array [.dictionary [("IN", text "one"), ("XN", text "one")],
        .dictionary [("IN", text "two"), ("XN", text "two")]])] ++ (default.map (("DV", ·))).toList) .empty) with
    | .ok (some model) => ((model.view? place {} own).toOption.join).map (·.internalName)
    | _ => none
  let printed (items : List Int) := (file? [("ViewerPreferences", .dictionary [("PrintPageRange", integers items)])] []).map (·.preferences.printPages)
  let chosen (index : Object) : List Nat :=
    let field : Field := { identifier := none, name := "c", above := [], widgets := []
                           entries := [("FT", name "Ch"), ("Opt", .array [text "x", text "x"]), ("V", text "x"), ("I", .array [index])] }
    field.selected place
  let locked (permission : Object) (before : Option Nat) : Option Nat :=
    (lockedBy { entries := [], fields := [] } place [("Action", name "All"), ("P", permission)] before).2
  article (.integer 0) && !article minus && !article (.integer 1) && article (text "a")
    && target (.integer 2) (.integer 1) == some (some 2, some 1) && target minus minus == some (none, none)
    && view (.integer 1) none == some "two" && view minus none == none && view (name "D") (some (.integer 1)) == some "two" && view (name "D") (some minus) == none
    && printed [1, 3, -4, 5, 7, 8, 9] == some [(1, 3), (7, 8)]
    && chosen (.integer 1) == [1] && chosen minus == [0]
    && [locked (.integer 1) (some 2), locked (.integer 3) (some 2), locked minus (some 2), locked minus none, locked (.integer 7) none] ==
      [some 1, some 2, some 2, none, none]

#guard integers_below_zero_name_nothing

/-- spec 070 FR10, FR16: a word of flags is the 32 bits of its integer, which has those of its two's complement where it is below 0
(7.6.4.2, 0x5d86a5d0): of a field, a widget, a font and what data change of them. -/
def flags_are_bits_of_any_integer : Bool :=
  let field (flags : Int) : Field := { identifier := none, name := "t", above := [], widgets := [], entries := [("FT", name "Tx"), ("Ff", .integer flags)] }
  let set (own : Dictionary) (before : Int) : Option Object :=
    match Fdf.read (data [("Fields", .array [.dictionary ([("T", text "t")] ++ own)])]) with
    | .ok fdf => ((fdf.importedInto place { name := "t", entries := own } (field before)).entries.lookup "Ff")
    | .error _ => none
  [.integer 5, .integer (-1), .integer (-2), .integer (2 ^ 32 + 1), .real 1].map Object.flags? == [some 5, some (2 ^ 32 - 1), some (2 ^ 32 - 2), some 1, none]
    && (field (-1)).has place "ReadOnly" && (field (-1)).has place "RichText" && !(field (-2)).has place "ReadOnly"
    && (field (-2)).has place "Required" && !(field (-1)).has place "Radio"
    && set [("SetFf", .integer 1)] (-8) == some (.integer (2 ^ 32 - 7)) && set [("ClrFf", .integer (-1))] 7 == some (.integer 0)

#guard flags_are_bits_of_any_integer

end Pdf.EntriesTest
