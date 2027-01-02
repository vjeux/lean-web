import Pdf.EntriesTest
import Pdf.LinearizedTest
import Pdf.Run.Document

/-!
# What `lean-web-pdf` answers about a document (ISO 32000-2, clauses 7 to 14)

Each answer is asked of a small file that is made here. What has to come back is worked out from the text, and stands beside the request.
-/

namespace Pdf.Run.AnswersTest

open PageTest
open DocumentTest hiding text
open Protocol (Json)
open EntriesTest (data)

/-! ## Questions -/

/-- What stands at a way through an answer: a name of an object, or the number of an item. -/
def Way := List (String ⊕ Nat)

def found (answer : Json) : List (String ⊕ Nat) → Json
  | [] => answer
  | .inl name :: rest => match answer.field? name with | some own => found own rest | none => .str s!"no `{name}`"
  | .inr i :: rest => match answer with
    | .arr items => match items[i]? with | some own => found own rest | none => .str s!"no item {i}"
    | _ => .str "no list"

/-- Several values at once, each by the names on its way, with a point between them: `all.0.type`. -/
def says (answer : Json) (wanted : List (String × Json)) : Bool := wanted.all fun (way, own) => at' answer way == own
where
  at' (answer : Json) (way : String) : Json :=
    found answer ((way.splitOn ".").map fun step => match step.toNat? with | some n => .inr n | none => .inl step)

/-- An answer about a file, which is `null` where there is no file. -/
def about (file : Option File) (of : File → Json) : Json := file.elim .null of

/-- The same about its first page. -/
def aboutPage (file : Option File) (of : File → Page → Json) : Json :=
  about file fun file => ((file.pages.toOption >>= List.head?).elim .null (of file))

def dict (entries : Dictionary) : Object := .dictionary entries
def str (value : String) : Object := DocumentTest.text value
def texts (all : List String) : Json := .arr (all.map .str)
def nats (all : List Nat) : Json := .arr (all.map fun (n : Nat) => .num n)

/-! ## Files that a document carries (7.11, 12.3.5, 14.13) -/

/-- spec 070 FR16: the files of a collection come in the order that it says, here the greatest price first, and one that has nothing there
comes last (12.3.5.1; table 156). Each has its folder by the number in front of its name (12.3.5.2), and a cell for each column, a date as
the minute that it is in Greenwich and a number with what stands before it (table 48). -/
def collections_are_listed_in_their_order : Bool :=
  let attached (label : String) (data : Nat) (item : Dictionary) : List Object := [str label, dict ([("Type", name "Filespec"),
    ("F", str "f"),
    ("UF", str "f"), ("EF", dict [("F", .reference data 0)])] ++ if item.isEmpty then [] else [("CI", dict item)])]
  let data (parameters : Dictionary) : Object := .stream [("Type", name "EmbeddedFile"), ("Params", dict parameters)] "x".toUTF8
  let file := file? [("Names", dict [("EmbeddedFiles", dict [("Names", .array (attached "<2>b" 11 [("price", .integer 5)]
    ++ attached "<9>c" 12 []
        ++ attached "a" 13 [("price", dict [("D", .integer 3), ("P", str "EUR ")])]))])]),
      ("Collection", dict [("Schema", dict [("price", dict [("Subtype", name "N"), ("N", str "Price"), ("O", .integer 1)]),
          ("when", dict [("Subtype", name "ModDate"), ("N", str "When"), ("O", .integer 2)])]),
        ("View", name "T"), ("D", str "none"), ("Sort", dict [("S", name "price"), ("A", .boolean false)]),
        ("Folders", dict [("ID", .integer 0), ("Name", str "r"), ("Free", integers [3, 3]), ("Child", .reference 10 0)])])] []
    [dict [("ID", .integer 2), ("Name", str "two."), ("Parent", .reference 10 0)], data [("Size", .integer 7)], data [],
      data [("Size", .integer 9), ("ModDate", str "D:20000101003000+01'00'")]]
  -- March 1 of the year 2000 is 730,485 days behind that of the year 0, whose number is 1, and January 1 is 60 days before it. Half past
  -- midnight an hour east of Greenwich is 23:30 of the day before.
  let minutes : Int := (730485 + 1 - 60 - 1) * 1440 + 23 * 60 + 30
  let answer := about file (Attached.files (.obj []))
  let names := match found answer [.inl "collection", .inl "files"] with
    | .arr files => files.map fun one => (one.field? "name", one.field? "folder")
    | _ => []
  names == [(some (.str "b"), some (.num 2)), (some (.str "a"), some (.num 0)), (some (.str "c"), some (.num 0))]
    && says answer [("collection.view", .str "tiles"), ("collection.sort", .arr [.arr [.str "price", .bool false]]),
      ("collection.files.1.cells.0", .arr [.str "EUR ", .arr [.str "number", .str "3"]]),
      ("collection.files.1.cells.1", .arr [.str "", .arr [.str "date", .num minutes, .num 0]]),
      ("collection.files.2.cells", .arr [.null, .null]), ("collection.folders.kids.0.fit", .bool false),
      ("collection.folders.fit", .bool true),
      -- A document that is to be shown first and isn't there: the first of the list is (table 153, `D`).
      ("collection.first", .str "<2>b"), ("collection.free", .num 3)]

#guard collections_are_listed_in_their_order

/-- spec 070 FR25: files that belong to a document, each with what it is to it (table 43), and which of them is taken for what; where a name
is that is relative to the file that has it (7.11.2.2); and whether a file is what its checksum was made of (table 46). -/
def files_belong_to_their_document : Bool :=
  let one (label relationship : String) (data : Nat) : Object := dict [("Type", name "Filespec"), ("F", str label), ("UF", str label),
    ("AFRelationship", name relationship), ("EF", dict [("F", .reference data 0)])]
  let data (sum : String) : Object := .stream [("Subtype", name "text/csv"), ("Params", dict [("CheckSum",
    .string (Crypto.Md5.digest { bytes := sum.toUTF8 }))])] "1,2".toUTF8
  let file := file? [("AF", .array [one "../d.csv" "Data" 10, one "s.xml" "Source" 11])] [] [data "1,2", data "3"]
  let answer := about file (Attached.files (.obj [("file", .str "a/b/c.pdf")]))
  says answer [("associated.0.1", .str "Data"), ("associated.0.2", .str "a/d.csv"), ("associated.0.0.whole", .bool true),
    ("associated.1.2", .str "a/b/s.xml"), ("associated.1.0.whole", .bool false), ("taken.source.target", .str "s.xml"),
    ("taken.data.type", .str "text/csv"), ("taken.instead", .null), ("collection", .null), ("payload", .null)]

#guard files_belong_to_their_document

/-! ## What lies on a page (12.5) -/

/-- spec 070 FR16: annotations in the order in which a key goes from one to the next, each with its window, its icon and where its appearance
is, and each markup annotation with its answers (12.5.6.2); what a redaction takes, and what it puts there; and what makes actions happen
while the pointer moves (table 197): the button goes up where it went down, and an annotation is entered only while it is up. -/
def annotations_say_all_they_have : Bool :=
  let file := file? [] [("Annots", .array [.reference 10 0, .reference 11 0, .reference 12 0, .reference 13 0, .reference 14 0])]
    [dict [("Type", name "Annot"), ("Subtype", name "Text"), ("Rect", integers [0, 0, 20, 20]), ("Contents", str "why?"), ("T", str "Ada"),
        ("Popup", .reference 12 0), ("M", str "D:20260102"), ("AA", dict [("E", dict [("S", name "Named"), ("N", name "NextPage")])])],
      dict [("Type", name "Annot"), ("Subtype", name "Text"), ("Rect", integers [0, 0, 20, 20]), ("Contents", str "so"), ("T", str "Bob"),
        ("IRT", .reference 10 0), ("F", .integer 2)],
      dict [("Type", name "Annot"), ("Subtype", name "Popup"), ("Rect", integers [50, 50, 90, 90]), ("Parent", .reference 10 0),
        ("Open", .boolean true)],
      dict [("Type", name "Annot"), ("Subtype", name "Redact"), ("Rect", integers [40, 0, 60, 20]), ("OverlayText", str "gone"),
        ("DA", str "/F 5 Tf"), ("Repeat", .boolean true), ("Q", .integer 2)],
      dict [("Type", name "Annot"), ("Subtype", name "Stamp"), ("Rect", integers [70, 0, 90, 40]), ("AP", dict [("N", .reference 15 0)])],
      .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 10, 10])] .empty]
  let answer := aboutPage file OnPages.annotations
  let pointer (events : List Json) : Json := aboutPage file fun file page => match OnPages.pointed file page events with
    | .ok own => own
    | .error why => .str why
  let at' (x y : Int) : Json := .arr [.num (100 * x), .num (100 * y)]
  says answer [("all.0.type", .str "Text"), ("all.0.author", .str "Ada"), ("all.0.modified", .str "2026-1-2 0:0:0 0"),
    ("all.0.known", .bool true),
      ("all.0.window.area", .str "50 50 90 90"), ("all.0.window.open", .bool true), ("all.0.icon", .str "Note"),
      ("all.1.answers", .bool true),
      ("comments", .arr [.arr [.num 0, .arr [.num 1]], .arr [.num 3], .arr [.num 4]]),
      ("all.3.puts.text", .arr [.str "gone", .num 2, .bool true]),
      ("all.3.takes", .arr [.str "40 0 60 0 60 20 40 20"]),
      -- The square of 10 units is made as wide and as high as the rectangle.
      ("all.4.appearance", .str "2 0 0 4 70 0")]
    && pointer [at' 5 5, .str "down", at' 80 5, .str "up", at' 99 99] == .arr [.arr [.arr [.num 0, .str "E", .bool true]],
      .arr [.arr [.num 0, .str "D", .bool false]], .arr [.arr [.num 0, .str "X", .bool false]], .arr [.arr [.num 4, .str "E", .bool false]],
      .arr [.arr [.num 4, .str "X", .bool false]]]
    && pointer [.num 3] == .str "`pointer` has `[x, y]`, `down` and `up`"

#guard annotations_say_all_they_have

/-- spec 070 FR16: a redaction changes the bytes of the images under it (12.5.6.23), and only of these: four pixels in a row over the page, of
which the first two are taken out. -/
def redactions_change_images : Bool :=
  let file := file? [] [("Annots", .array [.reference 10 0]), ("Resources", dict [("XObject", dict [("X", .reference 11 0)])])]
    [dict [("Type", name "Annot"), ("Subtype", name "Redact"), ("Rect", integers [0, 0, 50, 100])],
      .stream [("Type", name "XObject"), ("Subtype", name "Image"), ("Width", .integer 4), ("Height", .integer 1),
        ("ColorSpace", name "DeviceGray"), ("BitsPerComponent", .integer 8)] ⟨#[200, 201, 202, 203]⟩] "100 0 0 100 0 0 cm /X Do"
  aboutPage file OnPages.redactions == .arr [.num 2] && aboutPage (file? [] []) OnPages.redactions == .null

#guard redactions_change_images

/-- spec 070 FR16: a file that is written with its redactions applied has nothing of what was there in any byte (12.5.6.23), and can't be an update, which would keep it. -/
def redactions_are_written : Bool :=
  let file := file? [] [("Annots", .array [.reference 10 0])] [dict [("Type", name "Annot"), ("Subtype", name "Redact"), ("Rect", integers [20, 0, 30, 100])]]
    "BT /F 10 Tf 0 50 Td (aabbaa) Tj ET"
  let bytes (request : Json) : Option ByteArray := file.bind fun file => match Written.written request file with
    | .ok (.ok answer) => (answer.field? "bytes").bind fun own => own.str?.bind bytes?
    | _ => none
  let has (bytes : Option ByteArray) (words : String) : Bool := bytes.any fun bytes => (List.range bytes.size).any fun i => bytes.extract i (i + words.utf8ByteSize) == words.toUTF8
  let after := bytes (.obj [("redact", nats [0])])
  has (bytes (.obj [])) "bb" && after.isSome && !has after "bb" && !has after "Redact" && (bytes (.obj [("redact", nats [0]), ("as", .str "update")])).isNone
    && (after.bind fun bytes => (File.read bytes).toOption).any (·.faults.isEmpty)

#guard redactions_are_written

/-! ## What plays (clause 13) -/

/-- spec 070 FR24: what a system plays of a document is its own: of two renditions for a screen the first is for a faster way than it has
(table 280), so the second is taken; its clip begins two seconds later and ends at a mark; its volume is a half, it is twice as wide as its
picture, and after its end nothing is there. Somebody who has no player for its type gets the text that stands for it. -/
def media_are_chosen_for_a_system : Bool :=
  let clip : Object := dict [("Type", name "MediaClip"), ("S", name "MCS"), ("Alt", .array [str "en", str "a cat"]),
    ("MH", dict [("B", dict [("S", name "T"), ("T", dict [("S", name "S"), ("V", .integer 2)])]),
    ("E", dict [("S", name "M"), ("M", str "end")])]),
    ("D", dict [("Type", name "MediaClip"), ("S", name "MCD"), ("CT", str "video/mp4"), ("Alt", .array [str "", str "a cat"]),
      ("D", dict [("Type", name "Filespec"), ("F", str "clip.mp4")])])]
  let rendition (label : String) (rate : Int) : Object := dict [("Type", name "Rendition"), ("S", name "MR"), ("N", str label), ("C", clip),
    ("MH", dict [("C", dict [("R", .integer rate)])]), ("P", dict [("BE", dict [("V", .integer 50), ("F", .integer 0)])])]
  let file := file? [("Names", dict [("Renditions", dict [("Names",
    .array [str "best", rendition "best" 9000, str "small", rendition "small" 10])])])]
    [("Annots", .array [.reference 10 0])]
    [dict [("Type", name "Annot"), ("Subtype", name "Screen"), ("Rect", integers [0, 0, 80, 60]), ("P", .reference 3 0),
      ("A", dict [("S", name "Rendition"), ("OP", .integer 0), ("AN", .reference 10 0),
      ("R", dict [("Type", name "Rendition"), ("S", name "SR"),
        ("N", str "both"), ("R", .array [rendition "best" 9000, rendition "small" 10])])])]]
  let request (plays : String) : Json := .obj [("system", .obj [("bitsPerSecond", .num 100), ("language", .str "en"),
      ("players", .arr [.obj [("name", .str "p"), ("plays", texts [plays])]])]), ("seconds", .num 1000),
    ("markers", .obj [("end", .num 600)]), ("times", .arr [.num 0, .num 150, .num 450]), ("width", .num 40), ("height", .num 30)]
  let answer := about file (Playing.media (request "video/mp4"))
  says answer [("named.0.rendition.plays", .null), ("named.1.rendition.plays", .str "small"),
    ("pages.0.0.does.rendition.plays", .str "small"),
      ("pages.0.0.does.rendition.clip.from", .str "2"), ("pages.0.0.does.rendition.clip.to", .str "6"),
      ("pages.0.0.does.rendition.clip.type", .str "video/mp4"), ("pages.0.0.does.rendition.how.size", .str "80 60"),
      ("pages.0.0.does.rendition.how.volume", .str "50"),
      ("pages.0.0.does.rendition.how.at", .arr [.arr [.str "2", .bool false], .arr [.str "3.5", .bool false], .null])]
    && says (about file (Playing.media (request "audio/ogg"))) [("named.1.rendition.plays", .null),
      ("named.1.rendition.instead", .str "a cat")]

#guard media_are_chosen_for_a_system

/-- spec 070 FR24: a sound has its samples as numbers from -1 to 1, those of two channels in turns (13.3); a movie has what its action says in
place of what its annotation does (12.6.4.10), and is as large as it says, turned; and a slide show begins with the file that it names
(13.5). -/
def sounds_and_movies_are_read : Bool :=
  let file := file? [("Names", dict [("AlternatePresentations", dict [("Names", .array [str "show", dict [("Type", name "SlideShow"),
        ("Subtype", name "Embedded"), ("Resources", dict [("Names", .array [str "a", .reference 13 0, str "b", .reference 13 0])]),
        ("StartResource", str "b")]])])])]
    [("Annots", .array [.reference 10 0, .reference 11 0])]
    [dict [("Type", name "Annot"), ("Subtype", name "Movie"), ("Rect", integers [0, 0, 10, 10]), ("Movie", dict [("F", str "m.mov"),
          ("Aspect", integers [40, 30]), ("Rotate", .integer 90)]),
          ("A", dict [("Rate", .integer 3), ("Volume", .real (1 / 2)), ("Mode", name "Repeat")])],
      dict [("Type", name "Annot"), ("Subtype", name "Link"), ("Rect", integers [20, 0, 30, 10]), ("A", dict [("S", name "Sound"),
        ("Sound", .reference 12 0), ("Next", .array [])])],
      .stream [("Type", name "Sound"), ("R", .integer 8000), ("C", .integer 2), ("B", .integer 8), ("E", name "Signed")] ⟨#[64, 192, 0, 128]⟩,
      .stream [] .empty]
  let acted := file? [] [("Annots", .array [.reference 10 0, .reference 11 0])]
    [dict [("Type", name "Annot"), ("Subtype", name "Movie"), ("T", str "m"), ("Rect", integers [0, 0, 10, 10]),
      ("Movie", dict [("F", str "m.mov")]),
        ("A", dict [("Rate", .integer 3), ("Mode", name "Repeat")])],
      dict [("Type", name "Annot"), ("Subtype", name "Link"), ("Rect", integers [20, 0, 30, 10]),
        ("A", dict [("S", name "Movie"), ("Annotation", .reference 10 0), ("Rate", .integer 2)])]]
  let answer := about file (Playing.media (.obj []))
  says answer [("pages.0.0.does.movie.rate", .str "3"), ("pages.0.0.does.movie.volume", .str "0.5"), ("pages.0.0.does.movie.turned", .num 1),
      ("pages.0.0.does.movie.size", .str "40 30"), ("pages.0.1.does.sound.samples", .num 2), ("pages.0.1.does.sound.channels", .num 2),
      ("pages.0.1.does.sound.first", .arr [texts ["0.5", "0"], texts ["-0.5", "-1"]]), ("shows.0.first", .str "b"),
      ("shows.0.files", texts ["a", "b"])]
    && says (about acted (Playing.media (.obj []))) [("pages.0.1.does.movie.rate", .str "2"), ("pages.0.1.does.movie.mode", .str "Repeat")]

#guard sounds_and_movies_are_read


/-! ## Models and measures (12.9, 12.10, 13.6) -/

/-- spec 070 FR24: a camera 5 units before the middle of a model sees points of it by its angle of 90 degrees (13.6.4.2): the plane of the
box is where the cone is as wide as that, so that 3 to the right at a distance of 5 is three fifths of half of the box. A plane through the
middle cuts away what is in front of it, which its center and its direction say (13.6.4.6); and the views come one after the other in a
circle (12.6.4.16). -/
def models_are_seen_by_their_camera : Bool :=
  let view (label : String) (more : Dictionary := []) : Object := dict ([("XN", str label), ("IN", str label), ("MS", name "M"),
    ("C2W", integers [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -5]), ("CO", .integer 5),
    ("P", dict [("Subtype", name "P"), ("FOV", .integer 90)])] ++ more)
  let file := file? [] [("Annots", .array [.reference 10 0, .reference 14 0])]
    [dict [("Type", name "Annot"), ("Subtype", name "3D"), ("NM", str "m"), ("Rect", integers [0, 0, 100, 100]), ("3DD", .reference 11 0),
      ("3DV", name "F"),
        ("3DA", dict [("A", name "PO"), ("AIS", name "L")]), ("3DU", dict [("TU", str "mm"), ("TSm", .integer 1), ("TSn", .integer 10)])],
      .stream [("Type", name "3D"), ("Subtype", name "U3D"), ("VA", .array [.reference 12 0, .reference 13 0]),
        ("AN", dict [("Subtype", name "Linear"), ("PC", .integer 1), ("TM", .integer 2)])] "model".toUTF8,
      view "front", view "cut" [("SA", .array [dict [("C", integers [0, 0, 1]), ("O", .array [.null, .integer 0, .integer 0])]]),
        ("LS", dict [("Subtype", name "White")]), ("NA", .array [dict [("Type", name "3DNode"), ("N", str "lid"), ("V", .boolean false)]])],
      dict [("Type", name "Annot"), ("Subtype", name "Text"), ("Rect", integers [0, 0, 1, 1]), ("Contents", str "here"),
        ("ExData", dict [("Type", name "ExData"), ("Subtype", name "Markup3D"), ("3DA", str "m"),
          ("MD5", .string (Crypto.Md5.digest { bytes := "model".toUTF8 }))])]]
  let answer := aboutPage file (Models.models (.obj [("points", .arr [.arr [.num 3, .num 0, .num 0], .arr [.num 0, .num 5, .num 5]]),
    ("times", nats [0, 100, 9999])]))
  says answer [("0.format", .str "U3D"), ("0.known", .bool true), ("0.views.0.name", .str "front"), ("0.first.name", .str "front"),
    -- 50 points are half of the box; the second point is twice as far away as it is high.
    ("0.first.seen.places", texts ["30 0", "0 25"]), ("0.next", .num 1), ("0.life", .str "live"),
    ("0.units", .arr [.str "mm", .str "0.1"]), ("0.comments", .arr [.arr [.str "here", .bool true, .bool true]]),
    ("0.views.1.nodes.0.name", .str "lid"), ("0.views.1.nodes.0.visible", .bool false),
    ("0.views.1.sections.0.across", .str "1 0 0"), ("0.views.1.sections.0.cuts", .arr [.bool true, .bool false]),
    -- Two units a second along a line of 10, and gone after one time.
    ("0.motion.at", .arr [.str "0", .str "2", .null])]

#guard models_are_seen_by_their_camera

/-- spec 070 FR16: a drawing where 72 points are 2 feet has an inch as 2 feet, a way over two sides of a square as 4 and its half as 2 square
feet, a slope of 1 and an angle of 45 degrees at the corner (12.9.2). A map has three corners, and a point in its middle is in the middle of
the two that are across from each other (12.10.2); what stands beside it are its points with their names (12.10.5). -/
def distances_are_in_their_units : Bool :=
  let unit (label : String) (factor : Object) : Object := .array [dict [("U", str label), ("C", factor)]]
  let file := file? [] [("VP", .array [
      dict [("BBox", integers [0, 0, 100, 100]), ("Name", str "plan"), ("Measure", dict [("Type", name "Measure"), ("Subtype", name "RL"),
        ("R", str "1 in = 2 ft"), ("X", unit "ft" (.real (1 / 32))), ("Y", unit "ft" (.real (1 / 32))), ("CYX", .integer 1),
        ("D", unit "ft" (.integer 1)),
        ("A", unit "sq ft" (.integer 1)), ("S", unit "" (.integer 1)), ("T", unit "deg" (.integer 1))])],
      dict [("BBox", integers [50, 0, 70, 20]), ("Name", str "map"), ("Measure", dict [("Type", name "Measure"), ("Subtype", name "GEO"),
        ("GCS", dict [("Type", name "GEOGCS"), ("EPSG", .integer 4326)]), ("GPTS", integers [40, 10, 40, 20, 50, 20]),
        ("LPTS", integers [0, 0, 1, 0, 1, 1])]), ("PtData", dict [("Subtype", name "Cloud"), ("Names", .array [name "LAT", name "LON"]),
          ("XPTS", .array [integers [45, 15]])])]])]
  -- Here 64 points are 2 feet, so that all numbers are whole.
  let answer := aboutPage file (Models.measures (.obj []))
  says answer [("ports.0.scale", .str "1 in = 2 ft"), ("ports.0.inch", .str "2.25 ft "), ("ports.0.way", .str "4.5 ft "),
      ("ports.0.area", .str "2.53 sq ft "), ("ports.0.slope", .str "1  "), ("ports.0.angle", .str "45 deg "),
      ("ports.1.earth.system", .arr [.bool false, .num 4326]),
      ("ports.1.data", .arr [.arr [texts ["LAT", "LON"], .arr [texts ["45", "15"]]]])]
    -- At one point it is the last of the parts that have it, and its middle is `(1/2, 1/2)`.
    && says (aboutPage file (Models.measures (.obj [("at", nats [6000, 1000])]))) [("ports.0.name", .str "map"),
      ("ports.0.earth.at", .str "45 15"),
      ("ports.1", .str "no item 1")]

#guard distances_are_in_their_units

/-! ## What a page has for a printer (clause 10, 14.11) -/

/-- spec 070 FR25: what a page says to those who print it: how a box is drawn that it has itself, the ink of the plate that it is, the press
that it was made for, and the picture that stands for a larger one (tables 396, 397, 400, 401 and 406). -/
def printers_are_told_what_they_need : Bool :=
  let file := file? [("OutputIntents", .array [dict [("Type", name "OutputIntent"), ("S", name "GTS_PDFX"),
    ("OutputConditionIdentifier", str "CGATS TR 001"),
      ("RegistryName", str "http://www.color.org")]])]
    [("TrimBox", integers [5, 5, 95, 95]), ("BoxColorInfo", dict [("TrimBox", dict [("C", integers [1, 0, 0]), ("W", .integer 2),
      ("S", name "D"),
        ("D", integers [3])]), ("ArtBox", dict [("W", .integer 1)])]),
      ("SeparationInfo", dict [("DeviceColorant", name "Gold"), ("Pages", .array [.reference 3 0])]),
      ("Resources", dict [("ProcSet", .array [name "PDF", name "Text"]), ("XObject", dict [("X", .reference 10 0)])])]
    [.stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 1, 1]),
      ("OPI", dict [("1.3", dict [("Type", name "OPI"),
      ("Version", .real (13 / 10)), ("F", str "big.tif"), ("Size", integers [100, 80]),
      ("Position", integers [0, 0, 0, 80, 100, 80, 100, 0])])])] .empty]
  says (aboutPage file Printed.production) [("guides.TrimBox.color", .str "1 0 0"), ("guides.TrimBox.dashed", .bool true),
    ("guides.ArtBox", .str "no `ArtBox`"), ("plate.ink", .str "Gold"),
    ("plate.pages", nats [3]), ("intents.0.condition", .str "CGATS TR 001"), ("sets", texts ["PDF", "Text"]),
    ("proxies.0.file.target", .str "big.tif"),
    -- The square is turned into a picture 100 wide and 80 high, whose first corner is above on the left.
    ("proxies.0.size", .str "100 80"), ("traps", .arr []), ("marks", .arr [])]

#guard printers_are_told_what_they_need

/-- spec 070 FR13: a page of 4 by 2 points on a device with one ink and two steps. Without a halftone each half goes to the nearest step. With
one of the page the thresholds 50 and 200 make every other pixel of a half white; and by N.3 the object that is half transparent counts,
where by N.2 the halftone of the page does. Four inks of a press have a proof on a screen, where cyan alone is what the screen has for it. -/
def pages_are_made_for_devices : Bool :=
  let file (draws : String) (state : Dictionary := []) : Option File := file? []
    [("MediaBox", integers [0, 0, 4, 2]), ("Resources", dict [("ExtGState", dict [("G", dict ([("HT", .reference 10 0)] ++ state))])])]
    [.stream [("Type", name "Halftone"), ("HalftoneType", .integer 6), ("Width", .integer 2), ("Height", .integer 1)] ⟨#[50, 200]⟩] draws
  let made (draws : String) (own : List (String × Json)) (state : Dictionary := []) : Json := aboutPage (file draws state) fun file page =>
    match Printed.dots page file [] (.obj []) (.obj own) with
    | .ok (.ok answer) => answer
    | .ok (.error stop) => ofStop stop
    | .error why => .str why
  let gray := ("space", Json.str "gray")
  let half := "0.5 g 0 0 2 2 re f 0 g 2 0 2 2 re f"
  let dot := ("screen", Json.obj [("spot", .str "SimpleDot"), ("frequency", .num 3600), ("angle", .num 0)])
  let clear := "/G gs 0.5 g 0 0 4 2 re f"
  says (made half [gray]) [("width", .num 4), ("height", .num 2), ("dots", .arr [nats [1, 1, 0, 0], nats [1, 1, 0, 0]])]
    && says (made half [gray, ("steps", .num 4)]) [("dots.0", nats [2, 2, 0, 0])]
    && says (made clear [gray, dot]) [("dots.0", nats [1, 0, 1, 0])]
    && says (made clear [gray, dot, ("byObject", .bool true)] [("ca", .real (9 / 10))]) [("dots.0", nats [1, 0, 1, 0])]
    && found (made clear [gray, dot] [("ca", .real (9 / 10))]) [.inl "dots", .inr 0] != nats [1, 0, 1, 0]
    && says (made "1 0 0 0 k 0 0 4 2 re f" [("space", .str "cmyk")]) [("dots.0", nats ([0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1, 0, 1, 1, 1]))]
    && made half [("space", .str "lab")] == .str "`space` is none of `gray`, `rgb` and `cmyk`"

#guard pages_are_made_for_devices

/-! ## Fonts (9.8, 9.9.2) -/

/-- spec 070 FR10: a font of which only a part is there has a tag before its name; its flags have names (table 121); a class of its glyphs can
have a stem of its own (9.8.3.3), and `CIDSet` a bit for each character that is there, the first of a byte in its highest place. -/
def fonts_say_what_they_are : Bool :=
  let file := file? [] [("Resources", dict [("Font", dict [("G", .reference 10 0)])])]
    [dict [("Type", name "Font"), ("Subtype", name "Type0"), ("BaseFont", name "ABCDEF+Mincho"), ("Encoding", name "Identity-V"),
        ("DescendantFonts", .array [.reference 11 0])],
      dict [("Type", name "Font"), ("Subtype", name "CIDFontType2"), ("BaseFont", name "ABCDEF+Mincho"), ("FontDescriptor", .reference 12 0),
        ("CIDSystemInfo", dict [("Registry", str "Adobe"), ("Ordering", str "Identity"), ("Supplement", .integer 0)])],
      dict [("Type", name "FontDescriptor"), ("FontName", name "ABCDEF+Mincho"), ("Flags", .integer (4 + 2 ^ 18)), ("StemV", .integer 80),
        ("Style", dict [("Panose", .string ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12]⟩)]), ("CIDSet", .reference 13 0),
        ("FD", dict [("Proportional", dict [("StemV", .integer 50)])])],
      .stream [] ⟨#[0x81]⟩]
  says (aboutPage file (Fonts.fonts (.obj [("characters", nats [0, 1, 7, 8])]))) [("0.name", .str "Mincho"), ("0.part", .bool true),
    ("0.vertical", .bool true), ("0.descriptor.flags", texts ["Symbolic", "ForceBold"]), ("0.descriptor.bold", .bool true),
    ("0.classes.Proportional.1", .str "50"), ("0.panose", texts ["0102", "030405060708090a0b0c"]),
    ("0.has", .arr [.bool true, .bool false, .bool true, .bool false])]

#guard fonts_say_what_they_are


/-! ## Forms and signatures (12.7, 12.8) -/

/-- A document with a text field and a signature field, whose signature covers all of its bytes but itself, and whose author lets others
fill in fields or not (`P` of table 257). A field of some name is locked when it is signed. -/
def signed (permission : Nat) (locked : String := "t") : FileTest.Draft :=
  let of (gap behind length : Nat) : FileTest.Draft :=
    let range := s!"[0 {FileTest.digits 5 gap} {FileTest.digits 5 behind} {FileTest.digits 5 length}]"
    let rule := s!"[<</TransformMethod/DocMDP/TransformParams<</P {permission}/V/1.2>>>>]"
    ({} : FileTest.Draft).object 1 "<</Type/Catalog/Pages 2 0 R/Perms<</DocMDP 6 0 R>>/AcroForm<</Fields[4 0 R 5 0 R]/SigFlags 3>>>>"
      |>.object 2 "<</Kids[3 0 R]/Type/Pages/Count 1>>"
      |>.object 3 "<</MediaBox[0 0 9 9]/Type/Page/Resources<<>>/Annots[4 0 R 5 0 R]/Parent 2 0 R>>"
      |>.object 4 "<</FT/Tx/T(t)/V(a)/Rect[0 0 5 5]/Subtype/Widget/Type/Annot>>"
      |>.object 5 s!"<</FT/Sig/T(s)/V 6 0 R/Rect[0 0 0 0]/Subtype/Widget/Type/Annot/Lock<</Action/Include/Fields[({locked})]>>>>"
      |>.object 6 s!"<</Type/Sig/Filter/X/SubFilter/adbe.pkcs7.detached/Name(Ada)/Reference{rule}/ByteRange{range}/Contents<0102>>>"
      |>.table "/Root 1 0 R"
  let draft := of 0 0 0
  let gap := (Pdf.find? draft.bytes "<0102>" draft.bytes.size 0).getD 0
  of gap (gap + 6) (draft.bytes.size - gap - 6)

/-- spec 070 FR16: which bytes a signature is about, what was changed since, and whether that was allowed (12.8.2.2, table 257). Whether it is
that of its signer nobody here knows, and with somebody's word for that the changes decide. A value that is locked is locked by its name
(table 236). -/
def signatures_hold_for_their_document : Bool :=
  let after (permission : Nat) (isChanged : Bool) (locked := "t") : Option File := do
    let file ← FileTest.file? (signed permission locked)
    if !isChanged then return file
    let bytes ← Write.update? file.bytes file [(4, dict [("Type", name "Annot"), ("Subtype", name "Widget"), ("Rect", integers [0, 0, 5, 5]),
      ("T", str "t"), ("FT", name "Tx"), ("V", str "b")])] []
    (File.read bytes).toOption
  let request : Json := .obj [("signed", .arr [.obj [("holds", .bool true), ("certificates", .bool true)]])]
  let says' (permission : Nat) (isChanged : Bool) (request : Json) (wanted : List (String × Json)) (locked := "t") : Bool :=
    says (about (after permission isChanged locked) (Signed.signatures request)) wanted
  says' 1 false request [("all.0.field", .str "s"), ("all.0.name", .str "Ada"), ("all.0.covers", .bool true), ("all.0.changes", .arr []),
      ("all.0.verdict", .str "valid"), ("all.0.seen", .bool false), ("may.0", .arr [.arr [.str "field", .str ""], .bool false]),
      ("may.4", .arr [.str "other", .bool false])]
    && says' 1 false (.obj []) [("all.0.verdict", .arr [.str "unknown", .str "the signature"])]
    && says' 1 true request [("all.0.covers", .bool true), ("all.0.changes", .arr [.arr [.str "field", .str "t"]]),
      ("all.0.verdict", .arr [.str "invalid", .str "a change that the signature does not allow"])]
    && says' 2 true request [("all.0.verdict", .str "valid"), ("may.0", .arr [.arr [.str "field", .str ""], .bool true])] "u"
    && says' 2 true request [("all.0.verdict", .arr [.str "invalid", .str "a change that the signature does not allow"]),
      ("all.0.rules", .arr [.arr [.str "document", .num 2], .arr [.str "fields", .str "Include", texts ["t"]]])]
    && says (about (after 2 false) (Signed.form (.obj []))) [("signed", .bool true), ("appendOnly", .bool true), ("fields.0.name", .str "t"),
      ("fields.0.value", .str "(a)"), ("fields.1.type", .str "Sig"), ("fields.1.locks", texts ["t"])]

#guard signatures_hold_for_their_document

/-- spec 070 FR16: an object that an update writes again is no change when only the order of its entries is another one (7.3.7), an entry is null, or
a number has a point (12.8.2.2.2). A page that gets another annotation is a change of its annotations, in whatever order its entries stand, and one that is
turned or that loses a field is another one. -/
def order_of_entries_is_no_change : Bool :=
  let changes (number : Nat) (value : Object) (more : List (Nat × Object) := []) : Option (List Signature.Change) := do
    let file ← FileTest.file? (signed 1)
    let bytes ← Write.update? file.bytes file ((number, value) :: more) []
    (Signature.changes file (← (File.read bytes).toOption)).toOption
  let note : Nat × Object := (7, dict [("Type", name "Annot"), ("Subtype", name "Text"), ("Rect", integers [0, 0, 5, 5])])
  let page (more : Dictionary) (annotations := [4, 5]) : Object := dict ([("Parent", .reference 2 0), ("Annots", .array (annotations.map (.reference · 0))),
    ("Resources", dict []), ("Type", name "Page")] ++ more)
  let box : Object := .array [.integer 0, .real 0, .integer 9, .integer 9]
  changes 3 (page [("MediaBox", box)]) == some [] && changes 3 (page [("Rotate", .null), ("MediaBox", box)]) == some []
    && changes 3 (page [("MediaBox", box)] [4, 5, 7]) [note] == some [.annotation .create] && changes 3 (page [("MediaBox", box)] [4]) == some [.other]
    && changes 3 (page [("MediaBox", box), ("Rotate", .integer 90)]) == some [.other]
    && changes 1 (dict [("AcroForm", dict [("SigFlags", .integer 3), ("Fields", .array [.reference 4 0, .reference 5 0])]), ("Pages", .reference 2 0),
      ("Perms", dict [("DocMDP", .reference 6 0)]), ("Type", name "Catalog")]) == some []

#guard order_of_entries_is_no_change

/-- spec 070 FR16: the first of the formats that somebody can sign in is taken, and none where it has to be another one (table 237); and a
certificate is fit that has what the author asks for: a use of its key, and a name for its subject (table 238). -/
def signers_are_asked_for_what_they_have : Bool :=
  let file := file? [("AcroForm", dict [("Fields", .array [.reference 10 0])])] []
    [dict [("T", str "s"), ("FT", name "Sig"), ("SV", dict [("SubFilter", .array [name "ETSI.CAdES.detached", name "adbe.pkcs7.sha1"]),
      ("Ff", .integer 2),
      ("Cert", dict [("KeyUsage", .array [str "1X"]), ("SubjectDN", .array [dict [("CN", str "Ada")]]), ("Ff", .integer (8 + 32))])])]]
  let one (usage : Bool) (label : String) : Json := .obj [("keyUsage", .arr [.bool usage]), ("subject", .obj [("CN", .str label)])]
  let answer (formats : List String) := about file (Signed.form (.obj [("formats", texts formats),
    ("certificates", .arr [one true "Ada", one false "Ada", one true "Eve"])]))
  says (answer ["adbe.pkcs7.sha1"]) [("fields.0.seeds.takes", .str "adbe.pkcs7.sha1"),
    ("fields.0.fit", .arr [.bool true, .bool false, .bool false])]
    && says (answer ["adbe.pkcs7.detached"]) [("fields.0.seeds.takes", .null)]

#guard signers_are_asked_for_what_they_have

/-- spec 070 FR16: what a form sends after a click on its button (12.7.6.2): its values in the way of a form of HTML, or in a file of its own
kind, which is read again here. -/
def forms_send_their_values : Bool :=
  let file (flags : Int) : Option File := file? [("AcroForm", dict [("Fields", .array [.reference 10 0, .reference 11 0])])]
    [("Annots", .array [.reference 10 0, .reference 11 0])]
    [dict [("Type", name "Annot"), ("Subtype", name "Widget"), ("Rect", integers [50, 50, 60, 60]), ("T", str "t"), ("FT", name "Tx"),
      ("V", str "a b")],
      dict [("Type", name "Annot"), ("Subtype", name "Widget"), ("Rect", integers [0, 0, 20, 20]), ("T", str "go"), ("FT", name "Btn"),
        ("Ff", .integer (2 ^ 16)), ("A", dict [("S", name "SubmitForm"), ("F", str "https://a.example/"), ("Flags", .integer flags)])]]
  let sent (flags : Int) (x : Int) : Json := match file flags with
    | none => .null
    | some file => orStop id (Written.sent (.obj [("click", .arr [.num x, .num 1000])]) file Documents.viewer)
  says (sent 4 1000) [("type", .str "application/x-www-form-urlencoded"), ("sends", .str "t=a+b")]
    && says (sent 0 1000) [("type", .str "application/fdf"), ("sends.fields", texts ["t"])] && sent 4 9000 == .null
    && says (orStop id (Written.dataIn (data [("Fields", .array [dict [("T", str "x"), ("V", str "1")]])]) none)) [("fields", texts ["x"])]

#guard forms_send_their_values

/-! ## Structure (14.7, 14.8) -/

/-- spec 070 FR25: the cells of a table with the headers of their row and their column, and rows and columns as large as their cells say,
where one that goes over two columns gives each a half of what it needs more (14.8.4.8.3, 14.8.5.4.5); the labels of a list by how it is
numbered, and the list that it goes on with (14.8.5.5); and whose text is in which of two columns 10 apart in 100 (table 381). -/
def structures_are_laid_out : Bool :=
  let element (type : String) (above : Nat) (kids : List Nat) (more : Dictionary := []) : Object := dict ([("Type", name "StructElem"),
    ("S", name type), ("P", .reference above 0), ("K", .array (kids.map (.reference · 0)))] ++ more)
  let layout (more : Dictionary) := ("A", dict (("O", name "Layout") :: more))
  let list (style : String) (more : Dictionary := []) := ("A", dict ([("O", name "List"), ("ListNumbering", name style)] ++ more))
  let file := file? [("MarkInfo", dict [("Marked", .boolean true)]), ("StructTreeRoot", .reference 10 0)] [] [
    dict [("Type", name "StructTreeRoot"), ("K", .array ([11, 18, 21, 23].map (.reference · 0)))],
    element "Table" 10 [12, 15], element "TR" 11 [13, 14], element "TH" 12 [] [layout [("Width", .integer 20), ("Height", .integer 5)]],
    element "TH" 12 [] [layout [("Width", .integer 30), ("Height", .integer 8)]],
    element "TR" 11 [16], element "TD" 15 [] [("A", .array [dict [("O", name "Table"), ("ColSpan", .integer 2)],
      dict [("O", name "Layout"), ("Width", .integer 60), ("Height", .integer 6)]])], .null,
    element "L" 10 [19, 20] [list "UpperRoman"], element "LI" 18 [], element "LI" 18 [],
    element "L" 10 [22] [list "UpperRoman" [("ContinuedList", .boolean true)]], element "LI" 21 [],
    element "P" 10 [] [layout [("StartIndent", .integer 10), ("TextIndent", .integer 5), ("TextAlign", name "End"),
      ("ColumnCount", .integer 2),
      ("ColumnGap", .integer 10), ("LineHeight", .integer 15), ("BorderStyle", name "Double"), ("BorderThickness", .integer 3)]]]
  let answer := about file (Structured.structure' (.obj [("width", .num 100)]))
  says answer [("tagged", .bool true), ("elements.0.role", .str "Table"), ("elements.0.cells.2.at", nats [1, 0]),
    ("elements.0.cells.2.columns", .num 2),
    ("elements.0.cells.2.ofColumn", .arr [nats [0, 0]]), ("elements.0.tracks.rows", .str "8 6"), ("elements.0.tracks.columns", .str "25 35"),
    ("elements.6.numbering", .str "UpperRoman"), ("elements.6.labels", texts ["I", "II"]), ("elements.6.continues", .null),
    ("elements.9.continues", .num 18), ("elements.11.layout.extent", .str "10 100"), ("elements.11.layout.columns", texts ["0 45", "55 45"]),
    ("elements.11.layout.size", .str "15 50"), ("elements.11.layout.text", .arr [.str "End", .str "50 0"]),
    ("elements.11.layout.bands.0", texts ["0 0.333333 1", "0.666667 1 1"])]

#guard structures_are_laid_out

/-! ## A file as its bytes stand, and as it is written -/

/-- spec 070 FR1, FR26: what each page of a file for a slow way needs, and which pages stay as they are when an object changes (annexes F
and G); the objects that are there twice (annex J); a name of a developer in the catalog (annex E); and another state of the same file by
its identifiers (14.4). -/
def bytes_are_asked_about : Bool :=
  let other := File.read LinearizedTest.linearized.bytes |>.toOption
  let with' (identifier : String) (file : File) : File := { file with sections := file.sections.map fun own =>
    { own with trailer := Write.set own.trailer [("ID", .array [str "one", str identifier])] } }
  let file := (file? [("ACME_Extra", .integer 1), ("Names", .reference 10 0)] [] [dict [("a", .integer 1)], dict [("a", .integer 1)]]).map (with' "two")
  let later := file.map (with' "three")
  says (about other (Written.bytes (.obj [("changed", nats [2])]))) [("linearized.pages", .num 3), ("linearized.first", .num 1),
      ("linearized.problems", .arr []), ("linearized.needs.1", .arr [nats [0, LinearizedTest.linearized.stop 11]]),
      ("linearized.unchanged", nats [1, 2]), ("linearized.steps.0", texts ["links", "contents", "annotations", "fonts"])]
    && says (about file (Written.bytes (.obj [("same", .bool true)]))) [("copies", .arr [nats [11, 10]]), ("linearized", .null),
      ("private", .arr [texts ["ACME_Extra", "ACME"]]), ("identifiers", texts ["6f6e65", "74776f"])]
    && about file (fun file => about later (Written.matchOf file)) == .str "otherState"

#guard bytes_are_asked_about

/-- spec 070 FR5, FR8, FR22: a file that is written again is read as the same one: whole, with its objects in streams, with a change behind
it, with its data in each filter, and encrypted, where its password is needed. -/
def files_are_written_again : Bool :=
  let plain := "0 0 10 10 re f 0 0 10 10 re f 32".toUTF8
  let file := file? [("Lang", str "en")] [("Contents", .reference 10 0)] [.stream [] plain, dict [("n", .integer 7)]]
  let written (request : List (String × Json)) : Option ByteArray := do
    match Written.written (.obj request) (← file) with
    | .ok (.ok answer) => (← answer.field? "bytes").hex?
    | _ => none
  let read (request : List (String × Json)) (password : Option String := none) : Option (ByteArray × String × Nat) := do
    let file ← (File.read (← written request) (password := password)).toOption
    let .stream entries data := file.objects.getD (10, 0) .null | none
    let number := ((file.objects.getD (11, 0) .null).entries.lookup "n").bind Object.natural?
    return (← (decoded file.place entries data).toOption, file.opened.language, number.getD 0)
  let same := some (plain, "en", 7)
  let filters := ["ASCIIHexDecode", "ASCII85Decode", "RunLengthDecode", "LZWDecode", "LZWDecode with rows of PNG",
    "LZWDecode with rows of TIFF", "none"]
  read [] == same && read [("as", .str "compressed")] == same && filters.all (fun filter => read [("filter", .str filter)] == same)
    && read [("as", .str "update"), ("change", .obj [("11", .str "<</n 8>>")])] == some (plain, "en", 8)
    && read [("change", .obj [("11", .null)])] == some (plain, "en", 0)
    -- `EncryptionTest` has the newest revision with all of its passwords.
    && [("AES-128", 4, 16), ("RC4", 3, 16)].all (fun (method, revision, length) =>
      let own := [("encrypt", Json.obj [("method", .str method), ("revision", .num (revision : Nat)), ("length", .num (length : Nat)),
        ("user", .str "u"),
        ("owner", .str "o")])]
      read own (some "u") == same && read own (some "o") == same && read own (some "x") == none && read own == none)
    && (match file.map (Written.written (.obj [("filter", .str "Crypt")])) with | some (.error _) => true | _ => false)

#guard files_are_written_again

/-! ## What a document was made of, and what belongs to it (14.10, 14.12, 8.11) -/

/-- spec 070 FR25: a page of the web that a document has by its address in one form (14.10.3.2), the command that made it, which says what
of a site belongs to it, and the names of its destinations with the identifier of its set (14.10.3.4). -/
def captured_pages_have_their_address : Bool :=
  let file := file? [("SpiderInfo", dict [("V", .real 1), ("C", .array [.reference 11 0])]), ("Names", dict [("URLS", dict [("Names", .array [
        str "http://a.example/b", .reference 10 0])]), ("IDS", dict [("Names", .array [str "id", .reference 10 0])])])] [("ID", str "id"),
          ("PZ", .integer 2)]
    [dict [("Type", name "SpiderContentSet"), ("S", name "SPS"), ("ID", str "id"), ("O", .array [.reference 3 0]),
      ("SI", dict [("AU", str "http://a.example/b"),
        ("C", .reference 11 0)]), ("T", str "A page")],
      dict [("URL", str "http://a.example/b"), ("L", .integer 2), ("F", .integer 1)]]
  let answer := about file (Written.captured (.obj [("url", .str "HTTP://A.Example:80/x/../b#top"),
    ("links", texts ["http://a.example/c", "http://b.example/"]),
    ("data", .str "")]))
  says answer [("commands.0.levels", .num 2), ("commands.0.follows", .arr [.bool true, .bool false]), ("known.0", .str "http://a.example/b"),
    ("known.1.0.title", .str "A page"), ("pages.0.0.sources.0.url", .str "http://a.example/b"), ("pages.0.1", .str "2"), ("pages.1", .null),
    -- MD5 of nothing, by RFC 1321, A.5.
    ("identifier", .str "d41d8cd98f00b204e9800998ecf8427e")]

#guard captured_pages_have_their_address

/-- spec 070 FR16, FR25: the parts of a document as a tree with their pages (14.12), the groups that a user can switch, in the order of the
panel (8.11.4.3), what a page has beside its content (12.3.4, 14.5), and its fields in an outline that is closed (12.3.3). -/
def documents_have_their_parts : Bool :=
  let file := file? [("DPartRoot", dict [("NodeNameList", .array [name "book", name "chapter"]), ("RecordLevel", .integer 1),
    ("DPartRootNode", .reference 10 0)]),
      ("OCProperties", dict [("OCGs", .array [.reference 13 0, .reference 14 0]),
      ("D", dict [("Name", str "all"), ("Order", .array [.reference 14 0,
        .array [str "more", .reference 13 0]]), ("Locked", .array [.reference 14 0])]), ("Configs", .array [dict [("Name", str "few")]])]),
      ("PieceInfo", dict [("Prog", dict [("LastModified", str "D:20260101"), ("Private", .integer 1)])]),
      ("Outlines", dict [("First", .reference 15 0), ("Last", .reference 15 0), ("Count", .integer 0)])]
    [("DPart", .reference 11 0), ("Thumb", .reference 17 0), ("LastModified", str "D:20260101"),
      ("PieceInfo", dict [("Prog", dict [("LastModified", str "D:20260101")])])]
    [dict [("Type", name "DPart"), ("Parent", .null), ("DParts", .array [.array [.reference 11 0, .reference 12 0]])],
      dict [("Type", name "DPart"), ("Parent", .reference 10 0), ("Start", .reference 3 0)], dict [("Type", name "DPart"),
        ("Parent", .reference 10 0),
        ("Start", .reference 4 0), ("DPM", dict [("k", .integer 1)])],
      dict [("Type", name "OCG"), ("Name", str "red")], dict [("Type", name "OCG"), ("Name", str "blue")],
      dict [("Title", str "one"), ("First", .reference 16 0), ("Last", .reference 16 0),
        ("Count", .integer (-1))], dict [("Title", str "two"),
        ("Parent", .reference 15 0)],
      .stream [("Width", .integer 2), ("Height", .integer 1), ("ColorSpace", name "DeviceGray"),
        ("BitsPerComponent", .integer 8)] ⟨#[0, 255]⟩]
  says (about file Documents.parts) [("parts.0.depth", .num 0), ("parts.0.level", .str "book"), ("parts.1.pages", nats [0, 0]),
    ("parts.2.pages", nats [1, 1]),
      ("parts.2.metadata", .arr [.num 1, .bool true]), ("record", .num 1)]
    && says (about file Documents.optional) [("configurations", texts ["all", "few"]), ("panels.0.0", .arr [.str "blue", .bool true]),
      ("panels.0.1.label", .str "more"), ("panels.0.1.groups.0", .arr [.str "red", .bool false])]
    && says (aboutPage file Documents.beside) [("thumbnail", .arr [.num 2, .num 1, .str "DeviceGray"]),
      ("pieces", .arr [.arr [.str "Prog", .bool true]])]
    && says (about file fun file => orStop (fun items => .arr (items.map Documents.ofItem)) file.outline) [("0.count", .num (-1)),
      ("0.kids.0.title", .str "two")]

#guard documents_have_their_parts

/-! ## What few files say -/

/-- spec 070 FR16: what a file, a folder and a level of an extension say of themselves beside their names (tables 43, 45a, 49 and 159): a small
picture of each, a date, what a folder has in the columns of its files, and the type that Mac OS has for a file. -/
def files_and_folders_say_what_they_are : Bool :=
  let picture : Object := .stream [("Width", .integer 3), ("Height", .integer 1), ("ColorSpace", name "DeviceGray"),
    ("BitsPerComponent", .integer 8)] ⟨#[0, 128, 255]⟩
  let file := file? [("Names", dict [("EmbeddedFiles", dict [("Names", .array [str "a", .reference 11 0])]),
        ("AP", dict [("Names", .array [str "seal", .reference 13 0, str "gone", .integer 1])])]),
      ("Extensions", dict [("ACME", dict [("ExtensionRevision", str "b"), ("BaseVersion", name "1.7"), ("ExtensionLevel", .integer 3)])]),
      ("Collection", dict [("Schema", dict [("place", dict [("N", str "Place"), ("Subtype", name "S")])]),
        ("Folders", dict [("ID", .integer 0), ("Name", str "r"), ("Desc", str "all of it"), ("CreationDate", str "D:20260102"),
          ("Thumb", .reference 13 0), ("CI", dict [("place", dict [("P", str "in "), ("D", str "Paris")])])])])] []
    [.null, dict [("Type", name "Filespec"), ("UF", str "a"), ("F", str "a"), ("Thumb", .reference 13 0), ("EF", dict [("F", .reference 12 0)])],
      .stream [("Type", name "EmbeddedFile"), ("Params", dict [("Mac", dict [("Subtype", str "TEXT"), ("Creator", str "ttxt")])])] "x".toUTF8,
      picture]
  says (about file (Attached.files (.obj []))) [("attached.0.1.thumbnail", nats [3, 1]), ("attached.0.1.macOs", texts ["Subtype", "Creator"]),
      ("collection.folders.description", .str "all of it"), ("collection.folders.created", .str "2026-1-2 0:0:0 0"),
      ("collection.folders.modified", .null), ("collection.folders.thumbnail", nats [3, 1]),
      ("collection.folders.cells", .arr [.arr [.str "in ", .str "Paris"]])]
    && says (about file (Documents.information (.obj []))) [("extensions.0.revision", .str "b"), ("appearances", texts ["seal"])]

#guard files_and_folders_say_what_they_are

/-- spec 070 FR5, FR16: a stream whose data are in another file has other filters for these than for its own (table 5), and whoever has the
file by its name gets what they make of it. -/
def data_stand_in_other_files : Bool :=
  let file := file? [] [] [.stream [("F", str "b/data"), ("FFilter", name "ASCIIHexDecode"), ("Filter", name "ASCII85Decode")] "!".toUTF8,
    .stream [("F", str "none")] .empty, .stream [] "own".toUTF8]
  says (about file (Written.bytes (.obj []) (others := [("b/data", "01 02 03>".toUTF8)]))) [
    ("elsewhere", .arr [.arr [.num 10, .num 3], .arr [.num 11, .null]])]

#guard data_stand_in_other_files

/-- spec 070 FR16: a text with a style of its own beside the plain one, for an annotation and for a field that says so (tables 172, 177 and
228), the title of what plays in an annotation (table 190), and the measurement that a remark is about (table 332). -/
def texts_can_have_a_style : Bool :=
  let file := file? [("AcroForm", dict [("Fields", .array [.reference 12 0, .reference 13 0])])]
    [("Annots", .array [.reference 10 0, .reference 11 0, .reference 14 0])]
    [dict [("Type", name "Annot"), ("Subtype", name "FreeText"), ("Rect", integers [0, 0, 9, 9]), ("DA", str "/F 5 Tf"),
        ("RC", str "<body>a</body>"), ("DS", str "color: red")],
      dict [("Type", name "Annot"), ("Subtype", name "Screen"), ("Rect", integers [0, 0, 9, 9]), ("T", str "a film")],
      dict [("T", str "t"), ("FT", name "Tx"), ("Ff", .integer (2 ^ 25)), ("V", str "a"), ("RV", .reference 16 0)],
      dict [("T", str "u"), ("FT", name "Tx"), ("V", str "a"), ("RV", str "<body>a</body>")],
      dict [("Type", name "Annot"), ("Subtype", name "Projection"), ("Rect", integers [0, 0, 9, 9]),
        ("ExData", dict [("Type", name "ExData"), ("Subtype", name "3DM"), ("M3DREF", .reference 15 0)])], dict [("Type", name "3DMeasure")],
      .stream [] "<body>a</body>".toUTF8]
  says (aboutPage file OnPages.annotations) [("all.0.rich", texts ["<body>a</body>", "color: red"]), ("all.0.title", .null),
      ("all.1.rich", .null), ("all.1.title", .str "a film"), ("all.1.author", .str ""), ("all.2.about", .num 15)]
    && says (about file (Signed.form (.obj []))) [("fields.0.rich", texts ["<body>a</body>", ""]), ("fields.1.rich", .null)]

#guard texts_can_have_a_style

/-- spec 070 FR16: what a signature says beside its rules: its handler, and the terms of rights that it gives (tables 255 and 258); a rule of
another version is one that nobody knows (table 257), so that nobody can say that the signature holds; the time at which the data of a
signature were put together (table 262); and a signature that a document asks for before it is used (table 274). -/
def signatures_say_what_they_ask_for : Bool :=
  let signature (reference : Dictionary) (version : Int) : Object := dict [("Type", name "Sig"), ("Filter", name "Adobe.PPKLite"),
    ("SubFilter", name "ETSI.CAdES.detached"), ("Contents", str "x"), ("ByteRange", integers [0, 1, 2, 3]), ("V", .integer version),
    ("Reference", .array [dict reference])]
  let file (reference : Dictionary) (version : Int := 1) : Option File := file? [
      ("AcroForm", dict [("Fields", .array [.reference 10 0]), ("SigFlags", .integer 1)]),
      ("Requirements", .array [dict [("Type", name "Requirement"), ("S", name "DigSigValidation"), ("RH", .array []),
        ("DigSig", signature [] 1)], dict [("Type", name "Requirement"), ("S", name "Encryption"),
          ("Encrypt", dict [("Filter", name "Standard")])]]),
      ("DSS", dict [("VRI", dict [("11F6AD8EC52A2984ABAAFD7C3B516503785C2072", dict [("TU", str "D:20260102")])])])] []
    [dict [("FT", name "Sig"), ("T", str "s"), ("V", .reference 11 0)], signature reference version]
  let answer (reference : Dictionary) (version : Int := 1) := about (file reference version) (Signed.signatures (.obj []))
  let rule (method : String) (parameters : Dictionary) : Dictionary := [("TransformMethod", name method), ("TransformParams", dict parameters)]
  says (answer (rule "UR3" [("Msg", str "for a school"), ("P", .boolean true)])) [("all.0.handler", .str "Adobe.PPKLite"),
      ("all.0.terms", .arr [.str "for a school", .bool true]), ("all.0.unknownRule", .bool false),
      ("all.0.data.0.3", .str "2026-1-2 0:0:0 0"), ("all.0.data.0.4", .null)]
    && says (answer (rule "DocMDP" [("V", name "1.2")])) [("all.0.unknownRule", .bool false), ("all.0.terms", .null)]
    -- Its bytes are no document, so nobody knows what it allows.
    && says (answer (rule "DocMDP" [("V", name "1.3")])) [("all.0.unknownRule", .bool true), ("all.0.rules", .null)]
    && says (answer (rule "FieldMDP" [("V", name "1.3")]) 0) [("all.0.unknownRule", .bool false)]
    && says (about (file []) (Documents.information (.obj []))) [("requirements.signature.0.0", .str "Adobe.PPKLite"),
      ("requirements.encryption.0", .str "<</Filter /Standard >>")]

#guard signatures_say_what_they_ask_for

/-- spec 070 FR16: which program has made a group of optional content or a configuration, and what a group is (tables 99 and 100): the
watermark of a page by one program, and its heading by another. -/
def groups_say_who_made_them : Bool :=
  let file := file? [("OCProperties", dict [("OCGs", .array [.reference 10 0, .reference 11 0]),
      ("D", dict [("Creator", str "a viewer")]), ("Configs", .array [dict [("Name", str "few")]])])] []
    [dict [("Type", name "OCG"), ("Name", str "mark"), ("Usage", dict [("CreatorInfo", dict [("Creator", str "a press"),
        ("Subtype", name "Artwork"), ("Level", .integer 2)]), ("PageElement", dict [("Subtype", name "BG")])])],
      dict [("Type", name "OCG"), ("Name", str "head"), ("Usage", dict [("PageElement", dict [("Subtype", name "HF")])])]]
  says (about file Documents.optional) [("creators", .arr [.str "a viewer", .null]),
    ("facts.0", .arr [.str "a press", .str "Artwork", .str "BG", texts ["Level"]]), ("facts.1", .arr [.null, .str "", .str "HF", .arr []])]

#guard groups_say_who_made_them

/-- spec 070 FR16: half way, a page that wipes the old one away to the right has the left half of the window, one that pushes it lies half
outside, and one that splits it from its middle has the middle half (table 164). -/
def transitions_have_frames : Bool :=
  let page (style : String) (more : Dictionary) : List (String × Object) := [("Trans", dict ([("Type", name "Trans"), ("S", name style)] ++ more))]
  let middle (style : String) (more : Dictionary := []) : Json := about (file? [] (page style more)) fun file =>
    found (orStop id (Documents.presented file [])) [.inr 0, .inl "frames", .inr 1]
  says (middle "Wipe") [("seen", texts ["0 0 0.5 1"]), ("share", .str "1"), ("oldOnTop", .bool false)]
    && says (middle "Push" [("Di", .integer 270)]) [("seen", texts ["0 0 1 1"]), ("old", .str "0 -0.5"), ("new", .str "0 0.5")]
    && says (middle "Split" [("Dm", name "V"), ("M", name "O")]) [("seen", texts ["0.25 0 0.75 1"])]
    && says (middle "Uncover") [("seen", .arr []), ("old", .str "0.5 0"), ("oldOnTop", .bool true)]
    && says (middle "Dissolve") [("dots", .bool true), ("share", .str "0.5")]

#guard transitions_have_frames

/-- spec 070 FR10: what a descriptor says for whoever looks for another font (table 120): its family, how wide it is beside others of that,
the heights of its letters and the thickness of its stems; the classes of glyphs that its collection has (table 123); and the descriptor of a
font of type 3 (table 110). -/
def fonts_are_told_from_others : Bool :=
  let descriptor (more : Dictionary) : Object := dict ([("Type", name "FontDescriptor"), ("FontName", name "Mincho"), ("Flags", .integer 4),
    ("FontFamily", str "Min"), ("FontStretch", name "Condensed")] ++ more)
  let file := file? [] [("Resources", dict [("Font", dict [("G", .reference 10 0), ("T", .reference 12 0)])])]
    [dict [("Type", name "Font"), ("Subtype", name "Type0"), ("BaseFont", name "Mincho"), ("Encoding", name "Identity-H"),
        ("DescendantFonts", .array [.reference 11 0])],
      dict [("Type", name "Font"), ("Subtype", name "CIDFontType2"), ("BaseFont", name "Mincho"),
        ("FontDescriptor", descriptor [("CapHeight", .integer 700), ("XHeight", .integer 500), ("StemV", .integer 80), ("StemH", .integer 40),
          ("AvgWidth", .integer 600), ("MaxWidth", .integer 1000), ("FD", dict [("Kana", dict []), ("Hangul", dict [])])]),
        ("CIDSystemInfo", dict [("Registry", str "Adobe"), ("Ordering", str "Japan1"), ("Supplement", .integer 2)])],
      dict [("Type", name "Font"), ("Subtype", name "Type3"), ("FontBBox", integers [0, 0, 1, 1]), ("FontMatrix", integers [1, 0, 0, 1, 0, 0]),
        ("CharProcs", dict []), ("Encoding", dict [("Differences", .array [])]), ("FirstChar", .integer 0), ("LastChar", .integer 0),
        ("Widths", integers [1]), ("FontDescriptor", descriptor [])]]
  says (aboutPage file (Fonts.fonts (.obj []))) [("0.descriptor.family", .str "Min"), ("0.descriptor.stretch", .str "Condensed"),
    ("0.descriptor.heights", .str "700 500"), ("0.descriptor.stems", texts ["80", "40"]), ("0.descriptor.widths", .str "600 1000"),
    ("0.collection", texts ["Adobe", "Japan1"]), ("0.classes.Kana.2", .bool true), ("0.classes.Hangul.2", .bool false),
    ("1.descriptor.family", .str "Min")]

#guard fonts_are_told_from_others

/-- spec 070 FR24: what each mode draws of a model, and with whose colors (table 319); where the model is on the earth (table 309); and a
configuration of rich media by its name (table 343). -/
def models_say_how_they_are_drawn : Bool :=
  let places : Object := dict [("Type", name "Measure"), ("Subtype", name "GEO"), ("GCS", dict [("Type", name "PROJCS"), ("EPSG", .integer 3857)]),
    ("GPTS", integers [1, 2, 3]), ("LPTS", integers [0, 0, 1])]
  let file := file? [] [("Annots", .array [.reference 10 0, .reference 13 0])]
    [dict [("Type", name "Annot"), ("Subtype", name "3D"), ("Rect", integers [0, 0, 9, 9]), ("3DD", .reference 11 0), ("GEO", places)],
      .stream [("Type", name "3D"), ("Subtype", name "PRC"), ("VA", .array [.reference 12 0])] "m".toUTF8,
      dict [("XN", str "v"), ("IN", str "v"), ("MS", name "M"), ("C2W", integers [1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, -5]),
        ("RM", dict [("Type", name "3DRenderMode"), ("Subtype", name "Illustration")])],
      dict [("Type", name "Annot"), ("Subtype", name "RichMedia"), ("Rect", integers [0, 0, 9, 9]), ("RichMediaContent", dict [
        ("Configurations", .array [dict [("Type", name "RichMediaConfiguration"), ("Name", str "one"), ("Subtype", name "3D"),
          ("Instances", .array [])]])])]]
  says (aboutPage file (Models.models (.obj []))) [("0.earth.system", .arr [.bool true, .num 3857]), ("0.earth.earth", texts ["1 2 3"]),
    ("0.earth.points", texts ["0 0 1"]), ("0.views.0.mode.draws", .arr [.str "plain", .str "outlines", .bool false]),
    ("0.views.0.mode.own", .arr [.bool true, .bool true]), ("1.configurations", texts ["one"]), ("1.configuration", .str "one"),
    ("1.earth", .null)]

#guard models_say_how_they_are_drawn

/-- spec 070 FR25: a link whose annotations lead to two goals is none (issue #133), what an element is called and where its namespace is
described (tables 355 and 356), a table in short (table 384), the fonts that others stood for when a page got its traps (table 403), and a
form of another type than 1 (table 93). -/
def links_have_one_goal : Bool :=
  let link (number : Nat) : Object := dict [("Type", name "Annot"), ("Subtype", name "Link"), ("Rect", integers [0, 0, 1, 1]),
    ("Dest", integers [number])]
  let of (number : Nat) : Object := dict [("Type", name "OBJR"), ("Obj", .reference number 0)]
  let file := file? [("StructTreeRoot", .reference 10 0)] [("Annots", .array [.reference 20 0]),
      ("Resources", dict [("XObject", dict [("X", .reference 21 0), ("Y", .reference 22 0)])])]
    [dict [("Type", name "StructTreeRoot"), ("Namespaces", .array [.reference 14 0]), ("K", .array [.reference 11 0, .reference 12 0, .reference 13 0])],
      dict [("Type", name "StructElem"), ("S", name "Link"), ("P", .reference 10 0), ("NS", .reference 14 0), ("T", str "here"),
        ("K", .array [of 15, of 16])],
      dict [("Type", name "StructElem"), ("S", name "Link"), ("P", .reference 10 0), ("NS", .reference 14 0), ("K", .array [of 15, of 17])],
      dict [("Type", name "StructElem"), ("S", name "Table"), ("P", .reference 10 0), ("K", .array [.reference 18 0]),
        ("A", dict [("O", name "Table"), ("Summary", str "all in one")])],
      dict [("Type", name "Namespace"), ("NS", str "http://iso.org/pdf2/ssn"), ("Schema", str "a.rng")],
      link 1, link 1, link 2, dict [("Type", name "StructElem"), ("S", name "TR"), ("P", .reference 13 0), ("K", .array [.reference 19 0])],
      dict [("Type", name "StructElem"), ("S", name "TD"), ("P", .reference 18 0)],
      dict [("Type", name "Annot"), ("Subtype", name "TrapNet"), ("Rect", integers [0, 0, 1, 1]), ("FontFauxing", .array [.reference 23 0]),
        ("LastModified", str "D:20260102"), ("AP", dict [("N", .reference 21 0)])],
      .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 1, 1]), ("PCM", name "DeviceCMYK")] .empty,
      .stream [("Type", name "XObject"), ("Subtype", name "Form"), ("BBox", integers [0, 0, 1, 1]), ("FormType", .integer 2)] .empty]
  says (about file (Structured.structure' (.obj []))) [("elements.0.title", .str "here"), ("elements.0.schema.target", .str "a.rng"),
      ("elements.1.title", .null), ("elements.2.summary", .str "all in one"),
      ("problems", .arr [.obj [("type", .str "Link"), ("wrong", texts ["Link"])]])]
    && says (aboutPage file Printed.production) [("traps.0.replaced", nats [23]), ("traps.0.inks", texts ["Cyan", "Magenta", "Yellow", "Black"])]
    && says (aboutPage file Documents.beside) [("unknownForms", .num 1)]

#guard links_have_one_goal

/-- spec 070 FR24: a clip has the name that it has itself, or the one of the clip that it is a part of (table 284). -/
def clips_have_a_name : Bool :=
  let data (more : Dictionary) : Object := dict ([("Type", name "MediaClip"), ("S", name "MCD"), ("CT", str "video/mp4"),
    ("D", dict [("Type", name "Filespec"), ("F", str "a.mp4")])] ++ more)
  let part (more : Dictionary) (whole : Object) : Object := dict ([("Type", name "MediaClip"), ("S", name "MCS"), ("D", whole)] ++ more)
  let rendition (clip : Object) : Object := dict [("Type", name "Rendition"), ("S", name "MR"), ("C", clip)]
  let file := file? [("Names", dict [("Renditions", dict [("Names", .array [str "a", rendition (part [("N", str "its own")] (data [("N", str "whole")])),
    str "b", rendition (part [] (data [("N", str "whole")])), str "c", rendition (data [])])])])] [] []
  let request : Json := .obj [("system", .obj [("players", .arr [.obj [("name", .str "p"), ("plays", texts ["video/mp4"])]])])]
  says (about file (Playing.media request)) [("named.0.rendition.called", .str "its own"), ("named.1.rendition.called", .str "whole"),
    ("named.2.rendition.called", .null)]

#guard clips_have_a_name

/-- spec 070 FR10: what a page says in a font that is not in the file, whose strings have codes of an encoding with a name, and whose characters
have only numbers in a collection: `日本` in shifted codes of JIS X 0208 and `A` in one byte. Each is as wide as the font says, and lines go from top
to bottom by a map whose name ends with `V` (9.7.4.3, 9.7.5.2, 9.10.2). A name that is in no table stops the page. Whose characters the numbers
are, the map says, whatever the font does, be it one with a name or one in the file, and the font says it where the map is `Identity`. -/
def strings_have_codes_of_east_asia : Bool :=
  let system (ordering : String) : Object := dict [("Registry", str "Adobe"), ("Ordering", str ordering), ("Supplement", .integer 2)]
  let page (map : String) (ordering := "Japan1") (string := "93FA967B41") (own : List (String × Object) := []) : Json :=
    about (file? [] [("Resources", dict [("Font", dict [("F", .reference 10 0)])])]
    [dict [("Type", name "Font"), ("Subtype", name "Type0"), ("BaseFont", name "Mincho"),
        ("Encoding", if own.isEmpty then name map else .reference 13 0),
        ("DescendantFonts", .array [.reference 11 0])],
      dict [("Type", name "Font"), ("Subtype", name "CIDFontType0"), ("BaseFont", name "Mincho"), ("FontDescriptor", .reference 12 0),
        ("CIDSystemInfo", system ordering), ("W", integers [231, 389, 500])],
      dict [("Type", name "FontDescriptor"), ("FontName", name "Mincho"), ("Flags", .integer 4)],
      .stream ([("Type", name "CMap"), ("CMapName", name map)] ++ own)
        "1 begincodespacerange <00> <FF> endcodespacerange 1 begincidrange <41> <42> 843 endcidrange".toUTF8]
    s!"BT /F 10 Tf 20 50 Td <{string}> Tj ET") fun file =>
    orStop id (Pages.answerFor file 0 (.obj [("textOnly", .bool true)]) .view)
  says (page "90ms-RKSJ-H") [("texts", .arr [texts ["日", "20 50 30 50"], texts ["本", "30 50 40 50"], texts ["A", "40 50 45 50"]])]
    && says (page "90ms-RKSJ-V") [("texts", .arr [texts ["日", "20 50 20 40"], texts ["本", "20 40 20 30"], texts ["A", "20 30 20 20"]])]
    && says (page "90ms-RKSJ") [("wrong", .str "font")]
    && says (page "90ms-RKSJ-H" (ordering := "GB1")) [("texts.0.0", .str "日"), ("texts.1.0", .str "本")]
    && says (page "Identity-H" (string := "034B")) [("texts", .arr [texts ["あ", "20 50 30 50"]])]
    && says (page "Identity-H" (ordering := "Identity") (string := "034B")) [("texts.0.0", .null)]
    && says (page "Own" (ordering := "GB1") (string := "41") (own := [("CIDSystemInfo", system "Japan1")])) [("texts.0.0", .str "あ")]
    && says (page "Own" (string := "41") (own := [("CIDSystemInfo", system "Identity")])) [("texts.0.0", .str "あ")]
    -- In GB1 the narrow `!` is 814, and so 843 is `>`.
    && says (page "Own" (string := "41") (own := [("UseCMap", name "UniGB-UTF16-H")])) [("texts.0.0", .str ">")]

#guard strings_have_codes_of_east_asia

end Pdf.Run.AnswersTest
