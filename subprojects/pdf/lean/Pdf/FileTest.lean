import Pdf.Document

/-!
# Cases of whole files (ISO 32000-2, 7.5, 7.7 and 7.9)

The files are written here, so that each has its places right but where a case wants them wrong.
-/

namespace Pdf.FileTest

/-! ## Writing a file -/

/-- The decimal digits of a number, at least so many. -/
def digits : (atLeast n : Nat) → String
  | 0, _ => ""
  | atLeast + 1, n => digits atLeast (n / 10) ++ String.singleton (Char.ofNat ('0'.toNat + n % 10))

/-- A file that is being written: what it has, and where each object of its last section begins. -/
structure Draft where
  bytes : ByteArray := "%PDF-1.4\n".toUTF8
  places : List (Nat × Nat) := []

def Draft.add (draft : Draft) (text : String) : Draft := { draft with bytes := draft.bytes ++ text.toUTF8 }

/-- An object, from its number on. -/
def Draft.object (draft : Draft) (number : Nat) (value : String) (generation : Nat := 0) : Draft :=
  let place := draft.bytes.size
  let draft := draft.add s!"{digits 1 number} {digits 1 generation} obj {value} endobj\n"
  { draft with places := draft.places ++ [(number, place)] }

/-- The last three lines, for a section at a place. -/
def Draft.ended (draft : Draft) (section' : Nat) : Draft := { bytes := (draft.add s!"startxref\n{digits 6 section'}\n%%EOF\n").bytes }

/-- A table with a part for each object, and one for each number that is free, with a trailer, which has `Size` if nothing says it. -/
def Draft.table (draft : Draft) (trailer : String) (free : List Nat := [0]) : Draft :=
  let place := draft.bytes.size
  let size := (draft.places.map (·.1)).foldl max 0 + 1
  let trailer := if (trailer.splitOn "/Size").length = 1 then s!"{trailer}/Size {digits 2 size}" else trailer
  let draft := free.foldl (init := draft.add "xref\n") fun draft number => draft.add s!"{digits 1 number} 1\n0000000000 65535 f \n"
  let draft := draft.places.foldl (init := draft) fun draft (number, place) =>
    draft.add s!"{digits 2 number} 1\n{digits 10 place} 00000 n \n"
  (draft.add s!"trailer <<{trailer}>>\n").ended place

/-- The bytes of a hexadecimal string. -/
def hex (n width : Nat) : String :=
  String.ofList ((List.range width).map fun i => "0123456789ABCDEF".toList[n / 16 ^ (width - 1 - i) % 16]!)

/-- The section as a stream, in hexadecimal digits: `rows` has a type and two numbers for each object from 0 on, and one is this stream
itself. -/
def Draft.stream (draft : Draft) (number : Nat) (rows : List (Nat × Nat × Nat)) (more : String) : Draft :=
  let place := draft.bytes.size
  let rows := rows.set number (1, place, 0)
  let data := String.join (rows.map fun (type, a, b) => hex type 2 ++ hex a 4 ++ hex b 2) ++ ">"
  let entries := s!"/Type/XRef/W[1 2 1]/Size {digits 2 rows.length}/Filter/ASCIIHexDecode/Length {digits 3 data.utf8ByteSize}{more}"
  (draft.object number s!"<<{entries}>>stream\n{data}\nendstream").ended place

/-! ## What is read -/

def file? (draft : Draft) : Option File := (File.read draft.bytes).toOption

/-- Whether the object with a number is this one, in a file without a fault. -/
def has (draft : Draft) (number : Nat) (object : Object) (generation : Nat := 0) : Bool :=
  (file? draft).any fun file => file.faults.isEmpty && file.objects[(number, generation)]? = some object

def lacks (draft : Draft) (number : Nat) : Bool := (file? draft).any fun file => file.faults.isEmpty && !file.objects.contains (number, 0)

/-- What a file that can't be read is refused for. -/
def refused (draft : Draft) : Option Wrong :=
  match File.read draft.bytes with
  | .error (.wrong fault) => some fault.wrong
  | _ => none

/-- What is wrong with a file that can be read. -/
def faults (draft : Draft) : List Wrong := ((file? draft).map fun file => file.faults.map (·.wrong)).getD []

/-- Two objects: a catalog and a stream, whose length is a third one. -/
def plain : Draft :=
  let draft := ({} : Draft).object 1 "<</Type/Catalog/Pages 4 0 R>>"
  let draft := draft.object 2 "<</Length 3 0 R>>stream\r\nab\ncd\nendstream"
  draft.object 3 "5"

def once : Draft := plain.table "/Size 4/Root 1 0 R"

/-- spec 070 FR1: a file with a table, and a stream whose length is another object (7.5.2 to 7.5.5, 7.3.8.2, 7.3.10). -/
def a_file_is_read : Bool :=
  has once 1 (.dictionary [("Type", .name "Catalog"), ("Pages", .reference 4 0)])
    ∧ has once 2 (.stream [("Length", .reference 3 0)] "ab\ncd".toUTF8) ∧ has once 3 (.integer 5) ∧ lacks once 4
    ∧ (file? once).map (·.version) = some ⟨1, 4⟩
#guard a_file_is_read

/-- spec 070 FR1: bytes before the header move all places (7.5.2). -/
def a_header_can_come_later : Bool :=
  (File.read ("junk\n".toUTF8 ++ once.bytes)).toOption.map (·.objects.size) = some 3
#guard a_header_can_come_later

/-- An update of that file: one object is another now, one is gone, and one is new, in the generation of before. -/
def twice : Draft :=
  let before := (lastSection once.bytes).toOption.getD 0
  let draft := (once.object 1 "<</Type/Catalog/Version/1.7>>").object 5 "[true]"
  draft.table s!"/Size 6/Root 1 0 R/Prev {digits 4 before}" (free := [3])

/-- spec 070 FR1: the newest section that has a number counts, and what it says is free is not there (7.5.6). The version of the catalog
counts where it is the later one (7.5.2). -/
def an_update_is_read : Bool :=
  has once 3 (.integer 5) ∧ (file? twice).any (fun file => file.sections.length = 2 && file.place.version = ⟨1, 7⟩
    && file.objects[(5, 0)]? = some (.array [.boolean true]) && !file.objects.contains (3, 0)
    -- The stream has lost its length.
    && file.faults.map (·.wrong) = [.length])
#guard an_update_is_read

/-- spec 070 FR1: a version of the catalog that is before that of the header does not count (7.5.2, table 29). -/
def the_later_version_counts : Bool :=
  let of (version : String) := (file? ((({} : Draft).object 1 s!"<</Version{version}>>").table "/Root 1 0 R")).map (·.place.version)
  of "/1.7" = some ⟨1, 7⟩ && of "/1.2" = some ⟨1, 4⟩ && of "/2.0" = some ⟨2, 0⟩ && of "/new" = some ⟨1, 4⟩ && of " 1.7" = some ⟨1, 4⟩
#guard the_later_version_counts

/-- A file with streams for its places and for two of its objects: the length of the one with the number 2 is in there. -/
def compressed : Draft :=
  let draft := ({} : Draft).object 1 "<</Type/Catalog>>"
  let second := draft.bytes.size
  let draft := draft.object 2 "<</Length 5 0 R>>stream\nabc\nendstream"
  let third := draft.bytes.size
  let draft := draft.object 3 "<</Type/ObjStm/N 2/First 8/Length 15>>stream\n4 0 5 5 [1 2]3 \nendstream"
  draft.stream 6 [(0, 0, 255), (1, 9, 0), (1, second, 0), (1, third, 0), (2, 3, 0), (2, 3, 1), (1, 0, 0)] "/Root 1 0 R"

/-- spec 070 FR1: sections and objects in streams (7.5.7, 7.5.8), and a length that is in one. -/
def streams_of_objects_are_read : Bool :=
  has compressed 4 (.array [.integer 1, .integer 2]) ∧ has compressed 5 (.integer 3)
    ∧ has compressed 2 (.stream [("Length", .reference 5 0)] "abc".toUTF8)
    ∧ (file? compressed).any fun file => file.sections.any fun own => own.locations[0]? = some (.free 0 255)
#guard streams_of_objects_are_read

/-- spec 070 FR1, FR8: a section that is a stream is in no encryption, so a filter of that kind refuses it, whatever it names (7.5.8.2). -/
def sections_are_never_encrypted : Bool :=
  let section' (filters : String) : Option File :=
    let draft := ({} : Draft).object 1 "<</Type/Catalog>>"
    let place := draft.bytes.size

    let data := "00000000" ++ "01000900" ++ "01" ++ hex place 4 ++ "00" ++ ">"
    let entries := s!"/Type/XRef/W[1 2 1]/Size 3/Root 1 0 R{filters}/Length {data.utf8ByteSize}"
    file? ((draft.object 2 s!"<<{entries}>>stream\n{data}\nendstream").ended place)
  (section' "/Filter/ASCIIHexDecode").isSome && (section' "/Filter[/Crypt/ASCIIHexDecode]").isNone
    && (section' "/Filter[/Crypt/ASCIIHexDecode]/DecodeParms[<</Name/Identity>>null]").isNone
#guard sections_are_never_encrypted

/-- spec 070 FR1: the generation of an object is part of who it is, in a table and in a stream: one with another generation is not the one
that is looked for, and the file says so (7.3.10, 7.5.8.3). -/
def generations_count : Bool :=
  let later := ({} : Draft).object 1 "<</Type/Catalog>>" (generation := 3)
  let place := (later.places[0]!).2
  let stream (generation : Nat) := later.stream 2 [(0, 0, 255), (1, place, generation), (1, 0, 0)] "/Root 1 3 R"
  has (stream 3) 1 (.dictionary [("Type", .name "Catalog")]) (generation := 3)
    && faults (stream 0) = [.otherNumber 1, .trailerEntry "Root"]
    && faults (later.table "/Root 1 3 R") = [.otherNumber 1, .trailerEntry "Root"]
#guard generations_count

/-- spec 070 FR1: an object that two streams have is the one of the stream that its entry names (7.5.7, 7.5.8.3). -/
def an_entry_names_its_stream : Bool :=
  let holder (draft : Draft) (number other : Nat) (value : String) :=
    draft.object number s!"<</Type/ObjStm/N 2/First 8/Length 12>>stream\n4 0 {digits 1 other} 2 {value} {value} \nendstream"
  let first := ({} : Draft).object 1 "<</Type/Catalog>>"
  let second := holder first 2 6 "7"
  let third := holder second 3 7 "8"
  let whole (stream : Nat) := third.stream 5 [(0, 0, 255), (1, 9, 0), (1, first.bytes.size, 0), (1, second.bytes.size, 0),
    (2, stream, 0), (1, 0, 0), (2, 2, 1), (2, 3, 1)] "/Root 1 0 R"
  has (whole 2) 4 (.integer 7) && has (whole 3) 4 (.integer 8) && has (whole 2) 6 (.integer 7) && has (whole 2) 7 (.integer 8)
#guard an_entry_names_its_stream

/-- spec 070 FR1: what is wrong with an object stream is said of that stream, or of the one object in it that is wrong, and the other
objects are there (7.5.7). An entry names an object by its place in the stream, and it has the number there that it has in the entry (table
18). -/
def wrong_object_streams_are_said : Bool :=
  let file (entries data : String) (index : Nat) (more : List (Nat × Nat × Nat)) : Draft :=
    let draft := ({} : Draft).object 1 "<</Type/Catalog>>"
    let place := draft.bytes.size
    let draft := draft.object 2 s!"<</Type/ObjStm{entries}/Length {digits 2 data.utf8ByteSize}>>stream\n{data}\nendstream"
    draft.stream 3 ([(0, 0, 255), (1, 9, 0), (1, place, 0), (1, 0, 0), (2, 2, index)] ++ more) "/Root 1 0 R"
  let of (entries data : String) (index : Nat := 0) (more : List (Nat × Nat × Nat) := []) : List Wrong × Nat :=
    let whole := file entries data index more
    (faults whole, ((file? whole).map (·.objects.size)).getD 0)
  let twice (index : Nat) (object : Object) := has (file "/N 2/First 8" "4 0 4 2 7 8" index []) 4 object
  of "/N 1/First 4" "4 0 7" = ([], 4) && of "/N 2/First 4" "4 0 7" = ([.inStream 2 .objectStream], 3)
    && of "/N 1/First 4" "4 x 7" = ([.inStream 2 .objectStream], 3)
    -- A number, a place, how many there are or where the first one begins that is below 0.
    && of "/N 1/First 5" "4 -1 7" = ([.inStream 2 .objectStream], 3) && of "/N 1/First 5" "-4 0 7" = ([.inStream 2 .objectStream], 3)
    && of "/N -1/First 4" "4 0 7" = ([.inStream 2 .objectStream], 3) && of "/N 0/First -4" "4 0 7" = ([.inStream 2 .objectStream], 3)
    && of "/N 1/First 4" "4 0 7 8" = ([.inStream 2 (.inObject 4 .object)], 3)
    && of "/N 1/First 4" "4 0 1 0 R" = ([.inStream 2 (.inObject 4 .object)], 3)
    && of "/N 1/First 4" "4 0 [7" = ([.inStream 2 (.inObject 4 .openArray)], 3)
    && of "/N 2/First 8" "4 0 5 3 [7 8" (more := [(2, 2, 1)]) = ([.inStream 2 (.inObject 4 .openArray)], 4)
    && of "/N 1/First 4" "4 0 7" 1 = ([.inStream 2 (.otherNumber 4)], 3)
    && of "/N 1/First 4" "5 0 7" = ([.inStream 2 (.otherNumber 4)], 3) && twice 0 (.integer 7) && twice 1 (.integer 8)
    && of "/N 1" "4 0 7" = ([.inStream 2 .objectStream], 3) && of "/N 1/First 6" "4 0 9 7" = ([.inStream 2 .objectStream], 3)
    && of "/N 1/First 6" "4 0 x 7" = ([.inStream 2 .objectStream], 3) && of "/N 1/First 5" "4 /A 7" = ([.inStream 2 .objectStream], 3)
    && of "/N 1/First 4/Filter/ASCIIHexDecode" "34 20 30 20 37" = ([.inStream 2 .hexadecimal], 3)
#guard wrong_object_streams_are_said

/-- spec 070 FR1: a stream can leave out the type of its entries, which are then all of objects in the file (table 17), and an entry of a
type that nobody knows is the null object (7.5.8.3). -/
def entries_without_a_type : Bool :=
  let draft := ({} : Draft).object 1 "<</Type/Catalog>>"
  let place := draft.bytes.size
  let rows := hex 9 4 ++ "00" ++ hex place 4 ++ "00"
  let entries := "/Type/XRef/W[0 2 1]/Index[1 2]/Size 3/Root 1 0 R/Filter/ASCIIHexDecode/Length 13"
  let without := (draft.object 2 s!"<<{entries}>>stream\n{rows}>\nendstream").ended place
  has without 1 (.dictionary [("Type", .name "Catalog")])
    && lacks ((draft.object 3 "5").stream 2 [(0, 0, 255), (1, 9, 0), (1, 0, 0), (9, place, 0)] "/Root 1 0 R") 3
#guard entries_without_a_type

/-- The same objects for a reader that knows no such streams: its table has the first three, and `XRefStm` leads to the stream for the
others. -/
def hybrid : Draft :=
  let place := (lastSection compressed.bytes).toOption.getD 0
  let start := ({} : Draft).bytes.size
  let draft : Draft := { bytes := compressed.bytes, places := [(1, start)] }
  draft.table s!"/Size 7/Root 1 0 R/XRefStm {digits 4 place}"

/-- spec 070 FR1: a file with both kinds of sections (7.5.8.4). -/
def hybrid_files_are_read : Bool :=
  has hybrid 1 (.dictionary [("Type", .name "Catalog")]) ∧ has hybrid 5 (.integer 3)
    ∧ (file? hybrid).any (·.sections.length = 2)
#guard hybrid_files_are_read

/-- spec 070 FR1: white space counts nowhere how much it is: before the end of a line of a table, between its parts, and before `trailer`
(7.2.3). An entry has its 20 bytes and no other ones (7.5.4). -/
def white_space_in_a_table : Bool :=
  let of (line entry before : String) : Draft :=
    let draft := ({} : Draft).object 1 "<<>>"
    let place := draft.bytes.size
    let trailer := "trailer <</Size 2/Root 1 0 R>>\n"
    (draft.add s!"xref{line}0 2{line}0000000000 65535 f{entry}0000000009 00000 n{entry}{before}{trailer}").ended place
  [of "\n" " \n" "", of " \r\n" "\r\n" "\n \n", of "\r" " \r" "\t"].all (has · 1 (.dictionary []))
    && [of "\n" "\n" "", of "\n" " \n" "% no\n"].all (refused · = some .entry) && refused (of " " " \n" "") = some .section
#guard white_space_in_a_table

/-- spec 070 FR1: what is no file is refused with what is wrong (7.5.2, 7.5.4, 7.5.5, 7.5.6). -/
def no_file_is_refused : Bool :=
  refused { bytes := "%PDF-1.4".toUTF8 } = some .header ∧ refused { bytes := "PDF-1.4\n".toUTF8 } = some .header
    ∧ refused (once.add "x") = some .fileEnd ∧ refused { bytes := "%PDF-1.4\n%%EOF".toUTF8 } = some .fileEnd
    ∧ refused (plain.ended 7) = some .object
    ∧ refused (plain.table "/Size 4/Root 1 0 R" (free := [1])) = some (.numberTwice 1)
    ∧ refused ((once.object 6 "7").table s!"/Prev {digits 4 ((once.object 6 "7").bytes.size)}") = some .circle
    ∧ refused ({ plain with places := [] }.table "" (free := [])) = some .entry
#guard no_file_is_refused

/-- spec 070 FR1: an object that is not where it has to be is said, and the others are there. -/
def lost_objects_are_said : Bool :=
  let wrong (places : List (Nat × Nat)) := { plain with places }.table "/Size 4/Root 1 0 R"
  let at' (i : Nat) := (plain.places[i]!).2
  let after (value : String) := (({} : Draft).object 1 "<<>>").object 2 value |>.table "/Root 1 0 R"
  faults (wrong [(1, at' 1)]) = [.otherNumber 1, .trailerEntry "Root"]
    ∧ faults (wrong [(1, at' 0 + 1)]) = [.object, .trailerEntry "Root"]
    ∧ faults (after "<</Length 3>>stream\nabcd\nendstream") = [.length] ∧ faults (after "[1") = [.word "endobj"]
#guard lost_objects_are_said

/-- spec 070 FR1: what a trailer has to have and lacks is said (table 15). A place of a section that is none, and a number in `W` or `Index`
that is none, refuse the file: nobody could say what is missing (tables 17 and 19). -/
def trailers_have_their_entries : Bool :=
  let faults (trailer : String) := (file? ((({} : Draft).object 1 "<<>>").object 2 "[]" |>.table trailer)).map (·.faults.map (·.wrong))
  let section' (w index : String) :=
    let draft := ({} : Draft).object 1 "<<>>"
    let entries := s!"/Type/XRef/W[{w}]/Index[{index}]/Size 3/Root 1 0 R/Filter/ASCIIHexDecode/Length 17"
    (draft.object 2 s!"<<{entries}>>stream\n0100090001{hex draft.bytes.size 4}00>\nendstream").ended draft.bytes.size
  faults "/Root 1 0 R" = some [] && faults "" = some [.trailerEntry "Root"] && faults "/Root<<>>" = some [.trailerEntry "Root"]
    && faults "/Root 2 0 R" = some [.trailerEntry "Root"] && faults "/Root 1 0 R/Size 3.0" = some [.trailerEntry "Size"]
    && ["9.0", "3 0 R", "/a", "-9"].all (fun place => refused (once.table s!"/Prev {place}") = some (.trailerEntry "Prev")
      && refused (once.table s!"/XRefStm {place}") = some (.trailerEntry "XRefStm"))
    && has (section' "1 2 1" "1 2") 1 (.dictionary [])
    && ["1 2 1.0", "1 2 1 0", "1 2", "1 2 -1", "1 0 1"].all (fun w => refused (section' w "1 2") = some .section)
    && refused (section' "1 2 1" "1 (2)") = some .section && refused (section' "1 2 1" "1 1 2") = some .entry
#guard trailers_have_their_entries

/-! ## A document -/

/-- Three pages in two nodes. The second one has its own rotation, and the others have those of the nodes. -/
def pages : Draft :=
  let draft := ({} : Draft).object 1 "<</Type/Catalog/Pages 2 0 R>>"
  let draft := draft.object 2 "<</Type/Pages/Count 3/Kids[3 0 R 6 0 R]/Rotate 90/MediaBox[0 0 9 9]>>"
  let draft := draft.object 3 "<</Type/Pages/Parent 2 0 R/Count 2/Kids[4 0 R 5 0 R]/Rotate 180>>"
  let draft := draft.object 4 "<</Parent 3 0 R/Resources<<>>/Type/Page>>"
  let draft := draft.object 5 "<</Parent 3 0 R/Rotate 270/Resources<<>>/Type/Page>>"
  let draft := draft.object 6 "<</Parent 2 0 R/Resources<<>>/UserUnit 2/Type/Page>>"
  draft.table "/Size 7/Root 1 0 R"

/-- spec 070 FR2: the pages stand in the order of their tree, and each has from the nearest node what it lacks (7.7.3.3, 7.7.3.4). -/
def pages_have_what_is_above : Bool :=
  (file? pages).any fun file =>
    match file.pages with
    | .ok pages =>
      let value (entry : Entry) := pages.map (·.get file entry)
      pages.map (·.identifier.1) = [4, 5, 6]
        && value Gen.Page.Rotate = [some (.integer 180), some (.integer 270), some (.integer 90)]
        && value Gen.Page.MediaBox = List.replicate 3 (some (.array [.integer 0, .integer 0, .integer 9, .integer 9]))
        && value Gen.Page.UserUnit = [some (.real 1), some (.real 1), some (.integer 2)]
    | .error _ => false
#guard pages_have_what_is_above

/-- spec 070 FR2: a page that is in the tree twice is refused, and so is a node that leads back (7.7.3.2, 7.7.3.3). -/
def a_page_is_in_one_place : Bool :=
  let of (kids : String) := (({} : Draft).object 1 "<</Pages 2 0 R>>").object 2 s!"<</Type/Pages/Kids[{kids}]>>"
  let pages (draft : Draft) : Option (Except Fault Nat) :=
    (file? ((draft.object 3 "<</Type/Page>>").table "/Root 1 0 R")).map (·.pages.map (·.length))
  let refused (draft : Draft) : Option Wrong := (pages draft).bind fun
    | .error fault => some fault.wrong
    | .ok _ => none
  -- The number 4 is that of an object that is only a reference to the page.
  (pages (of "3 0 R")).any (· matches .ok 1) && refused (of "3 0 R 3 0 R") = some (.inObject 3 .node)
    && refused ((of "3 0 R 4 0 R").object 4 "3 0 R") = some (.inObject 3 .node)
    && (pages ((of "4 0 R").object 4 "3 0 R")).any (· matches .ok 1)
    && refused (of "2 0 R") = some (.inObject 2 .node) && refused (of "<</Type/Page>>") = some .node
    && refused (of "1 0 R") = some (.inObject 1 .node)
#guard a_page_is_in_one_place

/-- spec 070 FR2: the pairs of a tree of names and of one of numbers, in their order (7.9.6, 7.9.7). -/
def trees_have_pairs : Bool :=
  let objects := Objects.of [
    (1, .dictionary [("Kids", .array [.reference 2 0, .reference 3 0])]),
    (2, .dictionary [("Names", .array [.string "a".toUTF8, .integer 1, .string "b".toUTF8, .integer 2])]),
    (3, .dictionary [("Names", .array [.string "c".toUTF8, .integer 3])]),
    (4, .dictionary [("Nums", .array [.integer 0, .name "x", .integer 5, .name "y"])]),
    -- One that leads to itself.
    (5, .dictionary [("Kids", .array [.reference 5 0]), ("Nums", .array [.integer 1, .null])])]
  let place : Place := { version := ⟨1, 7⟩, objects }
  (place.nameTree (.reference 1 0)).toOption = some [("a".toUTF8, .integer 1), ("b".toUTF8, .integer 2), ("c".toUTF8, .integer 3)]
    ∧ (place.numberTree (.reference 4 0)).toOption = some [(0, .name "x"), (5, .name "y")]
    ∧ (place.numberTree (.reference 5 0)).toOption = none ∧ (place.numberTree (.integer 5)).toOption = none
#guard trees_have_pairs

/-- What is wrong with a tree of names, each with the number of its node. -/
def problems (objects : List (Nat × String)) (isOfPages : Bool := false) : Option (List (Nat × TreeProblem)) := do
  let objects ← objects.mapM fun (number, text) => do
    let ((all, _), _) ← (objectsAt text.toUTF8 0 (hasReferences := true) (atMost := 9)).toOption
    return (number, ← all.head?)
  let place : Place := { version := ⟨1, 7⟩, objects := .of objects }
  let found := if isOfPages then place.pageProblems (.reference 1 0) else place.treeProblems .names (.reference 1 0)
  found.toOption.map (·.map fun (node, problem) => ((node.map (·.1)).getD 0, problem))

/-- spec 070 FR2: what a tree of names has to be as a whole: its keys in their order over all of its ends, the limits of each node, and
which node has what (7.9.6, table 36). -/
def trees_have_an_order : Bool :=
  let ends (a b : String) := [(1, "<</Kids[2 0 R 3 0 R]>>"), (2, a), (3, b)]
  let good := "<</Limits[(a)(b)]/Names[(a)1(b)2]>>"
  let second (text : String) := problems (ends good text)
  let three (limits : String) := problems [(1, "<</Kids[2 0 R]>>"), (2, s!"<</Limits[{limits}]/Kids[3 0 R 4 0 R]>>"),
    (3, "<</Limits[(a)(a)]/Names[(a)1]>>"), (4, "<</Limits[(b)(b)]/Names[(b)1]>>")]
  second "<</Limits[(ba)(c)]/Names[(ba)3(c)4]>>" = some [] && second "<</Limits[(b)(c)]/Names[(b)3(c)4]>>" = some [(1, .order)]
    && second "<</Limits[(d)(c)]/Names[(d)3(c)4]>>" = some [(3, .order)]
    && second "<</Limits[(c)(d)]/Names[(c)3(c)4]>>" = some [(3, .order), (3, .limits)]
    && second "<</Limits[(c)(d)]/Names[(d)4]>>" = some [(3, .limits)]
    && second "<</Limits[(c)(d)]/Names[(c)3(d)]>>" = some [(3, .key), (3, .limits)]
    && second "<</Limits[(c)(c)]/Names[/c 3(c)4]>>" = some [(3, .key)]
    && second "<</Names[(c)3]>>" = some [(3, .table (.name "Limits") .missing)]
    && problems [(1, "<</Names[(a)1]>>")] = some []
    && problems [(1, "<</Limits[(a)(a)]/Names[(a)1]>>")] = some [(1, .table (.name "Limits") .unwanted)]
    && three "(a)(b)" = some [] && three "(a)(c)" = some [(2, .limits)] && three "(b)(b)" = some [(2, .limits)]
#guard trees_have_an_order

/-- spec 070 FR2: what a tree of pages has to be as a whole: `Parent` and `Count` of each node are what the tree is (7.7.3.2, table 30). -/
def pages_are_counted : Bool :=
  let page (parent : Nat) := s!"<</Type/Page/Parent {parent} 0 R/MediaBox[0 0 9 9]/Resources<<>>>>"
  let of (count : Nat) (last : String) (kids := "3 0 R 4 0 R") := problems (isOfPages := true) [
    (1, s!"<</Type/Pages/Count {count}/Kids[2 0 R 5 0 R]>>"), (2, s!"<</Type/Pages/Parent 1 0 R/Count 2/Kids[{kids}]>>"), (3, page 2),
    (4, page 2), (5, last)]
  of 3 (page 1) = some [] ∧ of 2 (page 1) = some [(1, .count)] ∧ of 3 (page 2) = some [(5, .parent)]
    ∧ of 2 (page 1) "4 0 R" = some [(2, .count)]
    ∧ of 2 "<</Type/Pages/Parent 1 0 R/Count 0/Kids[]>>" = some [(5, .noKids)]
    ∧ of 2 "<</Type/Pages/Count 0/Kids[]>>" = some [(5, .table (.name "Parent") .missing), (5, .noKids)]
#guard pages_are_counted

/-- spec 070 FR2: a rectangle is given by any two corners across from each other (7.9.5). -/
def rectangles_have_two_corners : Bool :=
  let place : Place := { version := ⟨1, 7⟩ }
  place.rectangle? (.array [.integer 5, .integer 1, .integer 2, .real (7 / 2)]) = some ⟨2, 1, 5, 7 / 2⟩
    ∧ place.rectangle? (.array [.integer 5]) = none
#guard rectangles_have_two_corners

/-- spec 070 FR2: the three encodings of a text, and the languages in it (7.9.2.2). -/
def texts_have_three_encodings : Bool :=
  let of (bytes : List UInt8) := textOf ⟨bytes.toArray⟩
  -- 0x18 is a breve and 0xA0 the sign of the euro there, and 0x9F is none.
  of [0x41, 0x18, 0xA0, 0x9F] = "A˘€\uFFFD"
    ∧ of [254, 255, 0, 0x41, 0xD8, 0x3D, 0xDE, 0x00, 0xD8, 0x3D] = "A😀\uFFFD" ∧ of [254, 255, 0, 0x41, 0] = "A\uFFFD"
    -- The first and the last unit of each half, and those beside them.
    ∧ of [254, 255, 0xD8, 0, 0xDC, 0, 0xDB, 0xFF, 0xDF, 0xFF, 0xD7, 0xFF, 0xE0, 0]
      = .ofList ([0x10000, 0x10FFFF, 0xD7FF, 0xE000].map Char.ofNat)
    ∧ of [239, 187, 191, 0xC3, 0xA9] = "é"
    ∧ written ("\x1ben\x1bone\x1bdeCH\x1btwo".toList) none [] = [⟨some ("en", none), "one"⟩, ⟨some ("de", some "CH"), "two"⟩]
    -- An escape of another form, and one without an end.
    ∧ written ("a\x1bdeutsch\x1bb\x1bfr\x1b\x1bc".toList) none [] = [⟨none, "a"⟩, ⟨none, "b"⟩]
    ∧ of [254, 255, 0, 0x1B, 0, 0x65, 0, 0x6E, 0, 0x1B, 0, 0x61] = "a"
#guard texts_have_three_encodings

/-- spec 070 FR2: dates, with as many of their fields as there are (7.9.4). -/
def dates_are_read : Bool :=
  date? "D:2026" = some { year := 2026 }
    ∧ date? "D:20261230050759+01'30" = some ⟨2026, 12, 30, 5, 7, 59, 90⟩
    ∧ date? "D:20261230050759-08'00'" = some ⟨2026, 12, 30, 5, 7, 59, -480⟩
    ∧ date? "D:20261230050759Z" = some ⟨2026, 12, 30, 5, 7, 59, 0⟩
    ∧ date? "D:20261230050759-08" = some ⟨2026, 12, 30, 5, 7, 59, -480⟩
    -- The example of 7.9.4, without seconds.
    ∧ date? "D:199812231952-08'00" = some ⟨1998, 12, 23, 19, 52, 0, -480⟩
    ∧ date? "D:20260131235959+23'59" = some ⟨2026, 1, 31, 23, 59, 59, 1439⟩
    ∧ ∀ text ∈ ["2026", "D:202", "D:202613", "D:202600", "D:2026123", "D:20260100", "D:20260132", "D:2026013124", "D:202601310060",
      "D:20260131000060", "D:20261230050759x", "D:20261230050759+01'60", "D:20261230050759+24", "D:2026123005-08'00", "D:202612300507x"],
      date? text = none
#guard dates_are_read

end Pdf.FileTest
