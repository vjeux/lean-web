import Pdf.FileTest
import Pdf.Linearized

/-!
# Files whose first page comes first (ISO 32000-2, annex F)
-/

namespace Pdf.LinearizedTest

open FileTest Linearized

/-- What is wrong with a document of one page, for one that says that it is linearized: its catalog, its tree of pages, its page and a number,
of which some stand in an object stream. -/
def problems (within : List Nat) : Option (List String) := do
  let objects : List (Nat × String) := [(1, "<</Type/Catalog/Pages 2 0 R>>"), (2, "<</Count 1/Kids[3 0 R]/Type/Pages>>"),
    (3, "<</MediaBox[0 0 9 9]/Resources<<>>/Parent 2 0 R/Type/Page>>"), (4, "7")]
  let (own, others) := objects.partition fun (number, _) => within.contains number
  let draft := others.foldl (init := ({} : Draft)) fun draft (number, value) => draft.object number value
  let (heads, data) := own.foldl (init := ("", "")) fun (heads, data) (number, value) =>
    (s!"{heads}{number} {data.utf8ByteSize} ", s!"{data}{value} ")
  let entries := s!"/Type/ObjStm/N {own.length}/First {heads.utf8ByteSize}/Length {(heads ++ data).utf8ByteSize}"
  let rows := objects.map fun (number, _) => match draft.places.lookup number with
    | some place => (1, place, 0)
    | none => (2, 5, own.findIdx (·.1 == number))
  let whole := (draft.object 5 s!"<<{entries}>>stream\n{heads}{data}\nendstream").stream 6
    ([(0, 0, 255)] ++ rows ++ [(1, draft.bytes.size, 0), (1, 0, 0)]) "/Root 1 0 R"
  let file ← FileTest.file? whole
  (file.linearizationProblems { number := 9, length := 0, hints := [], firstPage := 3, firstPageEnd := 0, firstIndex := 0, pages := 1
                                mainTable := 0 }).toOption

/-- spec 070 FR1: the catalog and the pages of a linearized file stand in no object stream (F.3.1, 0x10427be3), and other objects can. -/
def some_objects_are_in_no_stream : Bool :=
  let says (within : List Nat) : Option Bool := (problems within).map (·.contains "F.3.1: object streams")
  says [4] == some false && says [1, 4] == some true && says [3, 4] == some true && says [2, 4] == some false

#guard some_objects_are_in_no_stream

/-- spec 070 FR1: each page of a linearized file has all of its attributes itself (7.7.3.4): what the tree has for one of them is a fault, also for a later
page and for an attribute that no page needs, but not where every page says it itself. -/
def pages_have_their_own_attributes : Bool :=
  let inherits (ofTree ofSecond : String) : Option Bool := do
    let draft := ({} : FileTest.Draft).object 1 "<</Type/Catalog/Pages 2 0 R>>"
      |>.object 2 s!"<</Count 2/Kids[3 0 R 4 0 R]/Type/Pages{ofTree}>>"
      |>.object 3 "<</MediaBox[0 0 9 9]/Resources<<>>/Rotate 0/Parent 2 0 R/Type/Page>>"
      |>.object 4 s!"<</Resources<<>>/Parent 2 0 R/Type/Page{ofSecond}>>"
    let file ← FileTest.file? (draft.table "/Root 1 0 R")
    let all ← (file.linearizationProblems { number := 9, length := 0, hints := [], firstPage := 3, firstPageEnd := 0, firstIndex := 0, pages := 2
                                            mainTable := 0 }).toOption
    return all.contains "7.7.3.4: inheritance"
  inherits "" "/MediaBox[0 0 5 5]" == some false && inherits "/MediaBox[0 0 7 7]" "" == some true
    && inherits "/Rotate 90" "/MediaBox[0 0 5 5]" == some true && inherits "/Rotate 90" "/MediaBox[0 0 5 5]/Rotate 0" == some false

#guard pages_have_their_own_attributes

/-! ## Hint streams (annex F) -/

/-- A file that is being written, with the place where each object begins and where it ends. -/
structure Made where
  bytes : ByteArray := .empty
  places : List (Nat × Nat × Nat) := []
  /-- Where the first table begins, and the one at the end. -/
  tables : Nat × Nat := (0, 0)

def Made.add (made : Made) (more : ByteArray) : Made := { made with bytes := made.bytes ++ more }

def Made.object (made : Made) (number : Nat) (value : ByteArray) : Made :=
  let next := made.add (s!"{number} 0 obj\n".toUTF8 ++ value ++ "\nendobj\n".toUTF8)
  { next with places := made.places ++ [(number, made.bytes.size, next.bytes.size)] }

def Made.place (made : Made) (number : Nat) : Nat := ((made.places.lookup number).map (·.1)).getD 0
def Made.stop (made : Made) (number : Nat) : Nat := ((made.places.lookup number).map (·.2)).getD 0

/-- Numbers of so many bits one behind the other, the high ones first, and zeros up to the end of a byte (F.4.1). -/
def packed (all : List (Nat × Nat)) : List UInt8 :=
  let bits := all.flatMap fun (width, value) => (List.range width).map fun i => value.testBit (width - 1 - i)
  (List.range ((bits.length + 7) / 8)).map fun i =>
    ((List.range 8).foldl (fun byte k => 2 * byte + if (bits[8 * i + k]?).getD false then 1 else 0) 0).toUInt8

/-- An entry of a table for an object that begins there (7.5.4). -/
def entry (place : Nat) : String := s!"{FileTest.digits 10 place} 00000 n \n"

/-- A document of three pages in the order of annex F, whose second page comes first. That one has the objects 10 and 11. The first page has 1
and 2, the third 3, 4 and 5, and both use 6; behind them stands the tree of pages, 7. `known` is the same file as it was made before, since
places stand in front of what is there. The stream of hints has the last number (F.3.6). -/
def threePages (known : Made) : Made :=
  let (place, stop) := (known.place, known.stop)
  let hint := stop 12 - place 12
  -- The places in the tables are those of a file without them (F.4.1).
  let bare (at' : Nat) : Nat := if place 12 < at' then at' - hint else at'
  -- The pages in the order of the file: the first and the last object of each, and its content.
  let pages := [(10, 11, 11), (1, 2, 2), (3, 5, 4)]
  let least (all : List Nat) : Nat := all.foldl min (all.headD 0)
  let (lengths, offsets, contents) := (pages.map fun (first, last, _) => stop last - place first,
    pages.map fun (first, _, content) => place content - place first, pages.map fun (_, _, content) => stop content - place content)
  let column (width : Nat) (all : List Nat) : List UInt8 := packed (all.map (width, ·))
  let more (all : List Nat) : List UInt8 := column 8 (all.map (· - least all))
  -- Tables F.3 and F.4: 2, 2 and 3 objects; the last two pages use the third group, an eighth and three eighths behind the beginning.
  let ofPages := packed [(32, 2), (32, bare (place 10)), (16, 1), (32, least lengths), (16, 8), (32, least offsets), (16, 8),
    (32, least contents),
      (16, 8), (16, 1), (16, 2), (16, 4), (16, 8)]
    ++ column 1 [0, 0, 1] ++ more lengths ++ column 1 [0, 1, 1] ++ column 2 [2, 2] ++ column 4 [1, 3] ++ more offsets ++ more contents
  -- Tables F.5 and F.6: the two objects of the first page, and the one that is shared, which alone has a signature.
  let groups := [10, 11, 6].map fun number => stop number - place number
  let ofShared := packed [(32, 6), (32, bare (place 6)), (32, 2), (32, 3), (16, 1), (32, least groups), (16, 8)]
    ++ more groups ++ column 1 [0, 0, 1] ++ column 128 [7] ++ column 1 [0, 0, 0]
  let hints : ByteArray := ⟨(ofPages ++ ofShared).toArray⟩
  let number (n : Nat) : String := FileTest.digits 5 n
  let page (more contents : String) : ByteArray :=
    s!"<</Type/Page/Parent 7 0 R/MediaBox[0 0 9 9]/Resources<<{more}>>/Contents {contents}>>".toUTF8
  let content (n : Nat) : ByteArray := s!"<</Length {FileTest.digits 2 n}>>\nstream\n{String.ofList (List.replicate n 'n')}\nendstream".toUTF8
  let font := "/Font<</F 6 0 R>>"
  let made : Made := ({ bytes := "%PDF-1.4\n".toUTF8 } : Made).object 8
    (s!"<</Linearized 1/L {number known.bytes.size}/H[{number (place 12)} "
    ++ s!"{number hint}]/O 10/E {number (stop 11)}/N 3/P 1/T {number (known.tables.2 + 8)}>>").toUTF8
  let first := made.bytes.size
  let made := made.add (s!"xref\n8 5\n{String.join ([8, 9, 10, 11, 12].map fun n => entry (place n))}"
    ++ s!"trailer\n<</Size 13/Root 9 0 R/Prev {number known.tables.2}>>\nstartxref\n0\n%%EOF\n").toUTF8
  let made := (made.object 9 "<</Type/Catalog/Pages 7 0 R>>".toUTF8).object 12
    (s!"<</S {number ofPages.length}/Length {number hints.size}>>\nstream\n".toUTF8 ++ hints ++ "\nendstream".toUTF8)
  let made := (made.object 10 (page "" "11 0 R")).object 11 (content 10)
  let made := ((((made.object 1 (page font "2 0 R")).object 2 (content 20)).object 3 (page font "[4 0 R 5 0 R]")).object 4
    (content 30)).object
    5 (content 40)
  let made := (made.object 6 "<</BaseFont/Helvetica/Type/Font/Subtype/Type1>>".toUTF8).object 7
    "<</Type/Pages/Kids[1 0 R 10 0 R 3 0 R]/Count 3>>".toUTF8
  let last := made.bytes.size
  { made.add (s!"xref\n0 8\n0000000000 65535 f \n{String.join ([1, 2, 3, 4, 5, 6, 7].map fun n => entry (place n))}"
    ++ s!"trailer\n<</Size 8>>\nstartxref\n{number first}\n%%EOF\n").toUTF8 with tables := (first, last) }

/-- The file, whose places are known when it is made the second time: every number in it is as long as before. -/
def linearized : Made := threePages (threePages {})

/-- spec 070 FR1: whoever has the beginning of a file for a slow way knows which bytes each page needs (annexes F and G): all of its own
objects, those that it shares, and for each of them its entry in the table at the end, and no byte more. The first page comes by itself. And
after a change the tables count for all pages that have none of the changed objects (G.7). -/
def hint_tables_are_read : Bool :=
  let file := linearized.bytes
  let has (whole part : ByteArray) : Bool := (List.range (whole.size + 1 - part.size)).any fun i => whole.extract i (i + part.size) = part
  let needs (hints : Hints) (index : Nat) (objects : List Nat) : Bool :=
    let ranges := rangesFor hints index
    let parts := ranges.map fun (start, length) => file.extract start (start + length)
    objects.all (fun n => parts.any (has · (file.extract (linearized.place n) (linearized.stop n)))
      && parts.any (has · (entry (linearized.place n)).toUTF8))
      && (ranges.map (·.2)).sum == (objects.map fun n => linearized.stop n - linearized.place n + 20).sum
  match (File.read file).toOption, parameters? file, hints? file with
  | some read, some parameters, some hints =>
    read.faults.isEmpty && (read.linearizationProblems parameters).toOption == some [] && parameters.firstIndex == 1
      && rangesFor hints 1 == [(0, linearized.stop 11)] && needs hints 0 [1, 2, 6] && needs hints 2 [3, 4, 5, 6]
      && hints.pages.pages.map (·.shared) == [[], [(2, 1 / 8)], [(2, 3 / 8)]] && hints.shared.map (·.signature) == [none, none, some 7]
      && [[4], [2], [6], [11], [7]].map (unchanged hints) == [[0, 1], [1, 2], [1], [0, 2], [0, 1, 2]]
      -- One byte more, and the tables say nothing until somebody has looked (table F.1, `L`).
      && (parameters? (file.push 10)).isNone
  | _, _, _ => false

#guard hint_tables_are_read

/-- A document of one page for a slow way, whose objects stand there in this order: 1 is its tree of pages, and the others belong to the first group. `hint` is the
number of the stream of hints, which has nothing in it here. -/
def onePage (own : List (Nat × String)) (hint : Nat) (linearization : Nat := 2) : Option (List String) := do
  let draft := (own.foldl (init := ({} : Draft)) fun draft (number, value) => draft.object number value).object 1 "<</Count 1/Kids[3 0 R]/Type/Pages>>"
  let places := draft.places
  let first := (own.map (·.1)).mergeSort (· ≤ ·)
  let rows (numbers : List Nat) : String := String.join (numbers.map fun n => entry ((places.lookup n).getD 0))
  let main := draft.bytes.size
  let bytes := draft.bytes ++ s!"xref\n0 2\n0000000000 65535 f \n{rows [1]}trailer\n<</Size 2>>\nstartxref\n0\n%%EOF\n".toUTF8
  let start := bytes.size
  let bytes := bytes ++ (s!"xref\n{first.headD 0} {first.length}\n{rows first}trailer\n<</Root 4 0 R/Prev {main}/Size {first.length + 2}>>\n"
    ++ s!"startxref\n{start}\n%%EOF\n").toUTF8
  let file ← (File.read bytes).toOption
  (file.linearizationProblems { number := linearization, length := bytes.size, hints := [((places.lookup hint).getD 0, 10)], firstPage := 3
                                firstPageEnd := 0, firstIndex := 0, pages := 1, mainTable := main }).toOption

/-- spec 070 FR1: what annex F says of the two groups, of the streams of hints and of the first page, each with a file that breaks it. In the right one 2 has the
parameters, 3 is the page, 4 the catalog, 5 its content, 6 a font, and 7 the stream of hints. -/
def linearized_files_have_their_order : Bool :=
  let catalog := (4, "<</Pages 1 0 R/Type/Catalog>>")
  let page (content : Nat := 5) := (3, s!"<</MediaBox[0 0 9 9]/Contents {content} 0 R/Parent 1 0 R/Type/Page/Resources<</Font<</F 6 0 R>>>>>>")
  let (content, font, hints) := ((5, "<</Length 1>>stream\nq\nendstream"), (6, "<</BaseFont/Helvetica/Type/Font/Subtype/Type1>>"),
    (7, "<</Length 1>>stream\nh\nendstream"))
  let parameters := (2, "<</Linearized 1>>")
  onePage [parameters, catalog, hints, page, content, font] 7 == some []
    -- The content stands in front of its page (F.3.7).
    && onePage [parameters, catalog, hints, content, page, font] 7 == some ["F.3.7: page object"]
    -- An action that the document opens with can stand there (F.3.5), though the page has it too.
    && onePage [parameters, (4, "<</Pages 1 0 R/Type/Catalog/OpenAction 5 0 R>>"), hints, content, page, font] 7 == some []
    -- The stream of hints has a number in front of others, and something refers to it (F.3.6).
    && onePage [parameters, catalog, content, page, font, hints] 5 == some ["F.3.7: page object", "F.3.6: references", "F.3.6: numbers"]
    && onePage [parameters, (4, "<</Pages 1 0 R/Type/Catalog/Hints 7 0 R>>"), hints, page, content, font] 7 == some ["F.3.6: references"]
    -- There is no such stream in the first table, and no entry for the parameters (F.3.3).
    && onePage [parameters, catalog, page, content, font] 7 == some ["F.3.6: numbers"]
    -- The parameters have the number 9, which would put all others into the second group.
    && onePage [parameters, catalog, hints, page, content, font] 7 9 == some ["F.3.1: first group", "F.3.4: numbers", "F.3.3: entry"]

#guard linearized_files_have_their_order

/-- spec 070 FR1: where the entries are a stream, all of it is asked for once for the entries of any page (G.4, table F.1), and what stands behind the
parameters says that it is so. -/
def streams_of_entries_are_asked_for_whole : Bool :=
  let hasStreams (behind : String) : Option Bool :=
    let head := "%PDF-1.5\n1 0 obj\n<</Linearized 1/L 150/H [1 80]/O 4/E 100/N 1/T 110>>\nendobj\n" ++ behind
    (parameters? (head ++ String.ofList (List.replicate (150 - head.length) ' ')).toUTF8).map (·.hasStreams)
  let asked := (hints? linearized.bytes).map fun hints =>
    let parameters := { hints.parameters with hasStreams := true }
    (parameters, (rangesFor { hints with parameters } 0).filter fun (start, _) => parameters.mainTable ≤ start)
  hasStreams "xref\n" == some false && hasStreams "2 0 obj\n" == some true
    && asked.any (fun (parameters, ranges) => ranges == [(parameters.mainTable, parameters.length - parameters.mainTable)])

#guard streams_of_entries_are_asked_for_whole

/-- spec 070 FR1: negative `/H` hint offsets/lengths are rejected instead of clamping to `0` (table F.1). -/
def negative_linearized_hints_are_rejected : Bool :=
  let head := "%PDF-1.7\n1 0 obj\n<</Linearized 1/L 120/H [-1 80]/O 4/E 100/N 1/T 110>>\nendobj\n"
  let bad := (head ++ String.ofList (List.replicate (120 - head.length) ' ')).toUTF8
  let head4 := "%PDF-1.7\n1 0 obj\n<</Linearized 1/L 120/H [10 20 -1 40]/O 4/E 100/N 1/T 110>>\nendobj\n"
  let bad4 := (head4 ++ String.ofList (List.replicate (120 - head4.length) ' ')).toUTF8
  (parameters? bad).isNone && (parameters? bad4).isNone

#guard negative_linearized_hints_are_rejected

/-- spec 070 FR1: a range takes in all that lie in it or touch it, so no byte is asked for twice. -/
def merged_absorbs_nested_ranges : Bool :=
  merged [(0, 100), (10, 5), (50, 5)] == [(0, 100)]
    && merged [(0, 100), (10, 5), (50, 60)] == [(0, 110)]
    && merged [(0, 10), (10, 5), (15, 5)] == [(0, 20)]

#guard merged_absorbs_nested_ranges

end Pdf.LinearizedTest
