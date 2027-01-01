import Pdf.Document
import Pdf.FileSpecification
import Pdf.Gen.Data.Syntax
import Pdf.Gen.Linearized
import Pdf.Reach

/-!
# Files for a slow way (ISO 32000-2, annexes F and G)

A file can have its objects in such an order that its first page can be shown when only its beginning has come, and tables that say which
bytes any other page needs (F.1, 0x813c2e82; F.3.1: 0x620e91ee, 0x4812b640, 0x94071d4f). A reader that does not know this reads it like any
other file (0xacadae05).

Told to whoever writes such files: F.3.3, 0x9318b647; F.3.4: 0xa3dd934c, 0x0eed0431, 0xa7ce3021, 0x3afed52c, 0xb9bc0a6a, 0x280e1ea2; F.3.5:
0x6b74d2e7, 0x41e08389, 0xc4a43d18, 0x8b47173c, 0x1116c852, 0x80985020; F.3.6: 0x55574a18, 0xa31162d2, 0xe5f65a13, 0x2ebd7ea6, 0xfcd76c45,
0x41ec923c; F.3.7: 0x3a3889a8, 0xe3579b71, 0xe003ba8a, 0x1a3d6685, 0x8ac4d2a0, 0xbb6804c3, 0x764275f6, 0xf48a4c1f, 0x49cad958, 0xc2febaa4;
F.3.8: 0x52519dd2, 0x60523adc, 0x926b8a40, 0x62a32d8f, 0x17d033b1; F.3.9, 0xdb206d2c; F.3.10: 0x75acbf57, 0xffd64148, 0x850489e8,
0x7cc1640b, 0xb218281c, 0x27029716, 0x6af08135, 0x33f636ae, 0x66144e21, 0x837f1a28; F.3.11: 0x8f82b8a0, 0x5fa30be5; F.4.1, 0xdb21f309;
F.4.3: 0x322cb322, 0x82291d3c, 0x93c52566, 0x55ec2743, 0x73a0bf60, 0x938154c6, 0xa828e23e; F.4.5: 0xf675f6eb, 0x9a636d84, 0x574a16f5; F.4.6:
0x98a4026f, 0x16b0f46c; F.4.7: 0x8242ca00, 0xdd68c5f7; G.3, 0xb2cac751; tables F.4, F.7 and F.12: 0x3dbed93e, 0x0781fc95, 0x0d386f55,
0x5ef5cafa, 0xbd7264a1, 0xec57da33.
-/

namespace Pdf

namespace Linearized

/-- What the first object of such a file says (table F.1: 0x7b899a8a, 0x818b3721, 0x02a322ef, 0x113f767c, 0x8f561953, 0xa7e1e51c,
0x257d0e27; F.3.6, 0xba74b28d). -/
structure Parameters where
  /-- The number of its own object. -/
  number : Nat
  length : Nat
  /-- Where the streams with the tables are, the first and maybe one more: a place and a length with the words around the data. -/
  hints : List (Nat × Nat)
  /-- The object of the first page, where that page ends, and its index. -/
  firstPage : Nat
  firstPageEnd : Nat
  firstIndex : Nat
  pages : Nat
  /-- The place of the entry for the object 0 in the other table, or of its stream. -/
  mainTable : Nat
  /-- The file has streams in place of both tables (F.3.1, 0x24d86615), as what stands behind this object says. -/
  hasStreams : Bool := false
deriving Repr, DecidableEq, Inhabited

/-- Which bytes have the entries of some objects in the other table: 20 for each, one behind the other (0xd303496d). A stream of them can only be read as a whole,
and is the last part of the file (F.3.11; table F.1, 0x257d0e27), so all of it is asked for. -/
def Parameters.entries (parameters : Parameters) (number count : Nat) : Nat × Nat :=
  if parameters.hasStreams then (parameters.mainTable, parameters.length - parameters.mainTable)
  else (parameters.mainTable + 1 + 20 * number, 20 * count)

/-- The parameters of a file, whose dictionary is the first object and ends in its first 1024 bytes (F.3.2, 0xcd281807; F.3.3: 0x8243dd6b,
0x25d42dbb), or nothing for a file that is not in this order. That is so as well where bytes were put behind it and its length is another
one (table F.1, 0xd43870b9; G.2, 0x79ed12e1). -/
def parameters? (bytes : ByteArray) (size : Nat := bytes.size) : Option Parameters := do
  let head := bytes.extract 0 1024
  let from' ← (List.range head.size).find? fun i => head[i]?.any (fun c => 48 ≤ c && c ≤ 57)
      && (i = 0 || head[i - 1]?.any fun c => c = 10 || c = 13) && !(head[0]? = some 37 && i = 0)
  let (definition, next) ← (definitionAt head from').toOption
  let entries := definition.value.entries
  let natural (entry : Entry) : Option Nat := match entry.key with
    | .name key => match entries.lookup key with | some (.integer n) => if 0 ≤ n then some n.toNat else none | _ => none
    | _ => none
  guard ((entries.lookup "Linearized").isSome && natural Gen.Linearization.L = some size)
  let hints ← match entries.lookup "H" with
    | some (.array [.integer a, .integer b]) =>
      if 0 ≤ a && 0 ≤ b then some [(a.toNat, b.toNat)] else none
    | some (.array [.integer a, .integer b, .integer c, .integer d]) =>
      if 0 ≤ a && 0 ≤ b && 0 ≤ c && 0 ≤ d then some [(a.toNat, b.toNat), (c.toNat, d.toNat)] else none
    | _ => none
  return { number := definition.number, length := size, hints, firstPage := ← natural Gen.Linearization.O
           firstPageEnd := ← natural Gen.Linearization.E, firstIndex := (natural Gen.Linearization.P).getD 0
           pages := ← natural Gen.Linearization.N
           mainTable := ← natural Gen.Linearization.T, hasStreams := !isAt head (skip head head.size next) "xref" }

/-! ## Tables of bits (F.4.1) -/

/-- So many bits from a place on as a number, the high ones first (0x31cc3937), or nothing where the data end. -/
def bitsAt? (data : ByteArray) (place count : Nat) : Option Nat :=
  if place + count ≤ 8 * data.size then
    some ((List.range count).foldl (fun n i => 2 * n + if (data[(place + i) / 8]?.getD 0).toNat.testBit (7 - (place + i) % 8) then 1
      else 0) 0) else none

/-- The items of a header one behind the other, whose sizes the tables say, and where they end. -/
def headerAt? (data : ByteArray) : (items : List HintItem) → (place : Nat) → Option (List Nat × Nat)
  | [], place => some ([], place)
  | item :: rest, place => match item.size with
    | .bits n => do
      let value ← bitsAt? data place n
      let (others, place) ← headerAt? data rest (place + n)
      return (value :: others, place)
    | .item .. => none

/-- One item for each of several things: as many bits for each as an item of the header says (F.4.2, 0xad3e18ae). -/
def columnAt? (data : ByteArray) (width place : Nat) : (count : Nat) → Option (List Nat × Nat)
  | 0 => some ([], place)
  | count + 1 => do
    let (before, place) ← columnAt? data width place count
    return (before ++ [← bitsAt? data place width], place + width)

/-- Several rows, each with as many items as it says. -/
def rowsAt? (data : ByteArray) (width : Nat) : (counts : List Nat) → (place : Nat) → Option (List (List Nat) × Nat)
  | [], place => some ([], place)
  | count :: rest, place => do
    let (row, place) ← columnAt? data width place count
    let (rows, place) ← rowsAt? data width rest place
    return (row :: rows, place)

/-- The next item of a column begins where the one before has ended, and each table on a byte (0xc83d1d30). -/
def byteAfter (place : Nat) : Nat := (place + 7) / 8 * 8

/-- How many bits an item has: as many as it says, or as many as an item of a header has said, by the number of that header's table. -/
def widthOf (items : List HintItem) (headers : List (String × List Nat)) (number : Nat) : Nat :=
  match (items.find? fun (item : HintItem) => item.number == number).map HintItem.size with
  | some (HintSize.bits n) => n
  | some (HintSize.item table n) => (((headers.lookup table).getD [])[n - 1]?).getD 0
  | none => 0

/-! ## Pages (F.4.2) -/

/-- What a page needs (table F.4). -/
structure PageHint where
  objects : Nat
  /-- In bytes, with all of its own objects. -/
  length : Nat
  /-- The groups of shared objects, and where in the content each is first used, as a part of it (table F.3: 0x2e45a764, 0xde96a371; table
  F.4: 0x658c85b7, 0x313973de, 0x1f6af7fd, 0x10e4193d). -/
  shared : List (Nat × Rat)
  /-- Where its content begins behind its beginning, and how long it is, with the words around it (0xdd46db16). -/
  content : Nat
  contentLength : Nat
deriving Repr, DecidableEq, Inhabited

structure PageTable where
  /-- What stands before the pages, because other tables have sizes from there. -/
  header : List Nat
  /-- Where the object of the first page is. -/
  first : Nat
  /-- In the order of the pages, the first page of the file first. -/
  pages : List PageHint
deriving Repr, DecidableEq, Inhabited

/-- The first table of all (F.3.6, 0x9739d744; F.4.2: 0xfb804c79, 0xbb8e5660; tables F.3 and F.4: 0x83afbd40, 0xc197cc71, 0x5f10a8e3,
0x7a45fc55, 0x1df0bfd6, 0x6096817a): a header, and then each item for all pages, whose numbers are what is more than the least one. -/
def pageTable? (data : ByteArray) (count : Nat) (place : Nat := 0) : Option PageTable := do
  let (header, place) ← headerAt? data Gen.pageOffsetHeader place
  let least (number : Nat) : Nat := (header[number - 1]?).getD 0
  let width := widthOf Gen.pageOffsetEntry [("F.3", header)]
  let (objects, place) ← columnAt? data (width 1) place count
  let (lengths, place) ← columnAt? data (width 2) (byteAfter place) count
  let (uses, place) ← columnAt? data (width 3) (byteAfter place) count
  let (shared, place) ← rowsAt? data (width 4) uses (byteAfter place)
  let (parts, place) ← rowsAt? data (width 5) uses (byteAfter place)
  let (contents, place) ← columnAt? data (width 6) (byteAfter place) count
  let (contentLengths, _) ← columnAt? data (width 7) (byteAfter place) count
  let whole : Rat := (least 13 : Rat)
  return { header, first := least 2, pages := (List.range count).map fun i => {
    objects := least 1 + (objects[i]?).getD 0, length := least 4 + (lengths[i]?).getD 0, content := least 6 + (contents[i]?).getD 0
    contentLength := least 8 + (contentLengths[i]?).getD 0
    shared := ((shared[i]?).getD []).zip (((parts[i]?).getD []).map fun (n : Nat) => if whole = 0 then (0 : Rat) else (n : Rat) / whole) } }

/-- The number of the first object of each page (table F.4: 0x02a7fbb3, 0xba7664b7, 0xea4e3e3d): that of the first page is in the
parameters, and the others are counted from 1. -/
def firstObjects (table : PageTable) (firstPage : Nat) : List Nat := match table.pages with
  | [] => []
  | _ :: rest => firstPage :: (rest.foldl (init := (1, ([] : List Nat))) fun (next, all) page =>
    (next + page.objects, next :: all)).2.reverse

/-- Where a place of a table is in the file: the tables were made without the stream that they are in (F.4.1: 0x4c7e5d46, 0x4293b915; table
F.4, 0x13386d89). -/
def inFile (parameters : Parameters) (place : Nat) : Nat := match parameters.hints with
  | (start, length) :: _ => if start ≤ place then place + length else place
  | [] => place

/-- Where each page is, as a place and a length (table F.4, 0xddc2524a). The pages behind the first are one behind the other in the order of
the document, and the first of the file is not among them (F.3.8: 0xdda8adf3, 0x1a9dc022). -/
def pagePlaces (parameters : Parameters) (table : PageTable) : List (Nat × Nat) := match table.pages with
  | [] => []
  | first :: rest =>
    let behind := parameters.firstPageEnd - (match parameters.hints with
      | (start, length) :: _ => if start < parameters.firstPageEnd then length else 0
      | [] => 0)
    let others := (rest.foldl (init := (behind, ([] : List (Nat × Nat)))) fun (next, all) page =>
      (next + page.length, (inFile parameters next, page.length) :: all)).2.reverse
    (inFile parameters table.first, first.length) :: others

/-- The entry of a page of the document in the tables. -/
def placeOf (parameters : Parameters) (index : Nat) : Nat := if index = parameters.firstIndex then 0
  else if index < parameters.firstIndex then index + 1 else index

/-! ## Shared objects (F.4.3) -/

/-- Objects one behind the other of which only the first is used from outside (table F.6). An object in a stream of objects has the place of
that stream (F.3.1, 0x51fc2b5f). -/
structure Group where
  /-- The number of the first object, where it is, and how long all of them are. -/
  number : Nat
  place : Nat
  objects : Nat
  length : Nat
  /-- An MD5 sum (0xff417361). -/
  signature : Option Nat
deriving Repr, DecidableEq, Inhabited

/-- The table of shared objects (F.4.3: 0x47dce8cc, 0x414a992e, 0x39c0bd72, 0x88c4ad60, 0x81563756; tables F.5 and F.6: 0x72ad214d,
0x6ca1feda): first the groups of the first page, which begin with that page itself, and then the others. -/
def sharedTable? (data : ByteArray) (place : Nat) (parameters : Parameters) (pages : PageTable) : Option (List Group) := do
  let (header, place) ← headerAt? data Gen.sharedObjectHeader place
  let item (number : Nat) : Nat := (header[number - 1]?).getD 0
  let (count, width) := (item 4, widthOf Gen.sharedObjectEntry [("F.5", header)])
  let (lengths, place) ← columnAt? data (width 1) place count
  let (flags, place) ← columnAt? data (width 2) (byteAfter place) count
  let (signatures, place) ← rowsAt? data (width 3) flags (byteAfter place)
  let (others, _) ← columnAt? data (width 4) (byteAfter place) count
  let all := (List.range count).map fun i => (item 6 + (lengths[i]?).getD 0, 1 + (others[i]?).getD 0, ((signatures[i]?).getD []).head?)
  let place' (number place : Nat) (all : List (Nat × Nat × Option Nat)) : List Group :=
    (all.foldl (init := (number, place, ([] : List Group))) fun (number, place, found) (length, objects, signature) =>
      (number + objects, place + length, { number, place := inFile parameters place, objects, length, signature } :: found)).2.2.reverse
  return place' parameters.firstPage pages.first (all.take (item 3)) ++ place' (item 1) (item 2) (all.drop (item 3))

/-! ## The other tables (F.4.4 to F.4.7) -/

/-- The small picture of a page: its objects from a number on, and where they are (table F.8). -/
structure ThumbnailHint where
  page : Nat
  number : Nat
  place : Nat
  objects : Nat
  length : Nat
deriving Repr, DecidableEq, Inhabited

/-- The small pictures in the order of the document (F.4.4: 0x1eb03f45, 0x47113fd6), and what they share: a number, a place, how many, and
how long. -/
def thumbnailTable? (data : ByteArray) (place : Nat) (parameters : Parameters) : Option (List ThumbnailHint × Nat × Nat × Nat × Nat) := do
  let (header, place) ← headerAt? data Gen.thumbnailHeader place
  let item (number : Nat) : Nat := (header[number - 1]?).getD 0
  let (count, width) := (item 3, widthOf Gen.thumbnailEntry [("F.7", header)])
  let (missing, place) ← columnAt? data (width 1) place count
  let (objects, place) ← columnAt? data (width 2) (byteAfter place) count
  let (lengths, _) ← columnAt? data (width 3) (byteAfter place) count
  let all := ((missing.zip objects).zip lengths).foldl (init := (0, item 1, item 2, ([] : List ThumbnailHint)))
      fun (page, number, place, found) ((missing, more), longer) =>
    let (page, objects, length) := (page + missing, item 7 + more, item 5 + longer)
    (page + 1, number + objects, place + length, { page, number, place := inFile parameters place, objects, length } :: found)
  return (all.2.2.2.reverse, item 9, inFile parameters (item 10), item 11, item 12)

/-- A group of objects of the document as a whole (F.4.5, 0xe1662362; tables F.9 and F.10): a number, a place, how many, how long, and the
shared ones that they use (F.4.6, 0x21992b58; 0x94c7afc2). -/
structure GenericHint where
  number : Nat
  place : Nat
  objects : Nat
  length : Nat
  shared : List Nat := []
deriving Repr, DecidableEq, Inhabited

def genericTable? (data : ByteArray) (place : Nat) (parameters : Parameters) (pages : PageTable) (isExtended : Bool) : Option GenericHint :=
  do
  let items := if isExtended then Gen.extendedGenericHints.filter (!·.isRepeated) else Gen.genericHints
  let (header, place) ← headerAt? data items place
  let item (number : Nat) : Nat := (header[number - 1]?).getD 0
  -- Its item 6 says a width as well, which should be the same (`docs/open-points.md`).
  let (shared, _) ← if isExtended then columnAt? data (widthOf Gen.extendedGenericHints [("F.3", pages.header)] 7) place (item 5)
    else some ([], place)
  return { number := item 1, place := inFile parameters (item 2), objects := item 3, length := item 4, shared }

/-- The files that a document carries (F.4.7: 0x280202f4, 0xe3ed7ed4, 0x64ebafff, 0x0dcd3af8; tables F.11 and F.12, 0x3b1465c9): of each the
number of its stream, and its group. -/
def embeddedTable? (data : ByteArray) (place : Nat) (parameters : Parameters) (pages : PageTable) : Option (List (Nat × GenericHint)) := do
  let (header, place) ← headerAt? data Gen.embeddedFileHeader place
  let item (number : Nat) : Nat := (header[number - 1]?).getD 0
  let (count, width) := (item 3, widthOf Gen.embeddedFileEntry [("F.11", header), ("F.3", pages.header)])
  let (streams, place) ← columnAt? data (width 1) place count
  let (objects, place) ← columnAt? data (width 2) (byteAfter place) count
  let (lengths, place) ← columnAt? data (width 3) (byteAfter place) count
  let (uses, place) ← columnAt? data (width 4) (byteAfter place) count
  let (shared, _) ← rowsAt? data (width 5) uses (byteAfter place)
  let all := (List.range count).foldl (init := (item 1, item 2, ([] : List (Nat × GenericHint)))) fun (number, place, found) i =>
    let (own, length) := ((objects[i]?).getD 0, (lengths[i]?).getD 0)
    (number + own, place + length, ((streams[i]?).getD 0, { number, place := inFile parameters place, objects := own, length
                                                            shared := (shared[i]?).getD [] }) :: found)
  return all.2.2.reverse

/-- All tables of a file (F.4.1: 0x24f543ab, 0xb8c972fa, 0xe894712f; F.3.6: 0xdcf61839, 0x6b25fbe8, 0xd1706539, 0x841a0d01, 0x2720d105,
0x1c6d2f54, 0x1123838f; table F.2). -/
structure Hints where
  parameters : Parameters
  pages : PageTable
  shared : List Group
  thumbnails : Option (List ThumbnailHint × Nat × Nat × Nat × Nat)
  /-- By the names of table F.2: `O` outline, `A` articles, `E` destinations, `V` form, `I` information, `C` structure, `L` labels of pages,
  `R` renditions. -/
  others : List (String × GenericHint)
  files : List (Nat × GenericHint)
deriving Repr, Inhabited

/-- Read the tables, when the streams that have them are there: from the bytes of the whole file or of its beginning. 6.3.2.1,
0x9d205750. What can't be read is as good as not there, for a file is shown without them, too. -/
def hints? (bytes : ByteArray) (size : Nat := bytes.size) (limits : Limits := {}) : Option Hints := do
  let parameters ← parameters? bytes size
  let streams ← parameters.hints.mapM fun (place, _) => do
    let (definition, _) ← (definitionAt bytes place limits).toOption
    let entries := definition.value.entries
    let start ← definition.data
    let length ← match entries.lookup "Length" with
      | some (.integer n) => if 0 ≤ n then some n.toNat else none
      -- Its length stands behind it as an object of its own (table F.1, 0x113f767c), and then the data end at `endstream`.
      | some (.reference ..) => (find? bytes "endstream" (bytes.size - start) start).map (· - start)
      | _ => none
    let place : Place := { version := ⟨1, 2⟩ }
    return (entries, ← (decoded place entries (bytes.extract start (start + length)) limits).toOption)
  let data := streams.foldl (fun all (_, data) => all ++ data) ByteArray.empty
  let entries := (streams.head?.map (·.1)).getD []
  let place (key : String) : Option Nat := match entries.lookup key with
    | some (Object.integer n) => if 0 ≤ n then some (8 * n.toNat) else none
    | _ => none
  let pages ← pageTable? data parameters.pages
  let generic (isExtended : Bool) (key : String) : Option (String × GenericHint) :=
    ((place key).bind fun place => genericTable? data place parameters pages isExtended).map (key, ·)
  return { parameters, pages, shared := ← sharedTable? data (← place "S") parameters pages
           thumbnails := (place "T").bind fun place => thumbnailTable? data place parameters
           others := ["O", "A", "E", "I", "L"].filterMap (generic false) ++ ["V", "C", "R"].filterMap (generic true)
           files := ((place "B").bind fun place => embeddedTable? data place parameters pages).getD [] }

/-! ## What to ask for (annex G) -/

/-- Absorb a range into a sorted, non-overlapping tail of ranges, continuing while ranges touch or overlap. -/
def absorb (start length : Nat) : List (Nat × Nat) → List (Nat × Nat)
  | [] => [(start, length)]
  | (next, more) :: others =>
    if next ≤ start + length then absorb start (max (start + length) (next + more) - start) others
    else (start, length) :: (next, more) :: others

/-- Ranges of bytes, each once, with those together that touch. -/
def merged (ranges : List (Nat × Nat)) : List (Nat × Nat) :=
  ((ranges.filter (·.2 != 0)).mergeSort fun a b => a.1 ≤ b.1).foldr (init := []) fun (start, length) rest =>
    absorb start length rest

/-- spec 070 FR1: ranges of bytes that touch are asked for as one. -/
def ranges_together : Bool := merged [(50, 10), (0, 20), (20, 5), (22, 1)] == [(0, 25), (50, 10)]

#guard ranges_together

/-- All that a page needs (G.4, 0x89eb6e57), as ranges of bytes for one request: its own objects, the entries of the other table for these,
the shared ones that it uses, and the entries for those. The first page has nothing to ask for, since it comes by itself (G.2, 0x5286a5a2). -/
def rangesFor (hints : Hints) (index : Nat) : List (Nat × Nat) :=
  let parameters := hints.parameters
  let place := placeOf parameters index
  if place = 0 then [(0, parameters.firstPageEnd)]
  else
    let entries := parameters.entries
    let own := (pagePlaces parameters hints.pages)[place]?
    let page := hints.pages.pages[place]?
    let first := (firstObjects hints.pages parameters.firstPage)[place]?
    let shared := ((page.map (·.shared)).getD []).filterMap fun (group, _) => hints.shared[group]?
    let ofShared := shared.flatMap fun group => if group.place + group.length ≤ parameters.firstPageEnd then []
      else [(group.place, group.length), entries group.number group.objects]
    merged (own.toList ++ (match first, page with | some number, some page => [entries number page.objects] | _, _ => []) ++ ofShared)

/-- What of a page can be shown when only some has come (G.5: 0x950caacf, 0xdaa10572, 0x71fa21c8; F.3.7: 0xa9d3e63c, 0x5e72d6cf): links at
once, then the content without images and with other fonts, then annotations, images, and at last the text in its own fonts. Each step is
painted elsewhere and then shown. -/
inductive Step where
  | links
  | contents
  | annotations
  | images
  | fonts
deriving Repr, DecidableEq

def steps (hasContents hasImages hasFonts : Bool) : List Step :=
  .links :: if !hasContents then [] else [.contents, .annotations] ++ (if hasImages then [.images] else []) ++ if hasFonts then [.fonts]
    else []

/-- Whether the tables still count when a file is longer than it says (G.7, 0x65b7fc97): for all pages that none of the changed objects is
in, or is shared by. `none` stands for an update that changes the document as a whole. -/
def unchanged (hints : Hints) (changed : List Nat) : List Nat :=
  let parameters := hints.parameters
  let isIn (number count : Nat) : Bool := changed.any fun object => number ≤ object && object < number + count
  let firsts := firstObjects hints.pages parameters.firstPage
  (List.range parameters.pages).filter fun index =>
    let place := placeOf parameters index
    match hints.pages.pages[place]?, firsts[place]? with
    | some page, some first => !isIn first page.objects && page.shared.all fun (group, _) => (hints.shared[group]?).all
        fun group => !isIn group.number group.objects
    | _, _ => false

end Linearized

/-! ## Whether a file is in this order (F.3) -/

/-- What the page object of the first page leads to, and with it the catalog: all that belongs to the first group beside what is needed to open the document
(F.3.1, 0xf4bf566c; F.3.7, 0x6cb029eb). Nodes of the tree of pages, other pages and the parts of the document are none of it, nor what they lead to. -/
def File.firstGroup (file : File) (firstPage : Page) : List Nat :=
  let place := file.place
  let isElsewhere (entries : Dictionary) : Bool := match (place.find? entries "Type").map place.follow with
    | some (.name type) => ["Pages", "Page", "DPart", "DPartRoot", "Catalog"].contains type
    | _ => false
  let own := firstPage.entries.filterMap fun (key, object) => if key == "Parent" then none else some ((), object)
  let found := (place.visit (fun _ entries _ => if isElsewhere entries then none else some ()) own).filterMap fun (_, object) =>
    if isElsewhere (place.follow object).entries then none else (place.identifier? object).map (·.1)
  let root := match file.trailer.lookup "Root" with | some (.reference number _) => [number] | _ => []
  (root ++ [firstPage.identifier.1] ++ found).eraseDups

/-- What is wrong with a file that says that it is linearized: its groups of objects (F.3.1: 0xf4bf566c, 0x2eab9162, 0xdde70b13, 0x239bf9fe,
0xdc4ac503, 0x30ca4cca), its two tables (F.3.4: 0x654b0e59, 0x677e867c, 0x79a58cd2, 0x6185e17f; F.3.11: 0xdaebab86, 0xad22d4dc, 0xd2e72d08,
0xebcd9e81), references to the parameters and to the tables of hints, and their entries (F.3.3, 0xd502fefa; F.3.6: 0x1c690f8c, 0x71174627, 0x1b0f336f), its
first page (F.3.7: 0xcb0ecdf6, 0x95ab7a06, 0x9c80321f), pages that have something from a node above them (7.7.3.4, 0x7d744caf), and what may
be in no object stream (F.3.1: 0x479ddf69, 0x10427be3): the parameters, the catalog and the pages.

The streams of hints have the last numbers of all. The first page begins with its page object: no other object that is in the first table and that the
catalog and the document don't need stands between what comes before this part and that one. -/
def File.linearizationProblems (file : File) (parameters : Linearized.Parameters) : Except Fault (List String) := do
  let numbers := file.objects.toList.map (·.1)
  let first := file.sections.head?
  let main := file.sections[1]?
  let isMain (number : Nat) : Bool := number < parameters.number
  let pages ← file.pages
  let firstPage := pages.find? fun page => page.identifier = (parameters.firstPage, 0)
  let say (name : String) (isWrong : Bool) : List String := if isWrong then [name] else []
  let isAlone (number : Nat) : Bool := number = parameters.number || pages.any (·.identifier.1 = number)
    || (match file.trailer.lookup "Root" with | some (.reference root _) => number = root | _ => false)
  let inFirst : List (Nat × Location) := (first.map (·.locations.toList)).getD []
  let placeOf (number : Nat) : Option Nat := match inFirst.lookup number with | some (.inFile place _) => some place | _ => none
  -- The streams of hints, by where they begin.
  let hints := inFirst.filter fun (_, location) => match location with
    | .inFile place _ => parameters.hints.any (·.1 = place)
    | _ => false
  let group := (firstPage.map file.firstGroup).getD []
  -- What is painted or used on the first page, and stands in front of its page object though it is none of what opens the document.
  let opens : List Nat := ["ViewerPreferences", "PageMode", "Threads", "OpenAction", "AcroForm"].flatMap fun key =>
    ((file.catalog.lookup key).bind Object.reference?).toList.map (·.1)
  let isBefore := match placeOf parameters.firstPage with
    | none => false
    | some start => group.any fun number => !isAlone number && !opens.contains number && (placeOf number).any (· < start)
  return say "F.3.1: generations" (numbers.any (·.2 != 0))
    ++ say "F.3.1: sections" (file.sections.length != 2)
    ++ say "F.3.1: first group" (group.any isMain)
    ++ say "F.3.1: object streams" ((locations file.sections).toList.any fun (number, location) =>
      match location with | .inStream .. => isAlone number | _ => false)
    ++ say "F.3.4: numbers" ((first.map fun one => one.locations.keys.any isMain).getD true)
    ++ say "F.3.11: numbers" ((main.map fun one => one.locations.keys.any (!isMain ·) || !one.locations.contains 0).getD true)
    ++ say "F.3.4: Size" ((first.bind fun one => one.trailer.lookup "Size") != (main.map fun one =>
      .integer (one.locations.size + (first.map (·.locations.size)).getD 0)))
    ++ say "F.3.7: first page" (firstPage.isNone || firstPage.any fun page => (page.entries.lookup "Resources").isNone
        || (page.entries.lookup "MediaBox").isNone)
    ++ say "7.7.3.4: inheritance" (pages.any (·.inheritsSomething file))
    ++ say "F.3.7: index" (pages.findIdx? (·.identifier = (parameters.firstPage, 0)) != some parameters.firstIndex)
    ++ say "F.3.7: page object" isBefore
    ++ say "F.3.3: references" (file.objects.toList.any fun (_, object) =>
      (referencesIn [object]).contains (parameters.number, 0))
    ++ say "F.3.3: entry" (!(placeOf parameters.number).isSome)
    ++ say "F.3.6: references" (file.objects.toList.any fun (_, object) => (referencesIn [object]).any fun (number, _) => (hints.lookup number).isSome)
    ++ say "F.3.6: numbers" (hints.length != parameters.hints.length
      || inFirst.any fun (number, _) => (hints.lookup number).isNone && hints.any fun (hint, _) => hint < number)
where
  /-- All references in some objects. -/
  referencesIn (waiting : List Object) : List (Nat × Nat) := match waiting with
    | [] => []
    | object :: rest => object.reference?.toList ++ referencesIn (object.parts ++ rest)
  termination_by Object.sizeOfItems waiting
  decreasing_by rw [Object.sizeOfItems_append, Object.sizeOfItems, Object.size_of_parts object]; omega

end Pdf
