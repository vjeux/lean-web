import Compression.Crc32
import Pdf.Run.Collections
import Pdf.Run.Document
import Pdf.Run.Events
import Pdf.Run.Jpx
import Pdf.Run.Streams
import Pdf.Run.Tables
import Pdf.Run.VerifierTest

/-!
# The program of the suites

`lean-web-pdf` answers a line of JSON for a line of JSON: `{"file": "<path>"}` asks what is read of a file, and how many of its streams can
be decoded. `"password"` has a password for it. `{"page": …}` shows a page (`Pdf.Run.Page`), `{"document": …}` says what a viewer has beside
the pages (`Pdf.Run.Document`), and `{"entry": …}` what the tables of entries say (`Pdf.Run.Tables`). `{"jbig2": …}` and `{"jpx": …}` are
for the suites and the comparisons of these filters (`Pdf.Run.Streams`, `Pdf.Run.Jpx`), and `{"collections": …}` is for the codes of Chinese,
Japanese and Korean (`Pdf.Run.Collections`). `{"print": …}` makes a page for a device that is no screen (`Pdf.Run.Print`), `{"bytes": …}` is
about how a file lies in its bytes, `{"write": …}` writes it again, `{"send": …}` says what a form of it sends, and `{"data": …}` reads the
data of a form (`Pdf.Run.Written`). `{"after": …}` shows the page that is seen when somebody has done something to the document, and
`{"fields": …}` has the values of its fields then, and `{"submits": …}` what of a form is sent by the last thing (`Pdf.Run.Events`).
`{"held": "<name>"}` says whether a test holds that takes Lean's interpreter too long (`Pdf.Run.VerifierTest`).
-/

namespace Pdf.Run

open Protocol (Json)

/-! ## Objects as `pdf/files` compares them

One object is written in one way, whichever its file has, and the checksum of these bytes stands for it. -/

/-- A name or a key as text: its bytes are UTF-8, or else characters by their numbers. -/
def nameText (name : String) : String := (String.fromUTF8? ⟨(name.toList.map (·.toNat.toUInt8)).toArray⟩).getD name

mutual

def shown : Object → String
  | .null => "null "
  | .boolean value => s!"{value} "
  | .integer n => s!"{n} "
  | .real x => decimal x ++ " "
  | .string bytes => "(" ++ String.join (bytes.toList.map fun c => (text (Write.twoHexadecimal c)).toLower) ++ ") "
  | .name name => s!"/{nameText name} "
  | .reference number _ => s!"{number} R "
  | .array items => "[ " ++ shownItems items ++ "] "
  | .dictionary entries | .stream entries _ =>
    "<< " ++ String.join (((shownEntries entries).mergeSort fun a b => a.1 ≤ b.1).map fun (key, value) => s!"/{key} {value}") ++ ">> "

def shownItems : List Object → String
  | [] => ""
  | item :: rest => shown item ++ shownItems rest

def shownEntries : Dictionary → List (String × String)
  | [] => []
  | (key, value) :: rest => (nameText key, shown value) :: shownEntries rest

end

def sum (bytes : ByteArray) : Nat := (Compression.Crc32.of bytes).toNat

/-- The filters of pictures (table 6), which `pdf-text` doesn't read. -/
def isOfPictures (filter : String) : Bool := ["CCITTFaxDecode", "JBIG2Decode", "DCTDecode", "JPXDecode"].contains filter

/-- The number of an object, and why its data cannot be decoded, if it is a stream. How many bytes these are in the file is not in it. What
is compared of a picture are the data in front of its filter, and that this one can be undone is said beside it. -/
def numberOf (place : Place) (object : Object) : Nat × Option String :=
  match object with
  | .stream entries data =>
    let object := .dictionary (entries.filter (·.1 != "Length"))
    let unpacked : Except Stop (ByteArray × List (String × Dictionary)) := do
      let filters ← Filter.ofStream place entries
      let (plain, left) := filters.span (!isOfPictures ·.1)
      return (← Filter.undoAll place {} plain data, left)
    match unpacked with
    | .ok (data, left) =>
      let why := match Filter.undoAll place {} left data with
        | .ok _ => none
        | .error stop => some (nameOf stop)
      (sum (shown object ++ s!"stream {sum data} {" ".intercalate (left.map (·.1))}").toUTF8, why)
    | .error stop => (sum (shown object ++ "stream").toUTF8, some (nameOf stop))
  | object => (sum (shown object).toUTF8, none)

/-! ## Answers -/

/-- Whose password has opened a file that is encrypted. -/
def access (file : File) : List (String × Json) :=
  match file.security with
  | some security =>
    let who := (security.opened.map fun (who, _) => ((toString (repr who)).splitOn ".").getLastD "").getD "nobody"
    let all : List Handler.Operation := [.print, .printFaithfully, .modify, .copy, .annotate, .fillForms, .assemble]
    [("revision", .num security.handler.revision), ("opened", .str who), ("permits", words ((all.filter security.permits).map wordOf))]
  | none => []

/-- What the trees of a file have wrong, each kind of it once: `pages`, and the names of the catalog's name dictionary. -/
def treeProblems (file : File) : List String :=
  let said {α : Type} (name : String) (found : Except Fault (List (α × TreeProblem))) : List String :=
    match found with
    | .ok problems => (problems.map fun (_, problem) => s!"{name}: {(toString (repr problem)).replace "Pdf." ""}").eraseDups
    | .error fault => [s!"{name}: {nameOf fault.wrong}"]
  let names := ((file.catalog.lookup "Names").map fun names => (file.place.follow names).entries).getD []
  let trees := Gen.NameDictionary.entries.flatMap (·.key.names)
  said "pages" (file.place.pageProblems ((file.catalog.lookup "Pages").getD .null)) ++ trees.flatMap fun name =>
    match file.place.find? names name with
    | some root => said name (file.place.treeProblems .names root)
    | none => []

/-- What is read of a file: the version, how many sections, objects and streams it has, and each thing that is wrong. -/
def counts (file : File) : Json :=
  let place := file.place
  let streams := file.objects.toList.filterMap fun ((number, _), object) =>
    match object with
    | .stream entries data => some (number, entries, data)
    | _ => none
  let ends := streams.map fun (number, entries, data) =>
    match decoded place entries data with
    | .ok data => (number, data.size, none)
    | .error stop => (number, 0, some (nameOf stop))
  let version := s!"{place.version.major}.{place.version.minor}"
  .obj <| [("version", .str version), ("sections", .num file.sections.length)] ++ access file ++ [
    ("objects", .num file.objects.size), ("streams", .num streams.length),
    ("pages", match file.pages with | .ok pages => .num pages.length | .error fault => .str (nameOf fault.wrong)),
    ("trees", .arr ((treeProblems file).map .str)),
    ("decoded", .num (ends.foldl (fun sum (_, size, _) => sum + size) 0)),
    ("faults", .arr (file.faults.map fun fault => .str s!"{fault.place}: {nameOf fault.wrong}")),
    ("undecoded", .arr (ends.filterMap fun (number, _, why) => why.map fun why => .str s!"{number}: {why}"))]

/-- What a page has, its own or from above: the number of its object, how far it is turned, in quarters, and the part of it that is
shown. -/
def pageOf (file : File) (page : Page) : Json :=
  let quarters : Json := match page.get file Gen.Page.Rotate with
    | some (.integer degrees) => .num (degrees % 360 / 90)
    | _ => .null
  let bounds : Json := match (page.get file Gen.Page.CropBox).bind file.place.rectangle? with
    | some ⟨left, bottom, right, top⟩ => .str (" ".intercalate ([left, bottom, right, top].map decimal))
    | none => .null
  .arr [.num page.identifier.1, quarters, bounds]

/-- Every object of a file, each with its number, and its pages, for `pdf/files`. What is wrong is there without its place. -/
def objectsOf (file : File) : Json :=
  let place := file.place
  let all := file.objects.toList.map fun ((number, _), object) => (number, numberOf place object)
  .obj <| access file ++ [("faults", .arr (file.faults.map fun fault => .str (nameOf fault.wrong))),
    ("undecoded", .arr (all.filterMap fun (_, _, why) => why.map .str)),
    ("objects", .arr (all.map fun (number, own, _) => .arr [.num number, .num own])),
    ("pages", match file.pages with | .ok pages => .arr (pages.map (pageOf file)) | .error fault => .str (nameOf fault.wrong))]

/-- Whether the test with a name holds, of those that take Lean's interpreter too long, or `true` for the names of all of them. -/
def held : Json → Except String Json
  | .str name => match VerifierTest.all.lookup name with
    | some holds => return .obj [("holds", .bool (holds ()))]
    | none => throw s!"no test has the name `{name}`"
  | _ => return .obj [("names", words (VerifierTest.all.map (·.1)))]

def answer (request : Json) : Except String (IO Json) := do
  if let some own := request.field? "held" then return pure (← held own)
  if let some own := request.field? "jbig2" then return pure (← Streams.answer own)
  if let some own := request.field? "jpx" then return ← Jpx.answer own
  if let some own := request.field? "entry" then return pure (← Tables.answer own)
  if let some own := request.field? "collections" then return pure (← Coded.answer own)
  if let some own := request.field? "page" then return ← Pages.answer own
  if let some own := request.field? "document" then return ← Documents.answer own
  if let some own := request.field? "print" then return ← Printed.answer own
  if let some own := request.field? "bytes" then return ← Documents.ofBytes own
  if let some own := request.field? "write" then return ← Documents.ofWriting own
  if let some own := request.field? "send" then return ← Documents.ofSending own
  if let some own := request.field? "data" then return ← Documents.ofData own
  if let some own := request.field? "after" then return ← Events.page own
  if let some own := request.field? "fields" then return ← Events.fields own
  if let some own := request.field? "submits" then return ← Events.submits own
  let (path, isWhole) ← match request.field? "file", request.field? "objects" with
    | some (.str path), _ => pure (path, false)
    | _, some (.str path) => pure (path, true)
    | _, _ => throw "neither `file` nor `objects`"
  let password := match request.field? "password" with
    | some (.str password) => some password
    | _ => none
  return do
    match File.read (← IO.FS.readBinFile path) (password := password) with
    | .error (.unsupported what) => return Protocol.unsupported what
    | .error (.limit which) => return Protocol.limit which
    | .error .password => return .obj [("wrong", .str "password")]
    | .error (.wrong fault) => return .obj [("wrong", .str (nameOf fault.wrong)), ("place", .num fault.place)]
    | .ok file => return if isWhole then objectsOf file else counts file

end Pdf.Run

def main : IO UInt32 := Protocol.serve Pdf.Run.answer
