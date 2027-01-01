import Pdf.FileTest
import Pdf.Write

/-!
# What is written is read again

Objects of every kind, made by chance and the same every time, in each kind of file that `Pdf.Write` writes.
-/

namespace Pdf.WriteTest

/-- The next number that looks like chance. -/
def next (seed : Nat) : Nat := (seed * 6364136223846793005 + 1442695040888963407) % 2 ^ 64

/-- One of so many. -/
def pick (count seed : Nat) : Nat := seed / 2 ^ 33 % count

def someBytes (count seed : Nat) : ByteArray := (List.range count).foldl (init := (ByteArray.empty, seed)) (fun (bytes, seed) _ =>
  (bytes.push (pick 256 seed).toUInt8, next seed)) |>.1

/-- A name of characters from 1 to 255. -/
def someName (seed : Nat) : String :=
  .ofList (((someBytes (pick 6 seed) (next seed)).toList.filter (· ≠ 0)).map fun c => Char.ofNat c.toNat)

/-- An object that has others in it as deep as `depth` allows. -/
def some' : (depth seed : Nat) → Object
  | 0, seed =>
    let more := next seed
    match pick 7 seed with
    | 0 => .null
    | 1 => .boolean (pick 2 more = 0)
    | 2 => .integer ((pick 200001 more : Int) - 100000)
    | 3 => .real (mkRat ((pick 200001 more : Int) - 100000) (10 ^ pick 6 (next more)))
    | 4 => .string (someBytes (pick 9 more) (next more))
    | 5 => .name (someName more)
    | _ => .reference (pick 999 more + 1) (pick 3 (next more))
  | depth + 1, seed =>
    let more := next seed
    let count := pick 5 more
    let items := (List.range count).map fun i => some' depth (next (more + 977 * (i + 1)))
    match pick 3 seed with
    | 0 => .array items
    | 1 =>
      -- No key is there twice, and a value that is null would not be there.
      let keys := (List.range count).map fun i => s!"{i}{someName (more + i)}"
      .dictionary ((keys.zip items).filter fun (_, item) => !(item matches .null))
    | _ => some' depth more

/-- spec 070 FR1: an object that is written is that object when it is read. -/
def objects_are_read_again : Bool :=
  (List.range 2000).all fun i =>
    let object := some' (i % 5) (next i)
    match Write.object? object with
    | some bytes => match objectsAt ⟨bytes.toArray⟩ 0 with
      | .ok (([read], .dataEnd), _) => read.same object
      | _ => false
    | none => false
#guard objects_are_read_again

/-- spec 070 FR1: every byte in a string and in a name, before a digit and before nothing (7.3.4.2, 7.3.5). -/
def all_bytes_are_read_again : Bool :=
  (List.range 256).all fun c =>
    let read (object : Object) := match (Write.object? object).map fun bytes => objectsAt ⟨bytes.toArray⟩ 0 with
      | some (.ok (([read], .dataEnd), _)) => some read
      | _ => none
    let strings := [⟨#[c.toUInt8, '7'.toUInt8]⟩, ⟨#['x'.toUInt8, c.toUInt8]⟩].map Object.string
    let names := [[Char.ofNat c, '7'], ['x', Char.ofNat c]].map fun name => Object.name (.ofList name)
    strings.all (fun object => read object = some object) && names.all fun name => read name = if c = 0 then none else some name
#guard all_bytes_are_read_again

/-- What a file has, without its lengths and what is only there to hold it. -/
def isRead (bytes : Option ByteArray) (objects : List ((Nat × Nat) × Object)) (trailer : Dictionary) (sections : Nat := 1) : Bool :=
  match bytes.map (File.read ·) with
  | some (.ok file) =>
    let own := file.objects.toList.filterMap fun (number, object) =>
      match object with
      | .stream entries data =>
        if [some (.name "ObjStm"), some (.name "XRef")].contains (entries.lookup "Type") then none
        else some (number, Object.stream (entries.filter (·.1 != "Length")) data)
      | object => some (number, object)
    file.faults.isEmpty && file.sections.length = sections && own = objects
      && trailer.all fun (key, value) => file.trailer.lookup key = some value
  | _ => false

/-- Objects for a file: a catalog, and others whose numbers have gaps, of which some are streams, and none is a reference alone or null. -/
def many (count seed : Nat) : List (Nat × Object) :=
  (1, .dictionary [("Type", .name "Catalog")]) :: ((List.range count).drop 1).filterMap fun i =>
    let own := next (seed + 31 * i)
    let object := if i % 4 = 0 then .stream [("Own", .array [some' 1 own])] (someBytes (pick 40 own) own) else some' 3 own
    if i % 7 = 3 || object matches .null | .reference .. then none else some (i + 1, object)

def trailer : Dictionary := [("Root", .reference 1 0)]

/-- spec 070 FR1: a new file with a table (7.5.1 to 7.5.5), and one with its objects and its section in streams (7.5.7, 7.5.8), are read as
they were written. -/
def new_files_are_read_again : Bool :=
  (List.range 12).all fun i =>
    let objects := many (i * 9) i
    let expected := objects.map fun (number, object) => ((number, 0), object)
    isRead (Write.file? ⟨1, 7⟩ objects trailer) expected trailer
      && isRead (Write.compressedFile? ⟨2, 0⟩ objects trailer (outside := [2]) (each := i + 1)) expected trailer
#guard new_files_are_read_again

/-- spec 070 FR1: an update behind an update (7.5.6): objects that change, that are new, that go, and one that comes again under its number,
with a generation more. The file before it is still there, byte for byte. The first file can have a section of either kind. -/
def updates_are_read_again : Bool :=
  let before := many 30 5
  let one (seed : Nat) : Object := .array [some' 2 seed]
  let step (bytes : ByteArray) (changed : List (Nat × Object)) (gone : List Nat) : Option ByteArray := do
    Write.update? bytes (← (File.read bytes).toOption) changed gone
  let of (changed : List ((Nat × Nat) × Object)) (gone : List Nat) (objects : List ((Nat × Nat) × Object)) :=
    let kept := objects.filter fun ((number, _), _) => !gone.contains number && !changed.any (·.1.1 = number)
    (kept ++ changed).mergeSort fun a b => a.1.1 ≤ b.1.1
  let expected := before.map fun (number, object) => ((number, 0), object)
  let after := of [((2, 0), one 7), ((60, 0), one 8)] [5, 6] expected
  -- Where the sections are streams, the second one has the number 61, and the third one 63.
  [(Write.file? ⟨1, 7⟩ before trailer, 61, 62), (Write.compressedFile? ⟨1, 7⟩ before trailer, 62, 64)].all fun (first, new, size) =>
    match first with
    | some first =>
      let second := step first [(2, one 7), (60, one 8)] [5, 6]
      let third := second.bind fun second => step second [(5, one 9), (new, one 10)] [60]
      isRead second after trailer 2
        && isRead third (of [((5, 1), one 9), ((new, 0), one 10)] [60] after) (("Size", .integer size) :: trailer) 3
        && second.any (fun second => second.extract 0 first.size == first)
        -- Of the numbers that were free in the first file one is taken with the generation that its entry says.
        && isRead (step first [(3, one 11)] []) (of [((3, 0), one 11)] [] expected) trailer 2
    | none => false
#guard updates_are_read_again

/-- spec 070 FR1: the stream that the trailer of a file leads to beside its table is not named again by an update, for it would undo what the updates between
have changed (7.5.6, 7.5.8.4; `docs/spec-issues/pdf-update-of-a-hybrid-file.md`). Whoever names it sees just that. -/
def updates_of_hybrid_files : Bool :=
  let first := FileTest.hybrid
  let place : Option Object := do ((← (← FileTest.file? first).sections.head?).trailer.lookup "XRefStm")
  let after (trailer : Dictionary) : Option (Option Object × Bool) := do
    let second ← Write.update? first.bytes (← FileTest.file? first) [(5, .integer 7)] []
    let third ← Write.update? second (← (File.read second).toOption) [(4, .null)] [] trailer
    let file ← (File.read third).toOption
    return (file.objects[(5, 0)]?, file.sections.all fun one => (one.trailer.lookup "XRefStm").isNone || one.locations.contains 1)
  after [] == some (some (.integer 7), true) && (after [("XRefStm", place.getD .null)]).map (·.1) == some (some (.integer 3))
#guard updates_of_hybrid_files

/-- spec 070 FR1: a new file has an identifier twice, and two files have different ones; an update keeps the first and has a new second one, also behind an
update, and whoever gives others has those (14.4). -/
def files_have_identifiers : Bool :=
  let identifiers (bytes : Option ByteArray) : Option (ByteArray × ByteArray) := do
    match (← (File.read (← bytes)).toOption).trailer.lookup "ID" with
    | some (.array [.string first, .string second]) => some (first, second)
    | _ => none
  let given : Object := .array [.string "0123456789abcdef".toUTF8, .string "fedcba9876543210".toUTF8]
  let objects := many 12 3
  [Write.file? ⟨2, 0⟩ objects trailer, Write.compressedFile? ⟨2, 0⟩ objects trailer].all fun first =>
    let step (bytes : Option ByteArray) (value : Int) (trailer : Dictionary := []) : Option ByteArray := do
      Write.update? (← bytes) (← (File.read (← bytes)).toOption) [(1, .dictionary [("Type", .name "Catalog"), ("Own", .integer value)])] [] trailer
    let (second, other) := (step first 5, step first 6)
    match identifiers first, identifiers second, identifiers other, identifiers (step second 7), identifiers (step second 7 [("ID", given)]) with
    | some (a, b), some (c, d), some (e, f), some (g, h), some (i, _) =>
      a.size == 16 && a == b && c == a && e == a && g == a && [b, d, f, h].Nodup && i == "0123456789abcdef".toUTF8
    | _, _, _, _, _ => false
#guard files_have_identifiers

/-- The entries of a section, from the number 0 on. -/
def entriesOf (bytes : Option ByteArray) : Option (List (Nat × Location)) := do
  return (← (← (File.read (← bytes)).toOption).sections.head?).locations.toList

def updated (bytes : Option ByteArray) (changed : List (Nat × Object)) (gone : List Nat := []) (trailer : Dictionary := []) :
    Option ByteArray := do
  let bytes ← bytes
  Write.update? bytes (← (File.read bytes).toOption) changed gone trailer

/-- A file whose objects have the numbers 1, 2 and 5, so that 3 and 4 are free, with the other entries of a catalog. -/
def withGap (catalog : Dictionary := []) : List (Nat × Object) :=
  [(1, .dictionary (("Type", .name "Catalog") :: catalog)), (2, .integer 5), (5, .integer 6)]

/-- spec 070 FR1: an update has entries for the objects that are others, and for a free number only if what its entry says is something else than
before (7.5.6): with 2 deleted, 0 leads to 2 and 2 to 3, and 3 and 4 stay as they are. A new number beyond the end makes all numbers between free, for
there has to be an entry for each (7.5.4), and the last free one before them leads to the first of them. Deleting what nobody uses changes nothing. -/
def updates_have_only_what_changes : Bool :=
  let plain := Write.file? ⟨1, 7⟩ (withGap) trailer
  let places (found : Option (List (Nat × Location))) : Option (List (Nat × Location)) := found.map (·.filter (·.2 matches .free ..))
  places (entriesOf (updated plain [] [2])) == some [(0, .free 2 65535), (2, .free 3 1)]
    && places (entriesOf (updated plain [(3, .integer 7)])) == some [(0, .free 4 65535)]
    && places (entriesOf (updated plain [(4, .integer 7)])) == some [(0, .free 3 65535), (3, .free 0 0)]
    && places (entriesOf (updated plain [(9, .integer 7)])) == some [(0, .free 3 65535), (4, .free 6 0), (6, .free 7 0), (7, .free 8 0), (8, .free 0 0)]
    && (entriesOf (updated plain [] [3, 40, 0])) == some [(0, .free 3 65535)]
    && (updated plain [(9, .integer 7)]).any fun bytes => match File.read bytes with
      | .ok file => file.faults.isEmpty && (List.range 10).all fun number => (locations file.sections).contains number
      | .error _ => false
#guard updates_have_only_what_changes

/-- spec 070 FR1: behind a section that is a stream an update has one, too (7.5.8.1), with a number of its own and none of the entries that only the
stream before it had; and behind a table a table. Nothing of the file before it is another one. -/
def sections_stay_of_their_kind : Bool :=
  let stands (bytes : ByteArray) (word : String) : Bool := (find? bytes word bytes.size 0).isSome
  [Write.file? ⟨1, 7⟩ withGap trailer, Write.compressedFile? ⟨1, 7⟩ withGap trailer].map (fun first => do
      let first ← first
      let second ← updated (some first) [(2, .string "new".toUTF8)] [5]
      let own := second.extract first.size second.size
      let file ← (File.read second).toOption
      return (stands own "xref\n0 ", stands own "trailer", stands own "/Type /XRef", (file.trailer.lookup "Type").isSome, file.faults.isEmpty,
        (← file.trailer.lookup "Size") == .integer (if stands own "trailer" then 6 else 9), second.extract 0 first.size == first))
    == [some (true, true, false, false, true, true, true), some (false, false, true, true, true, true, true)]
#guard sections_stay_of_their_kind

/-- spec 070 FR1: what an update can't do: a number twice, one that changes and goes, 0, a free one with the generation 65535, which is never used again
(7.5.4), an object stream with the number of an object that is gone (7.5.7), and a catalog with a lower version than the one before (7.5.6). -/
def impossible_updates_are_refused : Bool :=
  let plain := Write.file? ⟨1, 4⟩ (withGap [("Version", .name "1.6")]) trailer
  let catalog (version : Option String) : Object :=
    .dictionary ([("Type", .name "Catalog")] ++ version.toList.map fun version => ("Version", .name version))
  let used := plain.bind fun bytes => (find? bytes "0000000004 00000 f" bytes.size 0).map fun place =>
    bytes.extract 0 (place + 11) ++ "65535".toUTF8 ++ bytes.extract (place + 16) bytes.size
  let objectStream : Object := .stream [("Type", .name "ObjStm"), ("N", .integer 0), ("First", .integer 0)] .empty
  (updated plain [(2, .integer 1)]).isSome && (updated plain [(2, .integer 1), (2, .integer 2)]).isNone && (updated plain [(2, .integer 1)] [2]).isNone
    && (updated plain [(0, .integer 1)]).isNone && (updated plain [(3, .integer 1)]).isSome && (updated used [(3, .integer 1)]).isNone
    && (updated used [(4, .integer 1)]).isSome
    && (updated plain [(3, objectStream)]).isNone && (updated plain [(6, objectStream)]).isSome && (updated (updated plain [] [2]) [(2, objectStream)]).isNone
    && (updated plain [(1, catalog (some "1.7"))]).isSome && (updated plain [(1, catalog (some "1.6"))]).isSome
    && (updated plain [(1, catalog (some "1.5"))]).isNone && (updated plain [(1, catalog none)]).isNone
    && (updated plain [(7, catalog none)] [] [("Root", .reference 7 0)]).isNone
    && (Write.file? ⟨1, 7⟩ [(1, .null), (1, .null)] trailer).isNone && (Write.compressedFile? ⟨1, 7⟩ [(0, .null)] trailer).isNone
#guard impossible_updates_are_refused

/-- spec 070 FR1: places are counted from the header, whatever stands before it, and an update is right behind such a file, too. -/
def updates_count_from_the_header : Bool :=
  let plain := (Write.file? ⟨1, 7⟩ withGap trailer).map fun bytes => "From: me\n\n".toUTF8 ++ bytes.extract 0 (bytes.size - 1)
  let second := updated plain [(2, .integer 9)] [5]
  (plain.bind fun first => second.map fun second => second.extract 0 first.size == first) == some true
    && isRead second [((1, 0), .dictionary [("Type", .name "Catalog")]), ((2, 0), .integer 9)] trailer 2
#guard updates_count_from_the_header

/-- spec 070 FR1, FR8: what can't stand in an object stream stands outside of it without being asked for (7.5.7): streams, a reference alone, the
encryption dictionary, and in an encrypted file its catalog. -/
def some_objects_stand_outside : Bool :=
  let objects : List (Nat × Object) := withGap ++ [(7, .dictionary [("Filter", .name "Standard")]), (8, .reference 2 0), (9, .stream [] "a".toUTF8)]
  let inside (trailer : Dictionary) : List Nat := (objects.filter fun (number, value) => Write.mayBeInside trailer number value).map (·.1)
  inside trailer == [1, 2, 5, 7] && inside (trailer ++ [("Encrypt", .reference 7 0)]) == [2, 5]
#guard some_objects_stand_outside

end Pdf.WriteTest
