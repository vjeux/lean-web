import Pdf.CrossReference
import Pdf.Gen.Tables
import Pdf.Security

/-!
# A file (ISO 32000-2, 7.5)

`File.read` gives the objects of a file as its cross-reference sections say where they are, without their encryption. A file that has no
header, no end, or a section that can't be read is none. An object that can't be read is not there, and `faults` says so, for the standard
has no reader that goes on.
-/

namespace Pdf

/-! ## The first line and the last three -/

/-- Where a word stands first, from a place on. -/
def find? (bytes : ByteArray) (word : String) : (fuel pos : Nat) → Option Nat
  | 0, _ => none
  | fuel + 1, pos => if isAt bytes pos word then some pos else find? bytes word fuel (pos + 1)

/-- The version that the header says (7.5.2): `%PDF-1.4`, with 1 or 2 before the point and one digit behind it, in a line of its own
(0x47081f2e, 0xba73a6a7). -/
def headerAt (bytes : ByteArray) (pos : Nat) : Except Fault Version := do
  let digit (at' : Nat) := digitsAt bytes (pos + at') 1
  if !isAt bytes pos "%PDF-" then throw ⟨pos, .header⟩
  match digit 5, digit 7 with
  | some major, some minor =>
    if (major = 1 || major = 2) && bytes[pos + 6]? = some '.'.toUInt8 && bytes[pos + 8]?.any isLineEnd then return ⟨major, minor⟩
    else throw ⟨pos, .header⟩
  | _, _ => throw ⟨pos, .header⟩

/-- The line that ends before a place, with the line end that may stand there: where it begins, and where it ends. -/
def lineBefore (bytes : ByteArray) (pos : Nat) : Nat × Nat :=
  let isBefore (pos : Nat) (c : UInt8) := pos ≠ 0 && bytes[pos - 1]? = some c
  let stop :=
    if isBefore pos 0x0a then if isBefore (pos - 1) 0x0d then pos - 2 else pos - 1
    else if isBefore pos 0x0d then pos - 1 else pos
  (go stop stop, stop)
where
  go : Nat → Nat → Nat
    | 0, pos => pos
    | fuel + 1, pos => if pos = 0 || (bytes[pos - 1]?.any isLineEnd) then pos else go fuel (pos - 1)

/-- Where the last section is (7.5.5): the last line is `%%EOF` alone (0x0870473f), and the two before it are `startxref` and the place
(0x82152a82, 0x71a8ac8a). So a file is read from its end (0xb9db40fb). -/
def lastSection (bytes : ByteArray) : Except Fault Nat := do
  let line (pos : Nat) := let (start, stop) := lineBefore bytes pos; ((bytes.extract start stop).toList, start)
  let (last, pos) := line bytes.size
  if text last != "%%EOF" then throw ⟨pos, .fileEnd⟩
  let (digits, pos) := line pos
  let (word, start) := line pos
  if text word == "startxref" && !digits.isEmpty && digits.all isDigit then return natural digits else throw ⟨start, .fileEnd⟩

/-! ## The objects -/

/-- A file with all of its objects. -/
structure File where
  /-- From its header on, for that is where places are counted from (0xb6278259, 0xb67e7457). -/
  bytes : ByteArray
  /-- What its header says. -/
  version : Version
  /-- The newest first. -/
  sections : List Section
  objects : Objects
  /-- Nothing for a file that is not encrypted. -/
  security : Option Security
  /-- What can't be read. -/
  faults : List Fault

namespace File

/-- The trailer that holds: the one of the last section (0xc2fcde6f). -/
def trailer (file : File) : Dictionary := (file.sections.head?.map (·.trailer)).getD []

/-- What is around a dictionary of the file (7.5.2, 0x9fc6babf, 0x06246e5d; table 29): its version is the one of the header, or a later one
that the catalog has. The later one of the header's version and the catalog's holds (table 29, 0x9184ec25). -/
def place (file : File) : Place :=
  let isSo : Fact → Option Bool := fun
    | .documentIsEncrypted => some file.security.isSome
    | .fileHasEarlierSections => some (file.sections.length > 1)
    | _ => none
  let place : Place := { version := file.version, objects := file.objects, isSo }
  let catalog := (Gen.Trailer.get place file.trailer Gen.Trailer.Root).map Object.entries
  match (catalog.bind (Gen.Catalog.get place · Gen.Catalog.Version)).bind later? with
  | some version => if (compare version file.version).isGT then { place with version } else place
  | none => place
where
  /-- A version as a name: `/1.7`. -/
  later? : Object → Option Version
    | .name name =>
      match name.toUTF8.toList with
      | [major, point, minor] =>
        if isDigit major && point == '.'.toUInt8 && isDigit minor then some ⟨natural [major], natural [minor]⟩ else none
      | _ => none
    | _ => none

/-- The definitions that the locations name (0x6b0a7178), and what is wrong: one that is not there, or has another number (0x55de1bb2). -/
def definitions (bytes : ByteArray) (locations : Locations) (limits : Limits) : Except Stop (List Definition × List Fault) :=
  locations.foldrM (init := ([], [])) fun number location (found, faults) =>
    match location with
    | .inFile offset generation =>
      match definitionAt bytes offset limits with
      | .ok (definition, _) =>
        if definition.number = number && definition.generation = generation then .ok (definition :: found, faults)
        else .ok (found, ⟨offset, .otherNumber number⟩ :: faults)
      | .error (.wrong fault) => .ok (found, fault :: faults)
      | .error stop => .error stop
    | _ => .ok (found, faults)

/-- An object with its strings decrypted, or nothing where they are not encrypted as the file says. Those in the dictionary of a
cross-reference stream are not (7.5.8.2: 0x4cd7dde4). -/
def unlocked (security : Option Security) (definition : Definition) : Option Object :=
  match security with
  | some security =>
    if definition.data.isSome && definition.value.entries.lookup "Type" == some (.name "XRef") then some definition.value
    else security.unlock definition.number definition.generation definition.value
  | none => some definition.value

/-- Put in the streams whose length is known by now (0xbf9bb6f3), with their data as they stand there, and give back the others. -/
def withStreams (bytes : ByteArray) (version : Version) (security : Option Security) (streams : List Definition) (objects : Objects) :
    Objects × List Definition × List Fault :=
  let place : Place := { version, objects }
  streams.foldr (init := (objects, [], [])) fun definition (objects, others, faults) =>
    let own := (definition.number, definition.generation)
    match (Gen.Stream.get place definition.value.entries Gen.Stream.Length).bind Object.natural?, definition.data with
    | some length, some start =>
      match dataAt bytes start length, unlocked security definition with
      | .ok (data, _), some value => (objects.insert own (.stream value.entries data), others, faults)
      | .error fault, _ => (objects, others, fault :: faults)
      | _, none => (objects, others, ⟨start, .encryption⟩ :: faults)
    | _, _ => (objects, definition :: others, faults)

/-- The numbers of the objects in a stream, each with its place there (7.5.7, 0xd45bf8c0). -/
def pairs : List Object → Option (List (Nat × Nat))
  | number :: offset :: rest => return (← number.natural?, ← offset.natural?) :: (← pairs rest)
  | [] => some []
  | [_] => none

/-- The objects of an object stream (7.5.7), each with its number and in their order (0x4c163436). Each begins at its place behind `First`
(0x16dddc8b, 0x5fe8e65a) and ends before the next one (0x8a714738), with neither `obj` nor `endobj` (0x32b0261a, 0xef9e94e7), so that one
which is wrong is so by itself. What it can't be is a stream (0xba969f58), or a reference alone (0x315455a0). -/
def compressed (place : Place) (entries : Dictionary) (data : ByteArray) (limits : Limits) :
    Except Stop (Array (Nat × Except Fault Object)) := do
  match Gen.ObjectStream.get place entries Gen.ObjectStream.Type, (Gen.ObjectStream.get place entries Gen.ObjectStream.N).bind Object.natural?,
      (Gen.ObjectStream.get place entries Gen.ObjectStream.First).bind Object.natural? with
  | some (.name "ObjStm"), some count, some first =>
    let data ← decoded place entries data limits
    let ((header, ending), _) ← objectsAt (data.extract 0 first) 0 (atMost := limits.depth)
    let some numbers := pairs header | throw (.wrong ⟨0, .objectStream⟩)
    if ending != .dataEnd || numbers.length ≠ count then throw (.wrong ⟨0, .objectStream⟩)
    let ends := (numbers.drop 1).map (first + ·.2) ++ [data.size]
    let all ← (numbers.zip ends).mapM fun ((number, offset), stop) => do
      let start := first + offset
      match objectsAt (data.extract start stop) 0 (atMost := limits.depth) with
      | .ok (([.reference ..], _), _) => return (number, .error ⟨start, .object⟩)
      | .ok (([object], .dataEnd), _) => return (number, .ok object)
      | .ok _ => return (number, .error ⟨start, .object⟩)
      | .error (.wrong fault) => return (number, .error ⟨start + fault.place, fault.wrong⟩)
      | .error stop => throw stop
    return all.toArray
  | _, _, _ => throw (.wrong ⟨0, .objectStream⟩)

/-- Put in the objects that are in streams, where the locations name one there: by its place among the others (table 18, 0x238877f2), and it
has to have the number there that it has in its entry. Their generation is 0 (0xe8d0dda8). The stream as a whole is encrypted, and its
strings not once more (0x38d2b6a5; 7.6.2: 0xec145a96). -/
def withCompressed (version : Version) (security : Option Security) (limits : Limits) (locations : Locations) (objects : Objects) :
    Except Stop (Objects × List Fault) :=
  let place : Place := { version, objects }
  -- The streams, each with the numbers and the places of the objects that are to be there.
  let streams : Std.TreeMap Nat (List (Nat × Nat)) := locations.foldr (init := {}) fun number location streams =>
    match location with
    | .inStream stream index => streams.insert stream ((number, index) :: streams.getD stream [])
    | _ => streams
  streams.foldlM (init := (objects, [])) fun (all, faults) stream own =>
    match (objects[(stream, 0)]? : Option Object) with
    | some (.stream entries data) =>
      let open' := match security with
        | some security => security.streamData place false stream 0 entries data
        | none => some data
      match open'.elim (.error (.wrong ⟨0, .encryption⟩)) (compressed place entries · limits) with
      | .ok found => .ok (own.foldl (init := (all, faults)) fun (all, faults) (number, index) =>
          let other : Fault := ⟨0, .inStream stream (.otherNumber number)⟩
          match (found[index]? : Option (Nat × Except Fault Object)) with
          | some (is, object) =>
            if is ≠ number then (all, other :: faults)
            else match object with
              | .ok object => (all.insert (number, 0) object, faults)
              | .error fault => (all, ⟨fault.place, .inStream stream (.inObject number fault.wrong)⟩ :: faults)
          | none => (all, other :: faults))
      | .error (.wrong fault) => .ok (all, ⟨fault.place, .inStream stream fault.wrong⟩ :: faults)
      | .error stop => .error stop
    | _ => return (all, ⟨0, .objectStream⟩ :: faults)

/-- A set of numbers. -/
abbrev Numbers := Std.TreeSet Nat

/-- The streams with the files that a document carries: those that `EF` and `RF` of a file specification lead to, wherever that is (table
43: 0x0b221ba6, 0x2cb08cd3, 0x19b44664, 0xfbaa91c7). Each of the two is a dictionary with the keys that such a specification has, which a
resource with the name `EF` is not. In `RF` each of them has an array of names and files (7.11.4.2: 0x4a43239f, 0x54463d61). -/
def embeddedFiles (place : Place) : Numbers :=
  place.objects.foldl (init := {}) fun found _ object => inObject [object] found
where
  /-- What an entry of a file specification has for each of its names. -/
  below (entries : Dictionary) (key : String) : List Object :=
    match (entries.lookup key).map place.follow with
    | some (.dictionary own) => ["UF", "F", "DOS", "Mac", "Unix"].filterMap fun name => own.lookup name
    | _ => []
  files (entries : Dictionary) : List Object :=
    below entries "EF" ++ (below entries "RF").flatMap fun related =>
      match place.follow related with
      | .array items => items
      | _ => []
  inObject (waiting : List Object) (found : Numbers) : Numbers := match waiting with
    | [] => found
    | object :: rest =>
      let numbers := (files object.entries).filterMap fun file => file.reference?.map (·.1)
      inObject (object.parts ++ rest) (numbers.foldl (·.insert ·) found)
  termination_by Object.sizeOfItems waiting
  decreasing_by rw [Object.sizeOfItems_append, Object.sizeOfItems, Object.size_of_parts object]; omega



/-- The data of all streams without their encryption. -/
def withoutEncryption (place : Place) (security : Security) : Objects × List Fault :=
  let embedded := if security.embedded = security.streams then {} else embeddedFiles place
  place.objects.foldl (init := (place.objects, [])) fun (objects, faults) (number, generation) object =>
    match object with
    | .stream entries data =>
      match security.streamData place (embedded.contains number) number generation entries data with
      | some data => (objects.insert (number, generation) (.stream entries data), faults)
      | none => (objects.erase (number, generation), ⟨0, .inStream number .encryption⟩ :: faults)
    | _ => (objects, faults)

/-- What the trailer that holds lacks (table 15): how many numbers there are, which stands there itself (0x245a81e7), and a reference to the
catalog (0x38e2c4b0). -/
def trailerFaults (place : Place) (trailer : Dictionary) : List Fault :=
  let catalog := (trailer.lookup "Root").filter fun root => root.reference?.isSome && place.follow root matches .dictionary _
  (if ((trailer.lookup "Size").bind Object.natural?).isSome then [] else [⟨0, .trailerEntry "Size"⟩])
    ++ if catalog.isSome then [] else [⟨0, .trailerEntry "Root"⟩]

/-- Read a file, with the password that somebody gives if it needs one. Its trailer and its sections say where everything is (7.5.1:
0x4c3bd84e). A linearized file is read in the same way, for its first part is only there to show a page sooner. -/
def read (bytes : ByteArray) (limits : Limits := {}) (password : Option String := none)
    (envelopes : Option Security.PublicKey.OpenEnvelope := none) :
    Except Stop File := do
  -- Anything can stand before the header (0xb67e7457).
  let some start := find? bytes "%PDF-" bytes.size 0 | throw (.wrong ⟨0, .header⟩)
  let bytes := bytes.extract start bytes.size
  let version ← headerAt bytes 0
  let sections ← sectionsFrom bytes limits (bytes.size + 1) (← lastSection bytes) []
  let locations := locations sections
  let (definitions, faults) ← definitions bytes locations limits
  let (streams, plain) := definitions.partition (·.data.isSome)
  let objects : Objects := plain.foldl (init := {}) fun objects own => objects.insert (own.number, own.generation) own.value
  let trailer := (sections.head?.map (·.trailer)).getD []
  let security ← Security.of? { version, objects } trailer password envelopes
  let (objects, faults) : Objects × List Fault := if security.isNone then (objects, faults) else plain.foldl (init := (objects, faults))
    fun (objects, faults) own => match unlocked security own with
      | some value => (objects.insert (own.number, own.generation) value, faults)
      | none => (objects.erase (own.number, own.generation), ⟨0, .inObject own.number .encryption⟩ :: faults)
  let (objects, streams, more) := withStreams bytes version security streams objects
  let (objects, wrong) ← withCompressed version security limits locations objects
  -- A length can be an object in a stream itself.
  let (objects, streams, last) := withStreams bytes version security streams objects
  let without := streams.map fun own => ⟨own.data.getD 0, .length⟩
  let security := security.map (·.withMetadata { version, objects } trailer)
  let (objects, sealed) := (security.map (withoutEncryption { version, objects })).getD (objects, [])
  let others := (security.map Security.faults).getD [] ++ trailerFaults { version, objects } trailer
  return { bytes, version, sections, objects, security, faults := faults ++ more ++ wrong ++ last ++ without ++ sealed ++ others }

end File

end Pdf
