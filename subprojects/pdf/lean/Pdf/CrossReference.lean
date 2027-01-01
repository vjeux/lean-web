import Pdf.Definition
import Pdf.Filter.Decode
import Pdf.Gen.Syntax

/-!
# Where the objects of a file are (ISO 32000-2, 7.5.4 to 7.5.8)

A file says at its end where a cross-reference section is, and each section leads to the one before it. A section is a table with a trailer,
or a stream whose dictionary is the trailer too. For each number the newest section that has it says where the object is.
-/

namespace Pdf

/-- Where an object is, by its entry in a section (7.5.4, 0xc5803162; table 18). -/
inductive Location where
  /-- Nowhere: the number is free. `next` is the next free one, and `generation` that of the next object with this number (0x12f8b871,
  0x5872a986). -/
  | free (next generation : Nat)
  /-- At this byte of the file (0x58a554f7, 0xc98e3c84, 0x320877a0). -/
  | inFile (offset generation : Nat)
  /-- In the object stream with this number, the one with this index there. -/
  | inStream (stream index : Nat)
  /-- An entry of a type that this version of the standard does not have: the null object (0xb66133bb). -/
  | unknown
deriving Repr, DecidableEq, Inhabited

/-- The locations of objects, by their numbers. -/
abbrev Locations := Std.TreeMap Nat Location

/-- A section with its trailer (7.5.5, 7.5.8.1). -/
structure Section where
  locations : Locations
  trailer : Dictionary

/-- Put in what an entry says. One number has one entry in a section (0x5feaeb50, 0x6e963f72). -/
def Locations.with (locations : Locations) (place number : Nat) (location : Location) : Except Fault Locations :=
  if locations.contains number then .error ⟨place, .numberTwice number⟩ else .ok (locations.insert number location)

/-! ## Tables (7.5.4) -/

/-- Whether a word stands at a place. -/
def isAt (bytes : ByteArray) (pos : Nat) (word : String) : Bool :=
  let word := word.toUTF8
  (List.range word.size).all fun i => bytes[pos + i]? == word[i]?

/-- The number that so many digits are. -/
def digitsAt (bytes : ByteArray) (pos count : Nat) : Option Nat :=
  let digits := (bytes.extract pos (pos + count)).toList
  if digits.length = count && digits.all isDigit then some (natural digits) else none

/-- An entry of a table: 20 bytes (0xe1b51cc6, 0x47f68c52), which are ten digits, a space, five digits, a space, `n` or `f`, and two
characters for the end of the line (0xeb301fd9, 0x0047150b, 0xa66202a9, 0x1f2ce82d, 0x79d95c20, 0x1c7dd09e, 0xe4024cf2). -/
def entryAt (bytes : ByteArray) (pos : Nat) : Option Location := do
  let first ← digitsAt bytes pos 10
  let generation ← digitsAt bytes (pos + 11) 5
  let space := ' '.toUInt8
  let ending := (bytes.extract (pos + 18) (pos + 20)).toList
  guard (bytes[pos + 10]? = some space && bytes[pos + 16]? = some space && [[space, 0x0d], [space, 0x0a], [0x0d, 0x0a]].contains ending)
  if bytes[pos + 17]? = some 'n'.toUInt8 then some (.inFile first generation)
  else if bytes[pos + 17]? = some 'f'.toUInt8 then some (.free first generation)
  else none

/-- So many entries (0xedb6c82e), for the objects from a number on. -/
def entriesAt (bytes : ByteArray) : (count number pos : Nat) → Locations → Except Fault (Locations × Nat)
  | 0, _, pos, locations => .ok (locations, pos)
  | count + 1, number, pos, locations =>
    match entryAt bytes pos with
    | some location => do entriesAt bytes count (number + 1) (pos + 20) (← locations.with pos number location)
    | none => .error ⟨pos, .entry⟩

/-- White space that has the end of a line in it, and the place behind it. -/
def lineEndAt (bytes : ByteArray) (pos : Nat) : Option Nat :=
  let next := skipWhite bytes bytes.size pos
  if (bytes.extract pos next).toList.any isLineEnd then some next else none

/-- The line that a part of a table begins with (0xa3b18f91, 0xd5c927c5): the first number, how many there are, and the place behind it.
More white space than one character is as good as one there, too (7.2.3: 0xdddd0097), so a space can stand before the end of the line. -/
def partAt (bytes : ByteArray) (pos : Nat) : Option (Nat × Nat × Nat) := do
  let (first, next) := regular bytes Class.inFile bytes.size pos []
  guard (!first.isEmpty && first.all isDigit)
  let (count, next) := regular bytes Class.inFile bytes.size (skipWhite bytes bytes.size next) []
  guard (!count.isEmpty && count.all isDigit)
  return (natural first, natural count, ← lineEndAt bytes next)

/-- The parts of a table (0x44f49214, 0x0f312ac8) up to the word `trailer`, with white space between them and no comment (0x36387257,
0x3d2a5d7e). -/
def partsAt (bytes : ByteArray) : (fuel pos : Nat) → Locations → Except Fault (Locations × Nat)
  | 0, pos, _ => .error ⟨pos, .entry⟩
  | fuel + 1, pos, locations =>
    let pos := skipWhite bytes bytes.size pos
    if isAt bytes pos "trailer" then .ok (locations, pos + 7)
    else match partAt bytes pos with
      | some (first, count, next) => do
        let (locations, next) ← entriesAt bytes count first next locations
        partsAt bytes fuel next locations
      | none => .error ⟨pos, .entry⟩

/-- A table with its trailer: `xref` in a line of its own (0xadfd34b6), at least one part, and `trailer` with a dictionary behind it, up to
`startxref` (0xdccac742). -/
def tableAt (bytes : ByteArray) (pos : Nat) (limits : Limits) : Except Stop Section := do
  let start ← match if isAt bytes pos "xref" then lineEndAt bytes (pos + 4) else none with
    | some start => pure start
    | none => throw (.wrong ⟨pos, .section⟩)
  if isAt bytes start "trailer" then throw (.wrong ⟨start, .entry⟩)
  let (locations, next) ← partsAt bytes bytes.size start {}
  match ← objectsAt bytes next (atMost := limits.depth) with
  | (([.dictionary trailer], .word "startxref"), _) => return { locations, trailer }
  | _ => throw (.wrong ⟨next, .trailer⟩)

/-! ## Streams (7.5.8) -/

/-- The number that some bytes are, the highest first (0xef0c14e6). -/
def fieldAt (data : ByteArray) (pos width : Nat) : Nat :=
  (List.range width).foldl (fun value i => 256 * value + data[pos + i]!.toNat) 0

/-- The entries of a stream for so many objects from a number on, each with its fields one after the other (0xaf048df3, 0x87e44b46). A field
without any bytes has the value that holds then (table 17, 0x2b18a2ef): 1 for the type (0x4fad2043), where table 18 has 0
(`docs/spec-issues/pdf-type-that-is-not-there.md`), and 0 for the last one (table 18). -/
def rowsAt (data : ByteArray) (type second third : Nat) : (count number pos : Nat) → Locations → Except Fault (Locations × Nat)
  | 0, _, pos, locations => .ok (locations, pos)
  | count + 1, number, pos, locations => do
    let width := type + second + third
    if data.size < pos + width then throw ⟨pos, .dataEnd⟩
    let a := fieldAt data (pos + type) second
    let b := fieldAt data (pos + type + second) third
    let location := match if type = 0 then 1 else fieldAt data pos type with
      | 0 => .free a b
      | 1 => .inFile a b
      | 2 => .inStream a b
      | _ => .unknown
    rowsAt data type second third count (number + 1) (pos + width) (← locations.with pos number location)

/-- The numbers of an array that has nothing else in it (0xf339ad85). -/
def naturals? : Option Object → Option (List Nat)
  | some (.array items) => items.mapM Object.natural?
  | _ => none

/-- The entries for all parts that `Index` names, two numbers for each (table 17: 0xb16fde97, 0xcca974fa). -/
def indexed (data : ByteArray) (type second third : Nat) : List Nat → (pos : Nat) → Locations → Except Fault Locations
  | first :: count :: rest, pos, locations => do
    let (locations, next) ← rowsAt data type second third count first pos locations
    indexed data type second third rest next locations
  | [], _, locations => .ok locations
  | [_], pos, _ => .error ⟨pos, .entry⟩

/-- A section that is a stream (0xa86d8c78, 0x614bc649). What its dictionary has is there itself and no reference (0x214a5e4c, 0x8a2f0a6a,
0xf339ad85, 0xe0dd22ff, 0x83408ef0), for nobody knows yet where other objects are; what a trailer has is looked at later and can be one
(0x42823f38). Its data are in no other file (0xf34573a2), and have no filter for encrypted ones (0x45d310fe), for nobody knows yet how a
file is encrypted. The second of the three fields has at least one byte (table 17, 0xb68dac9e). -/
def streamAt (bytes : ByteArray) (pos : Nat) (limits : Limits) : Except Stop Section := do
  let place : Place := { version := ⟨1, 5⟩ }
  let (definition, next) ← definitionAt bytes pos limits
  let trailer := definition.value.entries
  let get (entry : Entry) := Gen.CrossReferenceStream.get place trailer entry
  match definition.data, get Gen.CrossReferenceStream.Type, (trailer.lookup "Length").bind Object.natural?,
      naturals? (get Gen.CrossReferenceStream.W), naturals? (get Gen.CrossReferenceStream.Index) with
  | some start, some (.name "XRef"), some length, some [type, second, third], some index =>
    if second = 0 then throw (.wrong ⟨pos, .section⟩)
    if (← Filter.named place trailer).any (·.1 == "Crypt") then throw (.wrong ⟨pos, .section⟩)
    let (data, _) ← dataAt bytes start length
    return { locations := ← indexed (← decoded place trailer data limits) type second third index 0 {}, trailer }
  | _, _, _, _, _ => throw (.wrong ⟨next, .section⟩)

/-! ## All sections -/

def sectionAt (bytes : ByteArray) (pos : Nat) (limits : Limits) : Except Stop Section :=
  if isAt bytes pos "xref" then tableAt bytes pos limits else streamAt bytes pos limits

/-- The place that an entry of a trailer says, for a section before this one, if it has that entry. What is no place refuses the file, as a
place without a section does, for nobody knows then what is missing (tables 15, 17 and 19: 0x50a79f99, 0xef8c86ea, 0x8500bf3f). -/
def before (trailer : Dictionary) (key : String) : Except Fault (Option Nat) :=
  match trailer.lookup key with
  | some value => match value.natural? with
    | some place => .ok (some place)
    | none => .error ⟨0, .trailerEntry key⟩
  | none => .ok none

/-- The sections from one on, the newest first (7.5.6: 0xe4ec6eab). Each leads to the one before it with `Prev`. Where `XRefStm` names a
stream, that comes between the two (7.5.8.4: 0xf167031e). `seen` has the places of those that are there already: a circle has no end. -/
def sectionsFrom (bytes : ByteArray) (limits : Limits) : (fuel pos : Nat) → (seen : List Nat) → Except Stop (List Section)
  | 0, pos, _ => .error (.wrong ⟨pos, .circle⟩)
  | fuel + 1, pos, seen => do
    if seen.contains pos then throw (.wrong ⟨pos, .circle⟩)
    let own ← sectionAt bytes pos limits
    let hidden ← (← before own.trailer "XRefStm").toList.mapM (streamAt bytes · limits)
    let rest ← match ← before own.trailer "Prev" with
      | some before => sectionsFrom bytes limits fuel before (pos :: seen)
      | none => pure []
    return own :: hidden ++ rest

/-- Where every object is: the newest section that has its number says it (0x15b040f1, 0xf7cf5aba, 0x78852a10). A number above `Size` is of
no object (table 15: 0xda1450eb). -/
def locations (sections : List Section) : Locations :=
  let all := sections.foldl (init := {}) fun all own =>
    own.locations.foldl (init := all) fun all number location => all.insertIfNew number location
  match (sections.head?.bind (·.trailer.lookup "Size")).bind Object.natural? with
  | some size => all.filter fun number _ => number ≤ size
  | _ => all

end Pdf
