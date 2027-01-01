import Compression.Brotli.Stream
import JpegXl.Read

/-!
# Files of boxes (ISO/IEC 18181-2)

A file is a codestream by itself, or boxes, one or more of which have it.
-/

namespace JpegXl

/-- A box (Table 4): its type and what is in it. -/
structure Box where
  type : String
  content : ByteArray
deriving Inhabited

/-- A number whose highest byte comes first, 0 in the place of bytes that aren't there. -/
def bigEndian (data : ByteArray) (i count : Nat) : Nat := (List.range count).foldl (init := 0) fun n k => 256 * n + (data[i + k]?.getD 0).toNat

/-- Four bytes as letters. -/
def letters (data : ByteArray) (i : Nat) : String := String.ofList ((List.range 4).map fun k => Char.ofNat (data[i + k]?.getD 0).toNat)

/-- The boxes from a place on (clause 8). A box whose size is 0 goes on to the end. Bytes that end in the middle of a box give it as far as it is there, and say so. -/
def boxes (data : ByteArray) : (fuel i : Nat) → Except Stop (List Box × Bool)
  | 0, _ => return ([], false)
  | fuel + 1, i => do
    if data.size ≤ i then return ([], true)
    if data.size < i + 8 then return ([], false)
    let short := bigEndian data i 4
    -- A file can also end in the long form of the size.
    if short = 1 && data.size < i + 16 then return ([], false)
    let (size, header) := if short = 1 then (bigEndian data (i + 8) 8, 16) else (short, 8)
    if short = 0 then return ([{ type := letters data (i + 4), content := data.extract (i + 8) data.size }], true)
    if size < header then throw (.wrong "8")
    let own : Box := { type := letters data (i + 4), content := data.extract (i + header) (i + size) }
    if data.size < i + size then return ([own], false)
    let (more, isWhole) ← boxes data fuel (i + size)
    return (own :: more, isWhole)

/-- The index of a frame that stands by itself (9.8): the first byte of the codestream that has it, how long it is till the next one, and how many frames that are shown come till
then. -/
structure IndexEntry where
  first : Nat
  ticks : Nat
  frames : Nat
deriving Repr, DecidableEq, Inhabited

/-- `Varint` (part 1, E.4.2). -/
def varint (data : ByteArray) : (fuel i shift : Nat) → Option (Nat × Nat)
  | 0, _, _ => none
  | fuel + 1, i, shift => do
    let b ← data[i]?
    let low := (b.toNat % 128) <<< shift
    if b < 128 then return (low, i + 1)
    let (high, i) ← varint data fuel (i + 1) (shift + 7)
    return (low + high, i)

/-- Table 9: the numerator and the denominator of the seconds that a tick lasts, and the frames. -/
def readIndex (data : ByteArray) : Except Stop ((Nat × Nat) × Array IndexEntry) := do
  let number (i : Nat) : Except Stop (Nat × Nat) := match varint data 9 i 0 with | some own => .ok own | none => .error (.wrong "9.8")
  let (count, i) ← number 0
  let (numerator, denominator) := (bigEndian data i 4, bigEndian data (i + 4) 4)
  if denominator = 0 || data.size < i + 8 || data.size < count then throw (.wrong "9.8")
  let mut place := i + 8
  let mut first := 0
  let mut all := #[]
  for _ in [0:count] do
    let (offset, i) ← number place
    let (length, i) ← number i
    let (frames, i) ← number i
    first := first + offset
    all := all.push { first, ticks := length, frames }
    place := i
  if place ≠ data.size then throw (.wrong "9.8")
  return ((numerator, denominator), all)

/-- What a file has. -/
structure File where
  codestream : ByteArray
  level : Nat := 5
  /-- The payload of `Exif`, and where the header of TIFF begins in it. -/
  exif : Array (Nat × ByteArray) := #[]
  xml : Array ByteArray := #[]
  jumbf : Array ByteArray := #[]
  index? : Option ((Nat × Nat) × Array IndexEntry) := none
  /-- `jhgm`, with a gain map. -/
  gain? : Option ByteArray := none
  /-- `jbrd`, from which a JPEG file is made again. -/
  jpeg? : Option ByteArray := none
  /-- Whether all of its bytes were there. -/
  isWhole : Bool := true
deriving Inhabited

/-- What a box is by its type: that of its header, or for a compressed one the type that it says itself, by which it counts (9.7). One that is cut before it says it is only a compressed one. -/
def Box.kind (own : Box) : Except Stop String := do
  if own.type ≠ "brob" || own.content.size < 4 then return own.type
  let type := letters own.content 0
  if type = "brob" || type.startsWith "jxl" || type = "jbrd" then throw (.wrong "9.7")
  return type

/-- The types whose boxes are read here and can be compressed. Any other box is passed over whatever is in it (clause 5). -/
def read_ : List String := ["Exif", "xml ", "jumb", "jhgm"]

/-- A box that is compressed is the one that it says (9.7). -/
def unpacked (own : Box) (most : Nat) : Except Stop Box := do
  if own.type ≠ "brob" then return own
  if own.content.size < 4 then throw (.wrong "9.7")
  let type ← own.kind
  if !read_.contains type then return { type, content := .empty }
  let content := Compression.Brotli.decode (own.content.extract 4 own.content.size) { output := some most }
  match content.ended with
  | .done => return { type, content := content.output }
  | .limit _ => throw (.limit "box")
  | _ => throw (.wrong "9.7")

/-- The signature that a file of boxes begins with (9.1), and the box behind it (9.2). -/
def signature : ByteArray := ⟨#[0, 0, 0, 0x0C, 0x4A, 0x58, 0x4C, 0x20, 0x0D, 0x0A, 0x87, 0x0A]⟩
def fileType : ByteArray := ⟨#[0, 0, 0, 0x14, 0x66, 0x74, 0x79, 0x70, 0x6A, 0x78, 0x6C, 0x20, 0, 0, 0, 0, 0x6A, 0x78, 0x6C, 0x20]⟩

/-- Reads a file of either form (clauses 4 and 9). What is compressed may have `most` bytes. -/
def File.read (data : ByteArray) (most : Nat := 2 ^ 26) : Except Stop File := do
  if data.extract 0 12 ≠ signature then return { codestream := data }
  if data.size < 32 then throw .short
  if data.extract 12 32 ≠ fileType then throw (.wrong "9.2")
  let (all, isWhole) ← boxes data data.size 32
  let packed ← all.mapM Box.kind
  let once (type clause : String) : Except Stop Unit := if 1 < packed.count type then throw (.wrong clause) else return ()
  once "jxll" "9.3"
  once "jxlc" "9.9"
  once "jxli" "9.8"
  once "jhgm" "9.11"
  once "jbrd" "9.12"
  if packed.contains "jxll" && packed.head? ≠ some "jxll" then throw (.wrong "9.3")
  if packed.contains "JXL " then throw (.wrong "9.1")
  if packed.contains "ftyp" then throw (.wrong "9.2")
  if packed.contains "jxlc" && packed.contains "jxlp" then throw (.wrong "9.9")
  -- The parts of a codestream come in their order, and the last one says that it is the last.
  let parts := all.filter (·.type = "jxlp")
  let indices := parts.map fun own => bigEndian own.content 0 4
  if parts.any (·.content.size < 4) || indices.zipIdx.any (fun (n, k) => n % 2 ^ 31 ≠ k) || indices.dropLast.any (2 ^ 31 ≤ ·) || (isWhole && indices.getLast?.any (· < 2 ^ 31)) then
    throw (.wrong "9.10")
  let codestream := match all.find? (·.type = "jxlc") with
    | some own => own.content
    | none => parts.foldl (init := .empty) fun all own => all ++ own.content.extract 4 own.content.size
  if isWhole && codestream.isEmpty then throw (.wrong "4")
  let mut own : File := { codestream, isWhole }
  for box in all do
    -- What is compressed and not whole can't be read.
    let box ← if isWhole || box.type ≠ "brob" then unpacked box most else pure box
    match box.type with
    | "jxll" => own := { own with level := (box.content[0]?.getD 5).toNat }
    | "Exif" => if 4 ≤ box.content.size then own := { own with exif := own.exif.push (bigEndian box.content 0 4, box.content.extract 4 box.content.size) } else throw (.wrong "9.5")
    | "xml " => own := { own with xml := own.xml.push box.content }
    | "jumb" => own := { own with jumbf := own.jumbf.push box.content }
    | "jxli" => own := { own with index? := some (← readIndex box.content) }
    | "jhgm" => own := { own with gain? := some box.content }
    | "jbrd" => own := { own with jpeg? := some box.content }
    | _ => pure ()
  return own

end JpegXl
