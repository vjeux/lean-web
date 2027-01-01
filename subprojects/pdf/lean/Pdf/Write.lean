import Crypto.Hash.Md
import Pdf.File
import Pdf.TextString

/-!
# Writing a file (ISO 32000-2, 7.3 and 7.5)

Much of clause 7 says how a file has to be written. Here that is done, for what makes files: the tests, the comparisons with viewers, and a
page that is printed. What a reader has to take is more, since others write in other ways.
-/

namespace Pdf.Write

def ascii (text : String) : List UInt8 := text.toUTF8.toList

/-- The decimal digits of a number, at least so many. -/
def digits (n : Nat) (atLeast : Nat := 1) : List UInt8 :=
  let all := (Nat.toDigits 10 n).map fun c => c.toNat.toUInt8
  List.replicate (atLeast - all.length) '0'.toUInt8 ++ all

def twoHexadecimal (c : UInt8) : List UInt8 :=
  let digit (n : Nat) : UInt8 := (if n < 10 then '0'.toNat + n else 'A'.toNat + n - 10).toUInt8
  [digit (c.toNat / 16), digit (c.toNat % 16)]

/-! ## Objects (7.3) -/

def integer (n : Int) : List UInt8 := (if n < 0 then ['-'.toUInt8] else []) ++ digits n.natAbs

/-- A real with all of its digits behind the point: none has so many that the denominator does not say how many. There is always one, so
that it is a real when it is read again. Only a finite decimal can be written. -/
def real? (x : Rat) : Option (List UInt8) :=
  match (List.range (x.den.log2 + 1)).find? fun k => 10 ^ k % x.den == 0 with
  | some k =>
    let k := max k 1
    let all := x.num.natAbs * (10 ^ k / x.den)
    some ((if x.num < 0 then ['-'.toUInt8] else []) ++ digits (all / 10 ^ k) ++ ['.'.toUInt8] ++ digits (all % 10 ^ k) k)
  | none => none

/-- A literal string (7.3.4.2). Parentheses and `\` stand behind a `\`, whether they are balanced or not (0x41ad6872), and so does the
number of what is no printable character (0x70c4040d), always with three digits, since a digit can follow (0x8b8739ab). An encrypted string
is written like that, too (0x5cccd8c5). -/
def string (bytes : ByteArray) : List UInt8 :=
  '('.toUInt8 :: (bytes.toList.flatMap fun c =>
    if c == '('.toUInt8 || c == ')'.toUInt8 || c == '\\'.toUInt8 then ['\\'.toUInt8, c]
    else if ' '.toUInt8 ≤ c && c ≤ '~'.toUInt8 then [c]
    else '\\'.toUInt8 :: ([c.toNat / 64, c.toNat / 8 % 8, c.toNat % 8].map fun n => ('0'.toNat + n).toUInt8)) ++ [')'.toUInt8]

/-- A name (7.3.5: 0x252bb889, 0xea0896ec): regular characters from `!` to `~` as they are, but for `#`, and all others by their numbers
(0xf484c154, 0xe4cb8dba, 0x2a50647d, 0x8b99b49b). The character 0 can't be in one. -/
def name? (name : String) : Option (List UInt8) := do
  guard (name.toList.all fun c => c.toNat ≠ 0 && c.toNat < 256)
  let one (c : UInt8) : List UInt8 :=
    if isRegular c && '!'.toUInt8 ≤ c && c ≤ '~'.toUInt8 && c != '#'.toUInt8 then [c] else '#'.toUInt8 :: twoHexadecimal c
  return '/'.toUInt8 :: name.toList.flatMap fun c => one c.toNat.toUInt8

def space : List UInt8 := [' '.toUInt8]

def reference (number generation : Nat) (word : String) : List UInt8 := digits number ++ space ++ digits generation ++ space ++ ascii word

/-- A string that people read (7.9.2.2): in PDFDocEncoding where that has the characters below 128 at their own places, and otherwise in
UTF-16 behind its mark. -/
def text (text : String) : Object :=
  let isPlain (c : Char) : Bool := c.toNat < 128 && docCharacter? c.toNat.toUInt8 = some c
  let units (c : Char) : List Nat := if c.toNat < 0x10000 then [c.toNat]
    else [0xD800 + (c.toNat - 0x10000) / 1024, 0xDC00 + (c.toNat - 0x10000) % 1024]
  let bytes (unit : Nat) : List UInt8 := [(unit / 256).toUInt8, (unit % 256).toUInt8]
  if text.toList.all isPlain then .string text.toUTF8 else .string ⟨((0xFEFF :: text.toList.flatMap units).flatMap bytes).toArray⟩

/-- spec 070 FR3: what is written as a text reads as that text, with a character that only UTF-16 has, and with one below 32, which
PDFDocEncoding has as an accent. -/
theorem texts_are_read_as_written : ["Ada", "é", "𝄞 a", "a\x18"].all (fun one => match text one with
    | .string bytes => (characters bytes) = one.toList
    | _ => false) = true := by decide +kernel

mutual

/-- An object with a space between every two parts, which separates all of them (7.2.3). A stream is none that can stand in another object
(7.3.8.1: 0x5dbb1769), and an entry with the value null is the same as none (7.3.7: 0xb83fbf01). -/
def object? : Object → Option (List UInt8)
  | .null => some (ascii "null")
  | .boolean value => some (ascii (if value then "true" else "false"))
  | .integer value => some (integer value)
  | .real value => real? value
  | .string bytes => some (string bytes)
  | .name name => name? name
  | .array items => (items? items).map fun items => ascii "[" ++ items ++ ascii "]"
  | .dictionary entries => (entries? entries).map fun entries => ascii "<<" ++ entries ++ ascii ">>"
  | .reference number generation => some (reference number generation "R")
  | .stream .. => none

def items? : List Object → Option (List UInt8)
  | [] => some []
  | item :: rest => do return (← object? item) ++ space ++ (← items? rest)

def entries? : Dictionary → Option (List UInt8)
  | [] => some []
  | (key, value) :: rest => do return (← name? key) ++ space ++ (← object? value) ++ space ++ (← entries? rest)

end

/-- An indirect object with its number and its generation (7.3.10). A stream has its data between `stream`, with one LINE FEED behind it
(7.3.8.1: 0x78763dc1), and `endstream`, which stands in a line of its own (0x5654d42b), and its dictionary says how long they are (7.3.8.2:
0x944964ee, 0xbcc16c31). -/
def definition? (number generation : Nat) : Object → Option (List UInt8)
  | .stream entries data => do
    let entries := entries.filter (·.1 != "Length") ++ [("Length", .integer data.size)]
    let head := reference number generation "obj\n" ++ (← object? (.dictionary entries))
    return head ++ ascii "\nstream\n" ++ data.toList ++ ascii "\nendstream\nendobj\n"
  | value => do return reference number generation "obj\n" ++ (← object? value) ++ ascii "\nendobj\n"

/-- What is done with an object before it is written, by its number and its generation: nothing, or its encryption (`Pdf.Encrypt`). -/
abbrev Seal := (number generation : Nat) → Object → Option Object

/-! ## A new file (7.5.1 to 7.5.5) -/

/-- What is written of a file, and where the objects of its next section are. -/
structure Draft where
  bytes : ByteArray := .empty
  places : List (Nat × Location) := []

def Draft.add (draft : Draft) (more : List UInt8) : Draft := { draft with bytes := draft.bytes ++ ⟨more.toArray⟩ }

def Draft.define? (draft : Draft) (number generation : Nat) (value : Object) : Option Draft := do
  let next := draft.add (← definition? number generation value)
  return { next with places := draft.places ++ [(number, .inFile draft.bytes.size generation)] }

/-- The version, in a line of its own (7.5.2: 0x47081f2e, 0x9fc6babf), and a second line with four bytes above 127 (0xfbbf2334). -/
def header (version : Version) : List UInt8 :=
  ascii "%PDF-" ++ digits version.major ++ ascii "." ++ digits version.minor ++ ascii "\n%" ++ [0xE2, 0xE3, 0xCF, 0xD3] ++ ascii "\n"

/-- An entry of a table, 20 bytes with the end of its line (7.5.4: 0xe1b51cc6, 0xeb301fd9, 0x0047150b, 0xa66202a9). -/
def tableEntry : Location → List UInt8
  | .free next generation => digits next 10 ++ space ++ digits generation 5 ++ ascii " f \n"
  | .inFile offset generation => digits offset 10 ++ space ++ digits generation 5 ++ ascii " n \n"
  -- What a table can't say is hidden there (7.5.8.4).
  | _ => digits 0 10 ++ space ++ digits 65535 5 ++ ascii " f \n"

/-- Entries in the order of their numbers, in parts without a gap (0x0f312ac8, 0x44f49214). -/
def parts : List (Nat × Location) → List (Nat × List Location)
  | [] => []
  | (number, location) :: rest =>
    match parts rest with
    | (first, locations) :: others =>
      if first = number + 1 then (number, location :: locations) :: others else (number, [location]) :: (first, locations) :: others
    | [] => [(number, [location])]

/-- The numbers that nobody uses, as a list in which each has the next one, from 0 on and back to it (0xc9e78cdd, 0x55daaf0b). The number 0
has the generation 65535. -/
def freeList (generations : List (Nat × Nat)) : List (Nat × Location) :=
  let numbers := (generations.map (·.1)).drop 1 ++ [0]
  (generations.zip numbers).map fun ((number, generation), next) => (number, .free next generation)

/-- The last three lines (7.5.5: 0x0870473f, 0x82152a82; 7.5.6: 0x62268de4). -/
def Draft.finish (draft : Draft) (section' : Nat) : ByteArray :=
  (draft.add (ascii "startxref\n" ++ digits section' ++ ascii "\n%%EOF\n")).bytes

/-- A table with a trailer. `free` has the entries of numbers that nobody uses. -/
def Draft.withTable? (draft : Draft) (free : List (Nat × Location)) (trailer : Dictionary) : Option ByteArray := do
  let all := (draft.places ++ free).mergeSort fun a b => a.1 ≤ b.1
  let lines := (parts all).flatMap fun (first, locations) =>
    digits first ++ space ++ digits locations.length ++ ascii "\n" ++ locations.flatMap tableEntry
  let next := draft.add (ascii "xref\n" ++ lines ++ ascii "trailer\n" ++ (← object? (.dictionary trailer)) ++ ascii "\n")
  return next.finish draft.bytes.size

/-- The entries of a trailer with some of them set anew. -/
def set (entries new : Dictionary) : Dictionary := entries.filter (fun (key, _) => (new.lookup key).isNone) ++ new

/-- The identifiers of a file that is being written, which stands in `bytes` so far (14.4): a trailer that says them keeps them. In a new file
both are the same (0xa852e289), and in an update the first one stays what it was (0x0137b147), and the second one is of this state
(0x52af5264). A new one is the checksum of what is written, so that two files have different ones (0xdcdc1682). -/
def identified (trailer : Dictionary) (bytes : ByteArray) (before : Option Dictionary := none) : Dictionary :=
  let own := Object.string (Crypto.Md5.digest { bytes })
  let has (key : String) (of : Dictionary) : Option Object := of.lookup key
  match before, before.bind (has "ID") with
  | none, _ => if (has "ID" trailer).isSome then trailer else trailer ++ [("ID", .array [own, own])]
  | some _, old =>
    if (has "ID" trailer) != old then trailer
    else set trailer [("ID", .array [match old with | some (.array (first :: _)) => first | _ => own, own])]

/-- How many numbers there are: one more than the greatest that is used (table 15: 0x245a81e7; table 17: 0x6a495d7f, 0x822199c0). -/
def size (numbers : List Nat) : Nat := numbers.foldl (fun size number => max size (number + 1)) 1

/-- Whether objects can have these numbers: each is positive, and no two have the same one (7.3.10; 7.5.4, 0x6e963f72). -/
def areNumbers (numbers : List Nat) : Bool := !numbers.contains 0 && decide numbers.Nodup

/-- A new file (7.5.1: 0x026bcfae), whose objects are in this order and all have the generation 0 (7.3.10: 0x160a114e; 7.5.4: 0x27066cc0).
Its table has one part with an entry for each number from 0 to the greatest one, also for those that no object has (0xb1a19680,
0x57bb7865). -/
def file? (version : Version) (objects : List (Nat × Object)) (trailer : Dictionary) (encrypt : Seal := fun _ _ => some) :
    Option ByteArray := do
  guard (areNumbers (objects.map (·.1)))
  let draft : Draft := ({} : Draft).add (header version)
  let draft ← objects.foldlM (init := draft) fun draft (number, value) => do draft.define? number 0 (← encrypt number 0 value)
  let size := size (objects.map (·.1))
  let unused := (List.range size).filter fun number => number = 0 || !(objects.any (·.1 = number))
  draft.withTable? (freeList (unused.map fun number => (number, if number = 0 then 65535 else 0)))
    (identified (set trailer [("Size", .integer size)]) draft.bytes)

/-! ## Objects and sections in streams (7.5.7, 7.5.8) -/

/-- The bytes of a number, the highest first (7.5.8.3: 0xef0c14e6). -/
def bytesOf (value width : Nat) : List UInt8 := (List.range width).map fun i => (value >>> (8 * (width - 1 - i))).toUInt8

/-- An object stream (7.5.7: 0x4c163436): pairs with the number of each object and its place behind the first one, in the order of the
places (0xd45bf8c0, 0x21283def), with white space between all of them (0x84edf864), and then the objects. The first one stands right behind
the last pair and white space (0xf13078a0, 0x16dddc8b). No reference stands alone there (0x315455a0). Which others can't stand there
`mayBeInside` says. -/
def objectStream? (objects : List (Nat × Object)) : Option Object := do
  guard (objects.all fun (_, value) => !(value matches .reference ..) && !(value matches .stream ..))
  let (pairs, data) ← objects.foldlM (init := (([], []) : List UInt8 × List UInt8)) fun (pairs, data) (number, value) => do
    return (pairs ++ digits number ++ space ++ digits data.length ++ space, data ++ (← object? value) ++ space)
  return .stream [("Type", .name "ObjStm"), ("N", .integer objects.length), ("First", .integer pairs.length)] ⟨(pairs ++ data).toArray⟩

/-- An entry of a section that is a stream, with fields of one, four and two bytes (table 18: 0xfe95d6e6, 0x8a09cadf, 0xe9e656d7,
0x238877f2). -/
def streamEntry : Location → List UInt8
  | .free next generation => [0] ++ bytesOf next 4 ++ bytesOf generation 2
  | .inFile offset generation => [1] ++ bytesOf offset 4 ++ bytesOf generation 2
  | .inStream stream index => [2] ++ bytesOf stream 4 ++ bytesOf index 2
  | .unknown => [255] ++ bytesOf 0 6

/-- The entries that a section has as a stream, which it can't have as a table: those of every stream and those of table 17 alone. -/
def onlyInStreams : List String :=
  (Gen.Stream.entries ++ Gen.CrossReferenceStream.entries).flatMap (·.key.names) |>.filter fun key => !["Size", "Prev"].contains key

/-- The end of a file with a section that is a stream (7.5.8.1: 0xa86d8c78, 0x9bac4eb0), which has a number of its own and an entry for
itself (7.5.8.3: 0x1a451d79, 0xdfeb989a). `Index` has the parts in the order of their numbers, none twice (table 17: 0x58b30d6e,
0x6e963f72), and `W` says how many bytes each of the three fields has (0xcfaebe39, 0x5e4138ba). `count` is how many numbers there are
(0x6a495d7f). -/
def Draft.withStream? (draft : Draft) (number count : Nat) (free : List (Nat × Location)) (trailer : Dictionary) : Option ByteArray := do
  let place := draft.bytes.size
  let all := (draft.places ++ free ++ [(number, Location.inFile place 0)]).mergeSort fun a b => a.1 ≤ b.1
  let parts := parts all
  let index := parts.flatMap fun (first, locations) => [Object.integer first, .integer locations.length]
  let entries := set (trailer.filter fun (key, _) => !onlyInStreams.contains key) [("Type", .name "XRef"), ("Size", .integer count),
    ("Index", .array index), ("W", .array [.integer 1, .integer 4, .integer 2])]
  let next ← draft.define? number 0 (.stream entries ⟨(parts.flatMap fun (_, locations) => locations.flatMap streamEntry).toArray⟩)
  return next.finish place

/-- Whether an object of a new file can stand in an object stream (0x5f1ba9d7): no stream (0xba969f58) and no reference alone, and where
the trailer leads to them not the encryption dictionary (0xace41bad) and, in a file that has one, not the catalog (0x528c12ed; 7.7.2,
0x070be61b). All generations of a new file are 0 (0x68dc2424), and the length of an object stream stands in its dictionary itself
(0x8b72bffd). The file is not a linearized one, in which the catalog and the pages would be none of them either (0x20d4517c; 7.5.8.1,
0x649fa6b6). -/
def mayBeInside (trailer : Dictionary) (number : Nat) (value : Object) : Bool :=
  let named (key : String) : Option Nat := ((trailer.lookup key).bind Object.reference?).map (·.1)
  !(value matches .stream .. | .reference ..) && named "Encrypt" != some number
    && !((trailer.lookup "Encrypt").isSome && named "Root" == some number)

/-- A new file whose objects are in streams, so many in each, but for those that can't be (`mayBeInside`) and for what `outside` names. The
streams have new numbers (0xc9ddf8f1), and an entry each, though nothing refers to them (0x515374a2). In an encrypted file each of them is
encrypted as a whole, and what is in it not once more (0x38d2b6a5). -/
def compressedFile? (version : Version) (objects : List (Nat × Object)) (trailer : Dictionary) (outside : List Nat := [])
    (each : Nat := 100) (encrypt : Seal := fun _ _ => some) : Option ByteArray := do
  guard (areNumbers (objects.map (·.1)))
  let (inside, others) := objects.partition fun (number, value) => mayBeInside trailer number value && !outside.contains number
  let draft := ({} : Draft).add (header version)
  let draft ← others.foldlM (init := draft) fun draft (number, value) => do draft.define? number 0 (← encrypt number 0 value)
  let first := size (objects.map (·.1))
  let groups := (List.range (inside.length / max each 1 + 1)).filterMap fun i =>
    let own := (inside.drop (i * max each 1)).take (max each 1)
    if own.isEmpty then none else some (first + i, own)
  let draft ← groups.foldlM (init := draft) fun draft (number, own) => do
    let next ← draft.define? number 0 (← encrypt number 0 (← objectStream? own))
    let places := (own.zip (List.range own.length)).map fun ((inside, _), index) => (inside, Location.inStream number index)
    return { next with places := next.places ++ places }
  let unused := (List.range first).filter fun number => number = 0 || !(objects.any (·.1 = number))
  let own := first + groups.length
  draft.withStream? own (own + 1) (freeList (unused.map fun number => (number, if number = 0 then 65535 else 0)))
    (identified trailer draft.bytes)

/-! ## An update (7.5.6) -/

/-- The free numbers from one on, in the order of their list, each once, also where a file has them in a circle. -/
def following (left : Locations) (number : Nat) : List Nat :=
  if number = 0 then []
  else if is : left.contains number then
    have := size_erase_lt is
    match left[number]? with
    | some (.free next _) => number :: following (left.erase number) next
    | _ => []
  else []
termination_by left.size

/-- What an update says of the numbers of a file. -/
structure Update where
  /-- The objects that change or are new, each with its generation. -/
  objects : List (Nat × Nat × Object)
  /-- The entries of free numbers in its section. -/
  free : List (Nat × Location)
  /-- How many numbers there are behind it. -/
  count : Nat

/-- What an update says, whose section has the number `own?` if it is a stream.

- An object that was there keeps its generation, and so does one whose number was free: the entry said which is next (7.5.4: 0x20959093).
- A number whose object is gone is free from then on, and its next object has a generation more (0x8a29640a, 0xc4a41de7, 0x2d0fc50c), up to
  65535. It stands at the beginning of the list of those that are free. One that nobody uses stays as it is.
- Numbers between those of the file and a new one are free from then on as well, for the sections have an entry for each number up to the
  greatest (0x57bb7865).
- Of the free numbers only those have an entry that are new among them, or whose next one is another one than before (0x82261aaf). The one
  of 0 is always there, as in all updates of H.7.

Nothing comes out for two objects with one number, for a free number with the generation 65535, which is never used again (0xea78f40b), and
for an object stream with any free number, for it has to have a new one (7.5.7: 0xc9ddf8f1, 0x2351b021). -/
def Update.of? (before : File) (changed : List (Nat × Object)) (gone : List Nat) (own? : Option Nat := none) : Option Update := do
  let known := locations before.sections
  let generation (number : Nat) : Nat := match known[number]? with
    | some (.inFile _ generation) | some (.free _ generation) => generation
    | _ => 0
  let isFree (number : Nat) : Bool := (known[number]? : Option Location) matches some (.free ..)
  let gone := gone.eraseDups.filter fun number => number ≠ 0 && known.contains number && !isFree number
  guard (areNumbers (changed.map (·.1) ++ gone ++ own?.toList))
  guard (changed.all fun (number, value) =>
    !(isFree number && (65535 ≤ generation number || value.entries.lookup "Type" == some (.name "ObjStm"))))
  let used := changed.map (·.1) ++ own?.toList
  let first := max (size (known.foldl (init := []) fun numbers number _ => number :: numbers))
    (((before.trailer.lookup "Size").bind Object.natural?).getD 1)
  let count := max (size used) first
  let list := following known (match (known[0]? : Option Location) with | some (.free next _) => next | _ => 0)
  let free := (0, 65535) :: gone.map (fun number => (number, min 65535 (generation number + 1)))
    ++ (list.filter (!used.contains ·)).map (fun number => (number, generation number))
    ++ ((List.range' first (count - first)).filter (!used.contains ·)).map (·, 0)
  return { objects := changed.map fun (number, value) => (number, generation number, value), count
           free := (freeList free).filter fun (number, location) => number = 0 || known[number]? != some location }

/-- An update behind a file, of which nothing changes (0x63a500f7): objects that are new or others than before, and numbers whose objects
are gone. Only these have an entry in its section (0x82261aaf), which is one more and stands at the end (7.5.4: 0x3ff2601b; 7.5.8.4:
0x77944be0), and `Update.of?` says which. Places are counted from the header on, whatever stands before it.

- The section is of the kind that the last one of the file has: behind a stream it is one, too, for a file that has its sections in streams
  has no `xref` and no `trailer` any more (7.5.8.1, 0x9bac4eb0). It gets a new number, the one behind all others.
- The trailer has all entries of the one before (0xc2fcde6f) but for `Prev`, which leads to the section before (0xe4ec6eab), for those that
  only a stream has, and for `XRefStm`: the section before has that still, and here it would bring objects back that later updates have
  changed (7.5.8.4, 0xf167031e; `docs/spec-issues/pdf-update-of-a-hybrid-file.md`).
- `ID` keeps its first string and gets a new second one (`identified`), unless `trailer` has others.
- The catalog that holds then can't have a lower version than the one before (0xc44570bc): nothing comes out where it has. -/
def update? (bytes : ByteArray) (before : File) (changed : List (Nat × Object)) (gone : List Nat) (trailer : Dictionary := [])
    (encrypt : Seal := fun _ _ => some) : Option ByteArray := do
  let last ← (lastSection before.bytes).toOption
  let isStream := !isAt before.bytes last "xref"
  let plain ← Update.of? before changed gone
  let update ← if isStream then Update.of? before changed gone (own? := plain.count) else pure plain
  let trailer := set (before.trailer.filter fun (key, _) => key != "XRefStm" && !onlyInStreams.contains key)
    (trailer ++ [("Size", .integer update.count), ("Prev", .integer last)])
  let after : File := { before with
    sections := [{ locations := {}, trailer }]
    objects := update.objects.foldl (init := before.objects.filter fun (number, _) _ => !gone.contains number)
      fun all (number, generation, value) => all.insert (number, generation) value }
  guard !((compare after.place.version before.place.version).isLT)
  -- `%%EOF` stands in a line of its own, also when something follows.
  let draft : Draft := { bytes := before.bytes }
  let draft := if before.bytes[before.bytes.size - 1]?.any isLineEnd then draft else draft.add (ascii "\n")
  let draft ← update.objects.foldlM (init := draft) fun draft (number, generation, value) => do
    draft.define? number generation (← encrypt number generation value)
  let trailer := identified trailer draft.bytes (before := before.trailer)
  let all ← if isStream then draft.withStream? plain.count update.count update.free trailer else draft.withTable? update.free trailer
  return bytes.extract 0 (bytes.size - before.bytes.size) ++ all

end Pdf.Write
