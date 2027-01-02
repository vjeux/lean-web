import Net.Gen.Registries.Qpack
import Net.Http.Hpack

/-!
# QPACK

How HTTP/3 writes a list of fields in few bytes (RFC 9204): as HPACK does, but so that the sections of several streams can come in any order. What changes the dynamic table goes over a stream of its own, and each section says how
much of the table it needs. Numbers and strings are those of HPACK (RFC 9204, 4.1).

`Instruction` and `Answer` are what goes over these two streams, and `Line` is a field in a section. `Decoder` reads the sections of the peer and answers; `Encoder` keeps what the peer may still need of its own table, and writes
sections, with what it chooses.
-/

namespace Net.Qpack

open Net.Http (Field Fields)
open Net.Hpack (Limits huffman readHuffman readNumber tree writeNumber)

/-! ## What can be wrong -/

/-- The errors of a connection that RFC 9204, 6 has, each with a number in a registry of HTTP/3. [RFC 9204: 6/2 to 4; 8/1, 2; 8.3/1 to 4] -/
inductive Error where
  /-- "The decoder failed to interpret an encoded field section and is not able to continue decoding that field section" (RFC 9204, 6). -/
  | decompression
  /-- "The decoder failed to interpret an encoder instruction received on the encoder stream" (RFC 9204, 6). -/
  | encoderStream
  /-- "The encoder failed to interpret a decoder instruction received on the decoder stream" (RFC 9204, 6). -/
  | decoderStream
deriving DecidableEq, Repr

def Error.code : Error → Nat
  | .decompression => ErrorCode.QPACK_DECOMPRESSION_FAILED
  | .encoderStream => ErrorCode.QPACK_ENCODER_STREAM_ERROR
  | .decoderStream => ErrorCode.QPACK_DECODER_STREAM_ERROR

/-- What is read from some bytes: a value and those behind it, or that it is not all there, or nothing that it could be. A number has up to 62 bits, and so has nine bytes behind its first one at most; a longer one, and a string that is
longer than the limit, is larger than what the reader takes, which is an error where it stands. [RFC 9204: 4.1.1/2, 4; 7.4/1 to 5] -/
inductive Read (α : Type) where
  | more
  | wrong
  | done (own : α) (rest : List UInt8)
deriving DecidableEq, Repr

def Read.bind {α β : Type} (own : Read α) (next : α → List UInt8 → Read β) : Read β :=
  match own with
  | .more => .more
  | .wrong => .wrong
  | .done value rest => next value rest

def Read.map {α β : Type} (f : α → β) (own : Read α) : Read β := own.bind fun value rest => .done (f value) rest

/-- What a decoder takes. [RFC 9204: 4.1.1/4; 7.4/2 to 4] -/
def limits : Limits := { number := 2 ^ 62 - 1, octets := 9 }

/-- A number in the last `bits` bits of the first byte, and in those behind it (RFC 9204, 4.1.1). -/
def number (bits : Nat) : List UInt8 → Read Nat
  | [] => .more
  | first :: rest => match readNumber limits bits first rest with
    | .ok (n, rest) => .done n rest
    | .error .short => .more
    | .error _ => .wrong

/-- A string in an "N-bit prefix string literal": a bit that says whether it is in HPACK's code, and how long it is as a number in the N-1 bits behind it; then its bytes (RFC 9204, 4.1.2). `most` is how long it may get.
[RFC 9204: 4.1.2/1, 4, 5, 7 to 11; 7.4/3] -/
def string (most bits : Nat) (all : List UInt8) : Read (Bytes × Bool) :=
  match all with
  | [] => .more
  | first :: _ =>
    let isHuffman := first.toNat / 2 ^ (bits - 1) % 2 = 1
    (number (bits - 1) all).bind fun length rest =>
      if most < length then .wrong
      else if rest.length < length then .more
      else
        let data := rest.take length
        match if isHuffman then (readHuffman tree tree [] (data.flatMap Hpack.bitsOfByte)).toOption else some data with
        | some own => if most < own.length then .wrong else .done (⟨own.toArray⟩, isHuffman) (rest.drop length)
        | none => .wrong

/-- How a string is written: `flags` are the bits in front of it. -/
def writeString (flags bits : Nat) (own : Bytes) (isHuffman : Bool) : List UInt8 :=
  let data := if isHuffman then huffman own else own.toList
  writeNumber (flags + if isHuffman then 2 ^ (bits - 1) else 0) (bits - 1) data.length ++ data

/-! ## The two streams -/

/-- Where a name stands: in the static table, whose indices begin at 0, or in the dynamic one. [RFC 9204: 3/1; 3.1/2, 6] -/
inductive Place where
  | static (index : Nat)
  | dynamic (index : Nat)
deriving DecidableEq, Repr

/-- What an encoder says on its stream, of type 0x02, one behind the other and without frames (RFC 9204, 4.3). Dynamic places are relative: 0 is the newest entry. [RFC 9204: 3.2.5/1, 3, 6; 4.2/2, 3] -/
inductive Instruction where
  /-- "Set Dynamic Table Capacity": `001`, and the capacity in five bits and more. [RFC 9204: 4.3.1/1 to 3] -/
  | capacity (most : Nat)
  /-- "Insert with Name Reference": `1`, whether the table is the static one, and the place in six bits and more; and a value. [RFC 9204: 4.3.2/1 to 6] -/
  | named (name : Place) (value : Bytes) (isHuffman : Bool)
  /-- "Insert with Literal Name": `01`, and the name as a string in six bits; and a value. [RFC 9204: 4.3.3/1 to 3] -/
  | literal (name : Bytes) (isHuffman : Bool) (value : Bytes) (isValueHuffman : Bool)
  /-- "Duplicate": `000`, and the place in five bits and more. [RFC 9204: 4.3.4/1 to 4] -/
  | duplicate (index : Nat)
deriving DecidableEq, Repr

def Instruction.write : Instruction → List UInt8
  | .capacity most => writeNumber 0x20 5 most
  | .named (.static index) value isHuffman => writeNumber 0xc0 6 index ++ writeString 0 8 value isHuffman
  | .named (.dynamic index) value isHuffman => writeNumber 0x80 6 index ++ writeString 0 8 value isHuffman
  | .literal name isHuffman value isValueHuffman => writeString 0x40 6 name isHuffman ++ writeString 0 8 value isValueHuffman
  | .duplicate index => writeNumber 0 5 index

/-- The first instruction of some bytes. -/
def Instruction.read (most : Nat) : List UInt8 → Read Instruction
  | [] => .more
  | first :: more =>
    let all := first :: more
    if 0x80 ≤ first then
      (number 6 all).bind fun index rest => (string most 8 rest).map fun (value, isHuffman) =>
        .named (if first &&& 0x40 != 0 then .static index else .dynamic index) value isHuffman
    else if 0x40 ≤ first then
      (string most 6 all).bind fun (name, isHuffman) rest => (string most 8 rest).map fun (value, isValueHuffman) => .literal name isHuffman value isValueHuffman
    else if 0x20 ≤ first then (number 5 all).map .capacity
    else (number 5 all).map .duplicate

/-- What a decoder answers on its stream, of type 0x03 (RFC 9204, 4.4). [RFC 9204: 4.2/4, 5] -/
inductive Answer where
  /-- "Section Acknowledgment": `1`, and the stream's ID in seven bits and more. [RFC 9204: 4.4.1/2, 4, 5] -/
  | section_ (stream : Nat)
  /-- "Stream Cancellation": `01`, and the stream's ID in six bits and more. [RFC 9204: 4.4.2/2, 4, 5] -/
  | cancelled (stream : Nat)
  /-- "Insert Count Increment": `00`, and how many more in six bits and more. [RFC 9204: 4.4.3/1, 4] -/
  | inserts (more : Nat)
deriving DecidableEq, Repr

def Answer.write : Answer → List UInt8
  | .section_ stream => writeNumber 0x80 7 stream
  | .cancelled stream => writeNumber 0x40 6 stream
  | .inserts more => writeNumber 0 6 more

def Answer.read : List UInt8 → Read Answer
  | [] => .more
  | first :: more =>
    if 0x80 ≤ first then (number 7 (first :: more)).map .section_
    else if 0x40 ≤ first then (number 6 (first :: more)).map .cancelled
    else (number 6 (first :: more)).map .inserts

/-! ## Lines of a section -/

/-- Where an entry stands that a section names. In the dynamic table it is counted from the section's Base: down from it, or up, "post-Base". [RFC 9204: 3.2.5/8, 10, 12; 3.2.6/1, 4] -/
inductive Reference where
  | static (index : Nat)
  | relative (index : Nat)
  | postBase (index : Nat)
deriving DecidableEq, Repr

/-- A field as a section has it: "Each representation corresponds to a single field line", and none changes the tables (RFC 9204, 4.5). `isNever` is the bit N: no intermediary may put such a field into a table.
[RFC 9204: 4.5/2, 3; 4.5.4/6; 4.5.5/5; 4.5.6/5] -/
inductive Line where
  /-- `1T`, or `0001` for a place behind the Base. [RFC 9204: 4.5.2/1, 2, 4 to 6; 4.5.3/1, 2, 4, 5] -/
  | indexed (of_ : Reference)
  /-- `01NT`, or `0000N` for a place behind the Base: only the name is taken from there. [RFC 9204: 4.5.4/1, 2, 4, 6, 9 to 12; 4.5.5/1, 2, 4 to 7] -/
  | named (of_ : Reference) (isNever : Bool) (value : Bytes) (isHuffman : Bool)
  /-- `001N`, and the name as a string in four bits. [RFC 9204: 4.5.6/1, 2, 4 to 6] -/
  | literal (isNever : Bool) (name : Bytes) (isHuffman : Bool) (value : Bytes) (isValueHuffman : Bool)
deriving DecidableEq, Repr

def Line.write : Line → List UInt8
  | .indexed (.static index) => writeNumber 0xc0 6 index
  | .indexed (.relative index) => writeNumber 0x80 6 index
  | .indexed (.postBase index) => writeNumber 0x10 4 index
  | .named of_ isNever value isHuffman =>
    (match of_ with
      | .static index => writeNumber (0x50 + if isNever then 0x20 else 0) 4 index
      | .relative index => writeNumber (0x40 + if isNever then 0x20 else 0) 4 index
      | .postBase index => writeNumber (if isNever then 0x08 else 0) 3 index) ++ writeString 0 8 value isHuffman
  | .literal isNever name isHuffman value isValueHuffman => writeString (0x20 + if isNever then 0x10 else 0) 4 name isHuffman ++ writeString 0 8 value isValueHuffman

def Line.read (most : Nat) : List UInt8 → Read Line
  | [] => .more
  | first :: more =>
    let all := first :: more
    let has (bit : UInt8) : Bool := first &&& bit != 0
    let value (rest : List UInt8) (to : Bytes → Bool → Line) : Read Line := (string most 8 rest).map fun (value, isHuffman) => to value isHuffman
    if 0x80 ≤ first then (number 6 all).map fun index => .indexed (if has 0x40 then .static index else .relative index)
    else if 0x40 ≤ first then (number 4 all).bind fun index rest => value rest (.named (if has 0x10 then .static index else .relative index) (has 0x20))
    else if 0x20 ≤ first then (string most 4 all).bind fun (name, isHuffman) rest => value rest (.literal (has 0x10) name isHuffman)
    else if 0x10 ≤ first then (number 4 all).map fun index => .indexed (.postBase index)
    else (number 3 all).bind fun index rest => value rest (.named (.postBase index) (has 0x08))

/-! ## The dynamic table -/

/-- The dynamic table, which both ends fill in the same order, "a list of field lines maintained in first-in, first-out order", empty at first and of capacity 0 (RFC 9204, 3.2). `inserted` counts all that it has had, so the newest entry has the
absolute index `inserted - 1`. The same field can be in it twice. [RFC 9204: 3.2/1, 2, 5; 3.2.2/1, 2; 3.2.4/1, 2] -/
structure Table where
  /-- The newest first. -/
  entries : List Field := []
  capacity : Nat := 0
  inserted : Nat := 0
deriving DecidableEq, Repr

/-- The entry with an absolute index, if it is there still. [RFC 9204: 3.2.4/1, 2] -/
def Table.at? (own : Table) (absolute : Nat) : Option Field :=
  if absolute < own.inserted then own.entries[own.inserted - 1 - absolute]? else none

/-- With another capacity: the oldest entries go until the others have room (RFC 9204, 3.2.2). The size of an entry is that of its name and its value, as they are without HPACK's code, and 32.
[RFC 9204: 3.2.1/1 to 3; 3.2.2/10] -/
def Table.resize (own : Table) (capacity : Nat) : Table := { own with capacity, entries := Hpack.Table.fitting capacity own.entries }

/-- With one entry more, for which the oldest ones go; none for one that is larger than the whole table. The name and the value are given, so that what the new entry is made of can itself go. [RFC 9204: 3.2.2/4, 6, 7, 9] -/
def Table.insert? (own : Table) (field : Field) : Option Table :=
  if own.capacity < Hpack.sizeOf field then none
  else some { own with entries := Hpack.Table.fitting own.capacity (field :: own.entries), inserted := own.inserted + 1 }

/-- A field of the static table, whose indices begin at 0. [RFC 9204: 3.1/2, 6] -/
def static? (index : Nat) : Option Field := staticTable[index]?.map fun (name, value) => Http.field name value

/-- What an instruction does to the table; none for one that names what is not there, and for a capacity above `most`, which the decoder has set (RFC 9204, 4.3). [RFC 9204: 2.2.3/2; 3.1/8; 3.2.2/7; 3.2.3/3; 3.2.5/3; 4.3.1/5 to 7;
4.3.2/4; 4.3.4/2, 5] -/
def Table.apply? (own : Table) (most : Nat) : Instruction → Option Table
  | .capacity capacity => if most < capacity then none else some (own.resize capacity)
  | .named (.static index) value _ => do own.insert? { name := (← static? index).name, value }
  | .named (.dynamic index) value _ => do own.insert? { name := (← own.entries[index]?).name, value }
  | .literal name _ value _ => own.insert? { name, value }
  | .duplicate index => do own.insert? (← own.entries[index]?)

/-! ## The prefix of a section -/

/-- How many entries a table of this capacity can have: the smallest is 32 bytes large. [RFC 9204: 4.5.1.1/5, 6, 8, 9] -/
def maxEntries (capacity : Nat) : Nat := capacity / 32

/-- The Required Insert Count as it is written (RFC 9204, 4.5.1.1): 0 for none, and else what is left of it behind twice as many entries as the table can have, and one more. `most` is the largest capacity that the decoder takes.
[RFC 9204: 4.5.1/1, 2; 4.5.1.1/1, 4, 5, 8, 9] -/
def writeCount (most required : Nat) : Nat := if required = 0 then 0 else required % (2 * maxEntries most) + 1

/-- The Required Insert Count that was meant, for a decoder that has had `inserted` entries (RFC 9204, 4.5.1.1); none for a value that no encoder writes.
[RFC 9204: 4.5.1.1/1, 2, 11 to 17] -/
def readCount (most inserted written : Nat) : Option Nat :=
  let range := 2 * maxEntries most
  if written = 0 then some 0
  else if range < written then none
  else
    let largest := inserted + maxEntries most
    let required := largest / range * range + written - 1
    let required := if largest < required then if required ≤ range then none else some (required - range) else some required
    required.filter (· != 0)

/-- What stands in front of a section: how many entries it needs, and its Base (RFC 9204, 4.5.1). -/
structure Prefix where
  required : Nat := 0
  base : Nat := 0
deriving DecidableEq, Repr

/-- It is written as the count, and the Base by how far it is from that, with a sign: 0 for one that is as large or larger, and 1 for a smaller one (RFC 9204, 4.5.1.2). [RFC 9204: 4.5.1/1 to 4; 4.5.1.2/2 to 4, 6, 14, 17, 18] -/
def Prefix.write (most : Nat) (own : Prefix) : List UInt8 :=
  writeNumber 0 8 (writeCount most own.required) ++
    if own.required ≤ own.base then writeNumber 0 7 (own.base - own.required) else writeNumber 0x80 7 (own.required - own.base - 1)

/-- The prefix of some bytes: no Base is negative (RFC 9204, 4.5.1.2). [RFC 9204: 4.5.1/1 to 4; 4.5.1.1/12; 4.5.1.2/3, 4, 6, 10, 12] -/
def Prefix.read (most inserted : Nat) (all : List UInt8) : Read Prefix :=
  (number 8 all).bind fun written rest =>
    match readCount most inserted written, rest with
    | none, _ => .wrong
    | some _, [] => .more
    | some required, sign :: _ => (number 7 rest).bind fun delta rest =>
      if sign < 0x80 then .done { required, base := required + delta } rest
      else if required ≤ delta then .wrong
      else .done { required, base := required - delta - 1 } rest

/-! ## A decoder -/

/-- The absolute index of an entry that a line names, for a section with this Base; none for one in the static table. [RFC 9204: 3.2.5/8, 10; 3.2.6/1; 4.5.2/6; 4.5.4/11] -/
def Reference.absolute? (base : Nat) : Reference → Option Nat
  | .static _ => none
  | .relative index => if index < base then some (base - 1 - index) else none
  | .postBase index => some (base + index)

/-- The entry that a line names. One of the dynamic table has to stand below the Required Insert Count, and to be there still. [RFC 9204: 2.2.3/1; 3.1/7] -/
def Reference.field? (table : Table) (head : Prefix) (own : Reference) : Option Field :=
  match own with
  | .static index => static? index
  | _ => do
    let absolute ← own.absolute? head.base
    guard (absolute < head.required)
    table.at? absolute

def Line.reference? : Line → Option Reference
  | .indexed of_ | .named of_ .. => some of_
  | .literal .. => none

/-- The field of a line. -/
def Line.field? (table : Table) (head : Prefix) : Line → Option Field
  | .indexed of_ => of_.field? table head
  | .named of_ _ value _ => (of_.field? table head).map ({ · with value })
  | .literal _ name _ value _ => some { name, value }

/-- All lines of a section, in the order in which they stand there; each has one byte at least. [RFC 9204: 2.1/6; 2.2/5] -/
def linesOf (most : Nat) : (fuel : Nat) → List UInt8 → Option (List Line)
  | _, [] => some []
  | 0, _ => none
  | fuel + 1, all => match Line.read most all with
    | .done line rest => (linesOf most fuel rest).map (line :: ·)
    | _ => none

/-- How many entries the lines of a section need: one more than the largest index that one of them names, and 0 where none does (RFC 9204, 2.1.2). [RFC 9204: 2.1.2/2 to 4] -/
def requiredFor (base : Nat) (lines : List Line) : Nat :=
  ((lines.filterMap fun line => line.reference?.bind (·.absolute? base)).map (· + 1)).foldl max 0

/-- What a decoder has told its peer before, in its settings. -/
structure Settings where
  /-- SETTINGS_QPACK_MAX_TABLE_CAPACITY: 0 when nobody says more. [RFC 9204: 3.2.3/2; 5/2; 8.1/1 to 5] -/
  capacity : Nat := 0
  /-- SETTINGS_QPACK_BLOCKED_STREAMS: 0 when nobody says more. [RFC 9204: 2.1.2/6; 5/5; 8.1/1 to 5] -/
  blocked : Nat := 0
deriving DecidableEq, Repr

/-- A section that waits for entries of the table, with the stream that it came on. Its bytes stay where they are. [RFC 9204: 2.1.2/5; 2.2.1/3, 4] -/
structure Waiting where
  stream : Nat
  section_ : List UInt8
  required : Nat
deriving DecidableEq, Repr

/-- The end that reads. -/
structure Decoder where
  settings : Settings := {}
  /-- The longest name or value that it takes. [RFC 9204: 7.4/3, 4] -/
  longest : Nat := 2 ^ 20
  table : Table := {}
  /-- Bytes of the encoder's stream that are no whole instruction yet. -/
  bytes : List UInt8 := []
  /-- How many entries the peer knows that this end has: those of sections that it has acknowledged, and those it was told. -/
  told : Nat := 0
  waiting : List Waiting := []
deriving DecidableEq, Repr

/-- Fields that were read, with the stream that they came on, and with a mark for each that no intermediary may put into a table. -/
structure Section where
  stream : Nat
  fields : Fields
  never : List Bool
deriving DecidableEq, Repr

/-- What a decoder makes of a section whose entries are all there, and what it answers: it acknowledges one that needs any. It "expects the Required Insert Count to equal the lowest possible value", and one that is too small is an error, as is one that is too large
here. [RFC 9204: 2.1.4/4, 5; 2.2/5; 2.2.1/1, 2, 7 to 9; 2.2.2.1/1; 2.2.3/1; 4.4.1/1] -/
def Decoder.readNow (own : Decoder) (stream : Nat) (head : Prefix) (rest : List UInt8) : Except Error (Decoder × Section × List Answer) := do
  let some lines := linesOf own.longest rest.length rest | throw .decompression
  let some fields := lines.mapM (·.field? own.table head) | throw .decompression
  if head.required != requiredFor head.base lines then throw .decompression
  let never := lines.map fun
    | .named _ isNever .. | .literal isNever .. => isNever
    | .indexed _ => false
  return ({ own with told := max own.told head.required }, { stream, fields, never }, if head.required = 0 then [] else [.section_ stream])

/-- A section on a stream: read now, or kept until the table has what it needs. More streams that wait than this end has said it takes are an error. [RFC 9204: 2.1.2/5, 6, 8; 2.2.1/1 to 4] -/
def Decoder.section_ (own : Decoder) (stream : Nat) (bytes : List UInt8) : Except Error (Decoder × Option Section × List Answer) := do
  let .done head rest := Prefix.read own.settings.capacity own.table.inserted bytes | throw .decompression
  -- What came on a stream that waits waits behind it.
  if own.table.inserted < head.required || own.waiting.any (·.stream = stream) then
    let waiting := own.waiting ++ [{ stream, section_ := bytes, required := head.required }]
    if own.settings.blocked < ((waiting.map (·.stream)).eraseDups).length then throw .decompression
    return ({ own with waiting }, none, [])
  let (own, found, answers) ← own.readNow stream head rest
  return (own, some found, answers)

/-- The sections that waited and need to wait no more: of each stream the first one, and the next when that is read. [RFC 9204: 2.2.1/6] -/
def Decoder.release : (fuel : Nat) → Decoder → Except Error (Decoder × List Section × List Answer)
  | 0, own => .ok (own, [], [])
  | fuel + 1, own =>
    match own.waiting.find? fun one => one.required ≤ own.table.inserted && (own.waiting.find? (·.stream = one.stream)) == some one with
    | none => .ok (own, [], [])
    | some one => do
      -- Its count was read when it came: by now the table has had more entries.
      let .done _ rest := number 8 one.section_ | throw .decompression
      let .done delta behind := number 7 rest | throw .decompression
      let isLess := rest.head?.any (0x80 ≤ ·)
      if isLess && one.required ≤ delta then throw .decompression
      let base := if isLess then one.required - delta - 1 else one.required + delta
      let (own, found, answers) ← { own with waiting := own.waiting.erase one }.readNow one.stream { required := one.required, base } behind
      let (own, more, others) ← own.release fuel
      return (own, found :: more, answers ++ others)

/-- Bytes of the encoder's stream: each instruction that is whole changes the table. -/
def Decoder.instructions : (fuel : Nat) → Decoder → Except Error Decoder
  | 0, own => .ok own
  | fuel + 1, own => match Instruction.read own.longest own.bytes with
    | .more => .ok own
    | .wrong => .error .encoderStream
    | .done one bytes => match own.table.apply? own.settings.capacity one with
      | none => .error .encoderStream
      | some table => { own with table, bytes }.instructions fuel

/-- Bytes of the encoder's stream: what they change, the sections that can be read now, and what is answered. Entries that no section was acknowledged for are told when they have come, all at once: "The decoder should send an Increment value that
increases the Known Received Count to the total number of dynamic table insertions and duplications processed so far" (RFC 9204, 4.4.3). An end that can't read such a stream, because it is too long in one piece, says so too. [RFC 9204: 2.1.4/6; 2.2.2.3/1; 4.3.1/7;
4.4.3/2, 3; 7.3/22] -/
def Decoder.receive (own : Decoder) (bytes : Bytes) : Except Error (Decoder × List Section × List Answer) := do
  let all := own.bytes ++ bytes.toList
  let own ← { own with bytes := all }.instructions (all.length + 1)
  let (own, sections, answers) ← own.release own.waiting.length
  if own.told < own.table.inserted then
    return ({ own with told := own.table.inserted }, sections, answers ++ [.inserts (own.table.inserted - own.told)])
  return (own, sections, answers)

/-- A stream was reset, or nobody reads it any more: its sections don't wait, and the encoder is told, unless this end has no table, for then no section can have named an entry. [RFC 9204: 2.2.2.2/1, 3; 4.4.2/1] -/
def Decoder.cancel (own : Decoder) (stream : Nat) : Decoder × List Answer :=
  ({ own with waiting := own.waiting.filter (·.stream != stream) }, if own.settings.capacity = 0 then [] else [.cancelled stream])

/-! ## An encoder -/

/-- A section that the peer has not acknowledged: how many entries it needs, and which ones it names. -/
structure Sent where
  stream : Nat
  required : Nat
  names : List Nat
deriving DecidableEq, Repr

/-- What an encoder chooses: "An encoder MAY insert any entry in the dynamic table it chooses" (RFC 9204, 2.1). [RFC 9204: 2.1/5] -/
structure Choices where
  /-- How large it makes its table, where the peer allows that much. [RFC 9204: 3.2.3/3] -/
  capacity : Nat := 4096
  /-- Fields go into the table. -/
  indexes : Bool := true
  /-- Strings are in HPACK's code. -/
  isHuffman : Bool := true
  /-- How much of the table it keeps free of references, so that entries can go: one that stands in this last part is written again in front, with `Duplicate`, and the new one is named. [RFC 9204: 2.1.1.1/1 to 7] -/
  draining : Nat := 1024
  /-- The names of fields that never get into a table. [RFC 9204: 4.5.4/6] -/
  sensitive : List Bytes := ["authorization", "cookie"].map String.toUTF8
deriving DecidableEq, Repr

/-- The end that writes. -/
structure Encoder where
  choices : Choices := {}
  /-- What the peer has said in its settings; nothing before these have come, or what it said the last time, for 0-RTT. [RFC 9204: 3.2.3/2, 4, 8; 4.3.1/6] -/
  peer : Settings := {}
  table : Table := {}
  /-- "The Known Received Count is the total number of dynamic table insertions and duplications acknowledged by the decoder" (RFC 9204, 2.1.4). [RFC 9204: 2.1.4/1] -/
  known : Nat := 0
  /-- The sections that are not acknowledged, in the order in which they went. [RFC 9204: 2.1.1/6] -/
  sent : List Sent := []
  /-- Bytes of the decoder's stream that are no whole answer yet. -/
  bytes : List UInt8 := []
deriving DecidableEq, Repr

/-- The settings of the peer have come. In a connection with 0-RTT the encoder has used the ones from before, and a smaller capacity than these had, when they said any, is an error (RFC 9204, 3.2.3). [RFC 9204: 3.2.3/4, 7, 8] -/
def Encoder.settings (own : Encoder) (said : Settings) : Except Error Encoder :=
  if own.peer.capacity != 0 && said.capacity != own.peer.capacity then .error .decoderStream else .ok { own with peer := said }

/-- Whether an entry can go: the peer has it, and nobody waits for it (RFC 9204, 2.1.1). [RFC 9204: 2.1.1/2, 3, 6; 2.2.2.2/6] -/
def Encoder.isEvictable (own : Encoder) (absolute : Nat) : Bool := absolute < own.known && !own.sent.any (·.names.contains absolute)

/-- Whether the entries go that have to, for the others to have room in `room` bytes: each of them can. [RFC 9204: 2.1.1/5; 3.2.2/5; 4.3.1/9] -/
def Encoder.makesRoom (own : Encoder) (room : Nat) : Bool :=
  let kept := (Hpack.Table.fitting room own.table.entries).length
  (List.range (own.table.entries.length - kept)).all fun i => own.isEvictable (own.table.inserted - own.table.entries.length + i)

/-- One instruction more, if it may be given: it changes the table as it will change the peer's, whose capacity it stays within, and no entry goes that cannot. [RFC 9204: 2.1/5; 2.1.1/5; 3.2.2/3, 5; 3.2.3/3, 9; 4.3.1/5, 9, 10] -/
def Encoder.instruct (own : Encoder) (one : Instruction) : Option Encoder := do
  let table ← own.table.apply? own.peer.capacity one
  let room := match one with
    | .capacity most => most
    | _ => table.capacity - (table.entries.head?.elim 0 Hpack.sizeOf)
  guard (own.makesRoom room)
  return { own with table }

/-- The streams on which a section waits that the peer may not be able to read yet. [RFC 9204: 2.1.2/5, 7] -/
def Encoder.blocking (own : Encoder) : List Nat := ((own.sent.filter (own.known < ·.required)).map (·.stream)).eraseDups

/-- Whether a section on this stream may name an entry that the peer may not have: "An encoder MUST limit the number of streams that could become blocked" (RFC 9204, 2.1.2). [RFC 9204: 2.1.2/7] -/
def Encoder.mayBlock (own : Encoder) (stream : Nat) : Bool := ((stream :: own.blocking).eraseDups).length ≤ own.peer.blocked

/-- The newest entry with such a field that a section on this stream may name, by its absolute index. -/
def Encoder.find? (own : Encoder) (stream : Nat) (is : Field → Bool) : Option Nat :=
  let inReach (i : Nat) : Bool := own.table.inserted - 1 - i < own.known || own.mayBlock stream
  ((own.table.entries.zipIdx.find? fun (one, i) => is one && inReach i).map fun (_, i) => own.table.inserted - 1 - i)

/-- Whether an entry stands in the last part of the table, which the encoder wants to have free: below the draining index (RFC 9204, 2.1.1.1). [RFC 9204: 2.1.1.1/4 to 7] -/
def Encoder.isDraining (own : Encoder) (absolute : Nat) : Bool :=
  let newer := own.table.entries.take (own.table.inserted - absolute)
  own.table.capacity < own.choices.draining + (newer.map Hpack.sizeOf).sum

/-- A field of a section, as Appendix C has it: by its place in the static table; else by that in the dynamic one, after it was put there where it may be; else with the name of one of them; else plainly. What goes over the encoder's stream is given besides.
The Base is how many entries there were when the section began, so that new ones stand behind it. [RFC 9204: 2.1/5, 7; 2.1.1.1/2, 3; C/2 to 11, 13] -/
def Encoder.line (own : Encoder) (stream base : Nat) (field : Field) : Encoder × List Instruction × Line × Option Nat :=
  let isSensitive := own.choices.sensitive.contains field.name
  let isHuffman := own.choices.isHuffman
  let to (absolute : Nat) : Reference := if absolute < base then .relative (base - 1 - absolute) else .postBase (absolute - base)
  let staticPlace (is : String × String → Bool) : Option Nat := staticTable.findIdx? is
  let isOf (pair : String × String) : Bool := pair.1.toUTF8 == field.name
  let named := staticPlace isOf
  let literal (own : Encoder) : Encoder × List Instruction × Line × Option Nat :=
    match named, own.find? stream (·.name == field.name) with
    | some index, _ => (own, [], .named (.static index) isSensitive field.value isHuffman, none)
    | none, some absolute => (own, [], .named (to absolute) isSensitive field.value isHuffman, some absolute)
    | none, none => (own, [], .literal isSensitive field.name isHuffman field.value isHuffman, none)
  if isSensitive then literal own
  else match staticPlace fun pair => isOf pair && pair.2.toUTF8 == field.value with
    | some index => (own, [], .indexed (.static index), none)
    | none =>
      let found := own.find? stream (· == field)
      let again := found.filter own.isDraining
      let insert : Instruction := match again, named, own.table.entries.findIdx? (·.name == field.name) with
        | some absolute, _, _ => .duplicate (own.table.inserted - 1 - absolute)
        | none, some index, _ => .named (.static index) field.value isHuffman
        | none, none, some index => .named (.dynamic index) field.value isHuffman
        | none, none, none => .literal field.name isHuffman field.value isHuffman
      match if own.choices.indexes && own.mayBlock stream && (found.isNone || again.isSome) then own.instruct insert else none with
      | some next => (next, [insert], .indexed (to own.table.inserted), some own.table.inserted)
      | none => match found with
        | some absolute => (own, [], .indexed (to absolute), some absolute)
        | none => literal own

/-- All fields of a section, in their order. [RFC 9204: 2.1/6] -/
def Encoder.lines (own : Encoder) (stream base : Nat) : Fields → Encoder × List Instruction × List Line × List Nat
  | [] => (own, [], [], [])
  | field :: more =>
    let (own, first, line, name) := own.line stream base field
    -- What one line names nobody may take away for the next one.
    let held : List Sent := name.toList.map fun name => { stream, required := name + 1, names := [name] }
    let (own, instructions, lines, names) := Encoder.lines { own with sent := own.sent ++ held } stream base more
    (own, first ++ instructions, line :: lines, name.toList ++ names)

/-- A section for a stream, with the instructions that go first over the encoder's stream. They go out as a whole, or a deadlock could come of it: "an encoder SHOULD NOT write an instruction unless sufficient stream and connection flow-control credit is available
for the entire instruction" (RFC 9204, 2.1.3), and with `credit`, how much there is, none that is longer is given. The first section begins with the capacity of the table. [RFC 9204: 2.1/5, 7; 2.1.2/2 to 4; 2.1.3/5; 3.2.2/3; 4.5.1/1 to 3; 4.5.1.2/14; 7.3/22;
C/8, 9, 12, 13] -/
def Encoder.section_ (own : Encoder) (stream : Nat) (fields : Fields) (credit : Nat := 2 ^ 62) : Encoder × Bytes × Bytes :=
  let most := min own.choices.capacity own.peer.capacity
  let (ready, first) : Encoder × List Instruction := if own.table.capacity = 0 && most != 0 then ((own.instruct (.capacity most)).elim (own, []) fun own => (own, [.capacity most])) else (own, [])
  let write (own : Encoder) (isPlain : Bool) : Encoder × List UInt8 × Bytes :=
    let base := own.table.inserted
    let choices : Choices := { own.choices with indexes := own.choices.indexes && !isPlain }
    let (next, instructions, lines, names) := Encoder.lines { own with choices } stream base fields
    -- The count is one more than the index of the newest entry (erratum 8410 of RFC 9204).
    let required := names.foldl (fun most name => max most (name + 1)) 0
    -- A section that needs nothing has no Base to speak of.
    let head : Prefix := if required = 0 then {} else { required, base }
    let sent := if required = 0 then own.sent else own.sent ++ [{ stream, required, names }]
    ({ next with sent, choices := own.choices }, instructions.flatMap Instruction.write, ⟨(head.write own.peer.capacity ++ lines.flatMap Line.write).toArray⟩)
  let (next, instructions, block) := write ready false
  let all := first.flatMap Instruction.write ++ instructions
  if all.length ≤ credit then (next, ⟨all.toArray⟩, block)
  else
    let (next, _, block) := write own true
    (next, .empty, block)

/-- What an answer changes. An acknowledgment is for the first section of its stream that waits for one, and an error where none does; an increment of 0 is an error, and so is one for more than was sent. [RFC 9204: 2.1.4/4 to 6; 2.2.2.1/1, 3; 2.2.2.2/1, 6; 4.4.1/6; 4.4.3/2, 6] -/
def Encoder.answered (own : Encoder) : Answer → Except Error Encoder
  | .section_ stream => match own.sent.find? (·.stream = stream) with
    | none => .error .decoderStream
    | some one => .ok { own with known := max own.known one.required, sent := own.sent.erase one }
  | .cancelled stream => .ok { own with sent := own.sent.filter (·.stream != stream) }
  | .inserts more => if more = 0 || own.table.inserted < own.known + more then .error .decoderStream else .ok { own with known := own.known + more }

/-- Bytes of the decoder's stream. -/
def Encoder.receive (own : Encoder) (bytes : Bytes) : Except Error Encoder :=
  let all := own.bytes ++ bytes.toList
  let rec go : (fuel : Nat) → Encoder → List UInt8 → Except Error Encoder
    | 0, own, bytes => .ok { own with bytes }
    | fuel + 1, own, bytes => match Answer.read bytes with
      | .more => .ok { own with bytes }
      | .wrong => .error .decoderStream
      | .done one rest => do go fuel (← own.answered one) rest
  go (all.length + 1) own all

end Net.Qpack
