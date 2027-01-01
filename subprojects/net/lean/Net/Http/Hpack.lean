import Net.Gen.Registries.Hpack
import Net.Http.Message

/-!
# HPACK

How HTTP/2 writes a list of fields in few bytes (RFC 7541): by their places in two tables, one that both sides know from the
beginning and one that they fill together, and with a code that has few bits for the letters that are often there.

What an encoder writes is its choice: "This specification does not describe a specific algorithm for an encoder. Instead, it
defines precisely how a decoder is expected to operate" (RFC 7541, 2). So `Representation` has every way to write a field, and
an encoder is what picks them.
-/

namespace Net.Hpack

open Net.Http (Field Fields)

/-! ## Numbers and strings -/

/-- What can be wrong with a header block. All of them are errors of its decoder. -/
inductive Error where
  /-- The block ends in the middle of something. -/
  | short
  /-- "Integer encodings that exceed implementation limits -- in value or octet length -- MUST be treated as decoding errors"
  (RFC 7541, 5.1). -/
  | number
  /-- A string is longer than the decoder takes (RFC 7541, 7.4). -/
  | string
  /-- "A padding strictly longer than 7 bits MUST be treated as a decoding error" (RFC 7541, 5.2), and so must one that is no
  beginning of the code of the end of a string. -/
  | padding
  /-- "A Huffman-encoded string literal containing the EOS symbol MUST be treated as a decoding error" (RFC 7541, 5.2). -/
  | endOfString
  /-- "Indices strictly greater than the sum of the lengths of both tables MUST be treated as a decoding error" (RFC 7541,
  2.3.3), and "[t]he index value of 0 is not used. It MUST be treated as a decoding error if found in an indexed header field
  representation" (RFC 7541, 6.1). -/
  | index
  /-- "The new maximum size MUST be lower than or equal to the limit determined by the protocol using HPACK. A value that
  exceeds this limit MUST be treated as a decoding error" (RFC 7541, 6.3). -/
  | size
  /-- An update of the size of the table behind a field: "This dynamic table size update MUST occur at the beginning of the
  first header block following the change to the dynamic table size" (RFC 7541, 4.2). -/
  | late
deriving Repr, DecidableEq

/-- What a decoder takes: "An implementation has to set a limit for the values it accepts for integers, as well as for the
encoded length (see Section 5.1). In the same way, it has to set a limit to the length it accepts for string literals" (RFC
7541, 7.4). -/
structure Limits where
  /-- The largest number. -/
  number : Nat := 2 ^ 32 - 1
  /-- How many bytes a number can have behind its first one. -/
  octets : Nat := 6
  /-- The longest string, decoded. -/
  string : Nat := 2 ^ 32 - 1
deriving Repr, DecidableEq

/-- What is left of a number that has no room in its first byte: "The most significant bit of each octet is used as a
continuation flag: its value is set to 1 except for the last octet in the list" (RFC 7541, 5.1). -/
def writeRest (n : Nat) : List UInt8 :=
  if h : n < 128 then [UInt8.ofNat n] else UInt8.ofNat (n % 128 + 128) :: writeRest (n / 128)
termination_by n
decreasing_by omega

/-- A number in the last `bits` bits of a byte whose others are `flags`, and in as many bytes behind it as it needs (RFC 7541,
5.1): "encoded within the N-bit prefix" when it is less than 2^N-1, and else "all the bits of the prefix are set to 1, and the
value, decreased by 2^N-1, is encoded using a list of one or more octets". The most significant bits are the last ones. -/
def writeNumber (flags bits n : Nat) : List UInt8 :=
  let most := 2 ^ bits - 1
  if n < most then [UInt8.ofNat (flags + n)] else UInt8.ofNat (flags + most) :: writeRest (n - most)

/-- The number that these bytes begin with, `far` bits up: each has seven bits more, as long as its first bit is set (RFC 7541, 5.1). -/
def readRest (limits : Limits) : (octets far n : Nat) → List UInt8 → Except Error (Nat × List UInt8)
  | _, _, _, [] => .error .short
  | 0, _, _, _ => .error .number
  | octets + 1, far, n, b :: more =>
    let n := n + b.toNat % 128 * 2 ^ far
    if limits.number < n then .error .number
    else if b.toNat < 128 then .ok (n, more)
    else readRest limits octets (far + 7) n more

/-- A number whose first byte is `first`, of which the last `bits` bits are its own (RFC 7541, 5.1). -/
def readNumber (limits : Limits) (bits : Nat) (first : UInt8) (more : List UInt8) : Except Error (Nat × List UInt8) :=
  let most := 2 ^ bits - 1
  let n := first.toNat % 2 ^ bits
  if n < most then .ok (n, more) else readRest limits limits.octets 0 most more

/-- The number in the table for the end of a string, EOS (RFC 7541, B). -/
def eos : Nat := 256

/-- The bits of a code, the first one first. -/
def bitsOf (symbol : Nat) : List Bool :=
  let (code, length) := huffmanCode.getD symbol (0, 0)
  (List.range length).reverse.map code.testBit

/-- The byte of eight bits. -/
def byteOf (bits : List Bool) : UInt8 :=
  UInt8.ofNat (bits.foldl (fun n bit => 2 * n + bit.toNat) 0)

/-- Bits as bytes; the last ones have the beginning of the code of EOS behind them, which is all ones: "the most significant
bits of the code corresponding to the EOS (end-of-string) symbol are used" (RFC 7541, 5.2). -/
def packed (bits : List Bool) (fuel : Nat) : List UInt8 :=
  match fuel, bits with
  | _, [] | 0, _ => []
  | fuel + 1, bits =>
    byteOf ((bits ++ (bitsOf eos).take 7).take 8) :: packed (bits.drop 8) fuel

/-- Bytes in HPACK's code: "The encoded data is the bitwise concatenation of the codes corresponding to each octet of the string
literal" (RFC 7541, 5.2). -/
def huffman (own : Bytes) : List UInt8 :=
  let bits := own.toList.flatMap fun b => bitsOf b.toNat
  packed bits (bits.length + 1)

/-- The codes as a tree: at each place the symbol that ends there, or both ways to go on. -/
inductive Tree where
  | leaf (symbol : Nat)
  | node (zero one : Tree)
  | none
deriving Repr, Inhabited

/-- With one code more. -/
def Tree.add (symbol : Nat) : List Bool → Tree → Tree
  | [], _ => .leaf symbol
  | bit :: bits, tree =>
    let (zero, one) := match tree with
      | .node zero one => (zero, one)
      | _ => (.none, .none)
    if bit then .node zero (one.add symbol bits) else .node (zero.add symbol bits) one

/-- The tree of all codes. -/
def tree : Tree :=
  (List.range huffmanCode.size).foldl (fun tree symbol => tree.add symbol (bitsOf symbol)) .none

/-- The bits of a byte, the first one first. -/
def bitsOfByte (b : UInt8) : List Bool :=
  (List.range 8).reverse.map b.toNat.testBit

/-- The bytes of a string in HPACK's code (RFC 7541, 5.2). `here` is where in the tree the bits have got to, and `since` those
since the last code: "Upon decoding, an incomplete code at the end of the encoded data is to be considered as padding and
discarded." It has at most seven bits, all of them ones. -/
def readHuffman (tree here : Tree) (since : List Bool) : List Bool → Except Error (List UInt8)
  | [] => if since.length ≤ 7 && since.all id then .ok [] else .error .padding
  | bit :: bits =>
    match here with
    | .node zero one =>
      match if bit then one else zero with
      | .leaf symbol =>
        if symbol = eos then .error .endOfString
        else (readHuffman tree tree [] bits).map (UInt8.ofNat symbol :: ·)
      | next => readHuffman tree next (bit :: since) bits
    | _ => .error .padding

/-- A string, and whether it is in HPACK's code: "A one-bit flag, H, indicating whether or not the octets of the string are
Huffman encoded" (RFC 7541, 5.2). Which one is taken is the encoder's choice. -/
structure Literal where
  bytes : Bytes
  isHuffman : Bool := false
deriving DecidableEq, Repr

/-- How a string is written: how long it is, "encoded as an integer with a 7-bit prefix", and its bytes (RFC 7541, 5.2). -/
def Literal.write (own : Literal) : List UInt8 :=
  let data := if own.isHuffman then huffman own.bytes else own.bytes.toList
  writeNumber (if own.isHuffman then 128 else 0) 7 data.length ++ data

/-- A string (RFC 7541, 5.2). -/
def Literal.read (limits : Limits) : List UInt8 → Except Error (Literal × List UInt8)
  | [] => .error .short
  | first :: more => do
    let (length, more) ← readNumber limits 7 first more
    if more.length < length then throw .short
    let data := more.take length
    let isHuffman := 128 ≤ first.toNat
    let bytes ← if isHuffman then readHuffman tree tree [] (data.flatMap bitsOfByte) else .ok data
    if limits.string < bytes.length then throw .string
    return ({ bytes := ⟨bytes.toArray⟩, isHuffman }, more.drop length)

/-! ## The tables -/

/-- The dynamic table: "a list of header fields maintained in first-in, first-out order. The first and newest entry in a dynamic
table is at the lowest index, and the oldest entry of a dynamic table is at the highest index. The dynamic table is initially
empty" (RFC 7541, 2.3.2). The one of an encoder and that of its peer's decoder are the same; those of the two directions have
nothing to do with each other (RFC 7541, 2.2). -/
structure Table where
  entries : List Field := []
  /-- How large it may get. In HTTP/2 it begins with 4,096 (RFC 9113, 6.5.2). -/
  maximum : Nat := 4096
deriving DecidableEq, Repr, Inhabited

/-- "The size of an entry is the sum of its name's length in octets (as defined in Section 5.2), its value's length in octets,
and 32. The size of an entry is calculated using the length of its name and value without any Huffman encoding applied" (RFC
7541, 4.1). -/
def sizeOf (own : Field) : Nat :=
  own.name.size + own.value.size + 32

namespace Table

/-- "The size of the dynamic table is the sum of the size of its entries" (RFC 7541, 4.1). -/
def size (table : Table) : Nat :=
  (table.entries.map sizeOf).sum

/-- The newest entries that have room in this many bytes: "entries are evicted from the end of the dynamic table until the size
of the dynamic table is less than or equal to the maximum size" (RFC 7541, 4.3). -/
def fitting (room : Nat) : List Field → List Field
  | [] => []
  | a :: more => if sizeOf a ≤ room then a :: fitting (room - sizeOf a) more else []

/-- With another maximum size (RFC 7541, 4.3). -/
def resize (table : Table) (maximum : Nat) : Table :=
  { entries := fitting maximum table.entries, maximum }

/-- With a new entry in front, for which the oldest ones make room: "entries are evicted from the end of the dynamic table until
the size of the dynamic table is less than or equal to (maximum size - new entry size) or until the table is empty". An entry
that is larger than the maximum size "causes the table to be emptied of all existing entries and results in an empty table" (RFC
7541, 4.4). -/
def insert (table : Table) (own : Field) : Table :=
  { table with entries := fitting table.maximum (own :: table.entries) }

/-- The field at a place of both tables: "Indices between 1 and the length of the static table (inclusive) refer to elements in
the static table […] Indices strictly greater than the length of the static table refer to elements in the dynamic table (see
Section 2.3.2). The length of the static table is subtracted to find the index into the dynamic table" (RFC 7541, 2.3.3). -/
def at? (table : Table) (index : Nat) : Option Field :=
  if index = 0 then none
  else match staticTable[index - 1]? with
    | some (name, value) => some (Http.field name value)
    | none => table.entries[index - 1 - staticTable.length]?

end Table

/-! ## Header blocks -/

/-- What a literal does to the dynamic table: "This specification defines three forms of literal header field representations:
with indexing, without indexing, and never indexed" (RFC 7541, 6.2). -/
inductive Indexing where
  /-- The field becomes a new entry (RFC 7541, 6.2.1). -/
  | incremental
  /-- The table stays as it is (RFC 7541, 6.2.2). -/
  | without
  /-- The table stays as it is, and whoever sends the field on has to write it in the same way: "this header field always use a
  literal representation, in particular when re-encoded by an intermediary" (RFC 7541, 2.4; RFC 7541, 6.2.3). -/
  | never
deriving DecidableEq, Repr

/-- The name of a literal: "The header field name can be represented literally or as a reference to an entry in either the
static table or the dynamic table" (RFC 7541, 2.4). -/
inductive Name where
  | index (index : Nat)
  | literal (own : Literal)
deriving DecidableEq, Repr

/-- One instruction of a header block: "A header block is the concatenation of header field representations" (RFC 7541, 3.1),
and of updates of the size of the table. -/
inductive Representation where
  /-- "An indexed header field representation identifies an entry in either the static table or the dynamic table" (RFC 7541,
  6.1). -/
  | indexed (index : Nat)
  /-- "A literal header field representation contains a literal header field value" (RFC 7541, 6.2). -/
  | literal (indexing : Indexing) (name : Name) (value : Literal)
  /-- "A dynamic table size update signals a change to the size of the dynamic table" (RFC 7541, 6.3). -/
  | resize (maximum : Nat)
deriving DecidableEq, Repr

/-- The bits that a representation begins with, and how many bits of its first byte are the number: `1` for an indexed field,
`01` for a literal that is indexed, `0000` for one that is not, `0001` for one that never is, and `001` for a size (RFC 7541,
6.1 to 6.3). -/
def Indexing.prefix' : Indexing → Nat × Nat
  | .incremental => (0x40, 6)
  | .without => (0x00, 4)
  | .never => (0x10, 4)

/-- How it is written. "A value 0 is used in place of the 6-bit index, followed by the header field name" (RFC 7541, 6.2.1), and
the same for the other two literals. -/
def Representation.write : Representation → List UInt8
  | .indexed index => writeNumber 0x80 7 index
  | .literal indexing name value =>
    let (flags, bits) := indexing.prefix'
    match name with
    | .index index => writeNumber flags bits index ++ value.write
    | .literal own => writeNumber flags bits 0 ++ own.write ++ value.write
  | .resize maximum => writeNumber 0x20 5 maximum

/-- The representation that some bytes begin with (RFC 7541, 6). -/
def Representation.read (limits : Limits) : List UInt8 → Except Error (Representation × List UInt8)
  | [] => .error .short
  | first :: more => do
    let literal (indexing : Indexing) : Except Error (Representation × List UInt8) := do
      let (index, more) ← readNumber limits indexing.prefix'.2 first more
      let (name, more) ← if index = 0 then (Literal.read limits more).map fun (own, more) => (Name.literal own, more)
        else .ok (.index index, more)
      let (value, more) ← Literal.read limits more
      return (.literal indexing name value, more)
    if 0x80 ≤ first.toNat then (readNumber limits 7 first more).map fun (index, more) => (.indexed index, more)
    else if 0x40 ≤ first.toNat then literal .incremental
    else if 0x20 ≤ first.toNat then (readNumber limits 5 first more).map fun (maximum, more) => (.resize maximum, more)
    else if 0x10 ≤ first.toNat then literal .never
    else literal .without

/-- What a representation does (RFC 7541, 3.2): the field that it adds to the list, if it is none of a size, and the table
behind it. "A new entry can reference the name of an entry in the dynamic table that will be evicted when adding this new entry
into the dynamic table" (RFC 7541, 4.4). `limit` is what the protocol lets the table get: in HTTP/2 "the last value of the
SETTINGS_HEADER_TABLE_SIZE parameter […] received from the decoder and acknowledged by the encoder" (RFC 7541, 6.3). -/
def step (limit : Nat) (table : Table) : Representation → Except Error (Table × Option Field)
  | .indexed index =>
    match table.at? index with
    | some own => .ok (table, some own)
    | none => .error .index
  | .literal indexing name value => do
    let name ← match name with
      | .literal own => .ok own.bytes
      | .index index => match table.at? index with
        | some own => .ok own.name
        | none => .error .index
    let own : Field := { name, value := value.bytes }
    return (if indexing = .incremental then table.insert own else table, some own)
  | .resize maximum => if maximum ≤ limit then .ok (table.resize maximum, none) else .error .size

/-- What a header block is made of. -/
def readAll (limits : Limits) : (fuel : Nat) → List UInt8 → Except Error (List Representation)
  | _, [] => .ok []
  | 0, _ => .error .short
  | fuel + 1, bytes => do
    let (own, more) ← Representation.read limits bytes
    return own :: (← readAll limits fuel more)

/-- The fields of representations: "All the header field representations contained in a header block are processed in the order
in which they appear" (RFC 7541, 3.2), and the order of the fields is theirs (RFC 7541, 2.1). An update of the size can only
stand in front of all fields. -/
def run (limit : Nat) : (isBehind : Bool) → Table → List Representation → Except Error (Table × Fields)
  | _, table, [] => .ok (table, [])
  | isBehind, table, own :: more => do
    if let .resize _ := own then
      if isBehind then throw .late
    let (table, field) ← step limit table own
    let (table, fields) ← run limit (isBehind || field.isSome) table more
    return (table, field.toList ++ fields)

/-- The fields of a header block, and the table behind it (RFC 7541, 3). -/
def decode (limits : Limits) (limit : Nat) (table : Table) (block : Bytes) : Except Error (Table × Fields) := do
  run limit false table (← readAll limits (block.size + 1) block.toList)

/-- Which fields of representations nobody may ever put into a table, an answer for each: "when a peer sends a header field that it received
represented as a literal header field never indexed, it MUST use the same representation to forward this header field" (RFC 7541, 6.2.3). -/
def neverIndexed (all : List Representation) : List Bool :=
  all.filterMap fun
    | .resize _ => none
    | .literal .never _ _ => some true
    | _ => some false

/-- The bytes of representations. -/
def encode (all : List Representation) : Bytes :=
  ⟨(all.flatMap Representation.write).toArray⟩

/-- The updates that an encoder has to send in front of its next block when the maximum was changed since the last one: "the
smallest maximum table size that occurs in that interval MUST be signaled in a dynamic table size update. The final maximum size
is always signaled, resulting in at most two dynamic table size updates" (RFC 7541, 4.2). `sizes` are the maximum sizes since
then, in their order. -/
def updates (sizes : List Nat) : List Representation :=
  match sizes.getLast? with
  | none => []
  | some last =>
    let least := sizes.foldl min last
    if least < last then [.resize least, .resize last] else [.resize last]

/-- The table of an encoder behind these updates. -/
def Table.resizeAll (table : Table) (sizes : List Nat) : Table :=
  match sizes.getLast? with
  | none => table
  | some last => (table.resize (sizes.foldl min last)).resize last

/-! ## An encoder -/

/-- An encoder that writes a field by its place wherever a table has it, and what else it chooses. It is one of many: the text lets them
"produce any encoding that this definition permits" (RFC 7541, 2), so whoever sends fields can also pick the representations himself. -/
structure Encoder where
  /-- What a literal does to the table, when its field is not `sensitive`. -/
  indexing : Indexing := .incremental
  /-- Strings are in HPACK's code. -/
  isHuffman : Bool := true
  /-- The names of the fields that never get into a table: "An encoder might also choose not to index values for header fields that are
  considered to be highly valuable or sensitive to recovery, such as the Cookie or Authorization header fields" (RFC 7541, 7.1.3), and who sends
  on what came as `Event.sensitive` adds its names. -/
  sensitive : List Bytes := ["authorization", "cookie"].map String.toUTF8
deriving DecidableEq, Repr, Inhabited

/-- The first place of both tables whose field is such a one. -/
def Table.place? (table : Table) (is : Field → Bool) : Option Nat :=
  (List.range' 1 (staticTable.length + table.entries.length)).find? fun index => (table.at? index).any is

/-- A field by its place where a table has it, by the place of its name where a table has that, and else plainly. One that is sensitive is a
literal that is never indexed, whatever the tables have: "Implementations can also choose to protect sensitive header fields by not compressing
them and instead encoding their value as literals" (RFC 7541, 7.1.3). -/
def Encoder.pick (encoder : Encoder) (table : Table) (own : Field) : Representation :=
  let isSensitive := encoder.sensitive.contains own.name
  match if isSensitive then none else table.place? (· == own) with
  | some index => .indexed index
  | none =>
    let name : Name := match table.place? (·.name == own.name) with
      | some index => .index index
      | none => .literal { bytes := own.name, isHuffman := encoder.isHuffman }
    .literal (if isSensitive then .never else encoder.indexing) name { bytes := own.value, isHuffman := encoder.isHuffman }

/-- All fields of a block one after the other, each with the table as those before it have left it. They say just these fields to a decoder
(`Encoder.run_pickAll`). -/
def Encoder.pickAll (encoder : Encoder) (table : Table) : Fields → List Representation
  | [] => []
  | own :: more =>
    let next := encoder.pick table own
    let after := match step 0 table next with
      | .ok (table, _) => table
      | .error _ => table
    next :: encoder.pickAll after more

end Net.Hpack
