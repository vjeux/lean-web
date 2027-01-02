import Compression.Bytes
import Net.Gen.Examples.Shown7541
import Net.Http.Hpack

/-!
# Tests of HPACK

The header blocks that RFC 7541 shows, step by step: the fields that each gives, and the dynamic table behind it.
-/

namespace Net.Test.Hpack

open Net.Hpack Net.Examples.Shown7541

/-- What a table has, as the text shows it: the size of each entry, its name and its value. -/
def shown (table : Table) : List (Nat × Bytes × Bytes) :=
  table.entries.map fun own => (sizeOf own, own.name, own.value)

/-- Whether blocks one after the other give the fields and the tables that the text shows, from an empty table that may get this
large; and whether what was read of each is written with the same bytes. -/
def areRead (limit : Nat) (blocks : List Block) : Bool :=
  go { maximum := limit } blocks
where
  go (table : Table) : List Block → Bool
    | [] => true
    | block :: more =>
      match Compression.hex? block.bytes with
      | none => false
      | some bytes =>
        match decode {} limit table bytes, readAll {} (bytes.size + 1) bytes.toList with
        | .ok (table, fields), .ok all =>
          fields == block.fields.map (fun (name, value) => Http.field name value) &&
          shown table == block.table.map (fun (size, name, value) => (size, name.toUTF8, value.toUTF8)) &&
          table.size == block.size && encode all == bytes && go table more
        | _, _ => false

/-- spec 069 FR2, FR8: every header block that RFC 7541 shows (C.2 to C.6): literals of the three kinds, indexed fields,
requests and responses, with and without Huffman's code, and with entries that have to go because the table may have 256 bytes
only. -/
def blocks_of_rfc7541 : Bool :=
  [c2_1, c2_2, c2_3, c2_4].all (fun block => areRead 4096 [block]) && areRead 4096 [c3_1, c3_2, c3_3] &&
  areRead 4096 [c4_1, c4_2, c4_3] && areRead 256 [c5_1, c5_2, c5_3] && areRead 256 [c6_1, c6_2, c6_3]

#guard blocks_of_rfc7541

/-- spec 069 FR2, FR8: the numbers of RFC 7541, C.1: 10 and 1337 with five bits, and 42 with eight. -/
theorem numbers_of_rfc7541 :
    writeNumber 0 5 10 = [0b01010] ∧ writeNumber 0 5 1337 = [0b11111, 0b10011010, 0b00001010] ∧
      writeNumber 0 8 42 = [0b00101010] ∧
    (readNumber {} 5 0b11111 [0b10011010, 0b00001010]).toOption = some (1337, []) := by
  decide +kernel

/-- spec 069 FR1, FR8: what is wrong with a header block has a name (RFC 7541, 2.3.3, 4.2, 5.1, 5.2, 6.1 and 6.3). -/
def faults_in_header_blocks : Bool :=
  let fault (bytes : List UInt8) : Option Error := match decode {} 4096 {} ⟨bytes.toArray⟩ with
    | .error own => some own
    | .ok _ => none
  -- The index 0, one behind both tables, and a table that is too large.
  fault [0x80] = some .index ∧ fault [0xbe] = some .index ∧ fault [0x3f, 0xe2, 0x1f] = some .size ∧
  -- A number without an end, and one that is too large.
  fault [0xff, 0x80] = some .short ∧ fault [0xff, 0x80, 0x80, 0x80, 0x80, 0x80, 0x80, 0x00] = some .number ∧
  -- A code that ends with zeros, one with a whole byte of ones behind it, and the end of a string in one.
  fault [0x00, 0x81, 0x00, 0x00] = some .padding ∧ fault [0x00, 0x82, 0x1f, 0xff, 0x00] = some .padding ∧
  fault [0x00, 0x84, 0xff, 0xff, 0xff, 0xff, 0x00] = some .endOfString ∧
  -- A size behind a field.
  fault [0x82, 0x20] = some .late

#guard faults_in_header_blocks

/-- spec 069 FR8: what becomes of the table when a block says another size for it. "Whenever the maximum size for the dynamic table is reduced, entries are evicted from the end of the
dynamic table until the size of the dynamic table is less than or equal to the maximum size" (RFC 7541, 4.3): of three entries of 34 bytes two are left in 101 and in 68, one in 67, none in
33. With the size 0 a table is cleared, "which can subsequently be restored" (RFC 7541, 4.2), and then it takes as much as before and has nothing of it. -/
def sizes_in_header_blocks : Bool :=
  let field (n : UInt8) : Http.Field := { name := ⟨#[n]⟩, value := ⟨#[n]⟩ }
  let literal (n : UInt8) : List UInt8 := [0x40, 1, n, 1, n]
  let after (bytes : List UInt8) : Option (List Http.Field × Nat × Nat) := (decode {} 4096 {} ⟨bytes.toArray⟩).toOption.bind fun (table, fields) =>
    match decode {} 4096 table ⟨(literal 0x7a).toArray⟩ with
    | .ok (next, _) => if fields.isEmpty then some (table.entries, table.maximum, next.entries.length) else none
    | .error _ => none
  let filled : Table := { entries := [field 0x63, field 0x62, field 0x61] }
  let resized (sizes : List Nat) : Option (List Http.Field × Nat × Nat) :=
    match decode {} 4096 filled (encode (sizes.map .resize)) with
    | .ok (table, []) => (decode {} 4096 table ⟨(literal 0x7a).toArray⟩).toOption.map fun (next, _) => (table.entries, table.maximum, next.entries.length)
    | _ => none
  filled.size == 102 && after [] == some ([], 4096, 1) &&
  resized [102] == some ([field 0x63, field 0x62, field 0x61], 102, 3) && resized [101] == some ([field 0x63, field 0x62], 101, 2) &&
  resized [68] == some ([field 0x63, field 0x62], 68, 2) && resized [67] == some ([field 0x63], 67, 1) &&
  resized [33] == some ([], 33, 0) && resized [0, 4096] == some ([], 4096, 1) && resized [68, 4096] == some ([field 0x63, field 0x62], 4096, 3)

#guard sizes_in_header_blocks

end Net.Test.Hpack
