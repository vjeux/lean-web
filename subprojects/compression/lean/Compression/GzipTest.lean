import Compression.Gen.Gzip.Format
import Compression.Gzip

/-!
# Tests of the header of a gzip member (RFC 1952 §2.3.1)
-/

namespace Compression.Gzip.Test

/-- A header with every field: a time, the flags for the slowest algorithm, the file system 3, an extra field with two subfields,
a name with a letter of Latin-1, a comment of two lines, and CRC16 for it. -/
def whole : ByteArray :=
  let head : List UInt8 := [0x1F, 0x8B, 8, 0x1F, 0x80, 0x43, 0x6D, 0x38, 2, 3]
  let extra : List UInt8 := [11, 0, 0x41, 0x70, 1, 0, 7, 0x78, 0x79, 2, 0, 8, 9]
  let texts : List UInt8 := [0xE9, 0x2E, 0x74, 0, 0x61, 10, 0x62, 0]
  let crc := (Crc32.of (head ++ extra ++ texts).toByteArray).toNat
  (head ++ extra ++ texts ++ [crc.toUInt8, (crc / 256).toUInt8]).toByteArray

/-- A header without optional fields. -/
def plain : ByteArray := ⟨#[0x1F, 0x8B, 8, 0, 0, 0, 0, 0, 0, 0xFF]⟩

/-- spec 062 FR1, FR8: what each field says: the flags, MTIME in seconds, XFL, OS by the table of the text, the subfields with
their IDs, of which "Ap" is the only one that is defined, the name and the comment "of ISO 8859-1 (LATIN-1) characters" and its
lines. -/
theorem fields_of_a_header :
    ((headerOf whole).map fun h => (h.isText, h.time, h.system)) = some (true, 0x386D4380, 3) ∧
    ((headerOf whole).map fun h => (h.isSmallest, h.isFastest)) = some (true, false) ∧
    ((headerOf (whole.set! 8 4)).isNone && (headerOf (plain.set! 8 4)).any fun h => h.isFastest && !h.isSmallest) = true ∧
    ((headerOf plain).map fun h => (h.isSmallest, h.isFastest)) = some (false, false) ∧
    ((headerOf whole).bind (·.subfields?)) = some [⟨(0x41, 0x70), ⟨#[7]⟩⟩, ⟨(0x78, 0x79), ⟨#[8, 9]⟩⟩] ∧
    ((headerOf whole).bind (·.subfields?)).map (·.map (·.about?)) = some [some "Apollo file type information", none] ∧
    ((headerOf whole).bind (·.name?)) = some "é.t" ∧ ((headerOf whole).bind (·.comment?)) = some ["a", "b"] ∧
    Gen.Gzip.systems.lookup 3 = some "Unix" := by
  decide +kernel

/-- spec 062 FR1, FR8: a header without optional fields says so. -/
theorem headers_without_fields :
    ((headerOf plain).map fun h => (h.isText, h.time, h.system, h.extraFlags)) = some (false, 0, 255, 0) ∧
    (headerOf plain).map (·.name?) = some none ∧ (headerOf plain).map (·.comment?) = some none ∧
    (headerOf plain).map (·.subfields?) = some none := by
  decide +kernel

/-- spec 062 FR1, FR8: one that is not whole, or not right, says nothing: here without the last byte of its CRC16, and with a
wrong one. An extra field that is no series of subfields has none; an empty one has none either, and is one. -/
theorem headers_that_say_nothing :
    let extra (bytes : List UInt8) := (headerOf ([0x1F, 0x8B, 8, 4, 0, 0, 0, 0, 0, 0xFF] ++ bytes).toByteArray).map (·.subfields?)
    (headerOf (whole.extract 0 (whole.size - 1))).isNone = true ∧ (headerOf (whole.set! 31 (whole[31]! ^^^ 1))).isNone = true ∧
    extra [3, 0, 1, 2, 3] = some none ∧ extra [5, 0, 1, 2, 2, 0, 3] = some none ∧ extra [0, 0] = some (some []) := by
  decide +kernel

/-- spec 062 FR1, FR8: an extra field that ends within the head of a subfield, or within its data, has none, however many bytes are there. -/
theorem cut_subfields_are_none :
    let whole : ByteArray := ⟨#[0x41, 0x70, 1, 0, 7, 0x78, 0x79, 2, 0, 8, 9]⟩
    (List.range 12).map (fun size => (subfieldsFrom (whole.extract 0 size) 12 0).map (·.length)) =
      [some 0, none, none, none, none, some 1, none, none, none, none, none, some 2] := by
  decide +kernel

/-- spec 062 FR1, FR8: a subfield may have no data, also the last one, for LEN doesn't count "the 4 initial bytes" (§2.3.1.1). -/
theorem subfields_without_data :
    subfieldsFrom ⟨#[0x41, 0x70, 0, 0]⟩ 5 0 = some [⟨(0x41, 0x70), .empty⟩] ∧
    subfieldsFrom ⟨#[0x41, 0x70, 0, 0, 0x78, 0x79, 1, 0, 9, 0x41, 0x70, 0, 0]⟩ 14 0 =
      some [⟨(0x41, 0x70), .empty⟩, ⟨(0x78, 0x79), ⟨#[9]⟩⟩, ⟨(0x41, 0x70), .empty⟩] := by
  decide +kernel

/-- spec 062 FR1, FR8: the two bytes of XLEN are part of what the CRC16 of a header is made of, also when they say that the extra field is empty (§2.3.1.2). -/
theorem empty_extra_fields_are_checked :
    let head : List UInt8 := [0x1F, 0x8B, 8, 6, 0, 0, 0, 0, 0, 0xFF, 0, 0]
    let crc := (Crc32.of head.toByteArray).toNat
    let of (crc : Nat) := ((headerOf (head ++ [crc.toUInt8, (crc / 256).toUInt8]).toByteArray).map (·.extra.size))
    of crc = some 0 ∧ of (crc + 1) = none := by
  decide +kernel

/-- spec 062 FR8: decoding depends on none of what the fields say. -/
theorem fields_do_not_change_the_output :
    let body : ByteArray := ⟨#[0xF3, 0x48, 0xCD, 0xC9, 0xC9, 0x07, 0x00, 0x82, 0x89, 0xD1, 0xF7, 5, 0, 0, 0]⟩
    (decode (whole ++ body)).output = "Hello".toUTF8 ∧ (decode (whole ++ body)).ended = .done ∧
    (decode (plain ++ body)).output = "Hello".toUTF8 := by
  decide +kernel

end Compression.Gzip.Test
