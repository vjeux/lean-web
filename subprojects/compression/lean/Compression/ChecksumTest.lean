import Compression.Adler32
import Compression.Crc32
import Compression.XxHash.Digest

/-!
# Tests of the check values, and checksums that are wrong
-/

namespace Compression.ChecksumTest

/-- spec 062 FR18: the check values of "123456789", which the catalogues of checksums give, and those of nothing. -/
theorem checksums :
    let digits : ByteArray := ⟨#[0x31, 0x32, 0x33, 0x34, 0x35, 0x36, 0x37, 0x38, 0x39]⟩
    Crc32.of digits = 0xCBF43926 ∧ Adler32.of digits = 0x091E01DE ∧ Crc32.of .empty = 0 ∧ Adler32.of .empty = 1 ∧
    Crc32.update (Crc32.of (digits.extract 0 4)) (digits.extract 4 9) = Crc32.of digits ∧
    Adler32.update (Adler32.of (digits.extract 0 4)) (digits.extract 4 9) = Adler32.of digits := by
  decide +kernel

/-- spec 062 FR18: "Table of CRCs of all 8-bit messages" (RFC 1952 §8): 256 of them, those that the code of the text makes. -/
def table_of_all_messages : Bool :=
  Crc32.table.size == 256 && (Gen.Gzip.make_crc_table Gen.Gzip.crc_table_at_first Gen.Gzip.crc_table_computed_at_first).1 == Crc32.table

#guard table_of_all_messages

/-- spec 062 FR18: a loop goes on from its first number, one by one, as often as it says, which is how the codes of the texts are written. -/
theorem loops_count_on : count (fun i found => found ++ [i]) 3 5 [] = [5, 6, 7] ∧ count (fun i found => found ++ [i]) 0 5 [] = [] := by
  decide +kernel

/-- spec 062 FR18: the code of RFC 7932, appendix C, gives the same, as `Crc32.of_eq_brotli` says of every byte string. -/
theorem check_values_of_brotli :
    let digits := "123456789".toUTF8
    Gen.Brotli.CRC32 digits digits.size = 0xCBF43926 ∧ Gen.Brotli.CRC32 .empty 0 = 0 := by
  decide +kernel

/-- spec 062 FR18: digests of nothing, of fewer than four bytes, of more than a stripe, and of these in two pieces, as the C code
that the description refers to gives them. -/
theorem digests_of_xxh64 :
    let text := "Zstandard compressed data is made up of one or more frames.".toUTF8
    XxHash.digest64 .empty = 0xEF46DB3751D8E999 ∧ XxHash.digest64 "abc".toUTF8 = 0x44BC2CF5AD770999 ∧
    XxHash.digest64 (text.extract 0 36) = 0x3414CDD8C9FEEE31 ∧ XxHash.digest64 text = 0xFF862CFAE866D6C3 ∧
    XxHash.xxh64.digest (XxHash.xxh64.update (XxHash.xxh64.update (XxHash.xxh64.start 0) (text.extract 0 36)) (text.extract 36 59)) =
      0xFF862CFAE866D6C3 := by
  decide +kernel

/-! ## Checksums that are wrong (spec 005 FR13) -/

/-- What spec 062 FR18 asks of a checksum that can be updated. -/
def GoesOn (update : UInt32 → ByteArray → UInt32) : Prop := ∀ before a b, update before (a ++ b) = update (update before a) b

/-- CRC-32 without the complement at the beginning, which sees no zeros there; and with one at the end of each piece only. -/
def withoutComplements (crc : UInt32) (data : ByteArray) : UInt32 := count (Crc32.round data) data.size 0 crc ^^^ 0xFFFFFFFF

/-- CRC-32 with each byte's highest bit first, where the text has the lowest. -/
def highestFirst (data : ByteArray) : UInt32 :=
  let step (c : UInt32) : UInt32 := if c &&& 0x80000000 == 0 then c <<< 1 else (c <<< 1) ^^^ 0x04C11DB7
  (List.range data.size).foldl (init := 0xFFFFFFFF) fun c i =>
    (List.range 8).foldl (init := c ^^^ (data[i]!.toUInt32 <<< (24 : UInt32))) fun c _ => step c

/-- Adler-32 whose second sum begins again with each piece. -/
def forgetsTheSecondSum (adler : UInt32) (data : ByteArray) : UInt32 :=
  Adler32.pack (count (Adler32.round data) data.size 0 (adler &&& 0xFFFF, 0))

/-- What spec 062 FR18 asks of a CRC-32: that it is the function of RFC 7932, appendix C, for every byte string. -/
def IsThatOfBrotli (of : ByteArray → UInt32) : Prop := ∀ data, Gen.Brotli.CRC32 data data.size = of data

/-- spec 005 FR13, spec 062 FR18: checksums that do not go on from one piece to the next, and one that is another function. -/
theorem wrong_checksums_are_refused :
    GoesOn Crc32.update ∧ GoesOn Adler32.update ∧ ¬ GoesOn withoutComplements ∧ ¬ GoesOn forgetsTheSecondSum ∧
    IsThatOfBrotli Crc32.of ∧ ¬ IsThatOfBrotli fun data => highestFirst data ^^^ 0xFFFFFFFF := by
  refine ⟨Crc32.update_append, Adler32.update_append, fun h => ?_, fun h => ?_, Crc32.of_eq_brotli, fun h => ?_⟩
  · exact absurd (h 0 ⟨#[1]⟩ ⟨#[2]⟩) (by decide +kernel)
  · exact absurd (h 1 ⟨#[1]⟩ ⟨#[2]⟩) (by decide +kernel)
  · exact absurd (h "123456789".toUTF8) (by decide +kernel)

open XxHash XxHash.Algorithm

/-- What spec 062 FR18 asks of XXH64, whose state is more than its digest. -/
def StateGoesOn (update : State UInt64 → ByteArray → State UInt64) : Prop :=
  ∀ a b, xxh64.digest (update (xxh64.start 0) (a ++ b)) = xxh64.digest (update (update (xxh64.start 0) a) b)

/-- XXH64 whose stripes begin again with each piece. -/
def leavesTheRest (s : State UInt64) (data : ByteArray) : State UInt64 :=
  { xxh64.update s data with accumulators := xxh64.stripes data (data.size / 32) 0 s.accumulators }

/-- XXH64 that does not count the bytes of the pieces before. -/
def forgetsTheSize (s : State UInt64) (data : ByteArray) : State UInt64 := { xxh64.update s data with size := data.size }

/-- spec 005 FR13, spec 062 FR18: digests that are others when the data come in pieces. -/
theorem wrong_digests_are_refused :
    StateGoesOn xxh64.update ∧ ¬ StateGoesOn leavesTheRest ∧ ¬ StateGoesOn forgetsTheSize := by
  let half : ByteArray := ⟨Array.replicate 16 1⟩
  refine ⟨fun a b => by rw [update_append], fun h => ?_, fun h => ?_⟩
  · exact absurd (h half half) (by decide +kernel)
  · exact absurd (h half half) (by decide +kernel)

end Compression.ChecksumTest
