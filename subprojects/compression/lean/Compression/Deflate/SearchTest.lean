import Compression.Deflate.Send
import Compression.Test

/-!
# Tests of how a compressor finds what it copies (RFC 1951 §4)

What a stream decodes to is a theorem (`searched_streams_decode`), whatever is found. Here is what is found: each sentence of §4 by a text in which it makes a difference. A copy is written as `<length,distance>`.
-/

namespace Compression.Deflate.SearchTest

/-- Symbols as a text: literal bytes as they are, and a copy by its two numbers. -/
def shown (symbols : List Symbol) : String :=
  String.join (symbols.map fun
    | .literal b => String.singleton (Char.ofNat b.toNat)
    | .copy length distance => s!"<{length},{distance}>")

/-- The parameters that compare all there is, without an end of any of the searches of these short texts. -/
def all : Effort := { chain := 32, lazy := 16, good := 8, insert := 258 }

/-- What the algorithm finds in a text. -/
def found (text : String) (effort : Effort := all) (reaches : (length distance : Nat) → Bool := fun _ _ => true) : String :=
  shown (search reaches effort text.toUTF8 text.toUTF8.size 0 {})

/-- spec 062 FR3: "the compressor examines the hash chain for XYZ. If the chain is empty, the compressor simply writes out X as a literal byte and advances one byte in the input": three bytes at least are copied, up to the last one of the input, and a copy may overlap
what it makes. -/
def three_bytes_are_looked_for : Bool :=
  found "" == "" && found "ab" == "ab" && found "aaa" == "aaa" && found "aaaa" == "a<3,1>" && found "abcab" == "abcab" && found "abcabc" == "abc<3,3>" && found "abcabcd" == "abc<3,3>d" &&
  found "abcabcabcabc" == "abc<9,3>" && found "abcxbcd" == "abcxbcd"

#guard three_bytes_are_looked_for

/-- spec 062 FR3: "let XYZ be the next 3 input bytes to be examined", which are their own hash here, when there are so many; and of the strings of a chain only those before the place are matches, and only those of three bytes at least, here of four, two and five: a distance "is drawn from (1..32,768)" and a length "from (3..258)" (§3.2.5). -/
theorem strings_of_a_chain :
    let text := "abcd-abx-abcde-abcde".toUTF8
    (three? text 0, three? text 17, three? text 18) = (some 0x636261, some 0x656463, none) ∧
    longest (fun _ _ => true) text 9 8 [9, 5, 0] none = some (4, 9) ∧ longest (fun _ _ => true) text 9 8 [9, 5] none = none ∧
    longest (fun _ _ => true) text 15 8 [15, 9, 5, 0] none = some (5, 6) := by
  decide +kernel

/-- spec 062 FR3: "the compressor compares all strings on the XYZ hash chain with the actual input data sequence starting at the current point, and selects the longest match", "starting with the most recent strings, to favor small distances": here `-abcd-abcd` is 11 back,
and only the first five bytes of it 5 back. "very long hash chains are arbitrarily truncated at a certain length": with one string of a chain the longer match is not found, and with two it is. -/
def the_longest_match_is_taken : Bool :=
  let text := "abcd-abcde-abcd-abcdef"
  found text == "abcd-<4,5>e-<10,11>f" && found text { all with chain := 2 } == found text && found text { all with chain := 1 } == "abcd-<4,5>e<5,6><5,5>ef" &&
  found text { all with chain := 0 } == text &&
  -- Strings with the same two bytes at the beginning are in another chain.
  found "abc1abd2abc" { all with chain := 1 } == "abc1abd2<3,8>" &&
  -- Two of the same length: the nearer one.
  found "abc1abc2abc3" == "abc1<3,4>2<3,4>3"

#guard the_longest_match_is_taken

/-- spec 062 FR3: "after a match of length N has been found, the compressor searches for a longer match starting at the next input byte. If it finds a longer match, it truncates the previous match to a length of one (thus producing a single literal byte) and then emits the
longer match. Otherwise, it emits the original match". A match of three bytes is followed by one of six from its second byte on. One that is as long is no longer. "Run-time parameters also control this": a match as long as `lazy` is taken at once. -/
def longer_matches_from_the_next_byte : Bool :=
  let text := "abc-bcdefg-abcdefg"
  found text == "abc-bcdefg-a<6,8>" && found text { all with lazy := 4 } == found text && found text { all with lazy := 3 } == "abc-bcdefg-<3,11><4,8>" && found text { all with lazy := 0 } == "abc-bcdefg-<3,11><4,8>" &&
  found "abc-bcd-abcde" == "abc-bcd-<3,8>de"

#guard longer_matches_from_the_next_byte

/-- spec 062 FR3: "if the current match is "long enough", the compressor reduces the search for a longer match": with a chain of four strings and a match of three bytes that is long enough, one is compared for the second search, and `bcdef` is the fourth. With a chain of 16 four are. -/
def the_second_search_is_shorter : Bool :=
  let text := "abc_bcdef_bcd1_bcd2_bcd3_abcdef"
  found text { all with chain := 4, good := 4 } == "abc_bcdef<4,6>1<4,5>2<4,5>3_a<5,22>" && found text { all with chain := 4, good := 3 } == "abc_bcdef<4,6>1<4,5>2<4,5>3_<3,25><3,22>" &&
  found text { all with chain := 16, good := 3 } == found text { all with chain := 4, good := 4 } && found text { all with chain := 15, good := 3 } == found text { all with chain := 4, good := 3 }

#guard the_second_search_is_shorter

/-- spec 062 FR3: "the compressor inserts new strings in the hash table only when no match was found, or when the match is not "too long"": the strings inside of a match of six bytes are found again when as many are not too long, and otherwise those before it are. -/
def strings_of_long_matches_are_not_inserted : Bool :=
  let text := "abcdefabcdefcdef"
  found text { all with insert := 6 } == "abcdef<6,6><4,4>" && found text { all with insert := 5 } == "abcdef<6,6><4,10>" &&
  -- The second string of a match is among them, `bc3`, and so is the last one, `cdz`; the first one always is.
  found "1abc2abc3bc3" == "1abc2<3,4>3<3,3>" && found "1abc2abc3bc3" { all with insert := 2 } == "1abc2<3,4>3bc3" && found "abcdabcdzcdzz" == "abcd<4,4>z<3,3>z" &&
  found "abcabcYcabZ" { all with insert := 2 } == "abc<3,3>Y<3,5>Z"

#guard strings_of_long_matches_are_not_inserted

/-- spec 062 FR3, FR12: a length is 258 at most and a distance 32,768, "the length is drawn from (3..258) and the distance is drawn from (1..32,768)" (§3.2.5), and a limit of who reads the stream holds as well. -/
def matches_keep_to_their_limits : Bool :=
  let copies (input : ByteArray) (reaches : (length distance : Nat) → Bool := fun _ _ => true) : List Symbol := (search reaches all input input.size 0 {}).filter (· matches .copy ..)
  let zeros (count : Nat) : ByteArray := ⟨Array.replicate count 0⟩
  -- Three bytes, and again behind so many others, among which no three are like three before them.
  let apart (distance : Nat) : ByteArray := ⟨#[255, 255, 254]⟩ ++ ⟨((Array.range ((distance - 3) / 3 + 1)).flatMap fun i => #[(i % 250).toUInt8, (i / 250).toUInt8, 251]).extract 0 (distance - 3)⟩ ++ ⟨#[255, 255, 254]⟩
  copies (zeros 259) == [.copy 258 1] && copies (zeros 260) == [.copy 258 1] && copies (zeros 262) == [.copy 258 1, .copy 3 1] &&
  (copies (apart 32768)).getLast? == some (.copy 3 32768) && !(copies (apart 32769)).contains (.copy 3 32769) &&
  copies "abcdabcd".toUTF8 (fun _ distance => distance ≤ 4) == [.copy 4 4] && copies "abcdabcd".toUTF8 (fun _ distance => distance ≤ 3) == []

#guard matches_keep_to_their_limits

/-- spec 062 FR3: the code of a length and of a distance with its extra bits (§3.2.5): the first and the last value of a row, the one behind it, and the last of all, where 258 is code 285 and has no extra bits. -/
theorem rows_of_values :
    let length (value : Nat) := codedAs Gen.Deflate.lengths value
    let distance (value : Nat) := codedAs Gen.Deflate.distances value
    [3, 10, 11, 12, 13, 257, 258].map length = [some (0, 0, 0), some (7, 0, 0), some (8, 1, 0), some (8, 1, 1), some (9, 1, 0), some (27, 5, 30), some (28, 0, 0)] ∧
    [1, 4, 5, 6, 7, 24576, 24577, 32768].map distance = [some (0, 0, 0), some (3, 0, 0), some (4, 1, 0), some (4, 1, 1), some (5, 1, 0), some (28, 13, 8191), some (29, 13, 0), some (29, 13, 8191)] ∧
    length 2 = none ∧ distance 0 = none := by
  decide +kernel

/-- spec 062 FR3: a stream as it is written, with "abc" twice: three literals, the length 3 as code 257 and the distance 3 as code 2, and the end, in one last block with the fixed codes. As the payload of a message it is in a block that is not the last one, and behind that are
the three bits of the block whose other four octets are not sent (RFC 7692 §7.2.1), which begin a byte of their own here. -/
def streams_are_written : Bool :=
  let text := "abcabc".toUTF8
  let message (input : ByteArray) := Agreement.compress {} input
  (compress text).toList == [0x4B, 0x4C, 0x4A, 0x06, 0x22, 0x00] && decode (compress text) == ⟨text, 6, .done⟩ && (compress .empty).toList == [0x03, 0x00] &&
  (message text).toList == [0x4A, 0x4C, 0x4A, 0x06, 0x22, 0x00, 0x00] && (message .empty).toList == [0x02, 0x00] && ((Deflate.message (message text)).output, (Deflate.message (message text)).ended) == (text, .done)

#guard streams_are_written

/-- spec 062 FR3: what is only stored: a last block without bytes, and with five bytes before those of the input, its length and the complement of that (§3.2.4); and as many blocks as the length asks for, "limited to 65,535 bytes" (§2). -/
theorem stored_streams_are_written :
    store .empty = ⟨#[1, 0, 0, 0xFF, 0xFF]⟩ ∧ store ⟨#[7, 8]⟩ = ⟨#[1, 2, 0, 0xFD, 0xFF, 7, 8]⟩ ∧ [0, 1, 65535, 65536, 131070, 131071].map blocksBefore = [0, 0, 0, 1, 1, 2] := by
  decide +kernel

/-- spec 062 FR3: the same for one block that is full, and for a byte more, whose first block is not the last one. -/
def stored_blocks_are_full : Bool :=
  let bytes (count : Nat) : ByteArray := ⟨Array.ofFn (n := count) fun i => (i.val * 7).toUInt8⟩
  let (one, two) := (store (bytes 65535), store (bytes 65536))
  (one.extract 0 5).data.toList == [1, 0xFF, 0xFF, 0, 0] && one.size == 65540 && (two.extract 0 5).data.toList == [0, 0xFF, 0xFF, 0, 0] && two.size == 65546 &&
  (two.extract 65540 65546).data.toList == [1, 1, 0, 0xFE, 0xFF, (65535 * 7).toUInt8] && decode two == ⟨bytes 65536, 65546, .done⟩

#guard stored_blocks_are_full

end Compression.Deflate.SearchTest
