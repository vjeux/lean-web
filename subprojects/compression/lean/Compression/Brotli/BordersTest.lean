import Compression.Brotli.Compress
import Compression.Brotli.Container
import Compression.Test

/-!
# The borders of what RFC 9841 lets be

Each number that the text has for a least or a most is here with what is just inside and just outside, and each choice with all of its sides. Streams and files that have all of it at once are in
`Compression.Brotli.ContainerTest`.
-/

namespace Compression.Brotli.BordersTest

open Compression.Test (stream)
open Container Gen.Brotli.Shared

/-- The bytes of a text. -/
def text (s : String) : List UInt8 := s.toUTF8.data.toList

/-- Some bytes. -/
def bytes (all : List UInt8) : ByteArray := all.toByteArray

/-- What a result has for an error; nothing when it is none. -/
def errorOf {ε α : Type} : Except ε α → Option ε
  | .ok _ => none
  | .error e => some e

/-- What a reader finds from the first bit on, with the number of bits that it takes; nothing when it refuses them. -/
def found {ε α : Type} (r : Reader ε α) (fields : List (Nat × Nat)) : Option (α × Nat) := match r (stream fields) 0 with
  | .ok a pos => some (a, pos)
  | _ => none

/-! ## Operations on words (§3.1.1) -/

/-- spec 062 FR9: "0xFF0000 is added if the resulting value is greater or equal than 0x8000": 0x8000 is the first parameter of these, and 0x7FFF the last of the others. A scalar of 21 bits has the sum
whole, and its four bytes keep what they have around it. -/
theorem parameters_are_negative_from_0x8000_on :
    (addend 0x7FFF, addend 0x8000, addend 0xFFFF) = (0x7FFF, 0xFF8000, 0xFFFFFF) ∧
    -- 0x10000 and the sum, of which 21 bits are kept: 0x17FFF and 0x8000.
    operate ShiftFirst 0x7FFF [0xF0, 0x90, 0x80, 0x80] = [0xF0, 0x97, 0xBF, 0xBF] ∧
    operate ShiftFirst 0x8000 [0xF0, 0x90, 0x80, 0x80] = [0xF0, 0x88, 0x80, 0x80] := by
  decide +kernel

/-- spec 062 FR9: the first byte of each pattern, "0sssssss", "110sssss", "1110ssss" and "11110sss", from its least to its greatest: 1, 2, 3 and 4 bytes. What begins with "10" or with five ones begins none. -/
theorem patterns_of_scalars :
    let size (b : UInt8) : Nat := ((scalarOf? b).getD []).length
    [0x00, 0x7F, 0x80, 0xBF, 0xC0, 0xDF, 0xE0, 0xEF, 0xF0, 0xF7, 0xF8, 0xFF].map size = [1, 1, 0, 0, 2, 2, 3, 3, 4, 4, 0, 0] := by
  decide +kernel

/-- spec 062 FR9: "the SCALAR value is obtained by concatenation of the "s" bits, with the MSBs coming from the earliest byte. The "X" bits could have arbitrary value": the numbers of these letters in Unicode, and of one whose second byte begins otherwise. -/
theorem values_of_scalars :
    (readScalar [7] [0x61], readScalar [5, 6] [0xD0, 0xBF], readScalar [5, 6] [0xD0, 0x3F], readScalar [4, 6, 6] [0xE2, 0x82, 0xAC], readScalar [3, 6, 6, 6] [0xF0, 0x90, 0x8D, 0x88]) =
      ('a'.toNat, 'п'.toNat, 'п'.toNat, '€'.toNat, '𐍈'.toNat) := by
  decide +kernel

/-! ## Words and the order of dictionaries (§3.1, §5) -/

/-- Words of four letters and of six, with none of five between them. -/
def lists : Words := .custom (#[1, 0, 1] ++ Array.replicate 25 0) "fourFOURsixsixSIXSIX".toUTF8

/-- spec 062 FR9: "with all the words of shortest length first, then all words of the next length", where "0 meaning 0 words of this length": the words of six letters begin behind the two of four. -/
theorem words_stand_by_their_lengths :
    [lists.get 4 0, lists.get 4 1, lists.get 6 0, lists.get 6 1] = ["four", "FOUR", "sixsix", "SIXSIX"].map text ∧
    [3, 4, 5, 6, 7, 31, 32].map lists.bits = [0, 1, 0, 1, 0, 0, 0] := by
  decide +kernel

/-- spec 062 FR9: "If context dependent: - use the index matching the current context first, and then - use the same order as defined in the shared dictionary (excluding the current context) next", of three dictionaries; and "If not
context dependent: - use the same order". -/
theorem dictionaries_are_taken_in_their_order :
    let named (n : Nat) : Static := ⟨.custom #[n] .empty, .builtIn⟩
    let all := [named 1, named 2, named 3]
    let order (contexts : Option (Array Nat)) (context : Nat) := ({ dictionaries := all, contexts } : Shared).order context
    order none 5 = all ∧ order (some #[0, 1, 2]) 0 = all ∧ order (some #[0, 1, 2]) 1 = [named 2, named 1, named 3] ∧
    order (some #[0, 1, 2]) 2 = [named 3, named 1, named 2] := by
  decide +kernel

/-! ## Streams that describe a dictionary (§4, §5) -/

/-- What is wrong with a stream that is to be a dictionary; nothing when it is one. -/
def wrong (bytes : List UInt8) : Option SharedStream.Error := errorOf (SharedStream.read bytes.toByteArray)

/-- A list of transformations whose prefixes and suffixes are so many stringlets, the last one empty, each other one of so many bytes: PREFIX_SUFFIX_LENGTH, they, and no transformation. -/
def stringlets (count length : Nat) : List UInt8 :=
  let bytes := (List.replicate (count - 1) (length.toUInt8 :: List.replicate length 120)).flatten ++ [0]
  [bytes.length.toUInt8, (bytes.length / 256).toUInt8] ++ bytes ++ [0]

/-- spec 062 FR9, FR7: "NUM_PREFIX_SUFFIX is the number of stringlets parsed and must be in range 1..256", and "STRING_LENGTH must be in range 1..255"; 64 is the most for the lists of words, for those of transformations, and for the
dictionaries. Each is taken with its greatest number, and refused with one more. -/
def most_of_each_list : Bool :=
  let ofTransforms (lists : List (List UInt8)) : List UInt8 := [0x91, 0, 0, 0, lists.length.toUInt8] ++ lists.flatten ++ [1, 0, 0, 0]
  let ofWords (count : Nat) : List UInt8 :=
    [0x91, 0, 0, count.toUInt8] ++ List.replicate (28 * count) 0 ++ [0, 1, 0, 0, 0]
  let dictionaries (count : Nat) : List UInt8 :=
    [0x91, 0, 0, 0, 1] ++ stringlets 1 0 ++ [count.toUInt8] ++ List.replicate (2 * count) 0 ++ [0]
  wrong (ofTransforms [stringlets 1 0]) == none && wrong (ofTransforms [stringlets 2 255]) == none &&
  wrong (ofTransforms [stringlets 256 1]) == none && wrong (ofTransforms [stringlets 257 1]) == some .stringlets &&
  wrong (ofTransforms (List.replicate 64 (stringlets 1 0))) == none && wrong (ofTransforms (List.replicate 65 (stringlets 1 0))) == some .tooManyLists &&
  wrong (ofWords 64) == none && wrong (ofWords 65) == some .tooManyLists &&
  wrong (dictionaries 64) == none && wrong (dictionaries 65) == some .dictionaries

#guard most_of_each_list

/-- spec 062 FR9, FR7: a stringlet has all of its bytes before the empty one: here the last of two has one fewer than it says, for the 0 behind it is the third of its bytes. -/
theorem stringlets_have_all_their_bytes :
    let list (bytes : List UInt8) : List UInt8 := [0x91, 0, 0, 0, 1, bytes.length.toUInt8, 0] ++ bytes ++ [0, 1, 0, 0, 0]
    wrong (list [2, 97, 98, 0]) = none ∧ wrong (list [3, 97, 98, 0]) = some .stringlets ∧ wrong (list [4, 97, 98, 0]) = some .stringlets := by
  decide +kernel

/-- spec 062 FR9: numbers in base 128 at each border between two sizes, "where the "x" bits of the first byte are the LSBs of the value and the "x" bits of the last byte are the MSBs of the value". -/
theorem varints_at_their_borders :
    [0, 1, 127, 128, 129, 255, 16383, 16384].map SharedStream.writeVarint =
      [[0], [1], [0x7F], [0x80, 1], [0x81, 1], [0xFF, 1], [0xFF, 0x7F], [0x80, 0x80, 1]] := by
  decide +kernel

/-- A dictionary with prefixes of so many bytes and of 2, and with parameters of both of their bytes. -/
def long (count : Nat) : Shared where
  dictionaries := [⟨.builtIn, .custom #[⟨List.replicate count 120, 21, 0x0102, text "ab"⟩, ⟨[], 0, 0, []⟩, ⟨[], 22, 0xFF00, []⟩]⟩]

/-- spec 062 FR9: dictionaries whose stringlets have 255, 256 and 260 bytes together, and whose parameters have a number in each of their two bytes, are read back as they were written; "2 bytes: PREFIX_SUFFIX_LENGTH" has its lowest byte first. -/
def numbers_of_two_bytes : Bool :=
  [(250, [255, 0]), (251, [0, 1]), (255, [4, 1])].all fun (count, length) =>
    let bytes := SharedStream.write (long count)
    (SharedStream.read bytes).toOption == some (long count) && (bytes.extract 5 7).data.toList == length

#guard numbers_of_two_bytes

/-- spec 062 FR10: words as RFC 7932's appendix A has them one after the other: of the shortest and of the longest ones the first and the last, and both sides of a border between two numbers of sixteen words (`Packed`). -/
theorem words_of_the_built_in_dictionary :
    [(4, 0), (4, 1), (4, 15), (4, 16), (4, 1023), (24, 0), (24, 15), (24, 16), (24, 31)].map (fun (length, index) => word length index) =
      ["time", "down", "work", "text", "وش", "<script type=\"text/javas", " style=\"display:none;\"><", "<li><a href=\"http://www.", "सक्रियता"].map text := by
  decide +kernel

/-- spec 062 FR10: the elementary transforms by their numbers: "0 for Identity, 1 for FermentFirst, 2 for FermentAll, 3 to 11 for OmitFirst1 to OmitFirst9, and 12 to 20 for OmitLast1 to OmitLast9" (RFC 7932 appendix B), where what is left of a word is
"the last (length(word) - k) bytes of word, or empty string if length(word) < k", or "the first (length(word) - k) bytes of word, or empty string if length(word) < k" (RFC 7932 §8). -/
theorem elementary_transforms :
    (List.range 21).map (elementary · (text "abcdefgh")) =
      ["abcdefgh", "Abcdefgh", "ABCDEFGH", "bcdefgh", "cdefgh", "defgh", "efgh", "fgh", "gh", "h", "", "", "abcdefg", "abcdef", "abcde", "abcd", "abc", "ab", "a", "", ""].map text := by
  decide +kernel

/-- spec 062 FR10: how many bits the number of a word has: 0 for the lengths that no word has: "The copy length for a static dictionary reference must be between 4 and 24" (RFC 7932 §8). -/
theorem lengths_of_the_built_in_dictionary :
    (List.range 33).map Words.builtIn.bits = [0, 0, 0, 0, 10, 10, 11, 11, 10, 10, 10, 10, 10, 9, 9, 8, 7, 7, 8, 7, 7, 6, 6, 5, 5, 0, 0, 0, 0, 0, 0, 0, 0] := by
  decide +kernel

/-- spec 062 FR9: "If a distance goes beyond the dictionary for the current ID and multiple word/transform list combinations are defined, then the next dictionary is used" (§3.1): the references that the first one has are taken off, here two words with one transformation each. And of several dictionaries that are
set together the one with lists of its own gives them, also when it has only those, or only contexts. -/
theorem references_go_on_in_the_next_dictionary :
    let list (words : String) : Static := ⟨.custom (#[1] ++ Array.replicate 27 0) words.toUTF8, .custom #[⟨[], 0, 0, []⟩]⟩
    let of (word_id : Nat) := findWord 4 [list "aaaabbbb", list "ccccdddd"] word_id
    [0, 1, 2, 3, 4].map of = [some (text "aaaa"), some (text "bbbb"), some (text "cccc"), some (text "dddd"), none] ∧
    (let lists : Shared := { dictionaries := [list "aaaabbbb"] }
     let prefixes : Shared := { bytes := ⟨#[1]⟩ }
     Shared.join [prefixes, lists, { bytes := ⟨#[2]⟩ }] = { lists with bytes := ⟨#[1, 2]⟩ } ∧ Shared.join [prefixes, { contexts := some #[0] }] = { prefixes with contexts := some #[0] } ∧
     Shared.join [prefixes] = prefixes ∧ Shared.join [] = {}) := by
  decide +kernel

/-! ## Files (§8) -/

/-- What is wrong with a file that has these flags and chunks; nothing when it is one. -/
def wrongFile (flags : UInt8) (chunks : List (List UInt8)) (env : Environment := {}) : Option Container.Error :=
  errorOf (Container.read (containerSignature ++ flags :: chunks.flatten).toByteArray env)

/-- "Hello" that Brotli only stores, as one stream. -/
def hello : List UInt8 := (Gen.Brotli.BrotliCompressTrivial "Hello".toUTF8).data.toList

/-- A chunk of data without compression, and one in "shared brotli" with so many references before its flags and contents. -/
def data (contents : String) (flags : UInt8 := 0) : List UInt8 := chunk ([2, 0, flags] ++ text contents)
def shared (references : List (List UInt8)) (stream : List UInt8 := hello) (size : UInt8 := 5) : List UInt8 :=
  chunk ([2, 3, size, references.length.toUInt8] ++ references.flatten ++ [0] ++ stream)

/-- A final footer without numbers. -/
def last : List UInt8 := chunk [10, 0, 0]

/-- A dictionary with bytes of its own, and one without. -/
def withBytes : List UInt8 := (SharedStream.write { bytes := "x".toUTF8 }).data.toList
def withoutBytes : List UInt8 := (SharedStream.write {}).data.toList

/-- spec 062 FR9, FR7: "there can be 1 serialized dictionary and 15 prefix dictionaries maximum (a serialized dictionary may already contain one of those)" (§8.2): 15 prefixes are taken and 16 refused, also where the sixteenth is in the serialized one; beside
one without bytes there can be 15. -/
def most_dictionaries_of_a_chunk : Bool :=
  let prefixes (count : Nat) : List (List UInt8) := List.replicate count [0, 5]
  let of (dictionary : List UInt8) (references : List (List UInt8)) := wrongFile 4 [data "able", chunk ([2, 0, 1] ++ dictionary), shared references, last]
  -- The chunk with "able" begins at the byte 5, and that with the serialized dictionary at 13.
  of withBytes (prefixes 15) == none && of withBytes (prefixes 16) == some .tooManyDictionaries &&
  of withBytes (prefixes 14 ++ [[4, 13]]) == none && of withBytes ([4, 13] :: prefixes 15) == some .tooManyDictionaries &&
  of withoutBytes ([4, 13] :: prefixes 15) == none && of withoutBytes (prefixes 16) == some .tooManyDictionaries &&
  -- A prefix without bytes is one all the same.
  wrongFile 4 [data "", chunk ([2, 0, 1] ++ withBytes), shared ([4, 9] :: prefixes 14), last] == none &&
  wrongFile 4 [data "", chunk ([2, 0, 1] ++ withBytes), shared ([4, 9] :: prefixes 15), last] == some .tooManyDictionaries

#guard most_dictionaries_of_a_chunk

/-- spec 062 FR9, FR7: a dictionary "May point to any chunk with content (data or metadata)" that begins at the byte of the pointer (§8.2): data and metadata are taken, and neither is padding nor a place where no chunk begins. -/
def chunks_that_are_dictionaries : Bool :=
  let of (chunks : List (List UInt8)) (pointer : UInt8) := wrongFile 4 (chunks ++ [shared [[1, pointer]], last])
  let field : List UInt8 := chunk ([7, 0] ++ text "AB" ++ [0])
  -- "able" is at the byte 5, and what follows at 13.
  of [data "able"] 5 == none && of [data "able", field] 13 == none && of [data "able", [3, 0, 0, 0]] 13 == some .pointer && of [data "able"] 6 == some .pointer && of [data "able"] 4 == some .pointer

#guard chunks_that_are_dictionaries

/-- spec 062 FR9, FR7: the flags of a reference (§8.2): "00", "01" and "10" in bits 0 and 1 say where the dictionary is and "11" nothing, "00" and "01" in bits 2 and 3 which kind it is and "10" and "11" nothing. -/
def flags_of_references : Bool :=
  let hash : List UInt8 := 3 :: List.replicate 32 7
  let env : Environment := { dictionary := fun _ => some withBytes.toByteArray }
  let of (flags : UInt8) (rest : List UInt8) := wrongFile 4 [chunk ([2, 0, 0] ++ withBytes), shared [flags :: rest], last] env
  (of 0 [5], of 1 [5], of 2 hash, of 3 [5]) == (none, none, none, some .referenceFlags) &&
  (of 4 [5], of 5 [5], of 6 hash, of 7 [5]) == (none, some .referenceFlags, none, some .referenceFlags) &&
  [8, 9, 11, 12, 13, 15, 16, 32, 64, 128].all (fun flags => of flags [5] == some .referenceFlags) &&
  [10, 14].all fun flags => of flags hash == some .referenceFlags

#guard flags_of_references

/-- spec 062 FR9, FR7: which flags each kind of data may have (§8.4.3 to §8.4.6): all of a resource both, its first part the one that hides it, the last part a hash code, and one in the middle none. The bits behind these "Must be zero". -/
def flags_of_data : Bool :=
  let hash : List UInt8 := 3 :: List.replicate 32 7
  let of (type flags : UInt8) : Option Container.Error :=
    let own := chunk ([type, 0, flags] ++ if flags.toNat % 4 < 2 then [] else hash)
    wrongFile 0 (match type with
      | 2 => [own]
      | 3 => [own, chunk [5, 0, 0]]
      | 4 => [chunk [3, 0, 0], own, chunk [5, 0, 0]]
      | _ => [chunk [3, 0, 0], own])
  let taken (type : UInt8) : List UInt8 := (List.range 256).map (·.toUInt8) |>.filter fun flags => of type flags == none
  taken 2 == [0, 1, 2, 3] && taken 3 == [0, 1] && taken 4 == [0] && taken 5 == [0, 2] && of 4 1 == some .dataFlags && of 4 2 == some .dataFlags

#guard flags_of_data

/-- spec 062 FR9, FR7: a chunk ends where its length says (§8.2): one whose headers need more bytes than it has is refused, though the file goes on, and one without contents is not. -/
theorem headers_end_inside_of_their_chunk :
    let hashed : List UInt8 := [2, 0, 2, 3] ++ List.replicate 32 7
    wrongFile 0 [chunk hashed] = none ∧ wrongFile 0 [35 :: hashed] = some .tooShort ∧ wrongFile 0 [4 :: hashed] = some .tooShort ∧
    wrongFile 4 [data "a", 2 :: [2, 0, 0], last] = some .tooShort ∧ wrongFile 4 [data "a", data "", last] = none ∧
    -- One that goes over the end of the file, of which every kind is refused, and a file of only its first five bytes, and of four.
    [1, 2, 7, 10].map (fun type => wrongFile 4 [data "a", [9, type, 0, 0, 0]]) = List.replicate 4 (some .tooShort) ∧
    wrongFile 4 [] = some .order ∧ errorOf (Container.read containerSignature.toByteArray) = some .tooShort := by
  decide +kernel

/-- spec 062 FR9, FR7: "This must be two lowercase or two uppercase alpha ASCII characters" (§8.3): `AZ` and `ZA` are kept, a letter of each case is none, and neither are the characters before and behind the letters. Of the lowercase ones only two are known, so that `az` is refused as
well; they are what `isLower` says. -/
theorem codes_are_letters :
    let of (code : List UInt8) := errorOf (Container.metadata .metadataChunk (code ++ [0]).toByteArray)
    (of (text "AZ"), of (text "ZA"), of (text "az"), of (text "Az")) = (none, none, some .field, some .field) ∧
    [0x40, 0x5B, 0x60, 0x7B, 0x30, 0xC1].all (fun b => of [0x41, b] = some .field && of [b, 0x41] = some .field) = true ∧
    (List.range 256).filter (fun b => isLower b.toUInt8) = (List.range 26).map (· + 97) ∧
    (List.range 256).filter (fun b => isUpper b.toUInt8) = (List.range 26).map (· + 65) := by
  decide +kernel

/-- spec 062 FR9: metadata whose fields have no contents: as many as there can be for their bytes, three for each. And a central directory without chunks. -/
theorem fields_and_chunks_without_contents :
    let fields (bytes : List UInt8) := (Container.metadata .metadataChunk bytes.toByteArray).toOption
    let listed (bytes : List UInt8) := (Container.directory bytes.toByteArray).toOption
    fields [] = some [] ∧ fields (text "AB" ++ 0 :: text "CD" ++ [0]) = some [⟨text "AB", .empty⟩, ⟨text "CD", .empty⟩] ∧
    listed [0] = some (0, []) ∧ listed [0, 1, 0] = some (0, [⟨1, .empty⟩]) ∧ listed [] = none ∧ listed [0, 1] = none := by
  decide +kernel

/-- spec 062 FR9: "filenames ending in a slash with 0-length content in the matching data chunk should be treated as an empty directory" (§8.4.2): both have to be so; and "relative paths should be used". -/
def names_of_files_and_directories : Bool :=
  let path (name contents : String) := ({ start := 0, contents := contents.toUTF8, metadata := [⟨text "id", name.toUTF8⟩] } : Resource).path
  path "a/b/" "" == some (["a", "b"], true) && path "a/b/" "x" == some (["a", "b"], false) && path "a/b" "" == some (["a", "b"], false) && path "/a" "" == none &&
  ({ start := 0, contents := .empty } : Resource).path == none

#guard names_of_files_and_directories

/-- spec 062 FR9: metadata of the whole container can come in several chunks (§8.4.8), and stand in their order; and a resource is shown unless its flags say otherwise (§8.4.3), also one of several parts. -/
def metadata_and_resources_in_their_order : Bool :=
  let field (code : String) : List UInt8 := chunk ([7, 0] ++ text code ++ [0])
  let part (type flags : UInt8) (contents : String) : List UInt8 := chunk ([type, 0, flags] ++ text contents)
  let shown (flags : UInt8) := (Container.read (containerSignature ++ 4 :: (field "AB" ++ field "CD" ++ part 3 flags "a" ++ part 5 0 "b" ++ last)).toByteArray).toOption.map
    fun f => (f.metadata.map (·.code), f.shown.map (·.contents))
  shown 0 == some ([text "AB", text "CD"], ["ab".toUTF8]) && shown 1 == some ([text "AB", text "CD"], []) &&
  -- A footer is the one of the resource before it (§8.4.7), here of the second and of the last one.
  ((Container.read (containerSignature ++ 4 :: (data "a" ++ data "b" ++ chunk ([6, 0] ++ text "AB" ++ [0]) ++ data "c" ++ chunk ([6, 0] ++ text "CD" ++ [0]) ++ last)).toByteArray).toOption.map
    fun f => f.resources.map fun r => (r.contents, r.footer.map (·.code))) == some [("a".toUTF8, []), ("b".toUTF8, [text "AB"]), ("c".toUTF8, [text "CD"])]

#guard metadata_and_resources_in_their_order

/-- spec 062 FR9, FR7: repeated metadata is "decompressible without using other chunks of the framing format file" (§8.4.9): the stream of a chunk before it that is no such one does not go on there, and that of an earlier one does; its dictionary is not a resource,
and can be an earlier one of these chunks. -/
def repeated_metadata_stand_alone : Bool :=
  let field : List UInt8 := text "AB" ++ 1 :: text "x"
  let stored : List UInt8 := (Gen.Brotli.BrotliCompressTrivial field.toByteArray).data.toList
  let none? (chunks : List (List UInt8)) (e : Option Container.Error) := wrongFile 4 (chunks ++ [last]) == e
  let own (type : UInt8) : List UInt8 := chunk ([type, 0] ++ field)
  -- Two resources, each with its metadata before it, and then both metadata again: in one stream over two chunks.
  let all : List (List UInt8) := [own 1, data "a", own 1, data "b"]
  let two : List UInt8 := (Gen.Brotli.BrotliCompressTrivial (field ++ field).toByteArray).data.toList
  let cuts := (List.range two.length).filter fun n =>
    none? (all ++ [chunk ([8, 2, 4, 1] ++ two.take n), chunk ([8, 1, 4, 1] ++ two.drop n)]) none
  none? (all ++ [chunk ([8, 2, 4, 1] ++ stored), chunk ([8, 2, 4, 1] ++ stored)]) none && !cuts.isEmpty &&
  -- A chunk of data whose stream has not ended, and repeated metadata that would go on with it.
  cuts.all (fun n => none? [own 1, chunk ([3, 2, 4, 0] ++ two.take n), chunk ([8, 1, 4, 1] ++ two.drop n)] (some .order)) &&
  (List.range stored.length).all (fun n => none? [own 1, chunk ([2, 2, 0, 0] ++ stored.take n), chunk ([8, 1, 4, 1] ++ stored.drop n)] (some .noDecoder) ||
    none? [own 1, chunk ([2, 2, 0, 0] ++ stored.take n)] (some .size) || none? [own 1, chunk ([2, 2, 0, 0] ++ stored.take n), chunk ([8, 1, 4, 1] ++ stored.drop n)] (some .size)) &&
  -- By a dictionary: the resource at the byte 13, and the repeated chunk at the byte 18 itself is none that came before.
  none? [own 1, data "a", chunk ([8, 3, 4, 1, 0, 12, 1] ++ stored)] (some .pointer)

#guard repeated_metadata_stand_alone

/-- spec 062 FR9: a file that `write` makes of a resource with a hash code has its flag, bit 1, and the code behind it (§8.4.3), and is read back. -/
def resources_with_hash_codes_are_written : Bool :=
  let code := (List.replicate 32 9).toByteArray
  let file : File := { resources := [{ start := 0, contents := "a".toUTF8, hash := some code }, { start := 0, contents := "b".toUTF8, hash := some code, isHidden := true }] }
  (Container.read (Container.write file)).toOption.map (fun f => f.resources.map fun r => (r.contents, r.hash, r.isHidden)) == some [("a".toUTF8, some code, false), ("b".toUTF8, some code, true)]

#guard resources_with_hash_codes_are_written

/-- spec 062 FR9: padding of a number of bytes is one chunk of zeros (§8.4.1), and its length is written in the fewest bytes that can say it, but where that isn't possible: 129 bytes are two for the length and 127 zeros, for one byte would say 128 at most and has 127. So is that of 16,386 bytes. -/
theorem padding_is_one_chunk_of_zeros :
    let head (count width : Nat) := (padding count).take width
    -- What the header of such a chunk says: its kind, and that it ends with the last byte.
    let isOne (count width : Nat) : Bool := (padding count).length = count && ((padding count).drop width).all (· = 0) &&
      ((Container.header (padding count).toByteArray count).run 0).toOption.map (fun (h, _) => (h.type, h.stop)) = some (.paddingChunk, count)
    (head 1 1, head 2 1, head 128 1) = ([0], [1], [127]) ∧ (head 129 2, head 130 2, head 131 2) = ([0xFF, 0], [0x80, 1], [0x81, 1]) ∧
    (isOne 1 1 && isOne 2 1 && isOne 128 1 && isOne 129 2 && isOne 130 2 && isOne 300 2) = true ∧
    (varintIn 2 127, varintIn 2 128, varintIn 3 5, varintIn 3 16384) = ([0xFF, 0], [0x80, 1], [0x85, 0x80, 0], [0x80, 0x80, 1]) := by
  decide +kernel

/-! ## Streams (RFC 7932) -/

/-- spec 062 FR1: "The ring buffer of the four last distances is initialized by the values 16, 15, 11, and 4 (i.e., the fourth-to-last is set to 16, the third-to-last to 15, the second-to-last to 11, and the last distance to 4)" (RFC 7932 §4). -/
theorem first_distances : Past.start = ⟨4, 11, 15, 16⟩ := by decide +kernel

/-- spec 062 FR1: the lengths that a meta-block can say, with the fewest bits: "if MNIBBLES is greater than 4, and the last nibble is all zeros, then the stream should be rejected as invalid", and "if MSKIPBYTES is greater than 1, and the last byte is all zeros" (RFC 7932 §9.2), at the borders: the first length of five
nibbles is 65,537, and of two bytes 257. -/
theorem least_lengths_by_their_size :
    let length (count bits least n : Nat) : Option Nat := (found (readLength count bits least .metaBlockLength) [(n, count * bits)]).map (·.1)
    [0, 65535].map (length 4 4 4) = [some 1, some 65536] ∧ [65535, 65536, 65537, 1048575].map (length 5 4 4) = [none, some 65537, some 65538, some 1048576] ∧
    [1048575, 1048576].map (length 6 4 4) = [none, some 1048577] ∧ [0, 255].map (length 1 8 1) = [some 1, some 256] ∧ [255, 256, 65535].map (length 2 8 1) = [none, some 257, some 65536] ∧
    [65535, 65536].map (length 3 8 1) = [none, some 65537] := by
  decide +kernel

/-- spec 062 FR1, FR9: what follows the pattern of a large window: "6 bits: WBITS. Must have value in range 10 to 62" (RFC 9841 §6) is for the formats of RFC 9841, and a decoder can have a lower limit: 10 is the least, and the most is what its rules say. -/
theorem sizes_of_large_windows :
    let of (bits : Nat) : Option Nat := (found (ofWindowBits .shared none) [(0, 1), (bits, 6)]).map (·.1.size)
    let most := (Rules.shared.largeWindow.map (·.bits)).getD 0
    (of 9, of 10, of most, of (most + 1)) = (none, some (2 ^ 10 - 16), some (2 ^ most - 16), none) ∧ (found (ofWindowBits .shared none) [(1, 1), (10, 6)]).isNone ∧ (found (ofWindowBits .standard none) [(0, 1), (10, 6)]).isNone := by
  decide +kernel

/-- spec 062 FR9, FR7: which types of blocks a category had: RFC 9841 wants all of them used, and a switch notes the type that it goes to, here 3 after 0. -/
theorem types_that_were_used :
    let types (count : Nat) : Types := ⟨count, some (.symbol 5, .symbol 0)⟩
    (found ((types 4).switch .standard {}) [(0, 2)]).map (·.1) = some { type := 3, before := 0, left := 1, seen := 9 } ∧
    [(1, 1), (2, 1), (2, 3), (3, 5), (3, 7), (4, 15)].map (fun (count, seen) => (types count).areUsed { seen }) = [true, false, true, false, true, true] := by
  decide +kernel

/-- spec 062 FR1: "The context for encoding the next literal is defined by the last two bytes in the stream", and "At the start of the stream, p1 and p2 are initialized to zero" (RFC 7932 §7.1): behind no byte, one and two, in each mode: LSB6, MSB6, UTF8 and Signed. -/
theorem contexts_of_literals :
    let of (bytes : List UInt8) := [0, 1, 2, 3].map (contextOf · bytes.toByteArray)
    of [] = [0, 0, 0, 0] ∧ of [0xC5] = [5, 49, 3, 40] ∧ of [0x61, 0xC5] = [5, 49, 3, 43] ∧ of [0xC5, 0x61] = [33, 24, 56, 29] ∧ of [0x41, 0x2E] = [46, 11, 38, 19] ∧ of [0x2E, 0x41] = [1, 16, 49, 26] ∧
    of [0x07, 0x41, 0x2E] = of [0x41, 0x2E] := by
  decide +kernel

/-- spec 062 FR1: the last block type is 0 at the beginning and the one before it 1, as §6 has them and the correction of §10 (`docs/spec-issues/brotli-first-block-types.md`), and when there is one type "set block count, BLEN_i to 16777216" (RFC 7932 §10), which is as many as a meta-block can have bytes. -/
theorem first_blocks : ({} : Block) = { type := 0, before := 1, left := 16777216, seen := 1 } := by decide +kernel

/-- spec 062 FR1: 13 bytes that stand for 2,000,000 letters: neither the literals nor the command take a bit, for their codes have one symbol each (RFC 7932 §3.4). -/
def literals_without_bits : Bool :=
  let fields : List (Nat × Nat) := [(0, 1), (1, 1), (0, 1), (2, 2), (1999999, 24), (0, 3), (0, 6), (0, 2), (0, 2)] ++
    -- "a", the command with the insert length 22594 and 24 extra bits, and a distance that nothing asks for.
    [(1, 2), (0, 2), (97, 8)] ++ [(1, 2), (0, 2), (504, 10)] ++ [(1, 2), (0, 2), (0, 6)] ++ [(2000000 - 22594, 24)]
  let d := decode (stream fields)
  (stream fields).size == 13 && d.ended == .done && d.used == 13 && d.output.size == 2000000 && d.output.data.all (· == 97)

#guard literals_without_bits

/-- spec 062 FR1: "the smallest number of bits that can represent all symbols in the alphabet" (RFC 7932 §3.4), at the powers of two: one symbol needs none. -/
theorem bits_of_alphabets : [1, 2, 3, 4, 5, 256, 257, 704].map (fun size => ({ size } : Alphabet).bits) = [0, 1, 2, 2, 3, 8, 9, 10] := by decide +kernel

/-- spec 062 FR1, FR7: the code for lengths (RFC 7932 §3.5), whose own lengths come in the order 1, 2, 3, 4, 0, 5, 17 and so on, after as many as HSKIP leaves out, which are 0: two of length 1 end it. "If the lengths have been read for the entire code length alphabet and there was only one non-zero code length, then the prefix code has
one symbol whose code has zero length"; and lengths that leave room are none. 15, the last one of the order, is a length of a symbol and no repeat. -/
theorem codes_for_lengths_of_symbols :
    -- 0 by 00, 1 by 0111, 2 by 011 and 3 by 10, "parsed from right to left".
    let (l0, l1, l2, l3) := ((0, 2), (7, 4), (3, 3), (2, 2))
    let code (skip : Nat) (lengths : List (Nat × Nat)) := (found (readCodeLengthCode skip) lengths).map (·.1)
    code 0 [l1, l1] = some (.node (.symbol 1) (.symbol 2)) ∧ code 2 [l1, l1] = some (.node (.symbol 3) (.symbol 4)) ∧ code 3 [l1, l1] = some (.node (.symbol 0) (.symbol 4)) ∧
    code 2 [l0, l0, l2, l2, l1] = some (.node (.symbol 17) (.node (.symbol 0) (.symbol 5))) ∧
    -- 31 of 32 are no end yet: 1, 2, 3, 4 by 01, and two of length 5 by 1111.
    (code 0 [l1, l2, l3, (1, 2), (15, 4), (15, 4)]).isSome ∧
    code 3 (List.replicate 14 l0 ++ [l3]) = some (.symbol 15) ∧ code 3 (List.replicate 13 l0 ++ [l3, l3]) = none ∧ code 3 (List.replicate 15 l0) = none ∧
    -- 1, 2, 3, …, 15 and 15 add up, each by a code of four bits whose first bit is the lowest one.
    (let level (sons : List Code) : List Code := (List.range (sons.length / 2)).map fun i => .node sons[2 * i]! sons[2 * i + 1]!
     let half (first : Nat) : Code := (level (level (level ((List.range 8).map fun i => .symbol (first + i)))))[0]!
     let length (l : Nat) := (8 * (l % 2) + 4 * (l / 2 % 2) + 2 * (l / 4 % 2) + l / 8, 4)
     let all := (List.range 15).map (· + 1) ++ [15]
     found (readLengths (.node (half 0) (half 8)) 20 0 0 8 {} []) (all.map length) = some (all, 64)) := by
  decide +kernel

/-- spec 062 FR7: a complex prefix code whose lengths leave room is refused at the end of its alphabet (RFC 7932 §3.5), with the error about that. Here each of the 256 symbols has the length 9, by a code that has no other. -/
theorem lengths_that_leave_room :
    let rest := (List.replicate 256 (9, 9)).map fun _ => (0, 1)
    readLengths (.node (.symbol 9) (.symbol 0)) 256 0 0 8 {} [] (stream rest) 0 = .error .codeSpace ∧
    readLengths (.node (.symbol 8) (.symbol 0)) 256 0 0 8 {} [] (stream rest) 0 = .ok (List.replicate 256 8) 256 := by
  decide +kernel

/-- spec 062 FR7: a repeat that goes over the end of the alphabet (RFC 7932 §3.5): the length 2, and three more of it, are four symbols, and no three, though they add up. -/
theorem repeats_end_in_their_alphabet :
    let of (size : Nat) := found (readLengths (.node (.symbol 2) (.symbol 16)) size 0 0 8 {} []) [(0, 1), (1, 1), (0, 2)]
    of 4 = some ([2, 2, 2, 2], 4) ∧ of 3 = none := by
  decide +kernel

/-- A compressed last meta-block of so many bytes, whose commands copy four bytes each: one for each of these distances, which are written by a code of the symbol 0, "the last distance", by the bit 0, and of one other symbol, by 1. NDIRECT is `direct`, and the symbol has 7 bits when it is not 0. -/
def copies (size : Nat) (symbol : Nat) (distances : List (Nat × Nat)) (direct : Nat := 0) : List (Nat × Nat) :=
  let bits := if direct = 0 then 6 else 7
  [(1, 1), (0, 1), (0, 2), (size - 1, 16), (0, 3), (0, 2), (direct, 4), (0, 2), (0, 2)] ++ [(1, 2), (0, 2), (0, 8)] ++ [(1, 2), (0, 2), (130, 10)] ++ [(1, 2), (1, 2), (0, bits), (symbol, bits)] ++ distances

/-- spec 062 FR1: a distance that is written with extra bits is the last one for the next command (RFC 7932 §4): here 7, for which the symbol 18 has the bits 2, and then 7 again. So is one of the direct ones, which are "from 1 to NDIRECT": here 7 by the symbol 22. The eight bytes before come from a meta-block that is stored. -/
theorem distances_are_kept :
    let stored := [(0, 1), (0, 1), (0, 2), (7, 16), (1, 1), (0, 3)] ++ (text "abcdefgh").map fun b => (b.toNat, 8)
    decode (stream (stored ++ copies 8 18 [(1, 1), (2, 2), (0, 1)])) = ⟨"abcdefghbcdefghb".toUTF8, 21, .done⟩ ∧
    decode (stream (stored ++ copies 8 22 [(1, 1), (0, 1)] (direct := 7))) = ⟨"abcdefghbcdefghb".toUTF8, 21, .done⟩ := by
  decide +kernel

/-- spec 062 FR1, FR7: "fill bits" behind the last meta-block have to be zeros up to the end of the byte (RFC 7932 §9.2), also where that is one with commands: here it is one bit, and a command more leaves none or has another byte's seven. -/
theorem fill_bits_behind_commands_are_zeros :
    let stored := [(0, 1), (0, 1), (0, 2), (7, 16), (1, 1), (0, 3)] ++ (text "abcdefgh").map fun b => (b.toNat, 8)
    let of (size : Nat) (commands : List (Nat × Nat)) := let d := decode (stream (stored ++ copies size 18 commands)); (d.ended, d.used, d.output.size)
    let two : List (Nat × Nat) := [(1, 1), (2, 2), (0, 1)]
    [of 8 two, of 8 (two ++ [(1, 1)]), of 12 (two ++ [(0, 1)]), of 16 (two ++ [(0, 1), (0, 1)]), of 16 (two ++ [(0, 1), (0, 1), (64, 7)]), of 16 (two ++ [(0, 1), (0, 1), (1, 7)])] =
      [(.done, 21, 16), (.error .lastPadding, 21, 16), (.done, 21, 20), (.done, 22, 24), (.error .lastPadding, 22, 24), (.error .lastPadding, 22, 24)] := by
  decide +kernel

/-- spec 062 FR3, FR10: the stream that the text's function writes (RFC 7932 §11.2), byte for byte: the octet 12 for the header with an empty meta-block of metadata, 248, 255 and 15 before each 65,536 bytes, three octets before what is left, which is 1 to 65,535 bytes, and 3. Fonts write with the same function in Lean
(`trivialStream`), and `BrotliCompressTrivial` is the text's. -/
def trivial_streams_are_written : Bool :=
  let input (count : Nat) : ByteArray := ⟨Array.ofFn (n := count) fun i => (i.val * 7 + i.val / 256).toUInt8⟩
  let of (count : Nat) (heads : List (Nat × List UInt8)) : Bool :=
    let (u, c) := (input count, trivialStream (input count))
    -- The blocks of the input by their sizes, each behind its three octets.
    let (own, i) := heads.foldl (fun (own, i) (size, head) => (own ++ head.toByteArray ++ u.extract i (i + size), i + size)) (bytes [12], 0)
    i == count && c == own ++ bytes [3] && Gen.Brotli.BrotliCompressTrivial u == c && decode c == ⟨u, c.size, .done⟩
  of 1 [(1, [0, 0, 8])] && of 32 [(32, [248, 0, 8])] && of 33 [(33, [0, 1, 8])] && of 8192 [(8192, [248, 255, 8])] && of 8193 [(8193, [0, 0, 9])] && of 65535 [(65535, [240, 255, 15])] &&
  of 65536 [(65536, [248, 255, 15])] && of 65537 [(65536, [248, 255, 15]), (1, [0, 0, 8])] && of 131072 [(65536, [248, 255, 15]), (65536, [248, 255, 15])] && of 200000 [(65536, [248, 255, 15]), (65536, [248, 255, 15]), (65536, [248, 255, 15]), (3392, [248, 105, 8])] &&
  trivialStream .empty == bytes [12, 3]

#guard trivial_streams_are_written

/-- spec 062 FR9: a dictionary stands before the window and not before the output: of 1,008 bytes, for WBITS 10, behind 1,010 bytes. A distance of 1,012 is four bytes back in it, by the symbol 31 with the extra bits 247. -/
def dictionaries_stand_before_the_window : Bool :=
  let stored := [(0b0100001, 7), (0, 1), (0, 2), (1009, 16), (1, 1), (0, 5)] ++ List.replicate 1010 (120, 8)
  let d := decode (stream (stored ++ copies 4 31 [(1, 1), (247, 8)])) {} .standard ("abcdef".toUTF8 : ByteArray)
  d.ended == .done && d.output.size == 1014 && d.output.extract 1010 1014 == "cdef".toUTF8

#guard dictionaries_stand_before_the_window

/-- spec 062 FR9, FR10: what an LZ77 dictionary gives is a part of the meta-block, too, whose length it may not exceed (RFC 7932 §9.3): of a copy of four bytes three are too few, four are just enough, and behind more there is another command. The distance 2 begins in the dictionary and goes on in what it has given. -/
theorem copies_from_a_dictionary_end_in_their_meta_block :
    let of (length : Nat) (distances : List (Nat × Nat)) := let d := decode (stream ([(0, 1)] ++ copies length 16 distances)) {} .standard ("abcdef".toUTF8 : ByteArray); (d.ended, d.output)
    -- The symbol 16 has one more bit, for the distances 1 and 2.
    of 3 [(1, 1), (1, 1)] = (.error .tooLong, .empty) ∧ of 4 [(1, 1), (1, 1)] = (.done, "efef".toUTF8) ∧ of 8 [(1, 1), (1, 1), (0, 1)] = (.done, "efefefef".toUTF8) ∧
    of 8 [(1, 1), (0, 1), (1, 1), (1, 1)] = (.done, "ffffffff".toUTF8) := by
  decide +kernel

/-- spec 062 FR2: the window that a stream asks for which begins at a byte of a file: behind a stream with one of 2^16 - 16 bytes, which is a byte here, one with 2^17 - 16. -/
theorem windows_of_streams_in_a_file :
    let file : ByteArray := ⟨#[0x06, 0x81, 0x01]⟩
    [0, 1].map ((format .standard .empty).askedAt file) = [65520, 131056] := by
  decide +kernel

/-- spec 062 FR2, FR9: the sizes of the alphabets of distances in a large window, and how many symbols are written of them: "(16 + NDIRECT + (124 << NPOSTFIX))" (RFC 9841 §6). -/
theorem alphabets_of_large_windows :
    let written (npostfix ndirect : Nat) := (distanceAlphabet (.ofBits 30 Rules.shared.largeWindow) npostfix ndirect).written
    [(0, 0), (0, 15), (1, 0), (3, 120)].map (fun (npostfix, ndirect) => written npostfix ndirect) = [140, 155, 264, 1128] := by
  decide +kernel

end Compression.Brotli.BordersTest
