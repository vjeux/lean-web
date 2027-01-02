import Compression.Encoders.Brotli.Stream

/-!
# What the inner functions of Brotli's encoder give

No standard says which of the many right streams of a text an encoder writes, so what is expected here is what functions of the pinned Brotli gave, compiled from `firefox-compression` and called one by one, with no operation of floating-point
numbers fused into another:
<https://github.com/mozilla-firefox/firefox/tree/240969af5975604545e2a230c17bcb3868808f45/modules/brotli/enc>. Each test names its function. Most questions are the shortest of some ten thousands that tell single changes of the functions here from
them (`cargo xtask mutate`), and all others agreed as well. Whole streams are in `Compression.Encoders.BrotliTest`.
-/

namespace Compression.Encoders.Brotli.InnerTest

/-- Some bytes in hexadecimal digits. -/
def bytes (digits : String) : ByteArray := (hex? digits).getD .empty

/-- spec 062 FR17: `BrotliParseAsUTF8` (`utf8_util.c`): which bytes are a character, by where fewer bytes would have done and where there are no characters any more. -/
def characters_at_their_borders : Bool :=
  let of (digits : String) := let b := bytes digits; parseAsUtf8 b 0 b.size
  [("7f", 1, true), ("00", 1, false), ("c1bf", 1, false), ("c280", 2, true), ("dfbf", 2, true), ("c2", 1, false), ("c27f", 1, false), ("c2c0", 1, false), ("e09fbf", 1, false), ("e0a080", 3, true), ("efbfbf", 3, true), ("e0a0", 1, false),
    ("dfbf80", 2, true), ("c28080", 2, true), ("efbfbf80", 3, true), ("e08fbfbf", 1, false), ("f08fbfbf", 1, false), ("f0908080", 4, true), ("f48fbfbf", 4, true), ("f4908080", 1, false), ("f09080", 1, false), ("f8908080", 1, false), ("80", 1, false)].all
    fun (digits, size, is) => of digits == (size, is)

#guard characters_at_their_borders

/-- spec 062 FR17: `BrotliIsMostlyUTF8` (`utf8_util.c`): more than three quarters of the bytes, and not just as many. -/
def texts_are_mostly_characters : Bool :=
  [("616161ff", false), ("61616161ff", true), ("c280", true), ("e0a08001", true), ("f0908080", true), ("f48fbfbfc3", true), ("f08fbfbfe0", false), ("f4908080", false), ("", false)].all
    fun (digits, is) => let b := bytes digits; isMostlyUtf8 b 0 b.size == is

#guard texts_are_mostly_characters

/-- spec 062 FR17: `DecideMultiByteStatsLevel` (`literal_cost.c`): with 25 bytes that begin a character of several or are in the middle of one it counts as such a text. -/
def texts_of_several_bytes : Bool :=
  let of (b : ByteArray) := multiByteLevel b 0 b.size
  let many (count : Nat) (digits : String) := bytes (String.join (List.replicate count digits))
  of (many 24 "c3a9") == 0 && of (many 25 "c3a9") == 1 && of (many 12 "e4b8ad" ++ bytes "61") == 0 && of (many 12 "e4b8ad" ++ bytes "c3a9") == 1 &&
    of (bytes "d096c0e4b8ade0d096e4b8ade1d096e4b8ade4b8adf090bfbfffe4b8ade4b8adc280bfe4b8adff") == 1

#guard texts_of_several_bytes

/-- `count` numbers below `most`, by the generator of Park and Miller. -/
def park (seed count most : Nat) : List Nat :=
  ((List.range count).foldl (fun (all, x) _ => let x := x * 48271 % 2147483647; (all.push (x / 256 % most), x)) (#[], seed)).1.toList

/-- spec 062 FR17: `BrotliEstimateBitCostsForLiterals` and `EstimateBitCostsForLiteralsUTF8` (`literal_cost.c`): what the literals of a text cost whose letters have one, two and three bytes, and those of bytes of two kinds, more than 2,000 of them, one
of which is no text: all numbers of binary32 as one. -/
def costs_of_literals : Bool :=
  let text : ByteArray := (String.ofList ((park 1258 300 96).map fun x => Char.ofNat (match x % 12 with | 0 => 0xE0 + x / 12 | 1 => 0x4E00 + x / 12 | 2 => 0xD0A0 + x / 12 | _ => 97 + x % 26))).toUTF8
  let parts (seed first most second other : Nat) : ByteArray := ⟨((park (seed + 1) first most).map (· + 128) ++ (park (seed + 2) second other).map (· + 50)).toArray.map Nat.toUInt8⟩
  let all (input : ByteArray) : UInt64 := (literalCosts input 0 input.size).toList.foldl (fun n c => n * 31 + c.toFloat32.toBits.toUInt64) 0
  all text == 0xfac9a488fe6a8258 && all (parts 2164 664 58 1339 122) == 0x34568c140d32a5da && all (parts 1428 121 44 1880 48) == 0x7e36d673f11c88c5

#guard costs_of_literals

/-- spec 062 FR17: `UTF8Position` (`literal_cost.c`): which byte of a character comes next, by the two before it: none behind a byte of ASCII or the end of a character of two bytes, the second one behind a byte that begins a character, and the third
behind the second one when the first says so. -/
theorem places_in_a_character :
    [(0, 127, 2), (0, 128, 2), (0, 191, 2), (0, 192, 2), (0, 255, 1), (0xDF, 128, 2), (0xE0, 128, 2), (0xE0, 191, 1), (0xE0, 127, 2), (0xFF, 192, 2), (0xE0, 192, 0), (0xE0, 128, 0)].map
      (fun (last, c, clamp) => utf8Position last c clamp) = [0, 0, 0, 1, 1, 0, 2, 1, 0, 1, 0, 0] := by
  decide +kernel

/-- spec 062 FR17: `BrotliPopulationCost` (`bit_cost_inc.h`) for a histogram of six symbols, of which one is long enough for the longest code: the same number of binary64. -/
def costs_of_symbols : Bool :=
  let counts := #[16384, 8, 32768, 1, 4, 64] ++ Array.replicate 250 0
  (populationCost counts (counts.foldl (· + ·) 0)).toBits == 0x40e681d9b3e472d2

#guard costs_of_symbols

/-- spec 062 FR17: `BrotliOptimizeHuffmanCountsForRle` (`entropy_encode.c`): counts that lead to more runs: which holes are filled, which counts side by side become one, and where such a row ends. -/
def counts_for_runs : Bool :=
  [([1, 1, 1, 2, 1, 3, 2, 1, 3, 1, 3, 2, 3, 1, 0, 1, 1], [1, 1, 1, 2, 1, 3, 2, 1, 3, 1, 3, 2, 3, 1, 1, 1, 1]),
    ([4, 5, 6, 7, 0, 9, 10, 4, 5, 6, 7, 8, 9, 10, 4, 5, 6, 7, 8], [4, 5, 6, 7, 0, 9, 10, 4, 5, 6, 7, 8, 9, 10, 4, 5, 6, 7, 8]),
    ([1, 1, 0, 1, 3, 1, 3, 1, 3, 3, 2, 0, 2, 0, 1, 0, 1, 2, 2], [1, 1, 0, 1, 3, 1, 3, 1, 3, 3, 2, 0, 2, 0, 1, 0, 1, 2, 2]),
    ([7, 9, 0, 3, 0, 8, 6, 3, 3, 8, 8, 9, 8, 6, 5, 9, 0, 0, 4, 4, 0, 4], [7, 9, 1, 3, 1, 8, 6, 3, 3, 8, 8, 9, 8, 6, 5, 9, 0, 0, 4, 4, 1, 4]),
    (List.replicate 11 2 ++ List.replicate 5 4 ++ List.replicate 6 3 ++ List.replicate 4 5 ++ List.replicate 7 7, List.replicate 11 2 ++ List.replicate 15 4 ++ List.replicate 7 7),
    ([1506, 1509, 1508, 1508, 1508, 1508, 1508, 1510, 1507, 1510, 1507, 1506, 1509, 1510, 1508, 1508, 1507, 1509, 1499, 1498, 1501, 1501, 1499, 1501, 1500, 1498, 1500, 1500, 1498], List.replicate 18 1508 ++ List.replicate 11 1500),
    ([21, 19, 21, 22, 24, 26, 24, 24, 22, 24, 22, 22, 25, 22, 24, 24, 26, 24, 24, 28, 24, 25, 28, 28, 28, 24, 27, 28, 30, 27, 28, 29, 28, 28, 26, 27, 26, 29, 26, 27, 27, 27, 28, 27], List.replicate 19 23 ++ List.replicate 25 27),
    ([158, 156, 159, 155, 159, 159, 158, 156, 158, 158, 156, 156, 155, 155, 159, 158, 152, 150, 149, 150, 150, 150, 149, 152, 149, 157, 154, 154, 158], List.replicate 16 157 ++ List.replicate 9 150 ++ List.replicate 4 156),
    ([8, 3, 8, 2, 0, 4, 4, 1, 2, 4, 0, 0, 7, 1, 6, 3, 1, 3, 8, 2, 1, 1, 1, 2, 1, 6, 2, 0, 7, 8, 4, 3, 7, 4, 0, 2, 8, 3, 7, 0, 5],
      [8, 3, 8] ++ List.replicate 9 2 ++ [7] ++ List.replicate 16 3 ++ List.replicate 5 5 ++ List.replicate 7 4)].all fun (before, after) =>
    smoothed (before ++ List.replicate (256 - before.length) 0).toArray 256 == (after ++ List.replicate (256 - after.length) 0).toArray

#guard counts_for_runs

/-- spec 062 FR17: `BuildAndStoreHuffmanTree` (`brotli_bit_stream.c`) for an alphabet of so many symbols: what describes the code, with the bits after the last whole byte, and the code of each symbol with its length. Of symbols that come up as often the one behind
has the longer code; and the lengths are said one by one up to 50 symbols, and in runs for more. -/
def codes_and_what_describes_them : Bool :=
  let of (size : Nat) (counts : List Nat) := (codingOf (counts ++ List.replicate (size - counts.length) 0).toArray size).map fun c => let b := sendAll {} c.fields; (b.bytes, b.valid, b.buffer, c.codes.toList.take counts.length)
  of 30 [1024, 256, 1024, 1, 512, 32768, 32768, 2048, 32, 2, 8192, 512, 4096, 16, 64, 128, 32768, 4096, 8, 32768, 8192] == some (bytes "6020915555a45e40cc53be5df033", 2, 2,
      [(31, 7), (255, 9), (63, 8), (16383, 15), (191, 8), (0, 2), (2, 2), (95, 7), (2047, 12), (32767, 15), (7, 5), (127, 8), (15, 6), (4095, 13), (1023, 11), (511, 10), (1, 2), (47, 6), (8191, 14), (3, 3), (23, 5)]) &&
    (of 50 ([2, 2] ++ List.replicate 12 7 ++ List.replicate 18 5)).any (fun (b, valid, buffer, _) => b == bytes "8f631f000000" && valid == 3 && buffer == 0) &&
    (of 51 [2, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 2, 2, 1, 0, 1, 0, 0, 2, 1, 2, 2, 1, 1, 0, 1, 1, 1, 0, 1, 2, 2, 1]).any fun (b, valid, buffer, _) => b == bytes "9f93998bd6266ad5" && valid == 7 && buffer == 34

#guard codes_and_what_describes_them

/-- spec 062 FR17: `BuildAndStoreBlockSplitCode` and `EncodeContextMap` (`brotli_bit_stream.c`): blocks of 1 and of 70,000 symbols, and a map whose run of 129 zeros goes beyond the longest one that a symbol says. -/
def blocks_and_maps : Bool :=
  let bits (fields : List Field) := let b := sendAll {} fields; (b.bytes, b.valid, b.buffer)
  (switchesOf { types := 2, blocks := [(0, 1), (1, 70000)] }).any (fun (_, fields) => bits fields == (bytes "1115c8", 3, 0)) &&
    (mapFields ([0, 1] ++ List.replicate 129 0) 2).any fun fields => bits fields == (bytes "b112beef", 5, 23)

#guard blocks_and_maps

/-- spec 062 FR17: `ShouldCompress` (`encode.c`): two bytes never, and more always but when there are few commands, more than 99 of 100 bytes are literals, and every thirteenth byte is nearly always another one: then it depends on both numbers,
of the literals and of the commands. The bytes count up in steps. -/
def what_is_worth_it : Bool :=
  !shouldCompress (bytes "faed") 0 2 1 0 && shouldCompress (bytes "78b6b7") 0 3 2 0 &&
    [(3130, 223, 3130, 13, false), (3320, 249, 3287, 14, true), (3133, 243, 3133, 1, true), (3200, 239, 3168, 1, true), (3328, 245, 3295, 14, false)].all fun (size, step, literals, commands, is) =>
      shouldCompress ((List.range size).map fun i => (i * step).toUInt8).toByteArray 0 size literals commands == is

#guard what_is_worth_it

/-- What the dictionary's words are found with. -/
def dictionary : Thunk Dictionary := Thunk.mk fun _ => .make

/-- spec 062 FR17: `BrotliFindAllStaticDictionaryMatches` (`static_dict.c`): for each length the word with its distance and the length that is written for it, between two lengths: behind `s `, a no-break space and a space, with one letter and with all of them
in capitals, what has no capitals, and words whose ends are at the longest length. -/
def words_at_their_borders : Bool :=
  [("7320746f6e7920", 4, 7, [(7, 7862, 4)]), ("c2a070757368", 4, 6, [(6, 104890, 4)]), ("205a617261676f7a61656967687427", 4, 15, [(9, 31439, 8)]), ("4e6963616c2220687265663d22687474703a2f2f7777772e6c", 4, 25, [(24, 295, 24)]),
    ("4e4943414c2220485245463d22485454503a2f2f5757572e2873", 4, 26, [(24, 1415, 24), (25, 3623, 24)]), ("c39a4e49434f2e", 4, 7, []), ("205b495d2e3d27", 4, 7, [(5, 87721, 4), (7, 122537, 4)]), ("54696d6520", 4, 5, [(3, 12434, 4), (4, 146, 4)]),
    ("20746865202720747970653d27746578742f6a61766173637269707427206f6620746865206c7920", 7, 40, [(29, 1316, 24), (33, 1988, 24), (37, 2340, 24)]),
    ("2074686520616476657274697365206f662074686520", 4, 21, [(4, 49889, 11), (5, 58081, 11), (14, 41998, 9), (18, 63502, 9)]), ("d9a1d98a", 4, 4, []), ("6520d8b4d98a20", 4, 7, [(7, 19446, 4)])].all fun (digits, least, most, expected) =>
    let found := dictionary.get.search (bytes digits ++ ⟨.replicate 64 0⟩) 0 least most
    ((List.range found.size).filterMap fun i => found[i]!.map fun (distance, code) => (i, distance, code)) == expected

#guard words_at_their_borders

/-- spec 062 FR17: `Hash15` (`static_dict.c`) and `HashBytes` (`hash_to_binary_tree_inc.h`) of four bytes. -/
def hashes_of_four_bytes : Bool :=
  [("09bf4adc", 85, 341), ("54696d65", 29680, 118721)].all fun (digits, word, string) => let b := bytes digits; hash 15 b[0]! b[1]! b[2]! b[3]! == word && keyAt b 0 == string

#guard hashes_of_four_bytes

/-- spec 062 FR17: `ExtendLastCommand` (`encode.c`): by how much the last copy grows over the bytes behind it, its length and its symbol: with the last distance or one that is written, which is no longer than there are bytes. -/
def copies_that_go_on : Bool :=
  let of (digits : String) (processed insert copy code last : Nat) := let (count, c) := extend (bytes digits) processed ⟨#[.of {} insert copy copy code], [last], 0⟩; (count, c.commands[0]!.copy, c.commands[0]!.symbol)
  of "61616262" 3 1 2 16 1 == (1, 3, 137) && of "6161616161" 4 2 2 0 1 == (1, 3, 17) && of "636363" 2 0 2 0 4 == (0, 2, 0) && of "6263636263" 3 1 2 0 1 == (0, 2, 8) && of "62626261626262616162" 4 2 2 16 2 == (0, 2, 144) &&
    of "6162616261626162616263" 4 2 2 17 2 == (6, 8, 150) && of "6162616261626162616263" 4 2 2 0 2 == (6, 8, 22) && of "6162616261626162616263" 4 2 2 18 3 == (0, 2, 144)

#guard copies_that_go_on

/-- Bytes that don't come again soon. -/
def noise (size : Nat) : ByteArray := ⟨(park 1 size 256).toArray.map Nat.toUInt8⟩

/-- The positions that are in some trees. -/
def positionsIn (t : Trees) : List Nat := ((t.buckets.filter (· ≠ 0)).map (· - 1)).qsort (· < ·) |>.toList

/-- spec 062 FR17: `FindAllMatches` (`hash_to_binary_tree_inc.h`): what came before a place, with its distance, its length and the length that is written for it, where all places before are in the trees: each is longer than the one before it, and nothing is
looked for in the trees when a near one has all that is left. -/
def strings_that_came_before : Bool :=
  let all : List (String × Nat × List (Nat × Nat × Nat) × List Nat) := [("7a7a7a7a7a7a7769", 4, [(1, 2, 2)], [2, 3]), ("626162616261626161", 4, [(2, 4, 4)], [2, 3]), ("616262616262626162616262626161626261626162616162616162", 17, [(3, 2, 2), (10, 4, 4)], List.range' 7 10)]
  let of (text : ByteArray) (start : Nat) : Trees × Array Match :=
    let input := text ++ ⟨.replicate 64 0⟩
    findAll ((List.range start).foldl (fun t i => t.put input i) (({} : Trees).grow text.size)) dictionary.get input start (text.size - start)
  -- All 162 bytes that are left are the same as 37 places before; a near string, 14 places before, has two of them.
  let long := bytes "6463636264626261646264626163646264636363616463616161626364646164646162616364636362646262616462646261636462646363636164636161616263646461646461626163646363626462626164626462616364626463636361646361616162636464616464616261636463636264626261646264626163646264636363616463616161626364646164646162616364636362646262616462646261636462646363636164636161616263646461646461626163646363626462626164626462616364626463636361646361616162"
  (all.all fun (text, start, found, positions) => let (t, own) := of (bytes text) start; own.toList.map (fun m => (m.distance, m.length, m.code)) == found && positionsIn t == positions) &&
    (of long 50).2.toList.map (fun m => (m.distance, m.length, m.code)) == [(14, 2, 2), (37, 162, 162)]

#guard strings_that_came_before

/-- spec 062 FR17: `StoreRange` (`hash_to_binary_tree_inc.h`): the last 63 positions of a string, and every eighth one before them when there are 512 or more. -/
def positions_of_long_strings : Bool :=
  let input := noise 800
  let of (start stop : Nat) := positionsIn ((({} : Trees).grow input.size).putRange input start stop)
  let eighths (start count : Nat) := (List.range count).map (start + 8 * ·)
  of 3 65 == List.range' 3 62 && of 3 66 == List.range' 3 63 && of 3 67 == List.range' 4 63 && of 0 574 == List.range' 511 63 && of 0 575 == eighths 0 64 ++ List.range' 512 63 && of 0 576 == (eighths 0 65 ++ List.range' 513 63) &&
    of 1 583 == (eighths 1 65 ++ List.range' 520 63) && of 0 582 == eighths 0 65 ++ List.range' 519 63

#guard positions_of_long_strings

/-- spec 062 FR17: `StitchToPreviousBlock` (`hash_to_binary_tree_inc.h`): the last 127 positions before a block, as many as it has bytes, when it has three and there are 128 bytes before it. -/
def positions_before_a_block : Bool :=
  let input := noise 800
  let of (pos size : Nat) := positionsIn ((({} : Trees).grow input.size).stitch input pos size)
  of 127 3 == [] && of 128 2 == [] && of 128 3 == [1, 2, 3] && of 128 6 == [1, 2, 3, 4, 5, 6] && of 129 3 == [2, 3, 4] && of 129 400 == List.range' 2 127 && of 300 127 == List.range' 173 127

#guard positions_before_a_block

/-- spec 062 FR17: `WrapPosition` (`encode.c`): the first 3 GiB are as they are, and behind them each 2 GiB fall together, from 1 GiB on. -/
theorem positions_that_wrap :
    let g := 2 ^ 30
    [0, 5, 3 * g - 1, 3 * g, 3 * g + 7, 4 * g - 1, 4 * g, 4 * g + 9, 5 * g, 6 * g + 1, 7 * g, 8 * g + 41].map wrapped =
      [0, 5, 3 * g - 1, g, g + 7, 2 * g - 1, 2 * g, 2 * g + 9, g, 2 * g + 1, g, 2 * g + 41] := by
  decide +kernel

/-- spec 062 FR17: `InitInsertCommand` (`command.h`): literals without a copy say a copy of 4 bytes, with a distance that nobody reads. -/
theorem commands_without_a_copy : Command.ofInsert 7 = { insert := 7, copy := 0, code := 4, symbol := 178, distance := 16, extraBits := 0, extra := 0 } := by
  decide +kernel

end Compression.Encoders.Brotli.InnerTest
