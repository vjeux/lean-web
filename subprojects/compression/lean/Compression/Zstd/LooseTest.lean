import Compression.Writer
import Compression.Zstd.Test

/-!
# Tests of what Zstandard's reference decoder lets through

The frames are those of `tests/profiles/rfc8878/`, or smaller ones that show one rule alone. What each decoder makes of them is what the copies of Zstandard in
Chromium and in Firefox did, whole and in pieces, and Firefox's compiled without its fast loop. The comparisons with Node and the browsers have many more
(spec 062 FR13).
-/

namespace Compression.Zstd.LooseTest

/-- How a frame ends by some rules, with the size of its content. -/
def ends (data : ByteArray) (rules : Rules) : End Error × Nat :=
  let d := decode data {} rules
  (d.ended, d.output.size)

/-- spec 062 FR13: literals of one stream or four that leave a bit. The text refuses them (`Rules.standard`). In the first frame a table of two symbols at a time has the
last symbol of a stream with the one behind it, whatever the processor is (`literals-left-over`); in the second the fast loop doesn't look, and without it the frame
is refused. -/
def literals_that_are_left_over : Bool :=
  let slow := { Rules.reference with looseLiterals := some false }
  let both := hex ("28b52ffd000084030006301b801019001900190000000000000000000000000000000000000000000000000001000000000000000000000000000000000000000000" ++
    "000000010000000000000000000000000000000000000000000000000100000000000000000000000000000000000000000000000001002d00001340000400")
  let fast := hex ("28b52ffd1102008d02003e0480100017310b6b0cc36f540213f9cd3eb6afacfeffffc6e0f771160a00090009004d021809001101003e04808300429801d323e1a11b0100" ++
    "64913033202fb20066462a800a01841480ff010c38bd01")
  (ends both .standard).1 = .error .literalsStream && ends both .reference = (.done, 769) && ends both slow = (.done, 769) &&
  (ends fast .standard).1 = .error .literalsStream && ends fast .reference = (.done, 82) && (ends fast slow).1 = .error .literalsStream &&
  -- The same tables of two, by how many literals there are and in how many bytes.
  !takesPairs 82 60 && takesPairs 769 103 && !takesPairs 255 20

#guard literals_that_are_left_over

/-- spec 062 FR1, FR13: a stream of literals can have fewer bytes than a jump table, and what comes before a skippable frame's end fewer than its head. Nothing is read of what isn't there, by
the text's rules and by the reference decoder's: `cargo xtask mutate` runs this where a read behind the end stops the program. -/
def short_inputs_are_not_read_beyond : Bool :=
  (Huffman.of 11 #[4, 3, 2, 0, 1]).toOption.any (fun tree =>
    -- The code of the symbol 0 is a bit of 1. With five symbols and a bit that ends them, there's one left over for four.
    (List.range 6).all fun size =>
      let own : ByteArray := ⟨Array.replicate size 0xFF⟩
      (readStreams .standard tree own true (8 * size - 1)).toOption == (if size = 0 then none else some ⟨Array.replicate (8 * size - 1) 0⟩) &&
      [Rules.standard, .reference].all fun rules => (readStreams rules tree own true (8 * size)).toOption.isNone) &&
  let frame := hex "502a4d1803000000010203"
  (List.range 11).all (fun size => (skippableAt? (frame.extract 0 size) 0).isNone) && (skippableAt? frame 0).any (·.2 = 11)

#guard short_inputs_are_not_read_beyond

/-- spec 062 FR13: a tree that is right gives the same with the reference decoder's loops as by the text, in one stream and in four, with one symbol at a time and two. -/
def loops_give_what_the_text_does : Bool :=
  (Huffman.of 11 #[4, 3, 2, 0, 1]).toOption.any fun tree =>
    -- The symbols 0 to 5 have the codes 1, 01, 001, none, 0000 and 0001. A stream is written from its last symbol to its first, behind the bit that ends it.
    let codes : Array (List Bool) := #[[true], [false, true], [false, false, true], [], [false, false, false, false], [false, false, false, true]]
    let stream (symbols : List Nat) : ByteArray :=
      let bits := (symbols.flatMap (codes[·]!)).reverse ++ [true]
      pack bits
    let symbols (n k : Nat) := (List.range n).map fun i => [0, 1, 0, 2, 5, 0, 4, 1][(i * k + i / 7) % 8]!
    [1, 2, 7, 8, 31, 100, 333].all fun n => [1, 3, 5].all fun k => [false, true].all fun isDouble =>
      let tree := { tree with isDouble }
      let own := stream (symbols n k)
      let text := ((readStream tree own n .empty).toOption).getD .empty
      let four := List.replicate 4 own
      text.toList.map (·.toNat) == symbols n k && looseStream tree own 0 own.size n .empty == some text &&
      [true, false].all fun isFast =>
        looseStreams isFast tree (four.foldl (· ++ ·) .empty) 0 (four.map (·.size)) (4 * n) == some (text ++ text ++ text ++ text)

#guard loops_give_what_the_text_does

/-- spec 062 FR13: the description of a table that ends behind its block (`table-after-its-block`) goes on with the block's last four bytes, and here is a whole one
then. With no more than the block's own bits a block gives what the text says of it; and what the reference decoder can't read either stays an error. -/
def tables_that_are_longer_than_their_block : Bool :=
  let long := hex "28b52ffd000075000008610158010082aa8ac160c290a5"
  (ends long .standard).1 = .error .tableEnd && ends long .reference = (.done, 4) && ends long .atOnce = (.done, 4) &&
  (ends long { Rules.reference with wrapsTables := false }).1 = .error .tableEnd &&
  -- Tables that are whole, and by both readers the same, with bytes behind them and with none; and one that is cut short is none for either.
  [[0x10, 0xF0, 0x7B, 0x07, 0x00], [0x10, 0xF0, 0xFB, 0x19, 0x00], [0x10, 0xF0, 0x07, 0x02, 0x00], [0x64, 0x01, 0x10, 0xF2, 0x07, 0x00].drop 2].all (fun table =>
    let block : ByteArray := ⟨table.toArray⟩
    match readDistribution 9 256 1 block 0, wrappedDistribution 9 256 1 block 0 with
    | .ok own pos, some (theirs, stop) => own == theirs && pos = 8 * stop
    | _, _ => false) &&
  (ends (hex "28b52ffd00002d0000086101540101") .reference).1 = .error .tableEnd

#guard tables_that_are_longer_than_their_block

/-- spec 062 FR13: blocks that repeat a byte, each of 1,024 bytes as the window is, and a copy of three bytes from so many before the end. The buffer of the reference
decoder has room for 3,136 bytes, so it begins again behind the third block: Chromium's reaches all that was there before, Firefox's and Node's only a window of
it (`offset-beyond-the-window`, `offset-of-almost-two-windows`). When the decoder has all of the frame at once, and the frame says its size, all of its content is in reach. -/
def offsets_beyond_the_window : Bool :=
  let blocks (n : Nat) := (List.range n).flatMap fun i => Test.block 1 1024 [(0x61 + i).toUInt8] false
  let copy (offset : Nat) : List UInt8 :=
    -- The offset and 3 as the code for its highest bit and the bits below, behind the bit that ends the stream.
    let value := offset + 3
    let bits := if value < 256 then [value.toUInt8] else [(value % 256).toUInt8, (value / 256).toUInt8]
    Test.compressed ([0x08, 0x61, 0x01, 0x54, 1, value.log2.toUInt8, 0] ++ bits)
  let of (n offset : Nat) := Test.frame (blocks n ++ copy offset)
  let is (n offset : Nat) (rules : Rules) := (ends (of n offset) rules).1 = .done
  is 3 1024 .standard && !is 3 1025 .standard && is 2 1025 .reference && is 2 1025 .before16 &&
  is 3 1025 .reference && !is 3 1026 .reference && is 3 2000 .before16 && is 3 3073 .before16 && !is 3 3074 .before16 && is 3 3073 .atOnce &&
  -- Two bytes back from the literal is the end of the old content, behind which the new one is, that begins with the literal.
  (decode (of 3 2) {} .before16).output.extract 3072 3076 == "acac".toUTF8 && (decode (of 3 1026) {} .before16).output.extract 3072 3076 == "abcc".toUTF8 &&
  -- A frame that says its size, when it fits, has a buffer for all of it.
  (ends ⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x40, 0x00, 0x04, 0x0B] ++ (blocks 3 ++ copy 3073).toArray⟩ .reference).1 = .done

#guard offsets_beyond_the_window

/-- spec 062 FR13: a Raw_Block is put into that buffer in the pieces in which it comes over the network, and behind each the buffer may begin again: of five of them a
copy from 4,000 bytes back is there when they come whole, and is not when they come byte after byte. -/
def raw_blocks_come_in_pieces : Bool :=
  let blocks := (List.range 5).flatMap fun i => Test.block 0 1024 (List.replicate 1024 (0x61 + i).toUInt8) false
  let data := Test.frame (blocks ++ Test.compressed [0x08, 0x61, 0x01, 0x54, 1, 11, 0, 0xA3, 0x0F])
  ends data .before16 = (.done, 5124) && (ends data { Rules.before16 with rawPiece := 1 }).1 = .error .offset &&
  ({} : History).wrote 100 none 10 7 95 = { own := 4, before := 91, isAgain := true } &&
  ({} : History).wrote 100 none 10 95 95 = { own := 0, before := 95, isAgain := true } &&
  ({} : History).wrote 100 (some 100) 10 95 95 = { own := 95 }

#guard raw_blocks_come_in_pieces

/-! ## What the reference decoder's functions give, line by line

Each line is what the functions named here gave for it, inner ones of the copy of Zstandard in Chromium 159, compiled from `external/chromium-zstd` and run. They are the shortest of more than two million by chance of which each tells one or more single changes of the functions here from them (`cargo xtask mutate`), and all others agreed as well. -/

/-- The tree of a description, with one symbol at a time or two. -/
def treeOf (description : String) (isDouble : Bool) : Huffman := ((treeDescription .reference ((hex? description).getD .empty)).toOption.map fun (tree, _) => { tree with isDouble }).getD { depth := 0, cells := #[] }

/-- Some bytes in hexadecimal digits. -/
def read (digits : String) : ByteArray := (hex? digits).getD .empty

/-- spec 062 FR13: `BIT_initDStream` and `BIT_reloadDStream`: from where the 64 bits are loaded, how many of them are used then, and whether the stream goes on. The first byte that may be loaded is 0. -/
def bits_are_loaded_as_there : Bool :=
  let bytes := read "01264b7095badf04294e7398bde207"
  let reload (at_ consumed : Nat) : Nat × Nat × Bool := let (s, goesOn) := ({ bits := word bytes at_, consumed, at_, start := 0 } : Loaded).reload bytes; (s.at_, s.consumed, goesOn && s.bits == word bytes s.at_)
  reload 1 64 == (0, 56, false) && reload 1 65 == (1, 65, false) && reload 1 8 == (0, 0, true) && reload 1 9 == (0, 1, true) && reload 7 64 == (0, 8, false) && reload 0 0 == (0, 0, false) && reload 0 64 == (0, 64, false) && reload 7 55 == (1, 7, true) &&
  (Loaded.init (read "b3a415b76a32901d01") 0 9).any (fun s => (s.at_, s.consumed, s.bits) == (1, 8, 80378914575685028)) && (Loaded.init (read "b3a415b76a329000") 0 8).isNone &&
  (Loaded.init (read "b3a415") 0 3).any (fun s => (s.at_, s.consumed, s.bits) == (0, 44, 1418419)) &&
  [(1, 0), (0, 64), (2 ^ 63, 63), (2 ^ 62, 62)].all (fun (bits, zeros) => trailingZeros (.ofNat bits) == zeros) &&
  -- Nothing is used: then it is the highest bits that are looked at; and behind the last one they are the highest ones again.
  [(0, 8, 0xA5), (4, 8, 0x5F), (64, 8, 0xA5), (68, 4, 0x5), (53, 11, 0x401)].all fun (consumed, n, bits) => ({ bits := 0xA5F0000000000401, consumed, at_ := 0, start := 0 } : Loaded).look n == bits

/-- spec 062 FR13: `HUF_decodeStreamX1` and `HUF_decodeStreamX2`: what they give for so many symbols, and the place and the bits where they stop, also of a stream that is none for them. -/
def streams_are_left_as_there : Bool :=
  [("831110", true, "a75e8617d1a8bda801", 0, 0, 0, ""), ("8111", false, "f4dbf26947e78e9712", 4, 0, 3, "00020100"), ("8010", true, "ef", 1, 0, 59, "01"), ("8010", true, "3f11775973a912ec05", 2, 0, 0, "0001"),
   ("8bcba987654321", true, "6e22a677977272fcd5", 15, 0, 19, "000101010000000000000300000202")].all fun (tree, isDouble, bytes, count, at_, consumed, out) =>
    (Loaded.init (read bytes) 0 (read bytes).size).any fun stream =>
      let g := ({ stream, left := count, out := .empty } : Giving).all (treeOf tree isDouble) (read bytes)
      (g.stream.at_, g.stream.consumed, g.left, g.out) == (at_, consumed, 0, read out)

/-- spec 062 FR13: `HUF_decompress1X_usingDTable` and `HUF_decompress4X_usingDTable`, with the fast loop and without it: what they give, and nothing for an error. Four streams begin with the jump table. -/
def streams_are_taken_as_there : Bool :=
  let one (tree : String) (isDouble : Bool) (count : Nat) (bytes : String) := looseStream (treeOf tree isDouble) (read bytes) 0 (read bytes).size count .empty
  let four (tree : String) (isDouble : Bool) (count : Nat) (bytes : String) : Option ByteArray × Option ByteArray :=
    let bytes := read bytes
    let sizes := [little bytes 0 2, little bytes 2 2, little bytes 4 2]
    let of (isFast : Bool) := looseStreams isFast (treeOf tree isDouble) bytes 6 (sizes ++ [bytes.size - 6 - sizes.sum]) count
    (of true, of false)
  one "911b79511b1168a4a11a" true 10 "01010410000338800320800208" == some (read "0f09121210060d090201") && one "8010" false 60 "f1361b0c268710" == none &&
  four "8aba9876543210" true 85 "0a0009000800ffffffffffffffffffffffffffffffffffffff04010001000104040000ff0000000000ffff00ff000010" == (none, none) &&
  four "8010" true 9 "0800080008002dd5cc27f10cf2000fb7069ea726a6ef417d9bcc19c1686c792da90478268400" == (none, none) && four "8010" true 21 "0100010001004a487179" == (none, none) &&
  four "822110" true 10 "080008000800ffffffffffffffffffffffffffffff0046aea9f43b891400fb62402044e03100" == (some (read "03030301010201010101"), none) &&
  four "8aba9876543210" false 66 "0a0008000a00ffffffffffffffffffff00000101040001040000ff00ffffff00ffffffffffffffffffffff" == (none, none) &&
  four "8111" false 16 "0900080008008cc7f69dfa37ad5af0ffffffffffffffff7eaa3b9bf8cf8e00ffffffffffffff00" == (some (read "02020200020202020000000000000000"), none) &&
  four "8111" true 36 "090009000800d5a211378f167e24d28f8813afe86b8d7084ac9d724a10f24bddffffffffffffff00" == (some (read "020100020001000200000002000102020000020102020101000201000000000202020202"), none) &&
  four "8010" true 37 "080007000800ff00ffffffffffffff0000ffff000d0000ffffff00ff62ebe429057fc7086e" == (none, none) &&
  four "8aba9876543210" false 40 "0a00090008000e28000010000000e007000084000c01020402d4d58a5caba0e8ff00021000000020000078" == (some (read "00000000000a0a0b0a0a06080804000b040a0a01000000000000000000000000000a0b0a0a0b0b09"), none) &&
  four "8aba9876543210" false 55 "0800080009001080000000000008b52a20a000060020572b02010040000010b8c50309b812ff3f" == (some (read "0a0a0a0b0b0a05020a010a040a030a070009010707010101010001010a0b0a0b0603010100010101000000000000000000000000000000"), none) &&
  four "8665432100" true 40 "0a000800080095300600200880000880944210ddd620ff07ef394d82b5a8e00fee20911d610a922b" == (some (read "05070507050707050505000000000000000000000000000000000701010301010000020207010200"), none) &&
  -- At the edge of the loop for eleven symbols or ten, and with two symbols behind it.
  one "8665432100" true 11 "210001084000021002" == some (read "0405040504050405040504") && one "8665432100" true 11 "200001084000021002" == some (read "0405040504050405040504") &&
  one "8aba9876543210" true 10 "210020084108421002" == some (read "04050405040504050a04") && one "8aba9876543210" true 10 "210421084108020002" == some (read "0a040504050405040504") &&
  -- Streams of more than 256 bytes, of ones alone, and the first of these lines as `readStreams` has it, which asks the text's reader first.
  [false, true].all (fun isDouble =>
    let bytes : ByteArray := read "020101010001" ++ ⟨Array.replicate (258 + 257 + 256 + 300) 255⟩
    looseStreams true (treeOf "8010" isDouble) bytes 6 [258, 257, 256, 300] 8188 == some ⟨Array.replicate 8188 1⟩ && looseStreams false (treeOf "8010" isDouble) bytes 6 [258, 257, 256, 300] 8188 == none &&
      (readStreams .reference (treeOf "8010" isDouble) bytes false 8188).toOption == some ⟨Array.replicate 8188 1⟩) &&
  (readStreams .reference (treeOf "8aba9876543210" false) (read "0a00090008000e28000010000000e007000084000c01020402d4d58a5caba0e8ff00021000000020000078") false 40).toOption == some (read "00000000000a0a0b0a0a06080804000b040a0a01000000000000000000000000000a0b0a0a0b0b09") &&
  four "8f91a112419859671a" false 32 "09000c0008000820c002103080020403080001085080010c8000010a201440010808010520400104a008000002" == (some (read "100706030b0e06010e0707100e0e03070d060308100d04020103090804100e10"), none)

/-- spec 062 FR13: `FSE_readNCount` for a description that its block ends in: the accuracy log, the byte behind it, and the probabilities. Flags that go on are loaded again behind each twelve, and bits behind the last byte are those of the last four again, or zeros where there are fewer than eight bytes. -/
def descriptions_are_read_as_there : Bool :=
  let of (bytes : String) (symbols : Nat) := (wrappedDistribution 15 symbols 1 (read bytes) 0).map fun (d, stop) => (d.log, stop, d.points.toList)
  ["13403bc4ffffffc41bffffff", "14e0ffffffe2c7ffffff", "11fcffffffffff6ff0ffffffffff2704ffffffffffff"].all (of · 256 == none) && ["9184ffff7f0500", "910d855200"].all (of · 53 == none) && of "fcff3f" 13 == none &&
  of "f107" 9 == some (6, 2, [64]) && of "61fc" 32 == some (6, 2, [5, 59]) && of "2a0000000800feff" 32 == some (15, 8, [1, -1, 1, 32765]) &&
  -- 32 symbols with one point each, which are one more than 31.
  of "20841042444444444444444492244907" 32 == some (5, 16, List.replicate 32 1) && of "20841042444444444444444492244907" 31 == none &&
  -- Of fewer than eight bytes: with zeros behind them up to the eighth, and no more.
  of "01000b00008b" 32 == none && of "01004a2a0045" 53 == none && of "0000aa0000" 32 == none && of "002d8b0001" 53 == none &&
  numberAt (read "ffffff") 1 8 == 255 && numberAt (read "ffffff") 15 2 == 3 && numberAt (read "ff") 7 9 == 1

/-- spec 062 FR13: `HUF_selectDecoder`, for each sixteenth of their size to which literals can be compressed: from how many blocks of 256 on they get a table of pairs, up to the 512 that a block has at most, and that it is none below that. Where it is never one the row has nothing. -/
def tables_are_chosen_as_there : Bool :=
  let first : List (Option Nat) := [none, none, some 3, some 5, some 5, some 6, some 7, some 9, some 12, some 15, some 18, some 27, some 41, some 173, none, none]
  (List.range 513).all fun blocks => (first.zip (List.range 16)).all fun (first, sixteenths) =>
    let count := min (blocks * 256 + 255) 131072
    let size := (sixteenths * count + 15) / 16
    takesPairs count size == first.any (· ≤ blocks) && !takesPairs count count && (blocks = 0 || takesPairs (blocks * 256) ((sixteenths * blocks * 256 + 15) / 16) == first.any (· ≤ blocks))

#guard bits_are_loaded_as_there
#guard streams_are_left_as_there
#guard streams_are_taken_as_there
#guard descriptions_are_read_as_there
#guard tables_are_chosen_as_there

/-- spec 062 FR13: how many symbols the distribution of a tree's weights may have: in the reference decoder 92 with an accuracy log of 5 and 12 with one of 6, and by the text 12 with both, for weights are 0 to 11 (§4.2.1). Each description has its weights behind it, and by one symbol more it is none. -/
def symbols_of_weights_as_there : Bool :=
  let isOne (rules : Rules) (description : String) := (treeDescription rules (read description)).toOption.any fun (_, used) => used = (read description).size
  ["0610f07b070004", "0610f0fb190004", "0d10f0fbffffffffffff9f010004", "0d10f0fbffffffffffffbf010004", "0611e0ef1b0010", "0611e0ef1d0010"].all (isOne .reference) && !isOne .reference "0d10f0fbffffffffffffdf010004" && !isOne .reference "0611e0ef670010" &&
  -- The first one has 12 symbols, and the next one 13.
  isOne .standard "0610f07b070004" && !isOne .standard "0610f0fb190004" && isOne .standard "0611e0ef1d0010" && !isOne .standard "0611e0ef670010"

/-- spec 062 FR13: in a frame that it decodes at once the reference decoder keeps the dictionary in reach behind its window: 1,028 bytes of content, a window of 1,024, and a copy from 1,033 bytes back, where the dictionary of eight bytes begins. One byte more is none, in pieces neither is, and the text says so too. -/
def dictionaries_at_once_as_there : Bool :=
  let of (offset : Nat) (rules : Rules) : Option String :=
    let value := offset + 3
    let body := Test.block 0 1024 (List.replicate 1024 0x78) false ++ Test.compressed [0x08, 0x79, 0x01, 0x54, 1, 10, 0, value.toUInt8, (value / 256).toUInt8]
    let d := decode ⟨#[0x28, 0xB5, 0x2F, 0xFD, 0x40, 0x00, 0x04, 0x03] ++ body.toArray⟩ {} rules (((Dictionary.raw "abcdefgh".toUTF8 rules).toOption).getD .none)
    if d.ended = .done then String.fromUTF8? (d.output.extract 1024 1028) else none
  of 1033 .atOnce == some "yabc" && of 1034 .atOnce == none && of 1033 .reference == none && of 1033 .standard == none

#guard symbols_of_weights_as_there
#guard dictionaries_at_once_as_there

end Compression.Zstd.LooseTest
