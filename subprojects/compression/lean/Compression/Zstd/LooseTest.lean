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

end Compression.Zstd.LooseTest
