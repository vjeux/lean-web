import Compression.Gen.Zstd.Tables

/-!
# Where RFC 8878 and the reference decoder part (spec 062 FR13)
-/

namespace Compression.Zstd

/-- What a decoder does where the text and the reference decoder are not the same. -/
structure Rules where
  /-- The longest code of a Huffman tree. "This specification limits the maximum code length to 11 bits" (§4.2.1), and the
  reference decoder takes 12. -/
  depth : Nat
  /-- How many symbols the distribution of a tree's weights may have, when its accuracy log is 5 and when it is 6: at most as many
  as are expected (`readDistribution`), and weights are from 0 to 11. The reference decoder takes as many as it has memory for. -/
  weights : Nat × Nat
  /-- Whether a block reaches the dictionary when it begins before Window_Size bytes are decoded, and all of it does. The text
  says it of each sequence: "As long as the amount of data decoded from this frame is less than or equal to Window_Size" (§5). -/
  dictionaryByBlock : Bool
  /-- How many symbols of a distribution have a probability, at least: "Note that there must be two or more symbols with nonzero
  probability" (§4.1.1), and the mode of a table that has one "must not be used when only one symbol is present"
  (§3.1.1.3.2.1). The reference decoder takes one symbol. -/
  symbols : Nat
  /-- Whether a dictionary may be one of raw content with fewer than eight bytes, or have the identifier 0. The text says of the
  former that "they must be at least 8 bytes", and "Dictionary_ID can be any value, except 0" (§5). The reference decoder takes
  both. -/
  anyDictionary : Bool
  /-- The largest offset code: "Offset codes are values ranging from 0 to N. A decoder is free to limit its maximum supported
  value for N. Support for values of at least 22 is recommended. At the time of this writing, the reference decoder supports a
  maximum N value of 31" (§3.1.1.3.2.1.1). "That expected number of symbols never exceeds 256" (§4.1.1), so without such a limit
  it is 255, and an offset that goes beyond the window is an error where it is used. -/
  offsetCode : Nat
  /-- How much room the reference decoder has from the frames before this one: it keeps the largest that it had (`Header.room`). -/
  buffer : Nat := 0
  /-- Whether a Raw_Block and an RLE_Block are held to Block_Maximum_Size (§3.1.1.2.4). The reference decoder before its version 1.6 didn't look at that
  in a frame that it decoded at once. -/
  holdsBlocks : Bool := true
  /-- Whether what a Compressed_Block decodes to is held to Block_Maximum_Size, or only to the largest block, 128 KB. "This maximum is applicable to both the
  decompressed size and the compressed size of any block in the frame" (§3.1.1.2.4); before its version 1.6 the reference decoder held only to 128 KB what the
  sequences of a block add to its literals, in a frame that it decoded at once. -/
  holdsDecoded : Bool := true
  /-- Whether an RLE_Block that repeats its byte no time is held to Block_Maximum_Size, whose content is one byte: in a frame without content it is 0. The
  reference decoder takes such a block in a frame that it decodes at once. -/
  holdsEmptyRepeat : Bool := true
  /-- Whether the dictionary stays in reach after Window_Size bytes of the frame, though it "is no longer accessible" then (§5). The reference decoder keeps it
  in a frame that it decodes at once, and Chromium, which has its rules from before 1.6, in every frame. -/
  keepsDictionary : Bool := false
  /-- Whether offsets are held to the window. "[A]ll offsets leading to previously decoded data must be smaller than Window_Size"
  (§3.1.1.4), which the reference decoder does not check in a frame that it decodes at once: all of its content is there. -/
  holdsOffsets : Bool := true
  /-- Whether a Compressed_Block may have a Block_Size of 0, which has no room for its two sections, and whether an empty last block ends a
  frame without a look at Frame_Content_Size. The reference decoder went over empty blocks like that before its version 1.6, unless it
  decoded a frame at once. -/
  skipsEmpty : Bool := false
  /-- Whether literals are decoded once more as the reference decoder does it when their streams are not "entirely and exactly consumed" (§4.2.2), which lets
  some of them through (`Loose`); and whether its loop for four streams at once is there, which is for processors with 64 bits, on x86 with BMI2. -/
  looseLiterals : Option Bool := none
  /-- Whether the description of a table that needs more bits than there are goes on with the last four bytes of its block, as in the reference decoder
  (`Loose`). -/
  wrapsTables : Bool := false
  /-- Whether offsets reach as far as the buffer has data in which the reference decoder puts out a frame that comes in pieces (`History`), and whether that is
  held to Window_Size once so much is decoded, as in Firefox's copy of 1.6. -/
  ring : Option Bool := none
  /-- How many bytes of a Raw_Block are put into that buffer at once. The reference decoder takes as many as the piece of its input has, so the network decides that,
  and this is a free choice: 128 KB is all of a block. -/
  rawPiece : Nat := Gen.Zstd.mostBlock
deriving Repr, DecidableEq

/-- What RFC 8878 says. -/
def Rules.standard : Rules :=
  { depth := Gen.Zstd.mostTreeDepth, weights := (12, 12), dictionaryByBlock := false, symbols := 2, anyDictionary := false,
    offsetCode := Gen.Zstd.mostSymbols - 1 }

/-- What the reference decoder does, since its version 1.6, with a frame that comes in pieces, on a processor with all that its loops are for. -/
def Rules.reference : Rules :=
  { depth := 12, weights := (92, 12), dictionaryByBlock := true, symbols := 1, anyDictionary := true,
    offsetCode := Gen.Zstd.mostOffsetCode, looseLiterals := some true, wrapsTables := true, ring := some true }

/-- What the reference decoder does when it has all of a frame and room for all of its content, and decodes it at once. -/
def Rules.atOnce : Rules := { Rules.reference with holdsOffsets := false, ring := none, keepsDictionary := true, holdsEmptyRepeat := false }

/-- What it did before its version 1.6 with a frame that comes in pieces. -/
def Rules.before16 : Rules := { Rules.reference with skipsEmpty := true, keepsDictionary := true, ring := some false }

/-- And with one that it decoded at once: a block and what its sequences add were held to the largest block, 128 KB, and not to Block_Maximum_Size. -/
def Rules.atOnceBefore16 : Rules := { Rules.atOnce with holdsBlocks := false, holdsDecoded := false }

end Compression.Zstd
