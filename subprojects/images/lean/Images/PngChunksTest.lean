import Images.Png.View
import Images.PngFilesTest

/-!
# PNG: what is wrong with a file, a chunk or its data (§13.1)

The files are those of `PngFilesTest`, changed in one place each.
-/

namespace Images.PngChunksTest

open Raster Images.Png Images.Gen.Png Images.PngFilesTest

/-- What is wrong with the first bytes of a file. -/
def problemsOfFirst (n : Nat) : List Problem × Stopped := problems ((pixel.encode { compress := store }).extract 0 n)

/-- spec 066 FR1, FR9: a file that is cut asks for more, and has nothing else wrong: in its signature, its header, its image data and its end. -/
theorem a_file_that_is_cut_needs_more : ∀ n ∈ [0, 7, 8, 30, 45, 60], problemsOfFirst n = ([.endOfStream], .needsInput) := by
  decide +kernel

-- spec 066 FR9: it does wherever it is cut.
#guard (List.range (pixel.encode { compress := store }).size).all fun n => problemsOfFirst n = ([.endOfStream], .needsInput)

/-- spec 066 FR1, FR9: what is wrong with a chunk of any type is named by the number of the chunk, and ends the reading when the image needs it: another check value, a letter that is
none, the reserved bit, and a critical chunk that nobody knows. So is a wrong signature, what follows the end, and a length that no chunk may have, before its bytes come. -/
theorem chunks_that_are_wrong_are_named :
    let bad (i : Nat) := { chunk i with crc := (chunk i).crc + 1 }
    let unknown (type : String) := insert 3 [chunkOf type.toUTF8 ⟨#[1, 2, 3]⟩]
    problems (⟨#[0x89, 0x50, 0x4E, 0x47, 0x0A, 0x0A]⟩ ++ (fileOf chunks).extract 8 99) = ([.signature], .fatal) ∧
    problems ((fileOf chunks).push 0) = ([.afterEnd], .atEnd) ∧ problems (signature ++ ⟨#[0x80, 0, 0, 0]⟩) = ([.chunk 0 .length], .fatal) ∧
    replace 3 (bad 3) = ([.chunk 3 .crc], .fatal) ∧ replace 2 (bad 2) = ([.chunk 2 .crc], .atEnd) ∧ replace 1 (bad 1) = ([.chunk 1 .crc], .fatal) ∧
    unknown "abCd" = ([], .atEnd) ∧ unknown "abcd" = ([.chunk 3 .reservedBit], .atEnd) ∧ unknown "abC1" = ([.chunk 3 .chunkType], .atEnd) ∧
    unknown "ABCD" = ([.unknownCritical 3], .fatal) := by
  decide +kernel

/-- spec 066 FR1, FR9: a palette that only suggests colors is no loss: one that is damaged, by its check value or by its size, ends nothing in a truecolor image. One without a color does, as in all
browsers. -/
theorem suggested_palettes_can_be_damaged :
    let own (palette : Chunk) := problems (fileOf [chunkWith 2 (.IHDR ⟨1, 1, 8, 2, 0, 0, 0⟩), palette, chunkWith 2 (.IDAT ⟨store ⟨#[0, 1, 2, 3]⟩⟩), chunkWith 2 (.IEND {})])
    own (chunk 1) = ([], .atEnd) ∧ own { chunk 1 with crc := (chunk 1).crc + 1 } = ([.chunk 1 .crc], .atEnd) ∧
    own (chunkOf ChunkType.PLTE.bytes ⟨#[1]⟩) = ([.data 1 .PLTE], .atEnd) ∧ own (chunkOf ChunkType.PLTE.bytes .empty) = ([.value 1 .PLTE .paletteSize], .fatal) := by
  decide +kernel

/-- spec 066 FR1, FR9: the data of a frame are used though their check value is another one, and have no place before those of the image. -/
theorem frame_data_are_used_without_their_check_value :
    let frame := chunkWith 3 (.fdAT ⟨0, ⟨#[1, 2]⟩⟩)
    let of (all : List Chunk) := let r := (read (fileOf all)).1; (r.problems.toList, r.find? fun | .fdAT x => some x.frame_data.toList | _ => none)
    of (chunks.take 4 ++ [{ frame with crc := frame.crc + 1 }] ++ chunks.drop 4) = ([.chunk 4 .crc], some [1, 2]) ∧
    of (chunks.take 3 ++ [frame] ++ chunks.drop 3) = ([.misplaced 3 .fdAT], none) := by
  decide +kernel

/-- spec 066 FR9: an image that is beyond a limit is none, and which limit it was is told. -/
theorem images_stay_within_limits :
    let r : Reading := { known := some { header := ⟨1000, 2, 8, 0, 0, 0, 0⟩ }, chunks := #[.acTL ⟨3, 0⟩] }
    let of (limits : Limits) := ((r.header? limits).isSome, r.beyond? limits)
    of {} = (true, none) ∧ of { side := some 1000, pixels := some 2000, frames := some 3 } = (true, none) ∧ of { side := some 999 } = (false, some .side) ∧
    of { pixels := some 1999 } = (false, some .pixels) ∧ of { frames := some 2 } = (true, some .frames) := by
  decide

/-- spec 066 FR1, FR9: what can be wrong with image data is named, and the scanlines before it are there. The image has two scanlines of two bytes. -/
theorem problems_of_image_data_are_named :
    let header : Header := ⟨2, 2, .greyscale, 8, false⟩
    let of (data : ByteArray) := let (scanlines, isWhole, problems) := header.decompress data; (scanlines.toList, isWhole, problems)
    let good := store ⟨#[0, 1, 2, 1, 3, 4]⟩
    of good = ([1, 2, 3, 7], true, []) ∧ of (good.push 0) = ([1, 2, 3, 7], true, [.unusedBytes]) ∧
    of (good.extract 0 11) = ([1, 2], false, [.needsInput]) ∧ of (good.extract 0 (good.size - 1)) = ([1, 2, 3, 7], true, [.needsInput]) ∧
    of (store ⟨#[0, 1, 2, 1, 3]⟩) = ([1, 2], false, [.tooShort]) ∧ of (store ⟨#[0, 1, 2, 1, 3, 4, 5]⟩) = ([1, 2, 3, 7], true, [.tooLong]) ∧
    of (store ⟨#[0, 1, 2, 5, 3, 4]⟩) = ([1, 2], false, [.filterType 5]) ∧
    (of (good.set! (good.size - 1) 0)).2 = (true, [.compressed .dataCheck]) := by
  decide +kernel

end Images.PngChunksTest
