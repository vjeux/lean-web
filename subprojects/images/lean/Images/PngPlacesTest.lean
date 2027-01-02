import Images.Png.View
import Images.PngFilesTest

/-!
# PNG: what is missing, where chunks may stand, and which values they have (§5.6, §11, §13.1)

The files are those of `PngFilesTest`, changed in one place each.
-/

namespace Images.PngPlacesTest

open Raster Images.Png Images.Gen.Png Images.PngFilesTest

/-- spec 066 FR1, FR8, FR9: without image data there is no picture. They end with the next chunk, also with one that is not used: here another check value, a second header, and a length that its type has
not. -/
theorem images_need_their_data :
    let of (all : List Chunk) := ((read (fileOf all)).1.static?.map (·.isWhole), problems (fileOf all))
    let line := store ⟨#[0, 0x40]⟩
    let part (from_ to : Nat) := chunkOf ChunkType.IDAT.bytes (line.extract from_ to)
    let parted (between : List Chunk) := of (chunks.take 3 ++ [part 0 5] ++ between ++ [part 5 line.size] ++ chunks.drop 4)
    of (chunks.eraseIdx 3) = (none, [.missing .IDAT], .atEnd) ∧ of (chunks.take 3) = (none, [.endOfStream], .needsInput) ∧ parted [] = (some true, [], .atEnd) ∧
    parted [chunkOf "teXt".toUTF8 .empty] = (some false, [.misplaced 5 .IDAT], .fatal) ∧
    parted [{ chunkOf "teXt".toUTF8 .empty with crc := 1 }] = (some false, [.chunk 4 .crc, .misplaced 5 .IDAT], .fatal) ∧
    parted [chunk 2] = (some false, [.misplaced 4 .tRNS, .misplaced 5 .IDAT], .fatal) ∧
    parted [chunkOf ChunkType.tIME.bytes .empty] = (some false, [.data 4 .tIME, .misplaced 5 .IDAT], .fatal) := by
  decide +kernel

/-- spec 066 FR1, FR8, FR9: the pixels that are there stay when the chunk that has them turns out to be damaged. -/
theorem damaged_image_data_stay :
    let file (i : Nat) := (fileOf (chunks.set 3 { chunk 3 with crc := (chunk 3).crc + 1 })).extract 0 i
    let pixels (i : Nat) := (read (file i)).1.static?.map fun decoded => (decoded.isWhole, decoded.image.pixel 1 0)
    -- The chunk goes from byte 65 up to byte 90.
    problems (file 90) = ([.chunk 3 .crc], .fatal) ∧ pixels 90 = some (true, ⟨0, 0, 255, 128⟩) ∧
    problems (file 89) = ([.endOfStream], .needsInput) ∧ pixels 89 = some (true, ⟨0, 0, 255, 128⟩) ∧ (pixels 80).map (·.1) = some false := by
  decide +kernel

/-- spec 066 FR1, FR9: a chunk that stands where it may not, one that is not there, and data of another size than those of their type. -/
theorem places_and_sizes_are_looked_at :
    problems (fileOf (chunks.drop 1)) = ([.missing .IHDR], .fatal) ∧
    problems (fileOf (chunks.eraseIdx 1)) = ([.value 1 .tRNS .moreAlphasThanColors, .missing .PLTE], .fatal) ∧
    problems (fileOf (chunks.eraseIdx 3)) = ([.missing .IDAT], .atEnd) ∧ insert 4 [chunk 2] = ([.misplaced 4 .tRNS], .atEnd) ∧
    insert 4 (chunksOf [.tEXt ⟨"Title".toUTF8, .empty⟩, .IDAT ⟨.empty⟩]) = ([.misplaced 5 .IDAT], .fatal) ∧
    replace 2 (chunkOf ChunkType.tRNS.bytes .empty) = ([], .atEnd) ∧ insert 1 [chunkOf ChunkType.gAMA.bytes ⟨#[1]⟩] = ([.data 1 .gAMA], .atEnd) ∧
    replace 0 (chunkOf ChunkType.IHDR.bytes ⟨#[1]⟩) = ([.data 0 .IHDR], .fatal) := by
  decide +kernel

/-- spec 066 FR1, FR9: a chunk stands where the lines of table 7 that name it allow it, and not only its own: a suggested palette comes before what is transparent. Of the types that are there,
no more are remembered than can be asked for. -/
theorem places_are_those_of_all_rules :
    hasPlace [some .IHDR, some .tRNS] .PLTE = false ∧ hasPlace [some .IHDR, some .gAMA] .PLTE = true ∧ hasPlace [some .IHDR, some .PLTE] .gAMA = false ∧
    hasPlace [some .IHDR, some .IDAT] .IDAT = true ∧ hasPlace [some .IHDR, some .IDAT, none] .IDAT = false ∧ hasPlace [some .IHDR, some .fcTL] .fcTL = false ∧
    [some .tEXt, none, some .tEXt, none, some .IDAT, none, none, some .tEXt, some .fcTL, some .fdAT, some .fcTL, some .fdAT].foldl remember [some .IHDR] =
      [some .IHDR, some .tEXt, none, some .IDAT, none, some .fcTL, some .fdAT] := by
  decide

/-- spec 066 FR1, FR9: values that the text does not have, and chunks that do not belong together. -/
theorem values_are_looked_at :
    let header (h : IHDR) := replace 0 (chunkWith 3 (.IHDR h))
    header ⟨3, 0, 1, 3, 0, 0, 0⟩ = ([.value 0 .IHDR .noPixels], .fatal) ∧
    header ⟨3, 1, 16, 3, 1, 1, 2⟩ =
      ([.value 0 .IHDR .bitDepth, .value 0 .IHDR .compressionMethod, .value 0 .IHDR .filterMethod, .value 0 .IHDR .interlaceMethod], .fatal) ∧
    header ⟨2 ^ 31, 1, 1, 5, 0, 0, 0⟩ = ([.value 0 .IHDR .integerTooLarge, .value 0 .IHDR .colorType], .fatal) ∧
    replace 1 (chunkOf ChunkType.PLTE.bytes .empty) = ([.value 1 .PLTE .paletteSize], .fatal) ∧
    replace 1 (chunkOf ChunkType.PLTE.bytes ⟨#[1, 2, 3, 4, 5, 6, 7, 8, 9]⟩) = ([.value 1 .PLTE .paletteBeyondDepth], .atEnd) ∧
    replace 2 (chunkOf ChunkType.tRNS.bytes ⟨#[1, 2, 3]⟩) = ([.value 2 .tRNS .moreAlphasThanColors], .atEnd) ∧
    insert 3 (chunksOf [.sPLT ⟨"a".toUTF8, 8, #[]⟩, .sPLT ⟨"b".toUTF8, 8, #[]⟩, .sPLT ⟨"a".toUTF8, 8, #[]⟩]) = ([.samePaletteName 5], .atEnd) ∧
    insert 1 (chunksOf [.iCCP ⟨"a".toUTF8, 0, .empty⟩, .sRGB ⟨0⟩]) = ([.twoProfiles], .atEnd) ∧
    insert 1 (chunksOf [.sRGB ⟨0⟩, .gAMA ⟨50000⟩]) = ([.otherThanSRGB], .atEnd) ∧ insert 1 (chunksOf [.sRGB ⟨0⟩, .gAMA ⟨45455⟩]) = ([], .atEnd) ∧
    insert 1 (chunksOf [.cICP ⟨9, 16, 1, 2⟩]) = ([.value 1 .cICP .matrixCoefficients, .value 1 .cICP .fullRangeFlag], .atEnd) := by
  decide +kernel

end Images.PngPlacesTest
