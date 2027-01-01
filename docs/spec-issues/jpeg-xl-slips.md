# Places where JPEG XL's text gives other samples than its own suite

**Clause**: ISO/IEC 18181-1:2024, H.5.2, I.2.4, Table F.7, C.2.5, L.2.2 with Table E.6; I.8, F.2; G.2, H.1, H.6.4, I.6, K.4.2. ISO/IEC 18181-2:2026, 9.12, A.2, A.3, A.6, A.7 and A.10.

**What the text says, and what is meant.** A decoder that is written from the text decodes most files of the suite that part 3 belongs to (`testcases` of `libjxl/conformance`), and gives others at these places:

| Clause | What it says | What the suite asks for | A file that shows it |
|---|---|---|---|
| H.5.2 | The sum of five errors is taken modulo 2³², and at the right edge one of them is added once more behind that | the remainder of the whole sum: a sum can be far above 2³² where samples have 32 bits | `lossless_pfm` stops in two of its four groups, and is exact with it |
| I.2.4, the weights of AFV | An interpolated weight stands in row 2x and column 2y, for the number `y * 4 + x` of its table | in row 2y and column 2x: the table isn't symmetric | `upsampling` is off by up to 0.08 in the blocks of this kind |
| Table F.7 | `clamp` is there for `kBlend`, `kMulAdd` and `kMul` where the image has an extra channel | for `kMul` also without one | `mul_no_extra_channels` can't be read |
| F.2 | No frame is kept after its colors are changed (`save_before_ct` is false) in an image that is in XYB and has an ICC profile | only of frames that others can refer to. The last frame of an image isn't one of them, and the text has nothing else for its `save_before_ct` than false | six of its files break the sentence and are decoded: `grayscale`, `patches` and `progressive`, and the same three for level 5 |
| Table E.6 | Nothing about lights below 0, which colors outside of the primaries have | BT.709's straight line goes on below 0; the other functions are those of the opposite light | `bike` is off by up to 0.25 in 135 of its samples |

**JPEG files made again (part 2).** The suite has three packed JPEG files with the file that each comes from, and `libjxl` 0.10.4 packs any other one. By the text as it stands these don't come back:

| Clause | What it says | What the files have |
|---|---|---|
| 9.12, the lines that undo the coding by differences | An index of a block is the one before plus the number that is read | that plus one more: each number says how far a block is from the one behind the last |
| A.10 | A comment's segment is 0xFF, 0xFE and then the bytes of `com_data` | `com_data` begins with 0xFE and the length already, so only 0xFF comes in front |
| A.6 | Nothing about parts of the luma that the two other channels don't have (I.6 of part 1), which are real numbers there | the encoder took them away in whole numbers, by two products with 11 bits behind the point, each rounded: `JpegXl.Jpeg.share` |
| A.6 | Nothing about a progressive scan with the first coefficient and others, which ISO/IEC 10918-1 forbids | such files exist, are packed, and end each run of empty blocks with its first block |
| A.2 and A.7 | The number of a table in the header of a frame is `component_q_idx` | that is the place of the table among those of the box, and the header has the number that the table says there |
| A.3 | Nothing about a segment without any table | it is packed as a table that has no code at all, not even the one that none may use, and comes back with its length alone |
| A.6 | The header of a scan says its band and its bits | in a frame that isn't progressive a scan has whole blocks, whatever its header says; files with other numbers there exist |
| A.2 | The frames of two types with an arithmetic coding can be packed | the box has nothing for such data, and `libjxl` packs no such file. They are refused here |

**A file that breaks its level.** By 9.3 of part 2 a file without a level box is of level 5, and annex M has 16-bit buffers there. `mul_no_extra_channels`, which part 3 lists for level 5, says that it needs more. So `JpegXl.File.decoded` gives the image, and says beside it whether the level is kept.

**What can't be meant.**

- I.8 calls `ScaleF(y, cy)` with the number of blocks for a function whose second argument has to be the number of samples: with 2 it would divide by the cosine of a right angle. `ScaleF(y, 8 * cy)` gives the suite's samples.
- By F.2 a channel's size is that of the frame divided by the largest of the three factors and multiplied by its own. So 1 says that a channel has twice as many samples as one with 0 in both directions, and not half as many.
- Table F.7 reads the `source` of a channel unless `resets_canvas` holds, and F.2 defines that by the mode of the colors. But the table is read for each extra channel as well: by the letter a channel that is blended would have no source where the colors replace all that was there, and one that replaces would have one where the colors are blended. `libjxl` and `jxl-rs` ask for each channel's own mode. No file of the suite shows the difference: in none of them one of the two replaces and the other doesn't.
- G.2.3 and G.4.2 shift the size of a group: by the letter the last column of a channel with fewer samples would be in no group where the width isn't a multiple. What is left of the channel is meant.
- G.2.3 and G.4.2 add a channel to a group only for its columns in it. Where no channel has a sample in a group, by the letter there is a sub-bitstream all the same, with the header of its own that H.1 reads. Nothing is read here, as `libjxl` reads nothing: there is nothing for it to say (`JpegXl.Coded.readGroup`).
- H.1 gives the third channel of the metadata of blocks (G.2.4) the mark that it isn't a part of the image, −1. `libjxl` has 0 for it, and so has this: with it a tree can find it beside the last channel where both are as large.
- G.2.2 doesn't say in which order the three channels of the low frequencies come: Y, X, B. I.5.2 names G.2.3 and means G.2.2, and I.2.4 names Table F.1 and means I.5.
- I.6 doesn't say which factor counts for a transform that is larger than 64 × 64 samples: that of its first tile.
- H.6.4 asks for the last bit of an index and would compare first by 4.3; the bit is meant. Its divisions by 4 are those without a rest.
- K.4.2 divides 0 by 0 for a curve with a single point. Nothing is drawn.
- C.2.5 reads how many times a number is repeated and goes on behind these places; a repetition that would go beyond the last place isn't named. It is refused here.

**What runs.** What the suite asks for, in `JpegXl.Weighted.guess`, `JpegXl.Encoding.weights`, `JpegXl.Blending.read`, `JpegXl.Colors.written`, `JpegXl.scaleOf`, `JpegXl.Header.chromaShift`, `JpegXl.shares`, `JpegXl.Blocks.metadataChannels`, and for part 2 `JpegXl.Jpeg.sums`, `JpegXl.Jpeg.Turn.write`, `JpegXl.Jpeg.share` and `JpegXl.Jpeg.block`. All 27 files of the suite are within the bounds that it gives for them.

**Upstream.** Not looked for yet.
