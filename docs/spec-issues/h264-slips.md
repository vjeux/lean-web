# Signs too many or too few, and a wrong name, in H.264's specification

**Clause**: ITU-T H.264, edition of June 2026: §7.3.5.3, §7.4.2.1.1, §8.3.5, §8.4.2.2, §8.5.11, §8.5.11.2 in three places, §8.5.13.1, §8.5.14 in two places, §8.6.1.2, §9.3.3.1.1.7, §9.3.3.1.1.9 in three places, and §D.1.1.

**What the text says.** Seventeen places of its notation cannot be meant as they are written. A unit is a sentence, a formula or a table, counted in its section from 1.

| Section, and where in it | What is there | What is read |
|---|---|---|
| §7.3.5.3, its syntax | one brace fewer closes than opens | one more at its end |
| §7.4.2.1.1, unit 132 | the cropped width is made from a variable that nothing defines, whose index is missing | the width in luma samples, as the height beside it is made from the height in luma samples |
| §8.3.5, unit 7 | the second index of the luma samples has a closing parenthesis too much | without it, as for the chroma samples below |
| §8.4.2.2, unit 34 | where chroma has as many samples as luma, the quarter of a sample comes from a vector that nothing defines, twice: a letter of its name is missing | the chroma vector of the list that is used, as in the cases above it |
| §8.5.11, unit 7 | the chroma DC coefficients that are not transformed: the first index goes over the width of a macroblock and the second one over its height, though the array has a line for each four samples of the height | the two exchanged, as in Equation 8-328, and as the sizes of the array say (§8.5.11, units 2 and 3) |
| §8.5.11.2, unit 16 | the scaling of the chroma DC coefficients in 4:2:2 has, twice, the parameter without the offset for DC, though the case around it asks for the one with it | the one with the offset, as in unit 18 beside it |
| §8.5.11.2, unit 18 | an opening parenthesis too much before the sum | without it |
| §8.5.11.2, unit 18 | the quantization parameter of the chroma DC coefficients has another name in one of its three places | the name of the other two |
| §8.5.13.1, unit 10 | the sum is closed before its second part, so a closing parenthesis is left over | closed behind that part, as in §8.5.12.1 |
| §8.5.14, units 30 and 32 | the width of a chroma sample begins with a small letter, a name that nothing defines | the name with a capital letter, as everywhere else |
| §8.6.1.2, unit 10 | the place of a chroma block is in two variables that nothing in the section gives a value | the two that unit 7, just before, puts the place into |
| §9.3.3.1.1.7, unit 32 | the difference of the vector to the left is compared with 32 twice, and that of the one above never | the one to the left and the one above, as in units 33 to 35 |
| §9.3.3.1.1.9, unit 52 | between two words the space is missing, so that the number 7 stands in no list | with the space |
| §D.1.1, its syntax | the last `else` behind all types of messages has nothing under it, so that the alignment behind it would belong to it, and a message of a reserved type would be read as one without a payload | the structure of §D.1.39, which takes the size of a message and reads so many bytes; nothing else of the text refers to it |
| §9.3.3.1.1.9, units 54 and 69 | the blocks of Cb and Cr in 4:4:4 find those beside them by §6.4.11.5, which is for 4:2:0 and 4:2:2 only (§6.4.11.5, unit 1) | §6.4.11.6, which is for 4:4:4 (§6.4.11.6, unit 1) and has the same names |

**What shows it.** Streams of ITU-T H.264.1 that come to each of these places, decoded on Dec 31 2026 by the JM reference software 19.1 and by FFmpeg 9.1's own decoder, which are written independently of each other. Both give the same bytes.

| Section | Stream | What it has there | MD5 of the decoded planes, from both |
|---|---|---|---|
| §8.3.5 | `CAPCMNL1_Sand_E` | macroblocks whose samples are not coded | ee9968eeefe935f045c6b70be51691eb |
| §7.4.2.1.1 | `CVFC1_Sony_C` | pictures of 352×288 that are cropped to 300×168 | 9fdb17e17d332b5d9752362c9c7ff9b0 |
| §8.5.13.1 | `HPCV_BRCM_A` | transforms of 8×8 samples | 5eafc104844211893e1d8af0b8b66ed6 |
| §7.3.5.3, §8.5.11.2 | `Hi422FR1_SONY_A` | chroma in 4:2:2, whose DC coefficients §8.5.11.2 is about | e9828a1e3fdc1e3c1760e736ced80211 |

Those that came later, in §8.4.2.2, in §8.5.11, in §8.5.11.2, unit 16, and in §8.5.14, were looked at with small pictures of our own, the examples of §8.4.2.2, unit 34, §8.5.11, unit 7, §8.5.11.2, unit 16, and §8.5.14, unit 32, in `examples.txt`: the JM reference software, FFmpeg and the transcription give the same samples.

A program that reads the signs as they are can read none of the pieces with a brace or a parenthesis: one is left over, or an expression is no value. With the name in §7.4.2.1.1 as it is, the cropped width of the second stream has no value, and those of §8.5.14 are no variables of the text. The parameter in §8.5.11.2, unit 16, has a value, but another one than is meant: where the one with the offset is 36, 37 or 38, the shift is by a number below zero. With the text as it is, 35 of 600 random pictures of our own stop, and 11 have other samples than the JM reference software decodes; with the correction all 600 have the same. With the ranges in §8.5.11, unit 7, as they are, each of 75 random streams in 4:2:2 without transforms stops, for half of the array is never set.

Those of §9.3.3.1.1.9 were looked at with 1,000 random intra pictures with CABAC in all formats of chroma: the JM reference software and FFmpeg decode them with the samples that the same macroblocks have without CABAC, and so does the transcription. With unit 54 as it is written, 251 of them stop. What §9.3.3.1.1.7, unit 32, leaves out makes no difference: where the one above is greater than 32 alone, unit 33 gives the same number.

**What the transcription does.** `readings.txt` beside it has those of §9.3.3.1.1.7 and §9.3.3.1.1.9 (`slip`), and `corrections.txt` in `subprojects/codecs/crates/codecs-notation/src/h264/` has each sign with its place and what is read instead. The headers are compared with FFmpeg's, and small intra pictures with those of both programs (suite `codecs/examples`). The four streams above are decoded here whole, with these sums.

**Known elsewhere.** Not searched yet. We reported none of it.
