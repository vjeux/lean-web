# Two streams of the ITU's suite have more decisions than their bytes allow

**Clause**: ITU-T H.264, edition of June 2026: §7.4.2.10, unit 4. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** A picture whose macroblocks are written with the arithmetic code of CABAC has at most so many decisions as its bytes allow: 32 for each three bytes, and one more for each 32 bits that its samples would have without any compression. Whoever makes a stream can add words of zeros behind a slice until that holds.

**The problem.** The stream `HCAFR4_HHI_A` of ITU's conformance suite does not keep to it in 8 of its 10 pictures. Its first one has 871,004 decisions in 74,852 bytes, which allow 836,437. Neither do 2 of the 28 pictures of `PPH444P9_Mitsubishi_A`, whose three planes are coded apart: one of them has 11,099,419 decisions in 996,329 bytes, which allow 11,030,709. That counts all three planes and the samples of one, for a macroblock has no chroma then (§6.2, unit 58). The 242 other streams keep to it, by the decisions that the JM reference software 19.1 counts.

**What decoders do.** FFmpeg 9.1 and the JM reference software 19.1, run on Jan 1 2027, show all pictures of the first stream, and both give the bytes that the ITU has beside it (MD5 e590be1546b7093ea3bdcc5978d7594d). JM shows those of the second one, too, and FFmpeg has no pictures whose planes are coded apart. No sample depends on the condition: it bounds how much work a decoder has for so many bytes.

**What the transcription does.** The condition is written where the last slice of a picture ends (`checks.txt` beside the reader of the text), and a decoder does not ask it (`ignored` in `Codecs/H264/Check.lean`).

**Known elsewhere.** Not searched yet. We did not report it.
