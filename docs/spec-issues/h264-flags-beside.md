# In 4:4:4, CABAC asks a macroblock beside for the block of another place

**Clause**: ITU-T H.264, edition of June 2026: §9.3.3.1.1.9, units 50, 65 and 80. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** With CABAC each transform block of 8×8 samples in 4:4:4 begins with a flag that says whether it has levels (`coded_block_flag`). The context of this flag comes from the same flags of the blocks to the left and above. For each of them the process first asks the macroblock that the block lies in whether something is coded there, by one bit of its coded block pattern. In the three units for blocks of 8×8 samples, of Y, Cb and Cr, this bit has the number of the block that is being read, and not that of the block beside it. The transform block that is taken then is the one beside. In the units for blocks of 4×4 samples, 28, 57 and 72, the bit has the number of the block beside.

**What is read.** In all three units the bit has the number of the block beside, as in the units for blocks of 4×4 samples.

**What shows it.** Taken as it stands, the process asks for a flag that was never there: if the block beside has nothing coded and the one that is read has, its flag was neither read nor inferred. With any one of the three units as it is written, 71 of 1,000 random intra pictures in all formats of chroma stop here at such a flag; the other 929 have the same samples either way.

**What decoders do.** The JM reference software 19.1 and FFmpeg 9.1, run on Jan 1 2027, decode all 1,000 pictures, each with the samples that the same macroblocks have when they are written without CABAC. The transcription gives the same ones.

**What the transcription does.** `readings.txt` in `subprojects/codecs/crates/codecs-notation/src/h264/` has the three signs with their places and what is read instead (`slip`). Pictures in 4:4:4 with such blocks are among the examples of §9.3.3.1.1.9 in `examples.txt`.

**Known elsewhere.** Not searched yet. We did not report it.
