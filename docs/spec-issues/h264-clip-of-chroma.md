# Chroma between samples is cut to the range of luma in 4:4:4

**Clause**: ITU-T H.264, edition of June 2026: §8.4.2.2, units 41 and 42, and §8.4.2.2.1, units 24, 29 and 31 (Equations 8-243, 8-244 and 8-247 to 8-249). A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** In 4:4:4 the samples of Cb and Cr that lie between others are made by the process for luma. That process cuts what its filter gives to the range that a luma sample has. Wherever else a process for luma is done for Cb and Cr, the text says that the function for chroma takes the place of this one (§8.3.4.5, §8.5.5). Here it says nothing of the kind.

**The problem.** Luma and chroma can have two depths. With 9 bits for luma and 14 for chroma, every sample of chroma behind the filter would be cut to 511, where the samples around it can be about 8,000. The weights, the intra prediction and the residual all go by the depth of chroma.

**What decoders do.** The JM reference software 19.1, run on Jan 2 2027, cuts chroma to its own range: in 1,400 random streams with two depths, in all formats of chroma, with both codes, in frames, fields and pairs, every one of the 626 that keep to the other conditions of the text has the samples that the transcription gives with this reading. Where a stream in 4:4:4 has such a vector, the text as it stands gives others. FFmpeg 9.1 refuses two depths.

**What the transcription does.** §8.4.2.2.1 is done for the component whose sample it makes, as the processes of §8.3 and §8.5 are (`components` in `readings.txt` beside the reader of the text).

**Known elsewhere.** Not searched yet. We did not report it.
