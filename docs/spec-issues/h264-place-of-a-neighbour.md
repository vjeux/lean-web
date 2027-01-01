# In frames with pairs of macroblocks the place of any macroblock is worked out as if it were of the same kind as the current one

**Clause**: ITU-T H.264, edition of June 2026: §6.4.1, units 13, 14 and 17. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** §6.4.1 gets the address of a macroblock and gives the place of its first luma sample. In a frame whose macroblocks go by pairs (MBAFF), a pair is either two macroblocks of 16 lines one below the other, or two fields, whose lines go by turns. So the lower macroblock of a pair begins 16 lines below the pair's first line, or one line below. Which of the two it is depends, as the text says it, on the current macroblock.

**The problem.** The process is also asked for the place of other macroblocks. Intra prediction (§8.3.1.2, §8.3.2.2, §8.3.3, §8.3.4) asks for that of a neighbour and then takes its samples, every other line if the neighbour is one of a field. When the neighbour's pair is of the other kind, the place is that of other samples.

**What is read.** The macroblock whose address the process was given.

**What shows it.** 600 random streams of frames with pairs, with I, P and B slices and the deblocking filter, run on Jan 1 2027. The text refuses 186 of them, and 414 are shown. Read as it stands, the process gives for none of the 414 the samples of the JM reference software 19.1, nor those of FFmpeg 9.1. Read as above, it gives for all of them the samples of the JM reference software, and for 401 those of FFmpeg too.

**What decoders do.** The JM reference software 19.1 and FFmpeg 9.1 both take the place by the kind of the macroblock that has the samples, as those streams show. The 42 streams of the ITU's conformance suite that have such pairs say the same: read as above, each of them has the samples that are published with it.

**What the transcription does.** `readings.txt` in `subprojects/codecs/crates/codecs-notation/src/h264/` has the signs with their places and what is read instead (`slip`).

**Known elsewhere.** Not searched yet. We did not report it.
