# One line of a table of contexts has the number of another context

**Clause**: ITU-T H.264, edition of June 2026: §9.3.1.1, unit 31 (Table 9-26). A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** The table has the values with which the contexts 484 to 571 of CABAC begin, two halves of 44 lines beside each other. In the second half the numbers go up by one from line to line, 528, 529 and so on, but for the fourteenth one: between 540 and 542 stands 641.

**What is read.** 541, the number that the line has by its place.

**What shows it.** With 641 the context 541 has no values, though Table 9-11 (unit 12) lists it for the slices of every type, and 641 has two pairs of them, for Table 9-27 has that one with others. The values in the line are those that FFmpeg's own decoder has for 541: of the 4,043 pairs in these tables, each is the same there.

**What decoders do.** The JM reference software 19.1 and FFmpeg 9.1, run on Jan 1 2027, give the same samples for 1,000 random intra pictures of ours with CABAC as for the same macroblocks without it, and so does the transcription. In 4:4:4 the context is one of the map of Cb's blocks (`significant_coeff_flag`).

**What the transcription does.** `readings.txt` in `subprojects/codecs/crates/codecs-notation/src/h264/` has the cell with its place, what it is and what is read (`cell`). A context with two values, one that is listed without values, and one with values that is not listed stop the generator.

**Known elsewhere.** Not searched yet. We did not report it.
