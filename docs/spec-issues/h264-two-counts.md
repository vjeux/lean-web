# Two sets of buffers, and one name for how many each has

**Clause**: ITU-T H.264, edition of June 2026: §D.1.2, its syntax, with §E.1.2 and §E.2.2, unit 4. A unit is a sentence, a formula or a table, counted in its section from 1.

**What the text says.** A sequence can have two sets of parameters for the buffer that its bytes go through: one for all of its units, and one for its slices alone. Each set says for how many buffers it has numbers (§E.1.2), and the two can say different ones. A message at the start of a period has two numbers for each buffer, first for those of the one set and then for those of the other. Its syntax has a loop for each, and both go up to the same element, `cpb_cnt_minus1`.

**The problem.** The structure for a set is read twice, and the element has the value that was read last. So by the letter the first loop has as many turns as the second set has buffers. When the first set has one buffer and the second two, a message is too short by 48 bits, or has others in their place.

**What decoders do.** A stream with one buffer in the first set and two in the second, and another one with two and one. The JM reference software 19.1, run on Jan 2 2027, reads from the first `100, 1` and then `300, 3` and `500, 5`, and from the second `100, 1`, `200, 2` and then `300, 3`: each loop has the count of its own set. So does the part of FFmpeg 9.1 that prints headers (`trace_headers`). The decoder of FFmpeg, by its source (`libavcodec/h264_sei.c`), takes the count of the set that came last for both, and uses the numbers for nothing but to find out whether a message of the kind is there.

**What the transcription does.** Each loop has the count of its own set, for that is what the element says of the set that it stands in (§E.2.2, unit 4): `corrections.txt` beside the reader of the text has both places.

**Known elsewhere.** Not searched yet. We did not report it.
